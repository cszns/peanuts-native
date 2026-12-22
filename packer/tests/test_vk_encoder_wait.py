"""Run the production encoder ring and futex handshake on Linux; mock only driver calls and AArch64 WFE.

By Nociif, from 71f6a73a on branch fix/mkw of inazuma2k8/BananaNative, without its DM_VK_ENC_WAKE part (not in this change).
"""
from pathlib import Path
import shutil
import sys
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class EncoderWait(unittest.TestCase):
    @unittest.skipUnless(shutil.which("cc"), "C compiler required")
    @unittest.skipUnless(sys.platform.startswith("linux"), "needs Linux (linux/futex.h, the encoder's futex)")
    def test_ring_sleep_flush_and_wrap(self):
        src = (ROOT / "engine/gfx/vk_android/vka_enc.c").read_text()
        ring = src[src.index("enum { RING ="):src.index("// ---------- The records:")]
        a = ring.index("static inline uint64_t wait_change(")
        b = ring.index("static uint64_t mono_ns(", a)
        # Linux x86 has no WFE: model an event-stream wake at 100 us. Keep all
        # production publication, flag/sequence ordering, futex and ring code.
        ring = ring[:a] + r'''
        static _Atomic unsigned monitor_waits, replay_waits;
        static inline uint64_t wait_change(_Atomic uint64_t *a, uint64_t old) {
            if (a == &g_head) atomic_fetch_add(&monitor_waits, 1);
            if (a == &g_tail) atomic_fetch_add(&replay_waits, 1);
            uint64_t v = atomic_load_explicit(a, memory_order_acquire);
            if (v == old) { struct timespec ts = {0, 100000}; nanosleep(&ts, NULL); }
            return v;
        }
        ''' + ring[b:]
        # include the worker's real tail batching and statistics, with a portable counter.
        start = src.index("static _Atomic uint32_t g_tail_every")
        worker = src[start:src.index("// ---------- Interface", start)]
        counter = worker.index("static inline uint64_t enc_cnt(")
        worker = worker[:counter] + "#define enc_cnt mono_ns\n" + worker[worker.index("#define KADD", counter):]
        pre = r'''
        #define _GNU_SOURCE
        #include <assert.h>
        #include <errno.h>
        #include <linux/futex.h>
        #include <pthread.h>
        #include <sched.h>
        #include <stdatomic.h>
        #include <stdint.h>
        #include <stdio.h>
        #include <stdlib.h>
        #include <string.h>
        #include <sys/syscall.h>
        #include <time.h>
        #include <unistd.h>
        typedef void *VkCommandBuffer;
        enum { E_WRAP = 0, E_CALL = 1, E_N };   // PEANUTS: the worker records per-call statistics.
        #define VRED(...) do { fprintf(stderr, __VA_ARGS__); abort(); } while (0)
        static void vka_fp_host(const char *thread) { (void)thread; }
        static void vka_perf_thread(int nice) { (void)nice; }
        '''
        driver = r'''
        static uint64_t expected;
        static void run(const hdr *r) {
            const uint64_t *p = (const uint64_t *)(r + 1);
            assert(r->id == E_CALL && p[0] == expected++);
            for (unsigned i = 1; i < (r->size - sizeof *r) / sizeof *p; ++i)
                assert(p[i] == (p[0] ^ (UINT64_C(0x8123987654321000) + i)));
        }
        '''
        post = r'''
        static void idle(void) {
            uint64_t t0 = mono_ns();
            while (!atomic_load(&g_csleep)) {
                assert(mono_ns() - t0 < 2000000000);
                sched_yield();
            }
        }
        static void record(uint64_t seq) {
            size_t n = 64 + seq % 31 * 8;
            hdr *r = rec_alloc(E_CALL, n);
            uint64_t *p = (uint64_t *)(r + 1); p[0] = seq;
            for (unsigned i = 1; i < (n - sizeof *r) / sizeof *p; ++i)
                p[i] = seq ^ (UINT64_C(0x8123987654321000) + i);
            rec_done(n);
        }
        int main(void) {
            assert(atomic_load(&g_replay_spin_ns) == 200000 && atomic_load(&g_consumer_spin_ns) == 200000);
            set_spin(-1, -1);
            assert(!atomic_load(&g_replay_spin_ns) && !atomic_load(&g_consumer_spin_ns));
            set_spin(100001, -1);
            assert(atomic_load(&g_replay_spin_ns) == 100000000 && atomic_load(&g_consumer_spin_ns) == 100000000);
            set_spin(0, 100001);
            assert(!atomic_load(&g_replay_spin_ns) && atomic_load(&g_consumer_spin_ns) == 100000000);
            set_spin(50, 25);
            assert(atomic_load(&g_replay_spin_ns) == 50000 && atomic_load(&g_consumer_spin_ns) == 25000);
            set_spin(200, -1);
            assert(atomic_load(&g_consumer_spin_ns) == 200000);
            g_ring = malloc(RING); assert(g_ring);
            pthread_t th; assert(!pthread_create(&th, NULL, enc_main, NULL));
            idle();
            // A 200 us deadline cannot turn into 64 event-stream wakes.
            assert(atomic_load(&monitor_waits) <= 4);
            // Only the consumer skips WFE. Replay keeps its own budget.
            set_spin(50, 0);
            assert(atomic_load(&g_replay_spin_ns) == 50000 && !atomic_load(&g_consumer_spin_ns));
            unsigned before = atomic_load(&monitor_waits);
            // A record below the normal batch threshold must be forced out by sync.
            record(0); assert(atomic_load(&g_head) == 0);
            wait_tail(g_ph); idle();
            assert(atomic_load(&monitor_waits) == before);
            // Wake a sleeping consumer with a run of batches; the flush at the wait stays mandatory.
            uint64_t seq = 1;
            for (; seq < 500; seq++) record(seq);
            wait_tail(g_ph); idle();
            // Reverse the override. Replay must never use the consumer's budget.
            set_spin(0, 200);
            before = atomic_load(&replay_waits);
            for (; seq < 700; seq++) { record(seq); wait_tail(g_ph); }
            assert(atomic_load(&replay_waits) == before);
            // Many transitions between idle, publishing, and producer tail waits.
            g_batch = 0;
            for (; seq < 20000; seq++) {
                if (!(seq % 97)) set_spin(seq % 2 ? 200 : 0, seq % 3 ? 0 : -1);
                record(seq);
                if (!(seq % 7)) wait_tail(g_ph);
            }
            // Fill past ring capacity with pending unpublished data: rec_alloc must
            // flush before waiting for room. Unequal record sizes force wrap padding.
            g_batch = RING * 2;
            for (; seq < 250000; seq++) record(seq);
            wait_tail(g_ph); idle();
            assert(atomic_load(&g_tail) == g_ph && expected == seq && g_ph > RING * 4);
            puts("production ring: deadlines, zero spin, sleep/wake, flush, capacity and wrap passed");
            return 0;
        }
        '''
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "encoder.c"
            binary = Path(tmp) / "encoder"
            source.write_text(pre + ring + driver + worker + post)
            subprocess.run(["cc", "-O2", "-g", "-std=c11", "-Wall", "-Wextra",
                            "-Wno-unused-function", "-Wno-unused-variable", "-Werror",
                            "-pthread", "-fsanitize=address,undefined", str(source), "-o", str(binary)], check=True)
            subprocess.run([str(binary)], timeout=20, check=True)

    @unittest.skipUnless(shutil.which("cc"), "C compiler required")
    def test_start_reads_both_budgets(self):
        # vka_enc_start as it is: its switch names, defaults and argument order. Only the switch reader and the bypass checks are stubbed.
        src = (ROOT / "engine/gfx/vk_android/vka_enc.c").read_text()
        budgets = src[src.index("static _Atomic uint64_t g_replay_spin_ns"):src.index("static inline int spin_over(")]
        start = src.index("void vka_enc_start(")
        start = src[start:src.index("\n}\n", start) + 3]
        code = r'''
        #include <assert.h>
        #include <stdatomic.h>
        #include <stdint.h>
        #include <stdio.h>
        #include <string.h>
        typedef void *VkCommandBuffer;
        #define VK_NULL_HANDLE NULL
        static const char *keys[2]; static double vals[2]; static int nset;
        static double envf(const char *key, double def) {
            for (int i = 0; i < nset; i++) if (!strcmp(keys[i], key)) return vals[i];
            return def;
        }
        #define VKA_ENVF(key, def) envf(key, def)
        #define VKA_ENV(key, def) ((int)VKA_ENVF(key, def))
        static _Atomic(VkCommandBuffer) g_ecb;
        static uint32_t g_batch;
        static _Atomic uint32_t g_tail_every;
        int vka_gp_active;
        static void coal_config(int kb, uint32_t batch) { assert(kb == 0 && batch == 4096); }
        static void vka_enc_sync(void) {}
        static int vka_nan_on(void) { return 0; }
        static int vka_texstats_on(void) { return 0; }
        static int up(void) { return 1; }
        ''' + budgets + start + r'''
        static void check(const char *k0, double v0, const char *k1, double v1, uint64_t replay, uint64_t consumer) {
            nset = 0;
            if (k0) { keys[nset] = k0; vals[nset++] = v0; }
            if (k1) { keys[nset] = k1; vals[nset++] = v1; }
            static int cb; vka_enc_start(&cb);
            assert(atomic_load(&g_ecb) == &cb);
            assert(atomic_load(&g_replay_spin_ns) == replay && atomic_load(&g_consumer_spin_ns) == consumer);
        }
        int main(void) {
            check("DM_VK_ENC_SPIN", 50, "DM_VK_ENC_CONSUMER_SPIN", 25, 50000, 25000);   // each switch sets its own side
            check(NULL, 0, NULL, 0, 200000, 200000);                                     // unset: 200 us on both sides
            check("DM_VK_ENC_SPIN", 50, NULL, 0, 50000, 50000);                          // the consumer takes the replay's
            check("DM_VK_ENC_CONSUMER_SPIN", 0, NULL, 0, 200000, 0);                     // 0 skips WFE on the encoder side only
            puts("vka_enc_start: switch names, defaults, inheritance and argument order passed");
            return 0;
        }
        '''
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "start.c"
            binary = Path(tmp) / "start"
            source.write_text(code)
            subprocess.run(["cc", "-O2", "-g", "-std=c11", "-Wall", "-Wextra", "-Werror",
                            "-fsanitize=address,undefined", str(source), "-o", str(binary)], check=True)
            subprocess.run([str(binary)], timeout=20, check=True)


if __name__ == "__main__":
    unittest.main()
