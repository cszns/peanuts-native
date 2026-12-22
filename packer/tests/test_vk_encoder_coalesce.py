"""The command encoder's wake coalescing (DM_VK_ENC_COALESCE, engine/gfx/vk_android/vka_enc.c), run on Linux from the production source.

The ring, its publication, the coalescing state, the futex handshakes, the encoder thread and the interface functions (up, vka_enc_start,
vka_enc_sync, vka_enc_switch, vka_enc_stop, vka_enc_stats) are cut from vka_enc.c as they are; only the driver calls, AArch64 WFE, the
cycle counter and the environment readers are stand-ins (as in test_vk_encoder_wait.py). VRED aborts, so the production stall lines
("the replay thread has waited", "woke by its timeout with calls waiting") fail a case at once. Each case runs as its own process.
The separate feedback cases drive the same producer with a scripted clock, wake result and tail progress. They never start a worker.
Mutations must fail in the case that guards each production change.
"""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[2]
ENC = ROOT / "engine/gfx/vk_android/vka_enc.c"


def body(src, head):
    i = src.index(head)
    return src[i:src.index("\n}\n", i) + 3]


def line(src, head):
    i = src.index(head)
    return src[i:src.index("\n", i) + 1]


def harness(src, feedback=False):
    ring = src[src.index("enum { RING ="):src.index("// ---------- The records:")]
    a = ring.index("static inline uint64_t wait_change(")
    b = ring.index("static uint64_t mono_ns(", a)
    ring = ring[:a] + r'''
static inline uint64_t wait_change(_Atomic uint64_t *a, uint64_t old) {   // stand-in for LDAXR + WFE: an event-stream wake every 100 us
    uint64_t v = atomic_load_explicit(a, memory_order_acquire);
    if (v == old) { struct timespec ts = {0, 100000}; nanosleep(&ts, NULL); }
    return v;
}
''' + ring[b:]
    start = src.index("static _Atomic uint32_t g_tail_every")
    worker = src[start:src.index("// ---------- Interface", start)]
    counter = worker.index("static inline uint64_t enc_cnt(")
    worker = worker[:counter] + "#define enc_cnt mono_ns\n" + worker[worker.index("#define KADD", counter):]
    iface = "".join([body(src, "static int up(void) {"), body(src, "void vka_enc_sync(void) {"), body(src, "void vka_enc_start(VkCommandBuffer cb) {"),
                     body(src, "void vka_enc_stop(void) {"), line(src, "void vka_enc_switch(VkCommandBuffer cb) {"),
                     body(src, "void vka_enc_stats(char *b, size_t n, double frames) {")])
    if feedback:
        ring = ring[:ring.index("static long fwait(")] + SCRIPT + ring[ring.index("// WFE budgets"):]
    return PRE + ring + DRIVER + worker + iface + (FEEDBACK if feedback else POST)


PRE = r'''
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
#define VK_NULL_HANDLE NULL
enum { E_WRAP = 0, E_CALL = 1, E_N };
#define VRED(...) do { fprintf(stderr, "[RED] " __VA_ARGS__); fputc('\n', stderr); abort(); } while (0)
#define VLOG(...) do { fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); } while (0)
static int VKA_ENV(const char *k, int d) { const char *e = getenv(k); return e && *e ? atoi(e) : d; }
static double VKA_ENVF(const char *k, double d) { const char *e = getenv(k); return e && *e ? atof(e) : d; }
static int vka_gp_active;
static int vka_nan_on(void) { return 0; }
static int vka_texstats_on(void) { return 0; }
static void vka_fp_host(const char *thread) { (void)thread; }
static void vka_perf_thread(int nice) { (void)nice; }
'''

DRIVER = r'''
static uint64_t expected;
static void run(const hdr *r) {   // the "driver": every call in order, its bytes intact
    const uint64_t *p = (const uint64_t *)(r + 1);
    assert(r->id == E_CALL && p[0] == expected++);
    for (unsigned i = 1; i < (r->size - sizeof *r) / sizeof *p; ++i) assert(p[i] == (p[0] ^ (UINT64_C(0x8123987654321000) + i)));
}
'''

POST = r'''
static uint64_t seq;
static VkCommandBuffer CB = (VkCommandBuffer)0x1000;
static void record_n(size_t n) {   // one call of n bytes (8-byte multiple) through rec_alloc / rec_done, as BEGIN / END do
    hdr *r = rec_alloc(E_CALL, n); uint64_t *p = (uint64_t *)(r + 1); p[0] = seq;
    for (unsigned i = 1; i < (n - sizeof *r) / sizeof *p; ++i) p[i] = seq ^ (UINT64_C(0x8123987654321000) + i);
    seq++; rec_done(n);
}
static void record(void) { record_n(64 + seq % 31 * 8); }
static uint64_t now(void) { return mono_ns(); }
// The encoder thread is asleep in its futex wait (not spinning, not about to sleep): its current system call is futex
static int parked(void) {
    char p[64], b[64]; snprintf(p, sizeof p, "/proc/self/task/%d/syscall", vka_enc_tid());
    FILE *f = fopen(p, "r"); if (!f) return -1;
    int ok = fgets(b, sizeof b, f) != NULL; fclose(f);
    return ok && atol(b) == SYS_futex && atomic_load(&g_csleep);
}
static void wait_parked(void) {
    uint64_t t0 = now();
    for (;;) { int k = parked(); if (k < 0) { puts("SKIP no /proc syscall"); exit(77); } if (k) return; assert(now() - t0 < 2000000000ull); usleep(100); }
}
static void start(void) { vka_enc_start(CB); assert(vka_enc_tid() || g_up > 0); }
static void until_tid(void) { uint64_t t0 = now(); while (!vka_enc_tid()) { assert(now() - t0 < 2000000000ull); usleep(100); } }
static void drained(void) { assert(atomic_load(&g_tail) == g_ph && expected == seq); }
static void flush_by(int how) {   // the production flush points
    uint64_t t0 = now();
    if (how == 0) vka_enc_sync(); else if (how == 1) { vka_enc_switch(CB); vka_enc_sync(); } else { vka_enc_stop(); start(); }
    assert(now() - t0 < 50000000ull);   // no flush waits out a sleep: 50 ms against the 1 s futex bound
    drained();
}

static int case_default(void) {   // DM_VK_ENC_COALESCE unset: every batch hand-off wakes a sleeping encoder at once, nothing is held
    start(); until_tid(); wait_parked();
    uint64_t w0 = g_n_attempts;
    while (g_pub == 0) record();
    assert(g_n_decisions == 1 && g_n_unblocks <= g_n_attempts);
    assert(g_n_attempts == w0 + 1 && !g_coal_held && !atomic_load(&g_coal_hold) && g_coal_cfg == 0);
    uint64_t t0 = now(); while (atomic_load(&g_tail) < g_pub) { assert(now() - t0 < 1000000000ull); usleep(50); }   // no flush needed
    for (int i = 0; i < 20000; i++) { record(); if (!(i % 997)) flush_by(i % 3); }
    flush_by(0); assert(g_n_coal == 0 && !g_coal_held);
    puts("default: no deferred wake attempts"); return 0;
}
static int case_hold(void) {   // a hand-off to a sleeping encoder under the size leaves it asleep; enough waiting calls wake it without a flush
    setenv("DM_VK_ENC_COALESCE", "16", 1); setenv("DM_VK_ENC_CONSUMER_SPIN", "0", 1); setenv("DM_VK_ENC_BATCH", "4096", 1);
    start(); until_tid(); assert(g_coal_cfg == 16384 && g_coal_cur == 16384); wait_parked();
    uint64_t w0 = g_n_attempts;
    while (g_pub == 0) record();
    assert(g_n_attempts == w0 && g_coal_held && atomic_load(&g_coal_hold) && g_n_coal == 1);
    usleep(20000); assert(parked() == 1 && atomic_load(&g_tail) == 0);   // still asleep, nothing taken
    while (g_n_attempts == w0) record();   // the hand-off that brings 16 KB waiting wakes it
    assert(g_ph - atomic_load(&g_tail) >= 16384 || atomic_load(&g_tail) > 0);
    assert(!g_coal_held && !atomic_load(&g_coal_hold));
    flush_by(0);
    puts("hold: wake deferred under the threshold and attempted at it"); return 0;
}
static int case_boundary(void) {   // the flush finds everything handed over already (g_pub == g_ph) while a coalesced hand-off left the encoder asleep
    setenv("DM_VK_ENC_COALESCE", "64", 1); setenv("DM_VK_ENC_CONSUMER_SPIN", "0", 1); setenv("DM_VK_ENC_BATCH", "4096", 1);
    start(); until_tid();
    for (int i = 0; i < 300; i++) {
        g_coal_cur = g_coal_cfg;   // the size's adaptation has its own case (adapt); here every flush must find a held encoder
        wait_parked();
        uint64_t w0 = g_n_attempts;
        for (int k = 0; k < 4096 / 64; k++) record_n(64);   // exactly one batch: the last call's rec_done hands it over
        assert(g_pub == g_ph && g_coal_held && g_n_attempts == w0);
        flush_by(i % 3);
        assert(!g_coal_held);
    }
    assert(g_n_decisions >= g_n_attempts && g_n_attempts >= g_n_unblocks && g_n_unblocks > 0);
    puts("boundary: 300 forced flushes, confirmed futex unblocks"); return 0;
}
static int case_fullring(void) {   // three rings of unequal calls (wrap padding) with no flush but the last: coalescing at its largest (1 MB, an eighth
    // of the ring, so a held encoder is always woken before the ring is full) over 64 KB batches; the ring's own waits (rec_alloc) when the encoder falls behind
    setenv("DM_VK_ENC_COALESCE", "1024", 1); setenv("DM_VK_ENC_CONSUMER_SPIN", "0", 1); setenv("DM_VK_ENC_BATCH", "65536", 1);
    start(); until_tid(); assert(g_coal_cfg == 1024 * 1024 && g_batch == 65536 && g_coal_cfg * 8 <= RING);
    uint64_t r = 1;
    while (g_ph < 3ull * RING) { record(); r = r * 6364136223846793005ull + 1; if (!(r >> 52)) usleep(300); }   // pauses: the encoder drains and sleeps
    assert(g_n_coal > 0);   // hand-offs did leave it asleep
    flush_by(0); assert(g_ph > 3ull * RING);
    printf("full ring: three rings of calls, %llu deferred hand-offs, %llu wake attempts\n", (unsigned long long)g_n_coal, (unsigned long long)g_n_attempts); return 0;
}
static int case_timeout_hold(void) {   // calls held longer than the encoder's 1 s futex bound: no stall line, the flush still takes them
    setenv("DM_VK_ENC_COALESCE", "64", 1); setenv("DM_VK_ENC_CONSUMER_SPIN", "0", 1); setenv("DM_VK_ENC_BATCH", "4096", 1);
    start(); until_tid(); wait_parked();
    while (g_pub == 0) record();
    assert(g_coal_held);
    usleep(1300000);   // the encoder's futex wait times out with calls waiting (held back on purpose)
    flush_by(0);
    puts("timeout hold: a held sleep past the futex bound is not reported as lost"); return 0;
}
static int case_adapt(void) {   // the size's rules (coal_config, coal_adapt)
    coal_config(0, 4096); assert(!g_coal_cfg && !g_coal_cur);
    coal_config(-5, 4096); assert(!g_coal_cfg);
    coal_config(5000, 4096); assert(g_coal_cfg == 1024 * 1024 && g_coal_cur == g_coal_cfg);
    coal_config(64, 4096); assert(g_coal_cfg == 65536 && g_coal_cur == 65536);
    coal_adapt(150000, 4096); assert(g_coal_cur == 32768);
    for (int i = 0; i < 10; i++) coal_adapt(150000, 4096);
    assert(g_coal_cur == 4096);   // down to the batch: never holds
    coal_config(64, 4096); assert(g_coal_cur == 4096);   // same setting preserves the floor
    coal_config(64, 2048);   // a smaller batch allows holds again
    coal_adapt(50000, 2048); assert(g_coal_cur == 4096);
    coal_adapt(1000, 2048); assert(g_coal_cur == 8192);
    for (int i = 0; i < 10; i++) coal_adapt(0, 2048);
    assert(g_coal_cur == 65536);   // and back to the configured size
    coal_config(64, 4096); assert(g_coal_cur == 65536);                            // the same setting keeps the size
    coal_config(2, 4096); assert(g_coal_cfg == 2048 && g_coal_cur == 2048);       // under the batch: it can never hold
    coal_config(64, 0);
    for (int i = 0; i < 40; i++) coal_adapt(150000, 0);
    assert(g_coal_cur == 1);
    puts("adapt: sizes, bounds and floor"); return 0;
}
static int case_storm(void) {   // everything at once, with live setting changes at each start
    start(); until_tid();
    uint64_t r = 0x9e3779b97f4a7c15ull;
    static const char *const kb[] = {"0", "8", "64", "256", "1024"}, *const sp[] = {"0", "25", "200"}, *const bt[] = {"0", "4096", "8192", "65536"};
    for (int i = 0; i < 250000; i++) {
        record();
        r ^= r << 13; r ^= r >> 7; r ^= r << 17;
        if (r % 211 == 0) flush_by((int)(r >> 32) % 2);
        if (r % 4999 == 0) { setenv("DM_VK_ENC_COALESCE", kb[(r >> 8) % 5], 1); setenv("DM_VK_ENC_CONSUMER_SPIN", sp[(r >> 16) % 3], 1);
                             setenv("DM_VK_ENC_SPIN", sp[(r >> 24) % 3], 1); setenv("DM_VK_ENC_BATCH", bt[(r >> 40) % 4], 1); flush_by(2); }
        if (r % 3001 == 0) usleep(200);   // the replay off doing other work: the encoder drains and sleeps
    }
    flush_by(0);
    char b[512]; vka_enc_stats(b, sizeof b, 1.0); assert(strstr(b, "encoder wake decisions") && strstr(b, "wake attempts") && strstr(b, "confirmed unblocks"));
    setenv("DM_VK_ENC_COALESCE", "64", 1); flush_by(2); record(); flush_by(0); vka_enc_stats(b, sizeof b, 1.0);
    assert(strstr(b, "deferred hand-offs (DM_VK_ENC_COALESCE"));
    printf("storm: %llu calls in order; %s\n", (unsigned long long)seq, b); return 0;
}
int main(int argc, char **argv) {
    assert(argc == 2);
    const char *c = argv[1];
    int rc = !strcmp(c, "default") ? case_default() : !strcmp(c, "hold") ? case_hold() : !strcmp(c, "boundary") ? case_boundary() : !strcmp(c, "fullring") ? case_fullring()
           : !strcmp(c, "timeout_hold") ? case_timeout_hold() : !strcmp(c, "adapt") ? case_adapt() : !strcmp(c, "storm") ? case_storm() : 2;
    return rc;
}
'''

# Only the single-threaded cases use this clock. No time passes except in the wake and the wait for the tail.
SCRIPT = r'''
static uint64_t clock_ns, wake_ns, drain_ns;
static long result = 1;
static unsigned attempts;
static uint64_t mono_ns(void) { return clock_ns; }
static long fwake(_Atomic uint32_t *a) { assert(a == &g_cseq); attempts++; clock_ns += wake_ns; return result; }
static long fwait(_Atomic uint32_t *a, uint32_t v) { (void)a; (void)v; abort(); }
static uint64_t wait_change(_Atomic uint64_t *a, uint64_t old) {
    assert(a == &g_tail && !g_csleep && g_head > old);
    clock_ns += drain_ns;
    g_tail = g_head;
    return g_tail;
}
'''

FEEDBACK = r'''
static VkCommandBuffer cb = (VkCommandBuffer)0x1000;
static void hold(void) {
    assert(g_ph == g_tail && !g_coal_held);
    g_csleep = 1;
    rec_done(4096);
    assert(g_coal_held && g_head == g_ph && g_pub == g_ph);
}
static void drain(uint64_t ns) {
    drain_ns = ns;
    vka_enc_sync();
    assert(g_tail == g_ph && !g_coal_held && !g_coal_hold);
}
int main(int argc, char **argv) {
    assert(argc == 2);
    const char *c = argv[1];
    setenv("DM_VK_ENC_COALESCE", "64", 1);
    g_up = 1;   // up() succeeds without starting the worker
    vka_enc_start(cb);
    hold();
    if (!strcmp(c, "pressure")) {
        g_ring = calloc(1, RING);
        assert(g_ring);
        drain_ns = 150000;
        rec_alloc(E_CALL, RING - 2048);   // wrap, then wait for space with a held batch
        assert(attempts == 1 && g_tail == RING && !g_coal_held && g_coal_cur == 65536);
        rec_done(RING - 2048);
        drain(150000);
        assert(g_coal_cur == 65536 && "space wait leaked into sync");
        free(g_ring);
    } else if (!strcmp(c, "switch")) {
        vka_enc_switch(cb);
        assert(attempts == 1 && !g_coal_held && g_tail < g_head);
        g_tail = g_head;   // the part completed before an unrelated partial batch
        g_csleep = 1; rec_done(64); drain(150000);
        assert(attempts == 2 && g_coal_cur == 65536 && "part switch leaked into sync");
    } else if (!strcmp(c, "threshold")) {
        rec_done(65536 - 4096);   // regular publication reaches the threshold before sync
        assert(attempts == 1 && !g_coal_held);
        drain(150000);
        assert(g_coal_cur == 65536 && "threshold release leaked into sync");
    } else if (!strcmp(c, "expired")) {
        g_tail = g_head;   // timeout drained the hold, then the encoder went back to sleep
        rec_done(64); drain(150000);
        assert(attempts == 1 && g_coal_cur == 65536 && "old head already consumed");
    } else if (!strcmp(c, "miss")) {
        result = 0; drain(150000);
        assert(g_coal_cur == 65536 && "no task unblocked");
        hold(); result = -1; drain(150000);
        assert(g_coal_cur == 65536 && "failed wake");
        hold(); result = 1; drain(50000);
        char b[512]; vka_enc_stats(b, sizeof b, 1);
        assert(strstr(b, "wake decisions 3.0, wake attempts 3.0, confirmed unblocks 1.0") && strstr(b, "3.0 deferred hand-offs"));
        rec_done(64); drain(0); vka_enc_stats(b, sizeof b, 1);
        assert(strstr(b, "wake decisions 0.0, wake attempts 0.0, confirmed unblocks 0.0") && strstr(b, "0.0 deferred hand-offs"));
    } else if (!strcmp(c, "restart")) {
        drain_ns = 150000; vka_enc_stop();
        assert(!g_ecb && g_tail == g_ph && g_coal_cur == 32768);
        vka_enc_start(cb);
        assert(g_ecb == cb && g_coal_cur == 32768 && "start erased stop feedback");
    } else if (!strcmp(c, "bounds")) {
        wake_ns = 60000; drain(50000);   // only the sum exceeds 100 us
        assert(g_coal_cur == 32768 && "wake cost omitted");
        wake_ns = 0;
        hold(); drain(100000); assert(g_coal_cur == 32768);
        hold(); drain(20000); assert(g_coal_cur == 32768);
        hold(); drain(19999); assert(g_coal_cur == 65536 && "fast held drain must grow");
    } else {
        drain(150000);
        assert(g_coal_cur == 32768 && "slow held drain must shrink");
        if (!strcmp(c, "empty")) {
            drain(0); drain(0);
            assert(attempts == 1 && g_coal_cur == 32768 && "empty sync changed size");
        } else if (!strcmp(c, "unheld")) {
            g_csleep = 1; rec_done(64); drain(150000);
            assert(attempts == 2 && g_coal_cur == 32768 && "slow unheld drain changed size");
            rec_done(64); drain(1000);
            assert(g_coal_cur == 32768 && "fast unheld drain changed size");
        } else {
            assert(!strcmp(c, "slow"));
            for (unsigned size = 16384; size >= 4096; size /= 2) {
                hold(); drain(150000); assert(g_coal_cur == size && "consecutive slow drains");
            }
            g_csleep = 1; rec_done(4096); drain(1000);
            assert(!g_coal_held && g_coal_cur == 4096 && "batch floor");
        }
    }
    return 0;
}
'''

# One production mutation each, with the case and diagnostic that must catch it.
MUTANTS = {
    "flush skips a held encoder": ("g_pub == g_ph && !g_coal_held", "g_pub == g_ph", "boundary", "the replay thread has waited"),
    "a flush is coalesced too": ("return publish(1);", "return publish(0);", "boundary", "the replay thread has waited"),
    "held sleeps reported as lost": (" && !atomic_load_explicit(&g_coal_hold, memory_order_relaxed)) {", ") {", "timeout_hold", "woke by its timeout with calls waiting"),
    "grow on idle": ("if (pending && unblocked)", "if (!pending) coal_adapt(0, g_batch); else if (unblocked)", "empty", "empty sync changed size"),
    "sample an old hold": ("g_coal_held && atomic_load_explicit(&g_tail, memory_order_acquire) < g_pub", "g_coal_held", "expired", "old head already consumed"),
    "count every attempt as an unblock": ("if (fwake(&g_cseq) != 1) return 0;", "fwake(&g_cseq);", "miss", "no task unblocked"),
    "omit the wake cost": ("int unblocked = flush_pub();", "int unblocked = flush_pub(); t0 = mono_ns();", "bounds", "wake cost omitted"),
}


@unittest.skipUnless(shutil.which("cc"), "C compiler required")
@unittest.skipUnless(sys.platform.startswith("linux"), "needs Linux (linux/futex.h, /proc/self/task/<tid>/syscall)")
class EncoderCoalesce(unittest.TestCase):
    CASES = ("default", "hold", "boundary", "fullring", "timeout_hold", "adapt", "storm")
    FEEDBACK_CASES = ("empty", "restart", "pressure", "slow", "unheld", "switch", "threshold", "expired", "miss", "bounds")

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.src = ENC.read_text(encoding="utf-8")

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def build(self, src, name, sanitize="address,undefined", compiler="cc", feedback=False):
        c = Path(self.tmp.name) / f"{name}.c"
        exe = Path(self.tmp.name) / name
        c.write_text(harness(src, feedback))
        subprocess.run([compiler, "-O1", "-g", "-std=gnu11", "-Wall", "-Wextra", "-Wno-unused-function", "-Wno-unused-variable", "-Werror",
                        "-pthread", f"-fsanitize={sanitize}", str(c), "-o", str(exe)], check=True)
        return exe

    def run_case(self, exe, case, timeout=60):
        env = {k: v for k, v in os.environ.items() if not k.startswith("DM_VK_ENC")}
        env.setdefault("ASAN_OPTIONS", "detect_leaks=0")
        t0 = time.monotonic()
        p = subprocess.run([str(exe), case], env=env, capture_output=True, text=True, timeout=timeout)
        if p.returncode == 77:
            self.skipTest(p.stdout.strip())
        return p, time.monotonic() - t0

    def test_production_cases(self):
        exe = self.build(self.src, "coalesce")
        for case in self.CASES:
            with self.subTest(case=case):
                p, _ = self.run_case(exe, case)
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)

    def test_drain_feedback(self):
        exe = self.build(self.src, "feedback", feedback=True)
        for case in self.FEEDBACK_CASES:
            with self.subTest(case=case):
                p, _ = self.run_case(exe, case, timeout=5)
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)

    @unittest.skipUnless(shutil.which("clang"), "ThreadSanitizer build (GCC rejects the ring's atomic_thread_fence under -fsanitize=thread)")
    def test_production_cases_tsan(self):
        exe = self.build(self.src, "coalesce_tsan", "thread", "clang")
        for case in ("boundary", "storm"):
            with self.subTest(case=case):
                p, _ = self.run_case(exe, case, timeout=180)
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                self.assertNotIn("ThreadSanitizer", p.stderr)

    def test_mutations_fail_fast(self):
        for what, (old, new, case, line) in MUTANTS.items():
            with self.subTest(mutant=what):
                self.assertEqual(self.src.count(old), 1, f"the guarded production line moved: {old!r}")
                exe = self.build(self.src.replace(old, new), "mutant", feedback=case in self.FEEDBACK_CASES)
                p, took = self.run_case(exe, case, timeout=30)
                self.assertNotEqual(p.returncode, 0, f"{what}: {case} passed with the mutation")
                self.assertIn(line, p.stderr, p.stderr[-2000:])
                self.assertLess(took, 8.0, f"{what}: {case} took {took:.1f} s to fail")

    def test_default_is_off(self):
        self.assertIn('coal_config(VKA_ENV("DM_VK_ENC_COALESCE", 0), g_batch)', self.src)
        self.assertIsNotNone(re.search(r'^DM_VK_ENC_COALESCE\t', (ROOT / "peanuts-docs/reference/env_switches.tsv").read_text(encoding="utf-8"), re.M))
        self.assertIn('"DM_VK_ENC_COALESCE"', (ROOT / "engine/gfx/vk_android/vka_ctl.c").read_text(encoding="utf-8"), "registered as live")


if __name__ == "__main__":
    unittest.main()
