#!/usr/bin/env python3
"""Cold-path hardware differential check for the 6 proved leanSPHINCS callees on x86-64.

Usage:
  diff_callees_cpu.py --unexecuted FILE [--update-sites] [--elf PATH] [--undef-seed N]

Directly invokes `memcpy`, `memset`, `Hasher::update`, `Hasher::finalize` and `keccak256::hash` (and
transitively `keccak_f`) inside the real linked Linux x86-64 ELF (`liblean_pq_native.so`) across cold-path
edge lengths (0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 135, 136, 137, 272, 273) and
unaligned pointer offsets (+0, +1, +3, +5, +7) under `ptrace(PTRACE_SINGLESTEP)`, asserting
bit-for-bit `rip`, 16 GPRs and every status flag that Kraken defines at every instruction, and the
output buffer at return, against Kraken `step1`.

The instruction sites of those callees that no case executes must be exactly the committed list
`--unexecuted` (`symbol+0xoffset` per line); `--update-sites` rewrites it.
"""

import argparse
import json
import os
import pathlib
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import linked_layout  # noqa: E402


CALLEE_TRACER_C = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

// With DIFF_DF set, a callee is entered with the direction flag set (DF = 1), which the ABI forbids: the check that the
// proved code neither reads nor changes it. DF is clear again before any library call.
static int g_df;
#define DF_ON() do { if (g_df) __asm__ volatile("std" ::: "cc", "memory"); } while (0)
#define DF_OFF() do { __asm__ volatile("cld" ::: "cc", "memory"); } while (0)

typedef void *(*memcpy_fn_t)(void *, const void *, size_t);
typedef void *(*memset_fn_t)(void *, int, size_t);
typedef void *(*update_fn_t)(void *, const void *, size_t);
typedef void (*finalize_fn_t)(void *, const void *);
typedef void (*hash_fn_t)(void *, const void *, size_t);

struct BufDesc {
    uint64_t addr;
    uint64_t len;
    uint32_t writable;
    uint32_t pad;
};

struct CaseHeader {
    uint32_t done;
    uint32_t num_init;
    uint64_t target_vaddr;
    char callee[96];
    char name[96];
    struct BufDesc init_bufs[2];
    uint64_t expect_addr;
    uint64_t expect_len;
};

static uint64_t find_load_bias(pid_t pid, const char *elf_real, uint64_t first_load_diff) {
    char path[128];
    snprintf(path, sizeof(path), "/proc/%d/maps", pid);
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen maps"); exit(3); }
    char line[1024];
    int found = 0;
    uint64_t best_off = ~0ULL;
    uint64_t best_bias = 0;
    while (fgets(line, sizeof(line), f)) {
        unsigned long long start = 0, end = 0, foff = 0;
        char perms[16], dev[32], mapped[512];
        mapped[0] = '\0';
        int n = sscanf(line, "%llx-%llx %15s %llx %31s %*s %511[^\n]", &start, &end, perms, &foff, dev, mapped);
        if (n < 6) continue;
        char *p = mapped;
        while (*p == ' ' || *p == '\t') p++;
        char resolved[4096];
        if (!realpath(p, resolved)) continue;
        if (strcmp(resolved, elf_real) != 0) continue;
        if (!found || foff < best_off) {
            found = 1;
            best_off = foff;
            best_bias = (uint64_t)start - (uint64_t)foff - first_load_diff;
        }
    }
    fclose(f);
    if (!found) { fprintf(stderr, "ELF %s not found in /proc/%d/maps\n", elf_real, pid); exit(4); }
    return best_bias;
}

static void read_child_mem(pid_t pid, uint64_t addr, uint8_t *buf, size_t len) {
    if (len == 0) return;
    char path[128];
    snprintf(path, sizeof(path), "/proc/%d/mem", pid);
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen mem"); exit(5); }
    if (fseeko(f, (off_t)addr, SEEK_SET) != 0) { perror("fseeko mem"); exit(5); }
    if (fread(buf, 1, len, f) != len) { perror("fread mem"); exit(5); }
    fclose(f);
}

static void write_hex_json(FILE *f, const uint8_t *buf, size_t len) {
    fputc('"', f);
    for (size_t i = 0; i < len; i++) fprintf(f, "%02x", buf[i]);
    fputc('"', f);
}

static void write_regs_record(FILE *f, const struct user_regs_struct *r) {
    uint64_t rec[18] = {
        r->rip, r->rax, r->rbx, r->rcx, r->rdx, r->rsi, r->rdi, r->rbp, r->rsp,
        r->r8, r->r9, r->r10, r->r11, r->r12, r->r13, r->r14, r->r15, r->eflags
    };
    if (fwrite(rec, sizeof(uint64_t), 18, f) != 18) {
        perror("fwrite trace");
        exit(6);
    }
}

static void write_all(int fd, const void *buf, size_t n) {
    const uint8_t *p = (const uint8_t *)buf;
    while (n > 0) {
        ssize_t r = write(fd, p, n);
        if (r <= 0) { perror("write pipe"); _exit(20); }
        p += r;
        n -= (size_t)r;
    }
}

static int read_all(int fd, void *buf, size_t n) {
    uint8_t *p = (uint8_t *)buf;
    while (n > 0) {
        ssize_t r = read(fd, p, n);
        if (r == 0) return 0;
        if (r < 0) { perror("read pipe"); exit(21); }
        p += r;
        n -= (size_t)r;
    }
    return 1;
}

static void fill_pattern(uint8_t *buf, size_t len, uint8_t seed) {
    for (size_t i = 0; i < len; i++) buf[i] = (uint8_t)((i * 37u + seed * 13u + 5u) & 0xffu);
}

int main(int argc, char **argv) {
    if (argc < 11) {
        fprintf(stderr, "usage: tracer ELF_SO FIRST_LOAD_DIFF MEMCPY_V MEMSET_V UPDATE_V FINALIZE_V HASH_V OUT_DIR BATCH_JSON BIAS_OUT\n");
        return 2;
    }
    g_df = getenv("DIFF_DF") != NULL;
    const char *elf_so = argv[1];
    uint64_t first_load_diff = strtoull(argv[2], NULL, 0);
    uint64_t v_memcpy = strtoull(argv[3], NULL, 0);
    uint64_t v_memset = strtoull(argv[4], NULL, 0);
    uint64_t v_update = strtoull(argv[5], NULL, 0);
    uint64_t v_finalize = strtoull(argv[6], NULL, 0);
    uint64_t v_hash = strtoull(argv[7], NULL, 0);
    const char *out_dir = argv[8];
    const char *batch_json_path = argv[9];
    const char *bias_out_path = argv[10];

    char elf_real[4096];
    if (!realpath(elf_so, elf_real)) { perror("realpath"); return 2; }

    int pfd[2];
    if (pipe(pfd) != 0) { perror("pipe"); return 2; }

    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 2; }
    if (pid == 0) {
        close(pfd[0]);
        if (ptrace(PTRACE_TRACEME, 0, NULL, NULL) != 0) { perror("PTRACE_TRACEME"); _exit(10); }
        void *h = dlopen(elf_real, RTLD_NOW);
        if (!h) { fprintf(stderr, "dlopen: %s\n", dlerror()); _exit(11); }

        uint64_t bias = find_load_bias(getpid(), elf_real, first_load_diff);
        memcpy_fn_t fn_memcpy = (memcpy_fn_t)(uintptr_t)(bias + v_memcpy);
        memset_fn_t fn_memset = (memset_fn_t)(uintptr_t)(bias + v_memset);
        update_fn_t fn_update = (update_fn_t)(uintptr_t)(bias + v_update);
        finalize_fn_t fn_finalize = (finalize_fn_t)(uintptr_t)(bias + v_finalize);
        hash_fn_t fn_hash = (hash_fn_t)(uintptr_t)(bias + v_hash);

        static uint8_t dst_buf[512] __attribute__((aligned(64)));
        static uint8_t src_buf[512] __attribute__((aligned(64)));
        static uint8_t hasher_buf[344] __attribute__((aligned(64)));
        static uint8_t out_buf[64] __attribute__((aligned(64)));

        struct CaseHeader hdr;

        // 1. memcpy cold-path cases: lengths x alignments
        const size_t mc_lens[] = {0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 136};
        const size_t mc_aligns[][2] = {{0, 0}, {1, 1}, {0, 3}, {3, 0}, {5, 2}};
        for (size_t li = 0; li < sizeof(mc_lens)/sizeof(mc_lens[0]); li++) {
            size_t len = mc_lens[li];
            for (size_t ai = 0; ai < sizeof(mc_aligns)/sizeof(mc_aligns[0]); ai++) {
                // Keep total cases crisp: all alignments for small/boundary lengths, (0,0)+(3,0) for large.
                if (len > 33 && ai >= 2) continue;
                size_t doff = mc_aligns[ai][0];
                size_t soff = mc_aligns[ai][1];
                fill_pattern(dst_buf, sizeof(dst_buf), (uint8_t)(0xa0 + li));
                fill_pattern(src_buf, sizeof(src_buf), (uint8_t)(0x10 + li + ai));
                memset(&hdr, 0, sizeof(hdr));
                hdr.done = 0;
                hdr.num_init = 2;
                hdr.target_vaddr = bias + v_memcpy;
                snprintf(hdr.callee, sizeof(hdr.callee), "memcpy");
                snprintf(hdr.name, sizeof(hdr.name), "memcpy_n%zu_d%zu_s%zu", len, doff, soff);
                hdr.init_bufs[0] = (struct BufDesc){ (uint64_t)(uintptr_t)(dst_buf + doff), len, 1, 0 };
                hdr.init_bufs[1] = (struct BufDesc){ (uint64_t)(uintptr_t)(src_buf + soff), len, 0, 0 };
                hdr.expect_addr = (uint64_t)(uintptr_t)(dst_buf + doff);
                hdr.expect_len = len;
                write_all(pfd[1], &hdr, sizeof(hdr));
                raise(SIGSTOP);
                DF_ON();
                void *ret = fn_memcpy(dst_buf + doff, src_buf + soff, len);
                DF_OFF();
                if (ret != dst_buf + doff) _exit(30);
            }
        }

        // 2. memset cold-path cases: lengths x alignments x fill values
        const size_t ms_lens[] = {0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 136};
        const size_t ms_aligns[] = {0, 1, 3, 7};
        const int ms_vals[] = {0x00, 0x5a, 0xff};
        for (size_t li = 0; li < sizeof(ms_lens)/sizeof(ms_lens[0]); li++) {
            size_t len = ms_lens[li];
            for (size_t ai = 0; ai < sizeof(ms_aligns)/sizeof(ms_aligns[0]); ai++) {
                if (len > 33 && ai >= 2) continue;
                size_t doff = ms_aligns[ai];
                int val = ms_vals[(li + ai) % 3];
                fill_pattern(dst_buf, sizeof(dst_buf), (uint8_t)(0x50 + li));
                memset(&hdr, 0, sizeof(hdr));
                hdr.done = 0;
                hdr.num_init = 1;
                hdr.target_vaddr = bias + v_memset;
                snprintf(hdr.callee, sizeof(hdr.callee), "memset");
                snprintf(hdr.name, sizeof(hdr.name), "memset_n%zu_d%zu_v%02x", len, doff, val);
                hdr.init_bufs[0] = (struct BufDesc){ (uint64_t)(uintptr_t)(dst_buf + doff), len, 1, 0 };
                hdr.expect_addr = (uint64_t)(uintptr_t)(dst_buf + doff);
                hdr.expect_len = len;
                write_all(pfd[1], &hdr, sizeof(hdr));
                raise(SIGSTOP);
                DF_ON();
                void *ret = fn_memset(dst_buf + doff, val, len);
                DF_OFF();
                if (ret != dst_buf + doff) _exit(31);
            }
        }

        // 3. Hasher::update cold-path cases: pre-absorbed prefix x new chunk len x alignment
        const size_t up_prefixes[] = {0, 7, 135};
        const size_t up_lens[] = {0, 1, 7, 8, 15, 32, 135, 136, 137, 272, 273};
        for (size_t pi = 0; pi < sizeof(up_prefixes)/sizeof(up_prefixes[0]); pi++) {
            size_t pre = up_prefixes[pi];
            for (size_t li = 0; li < sizeof(up_lens)/sizeof(up_lens[0]); li++) {
                size_t len = up_lens[li];
                size_t soff = (pi + li) % 2 ? 3 : 0;
                memset(hasher_buf, 0, sizeof(hasher_buf));
                fill_pattern(src_buf, sizeof(src_buf), (uint8_t)(0x30 + pi * 17 + li));
                if (pre > 0) {
                    // Untraced prefix call to construct a valid partially-filled Hasher state.
                    DF_ON();
                    fn_update(hasher_buf, src_buf + 200, pre);
                    DF_OFF();
                }
                memset(&hdr, 0, sizeof(hdr));
                hdr.done = 0;
                hdr.num_init = 2;
                hdr.target_vaddr = bias + v_update;
                snprintf(hdr.callee, sizeof(hdr.callee), "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update");
                snprintf(hdr.name, sizeof(hdr.name), "update_pre%zu_n%zu_s%zu", pre, len, soff);
                hdr.init_bufs[0] = (struct BufDesc){ (uint64_t)(uintptr_t)hasher_buf, 344, 1, 0 };
                hdr.init_bufs[1] = (struct BufDesc){ (uint64_t)(uintptr_t)(src_buf + soff), len, 0, 0 };
                hdr.expect_addr = (uint64_t)(uintptr_t)hasher_buf;
                hdr.expect_len = 344;
                write_all(pfd[1], &hdr, sizeof(hdr));
                raise(SIGSTOP);
                DF_ON();
                void *ret = fn_update(hasher_buf, src_buf + soff, len);
                DF_OFF();
                if (ret != hasher_buf) _exit(32);
            }
        }

        // 4. Hasher::finalize cold-path cases: absorbed lengths including 0, 1, 134, 135 (0x81 edge!)
        const size_t fin_absorbed[] = {0, 1, 7, 32, 134, 135, 136, 271};
        for (size_t fi = 0; fi < sizeof(fin_absorbed)/sizeof(fin_absorbed[0]); fi++) {
            size_t ab = fin_absorbed[fi];
            size_t ooff = (fi % 2) ? 3 : 0;
            memset(hasher_buf, 0, sizeof(hasher_buf));
            fill_pattern(src_buf, sizeof(src_buf), (uint8_t)(0x70 + fi));
            fill_pattern(out_buf, sizeof(out_buf), 0xee);
            if (ab > 0) {
                DF_ON();
                fn_update(hasher_buf, src_buf, ab);
                DF_OFF();
            }
            memset(&hdr, 0, sizeof(hdr));
            hdr.done = 0;
            hdr.num_init = 2;
            hdr.target_vaddr = bias + v_finalize;
            snprintf(hdr.callee, sizeof(hdr.callee), "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize");
            snprintf(hdr.name, sizeof(hdr.name), "finalize_ab%zu_o%zu", ab, ooff);
            hdr.init_bufs[0] = (struct BufDesc){ (uint64_t)(uintptr_t)(out_buf + ooff), 32, 1, 0 };
            hdr.init_bufs[1] = (struct BufDesc){ (uint64_t)(uintptr_t)hasher_buf, 344, 0, 0 };
            hdr.expect_addr = (uint64_t)(uintptr_t)(out_buf + ooff);
            hdr.expect_len = 32;
            write_all(pfd[1], &hdr, sizeof(hdr));
            raise(SIGSTOP);
            DF_ON();
            fn_finalize(out_buf + ooff, hasher_buf);
            DF_OFF();
        }

        // 5. keccak256::hash: input lengths below one block (the 160-bit callers pass 66, 120 and 124), output at two alignments
        const size_t hash_lens[] = {0, 1, 7, 8, 20, 40, 66, 91, 120, 124, 134, 135};
        for (size_t hi = 0; hi < sizeof(hash_lens)/sizeof(hash_lens[0]); hi++) {
            size_t len = hash_lens[hi];
            size_t ooff = (hi % 2) ? 3 : 0;
            size_t soff = (hi % 3) ? 1 : 0;
            fill_pattern(src_buf, sizeof(src_buf), (uint8_t)(0x90 + hi));
            fill_pattern(out_buf, sizeof(out_buf), 0xdd);
            memset(&hdr, 0, sizeof(hdr));
            hdr.done = 0;
            hdr.num_init = 2;
            hdr.target_vaddr = bias + v_hash;
            snprintf(hdr.callee, sizeof(hdr.callee), "_RNvCsndc0WgnAaH_9keccak2564hash");
            snprintf(hdr.name, sizeof(hdr.name), "hash_n%zu_o%zu_s%zu", len, ooff, soff);
            hdr.init_bufs[0] = (struct BufDesc){ (uint64_t)(uintptr_t)(out_buf + ooff), 32, 1, 0 };
            hdr.init_bufs[1] = (struct BufDesc){ (uint64_t)(uintptr_t)(src_buf + soff), len, 0, 0 };
            hdr.expect_addr = (uint64_t)(uintptr_t)(out_buf + ooff);
            hdr.expect_len = 32;
            write_all(pfd[1], &hdr, sizeof(hdr));
            raise(SIGSTOP);
            DF_ON();
            fn_hash(out_buf + ooff, src_buf + soff, len);
            DF_OFF();
        }

        memset(&hdr, 0, sizeof(hdr));
        hdr.done = 1;
        write_all(pfd[1], &hdr, sizeof(hdr));
        close(pfd[1]);
        _exit(0);
    }

    close(pfd[1]);
    FILE *bf = fopen(batch_json_path, "w");
    if (!bf) { perror("fopen batch"); return 9; }
    fprintf(bf, "[\n");

    int case_idx = 0;
    uint64_t total_hw_steps = 0;
    uint64_t recorded_bias = 0;
    int status = 0;
    struct CaseHeader hdr;
    uint8_t tmp_buf[1024];

    while (read_all(pfd[0], &hdr, sizeof(hdr))) {
        if (hdr.done) break;
        if (waitpid(pid, &status, 0) < 0 || !WIFSTOPPED(status)) {
            fprintf(stderr, "child did not stop at SIGSTOP for %s (status=0x%x)\n", hdr.name, status);
            return 3;
        }
        if (case_idx == 0) {
            recorded_bias = find_load_bias(pid, elf_real, first_load_diff);
            FILE *biasf = fopen(bias_out_path, "w");
            if (!biasf) { perror("fopen bias"); return 3; }
            fprintf(biasf, "%llu\n", (unsigned long long)recorded_bias);
            fclose(biasf);
        }

        uint64_t live_entry = hdr.target_vaddr;
        errno = 0;
        long orig_word = ptrace(PTRACE_PEEKTEXT, pid, (void*)live_entry, NULL);
        if (errno != 0) { perror("PTRACE_PEEKTEXT"); return 4; }
        long bp_word = (orig_word & ~0xFFL) | 0xCCL;
        if (ptrace(PTRACE_POKETEXT, pid, (void*)live_entry, (void*)bp_word) != 0) { perror("PTRACE_POKETEXT bp"); return 4; }
        if (ptrace(PTRACE_CONT, pid, NULL, NULL) != 0) { perror("PTRACE_CONT"); return 4; }

        if (waitpid(pid, &status, 0) < 0 || !WIFSTOPPED(status) || WSTOPSIG(status) != SIGTRAP) {
            fprintf(stderr, "child did not hit breakpoint for %s (status=0x%x)\n", hdr.name, status);
            return 5;
        }
        struct user_regs_struct regs_entry;
        if (ptrace(PTRACE_GETREGS, pid, NULL, &regs_entry) != 0) { perror("PTRACE_GETREGS entry"); return 5; }
        regs_entry.rip -= 1;
        if (((regs_entry.eflags >> 10) & 1) != (uint64_t)(g_df != 0)) {
            fprintf(stderr, "%s: DF at entry is %llu, expected %d\n", hdr.name, (unsigned long long)((regs_entry.eflags >> 10) & 1), g_df != 0);
            return 5;
        }
        if (regs_entry.rip != live_entry) {
            fprintf(stderr, "%s: unexpected rip 0x%llx != 0x%llx\n", hdr.name, (unsigned long long)regs_entry.rip, (unsigned long long)live_entry);
            return 5;
        }
        if (ptrace(PTRACE_POKETEXT, pid, (void*)live_entry, (void*)orig_word) != 0) { perror("PTRACE_POKETEXT restore"); return 5; }
        if (ptrace(PTRACE_SETREGS, pid, NULL, &regs_entry) != 0) { perror("PTRACE_SETREGS"); return 5; }

        uint64_t ret_addr = 0;
        read_child_mem(pid, regs_entry.rsp, (uint8_t*)&ret_addr, 8);

        // Snapshot initial buffers before stepping.
        uint8_t init_data[2][512];
        for (uint32_t b = 0; b < hdr.num_init; b++) {
            read_child_mem(pid, hdr.init_bufs[b].addr, init_data[b], (size_t)hdr.init_bufs[b].len);
        }

        char trace_path[512];
        snprintf(trace_path, sizeof(trace_path), "%s/trace_%03d.bin", out_dir, case_idx);
        FILE *tf = fopen(trace_path, "wb");
        if (!tf) { perror("fopen trace"); return 6; }
        write_regs_record(tf, &regs_entry);

        struct user_regs_struct cur = regs_entry;
        uint64_t hw_steps = 1;
        while (cur.rip != ret_addr) {
            if (ptrace(PTRACE_SINGLESTEP, pid, NULL, NULL) != 0) { perror("PTRACE_SINGLESTEP"); return 7; }
            if (waitpid(pid, &status, 0) < 0 || !WIFSTOPPED(status)) {
                fprintf(stderr, "%s: child stopped unexpectedly at step %llu (status=0x%x)\n", hdr.name, (unsigned long long)hw_steps, status);
                return 7;
            }
            if (ptrace(PTRACE_GETREGS, pid, NULL, &cur) != 0) { perror("PTRACE_GETREGS loop"); return 7; }
            write_regs_record(tf, &cur);
            hw_steps++;
            if (hw_steps > 200000ULL) {
                fprintf(stderr, "%s: exceeded 200k hw steps\n", hdr.name);
                return 8;
            }
        }
        fclose(tf);
        total_hw_steps += hw_steps;

        // Snapshot post-call output buffer directly at return point.
        read_child_mem(pid, hdr.expect_addr, tmp_buf, (size_t)hdr.expect_len);

        if (case_idx > 0) fprintf(bf, ",\n");
        fprintf(bf, "  {\n");
        fprintf(bf, "    \"name\": \"%s\",\n", hdr.name);
        fprintf(bf, "    \"callee\": \"%s\",\n", hdr.callee);
        fprintf(bf, "    \"trace_bin\": \"%s\",\n", trace_path);
        fprintf(bf, "    \"ret_addr\": %llu,\n", (unsigned long long)ret_addr);
        fprintf(bf, "    \"regs_entry\": {\n");
        fprintf(bf, "      \"rax\": %llu, \"rbx\": %llu, \"rcx\": %llu, \"rdx\": %llu,\n",
                (unsigned long long)regs_entry.rax, (unsigned long long)regs_entry.rbx,
                (unsigned long long)regs_entry.rcx, (unsigned long long)regs_entry.rdx);
        fprintf(bf, "      \"rsi\": %llu, \"rdi\": %llu, \"rbp\": %llu, \"rsp\": %llu,\n",
                (unsigned long long)regs_entry.rsi, (unsigned long long)regs_entry.rdi,
                (unsigned long long)regs_entry.rbp, (unsigned long long)regs_entry.rsp);
        fprintf(bf, "      \"r8\": %llu, \"r9\": %llu, \"r10\": %llu, \"r11\": %llu,\n",
                (unsigned long long)regs_entry.r8, (unsigned long long)regs_entry.r9,
                (unsigned long long)regs_entry.r10, (unsigned long long)regs_entry.r11);
        fprintf(bf, "      \"r12\": %llu, \"r13\": %llu, \"r14\": %llu, \"r15\": %llu, \"eflags\": %llu\n",
                (unsigned long long)regs_entry.r12, (unsigned long long)regs_entry.r13,
                (unsigned long long)regs_entry.r14, (unsigned long long)regs_entry.r15,
                (unsigned long long)regs_entry.eflags);
        fprintf(bf, "    },\n");
        fprintf(bf, "    \"mem_init\": [");
        for (uint32_t b = 0; b < hdr.num_init; b++) {
            if (b > 0) fprintf(bf, ", ");
            fprintf(bf, "{\"addr\": %llu, \"writable\": %s, \"hex\": ",
                    (unsigned long long)hdr.init_bufs[b].addr,
                    hdr.init_bufs[b].writable ? "true" : "false");
            write_hex_json(bf, init_data[b], (size_t)hdr.init_bufs[b].len);
            fprintf(bf, "}");
        }
        fprintf(bf, "],\n");
        fprintf(bf, "    \"mem_expect\": [{\"addr\": %llu, \"hex\": ", (unsigned long long)hdr.expect_addr);
        write_hex_json(bf, tmp_buf, (size_t)hdr.expect_len);
        fprintf(bf, "}]\n");
        fprintf(bf, "  }");

        case_idx++;
        if (ptrace(PTRACE_CONT, pid, NULL, NULL) != 0) { perror("PTRACE_CONT next"); return 9; }
    }

    fprintf(bf, "\n]\n");
    fclose(bf);
    close(pfd[0]);
    waitpid(pid, &status, 0);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "child exited abnormally (status=0x%x)\n", status);
        return 10;
    }
    printf("TRACED %d cold-path callee cases on physical x86_64 CPU: load_bias=0x%llx total_hw_steps=%llu\n",
           case_idx, (unsigned long long)recorded_bias, (unsigned long long)total_hw_steps);
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description="Cold-path hardware differential check for proved x86-64 callees")
    parser.add_argument("--elf", help="Path to linked x86-64 .so (default: bindings/target/release/liblean_pq_native.so)")
    parser.add_argument("--undef-seed", type=int, default=0, help="Seed for Kraken Effects.undefined")
    parser.add_argument("--direction-flag", action="store_true", help="Enter every callee with the direction flag set")
    parser.add_argument("--unexecuted", required=True, help="Committed list of the callee sites no case executes")
    parser.add_argument("--update-sites", action="store_true", help="Rewrite --unexecuted instead of checking it")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument("--objdump", default=os.environ.get("OBJDUMP", "llvm-objdump"))
    args = parser.parse_args()
    if args.direction_flag:
        os.environ["DIFF_DF"] = "1"

    run_dir = pathlib.Path(__file__).resolve().parent
    native_dir = run_dir.parent
    repo_root = native_dir.parents[2]
    elf_path = pathlib.Path(args.elf) if args.elf else repo_root / "bindings/target/release/liblean_pq_native.so"

    funcs, rodata, got_slots, instr_sizes, _, _ = linked_layout.inspect_elf(
        "x86_64", elf_path, args.clang, args.objdump
    )
    _, _, first_diff = linked_layout.elf_type(elf_path)

    run_elf_bin = native_dir / ".lake/build/bin/run-elf-x64"
    if not run_elf_bin.exists():
        subprocess.run(["lake", "build", "run-elf-x64"], cwd=native_dir, check=True)

    with tempfile.TemporaryDirectory() as tmp:
        tmp_p = pathlib.Path(tmp)
        tracer_c = tmp_p / "callee_tracer.c"
        tracer_bin = tmp_p / "callee_tracer"
        tracer_c.write_text(CALLEE_TRACER_C)
        subprocess.run([args.clang, "-O2", str(tracer_c), "-ldl", "-o", str(tracer_bin)], check=True)

        batch_json = tmp_p / "batch.json"
        bias_txt = tmp_p / "bias.txt"
        layout_json = tmp_p / "layout.json"

        subprocess.run(
            [
                str(tracer_bin),
                str(elf_path.resolve()),
                hex(first_diff),
                hex(funcs["memcpy"][0]),
                hex(funcs["memset"][0]),
                hex(funcs["_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update"][0]),
                hex(funcs["_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize"][0]),
                hex(funcs["_RNvCsndc0WgnAaH_9keccak2564hash"][0]),
                str(tmp_p),
                str(batch_json),
                str(bias_txt),
            ],
            check=True,
        )

        load_bias = int(bias_txt.read_text().strip())
        layout = {
            "funcs": {
                sym: {"vaddr": vaddr + load_bias, "instr_sizes": instr_sizes[sym]}
                for sym, (vaddr, _) in funcs.items()
            },
            "rodata": {k: v + load_bias for k, v in rodata.items()},
            "got_slots": {k: v + load_bias for k, v in got_slots.items()},
        }
        layout_json.write_text(json.dumps(layout))

        subprocess.run(
            [
                str(run_elf_bin),
                "--layout",
                str(layout_json),
                "--callee-batch",
                str(batch_json),
                "--undef-seed",
                str(args.undef_seed),
            ],
            check=True,
        )

        # Kraken agreed with every hardware `rip`, so the traces give the executed sites.
        executed = set()
        for case in json.loads(batch_json.read_text()):
            data = pathlib.Path(case["trace_bin"]).read_bytes()
            executed.update(struct.unpack_from("<Q", data, off)[0] - load_bias for off in range(0, len(data), 144))
        exercised = ("memcpy", "memset", "keccak_f", "Hasher6update", "Hasher8finalize", "9keccak2564hash")
        callees = {k: v for k, v in funcs.items() if k.endswith(exercised)}
        linked_layout.check_sites(
            args.unexecuted, linked_layout.site_names(callees, instr_sizes, "x86_64"), executed, args.update_sites
        )


if __name__ == "__main__":
    main()
