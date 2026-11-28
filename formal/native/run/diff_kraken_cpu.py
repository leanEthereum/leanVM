#!/usr/bin/env python3
"""Full-instruction differential check: Kraken x86-64 `elfStep1` vs physical x86-64 CPU.

Usage:
  diff_kraken_cpu.py [--elf PATH] [--kat-hex PATH] [--tamper-offset N] [--undef-seed N]

Runs the real linked Linux x86-64 ELF (`liblean_pq_native.so` by default) loaded via `dlopen` with
live ASLR under a native C `ptrace(PTRACE_SINGLESTEP)` tracer, recording `rip` and all 16 GPRs at
EVERY SINGLE EXECUTED HARDWARE INSTRUCTION from `sphincs_verify` entry through `ret`, then runs
`lake exe run-elf-x64 --trace-bin` on the exact same live ASLR layout and initial state to assert
100% bit-for-bit register and PC agreement across the entire execution.
"""

import argparse
import importlib.util
import json
import os
import pathlib
import struct
import subprocess
import sys
import tempfile


PTRACE_TRACER_C = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

static int hexval(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static void read_hex_line(FILE *f, uint8_t *out, size_t n) {
    char *line = NULL;
    size_t cap = 0;
    ssize_t len = getline(&line, &cap, f);
    if (len < (ssize_t)(2 * n)) {
        fprintf(stderr, "short hex line\n");
        exit(2);
    }
    for (size_t i = 0; i < n; i++) {
        out[i] = (uint8_t)((hexval(line[2 * i]) << 4) | hexval(line[2 * i + 1]));
    }
    free(line);
}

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
    uint64_t rec[17] = {
        r->rip, r->rax, r->rbx, r->rcx, r->rdx, r->rsi, r->rdi, r->rbp, r->rsp,
        r->r8, r->r9, r->r10, r->r11, r->r12, r->r13, r->r14, r->r15
    };
    if (fwrite(rec, sizeof(uint64_t), 17, f) != 17) {
        perror("fwrite trace");
        exit(6);
    }
}

int main(int argc, char **argv) {
    if (argc < 12) {
        fprintf(stderr, "usage: tracer ELF_SO KAT_HEX TAMPER_OFF FIRST_LOAD_DIFF ENTRY_VADDR MEMCPY_VADDR MEMSET_VADDR RC_VADDR LH_VADDR GOT_MEMCPY GOT_MEMSET SNAP_JSON TRACE_BIN\n");
        return 2;
    }
    const char *elf_so = argv[1];
    const char *kat_hex = argv[2];
    int tamper_off = atoi(argv[3]);
    uint64_t first_load_diff = strtoull(argv[4], NULL, 0);
    uint64_t entry_vaddr = strtoull(argv[5], NULL, 0);
    uint64_t memcpy_vaddr = strtoull(argv[6], NULL, 0);
    uint64_t memset_vaddr = strtoull(argv[7], NULL, 0);
    uint64_t rc_vaddr = strtoull(argv[8], NULL, 0);
    uint64_t lh_vaddr = strtoull(argv[9], NULL, 0);
    uint64_t got_memcpy_vaddr = strtoull(argv[10], NULL, 0);
    uint64_t got_memset_vaddr = strtoull(argv[11], NULL, 0);
    const char *snap_path = argv[12];
    const char *trace_path = argv[13];

    char elf_real[4096];
    if (!realpath(elf_so, elf_real)) { perror("realpath"); return 2; }

    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 2; }
    if (pid == 0) {
        if (ptrace(PTRACE_TRACEME, 0, NULL, NULL) != 0) { perror("PTRACE_TRACEME"); _exit(10); }
        void *h = dlopen(elf_real, RTLD_NOW);
        if (!h) { fprintf(stderr, "dlopen: %s\n", dlerror()); _exit(11); }
        typedef int32_t (*verify_fn)(const uint8_t*, size_t, const uint8_t*, size_t, const uint8_t*, size_t);
        verify_fn vfn = (verify_fn)dlsym(h, "lpq_sphincs_verify");
        if (!vfn) { fprintf(stderr, "dlsym failed\n"); _exit(12); }

        FILE *kf = fopen(kat_hex, "r");
        if (!kf) { perror("fopen kat"); _exit(13); }
        uint8_t pk[32], msg[32], sig[7740];
        read_hex_line(kf, pk, 32);
        read_hex_line(kf, sig, 7740);
        fclose(kf);
        for (int i = 0; i < 32; i++) msg[i] = (uint8_t)((7 * i + 3) & 0xff);
        if (tamper_off >= 0 && tamper_off < 7740) sig[tamper_off] ^= 0x01;

        raise(SIGSTOP);
        int32_t rc = vfn(pk, 32, msg, 32, sig, 7740);
        _exit(rc == 0 ? 0 : 1);
    }

    int status = 0;
    if (waitpid(pid, &status, 0) < 0 || !WIFSTOPPED(status)) {
        fprintf(stderr, "child did not stop at initial SIGSTOP\n");
        return 3;
    }

    uint64_t load_bias = find_load_bias(pid, elf_real, first_load_diff);
    uint64_t live_entry = load_bias + entry_vaddr;

    // Set int3 software breakpoint at live sphincs_verify entry.
    errno = 0;
    long orig_word = ptrace(PTRACE_PEEKTEXT, pid, (void*)live_entry, NULL);
    if (errno != 0) { perror("PTRACE_PEEKTEXT"); return 4; }
    long bp_word = (orig_word & ~0xFFL) | 0xCCL;
    if (ptrace(PTRACE_POKETEXT, pid, (void*)live_entry, (void*)bp_word) != 0) { perror("PTRACE_POKETEXT bp"); return 4; }
    if (ptrace(PTRACE_CONT, pid, NULL, NULL) != 0) { perror("PTRACE_CONT"); return 4; }

    if (waitpid(pid, &status, 0) < 0 || !WIFSTOPPED(status) || WSTOPSIG(status) != SIGTRAP) {
        fprintf(stderr, "child did not hit sphincs_verify breakpoint (status=0x%x)\n", status);
        return 5;
    }

    struct user_regs_struct regs_entry;
    if (ptrace(PTRACE_GETREGS, pid, NULL, &regs_entry) != 0) { perror("PTRACE_GETREGS entry"); return 5; }
    regs_entry.rip -= 1;
    if (regs_entry.rip != live_entry) {
        fprintf(stderr, "unexpected rip 0x%llx != 0x%llx\n", (unsigned long long)regs_entry.rip, (unsigned long long)live_entry);
        return 5;
    }
    if (ptrace(PTRACE_POKETEXT, pid, (void*)live_entry, (void*)orig_word) != 0) { perror("PTRACE_POKETEXT restore"); return 5; }
    if (ptrace(PTRACE_SETREGS, pid, NULL, &regs_entry) != 0) { perror("PTRACE_SETREGS"); return 5; }

    uint64_t ret_addr = 0;
    read_child_mem(pid, regs_entry.rsp, (uint8_t*)&ret_addr, 8);
    uint8_t pk[32], msg[32], sig[7740];
    read_child_mem(pid, regs_entry.rdi, pk, 32);
    read_child_mem(pid, regs_entry.rsi, msg, 32);
    read_child_mem(pid, regs_entry.rdx, sig, 7740);

    uint64_t got_memcpy_val = 0, got_memset_val = 0;
    read_child_mem(pid, load_bias + got_memcpy_vaddr, (uint8_t*)&got_memcpy_val, 8);
    read_child_mem(pid, load_bias + got_memset_vaddr, (uint8_t*)&got_memset_val, 8);
    if (got_memcpy_val != load_bias + memcpy_vaddr || got_memset_val != load_bias + memset_vaddr) {
        fprintf(stderr, "live GOT target mismatch!\n");
        return 6;
    }

    FILE *tf = fopen(trace_path, "wb");
    if (!tf) { perror("fopen trace"); return 6; }
    write_regs_record(tf, &regs_entry);

    struct user_regs_struct cur = regs_entry;
    uint64_t hw_steps = 1;
    while (cur.rip != ret_addr) {
        if (ptrace(PTRACE_SINGLESTEP, pid, NULL, NULL) != 0) { perror("PTRACE_SINGLESTEP"); return 7; }
        if (waitpid(pid, &status, 0) < 0 || !WIFSTOPPED(status)) {
            fprintf(stderr, "child stopped unexpectedly at hw_step=%llu (status=0x%x)\n", (unsigned long long)hw_steps, status);
            return 7;
        }
        if (ptrace(PTRACE_GETREGS, pid, NULL, &cur) != 0) { perror("PTRACE_GETREGS loop"); return 7; }
        write_regs_record(tf, &cur);
        hw_steps++;
        if (hw_steps > 5000000ULL) {
            fprintf(stderr, "exceeded 5M hardware steps\n");
            return 8;
        }
    }
    fclose(tf);

    ptrace(PTRACE_KILL, pid, NULL, NULL);
    waitpid(pid, &status, 0);

    FILE *sf = fopen(snap_path, "w");
    if (!sf) { perror("fopen snap"); return 9; }
    fprintf(sf, "{\n");
    fprintf(sf, "  \"arch\": \"x86_64\",\n");
    fprintf(sf, "  \"elf_path\": \"%s\",\n", elf_real);
    fprintf(sf, "  \"load_bias\": %llu,\n", (unsigned long long)load_bias);
    fprintf(sf, "  \"entry_vaddr_live\": %llu,\n", (unsigned long long)live_entry);
    fprintf(sf, "  \"ret_addr\": %llu,\n", (unsigned long long)ret_addr);
    fprintf(sf, "  \"rax_exit\": %llu,\n", (unsigned long long)cur.rax);
    fprintf(sf, "  \"hw_steps\": %llu,\n", (unsigned long long)hw_steps);
    fprintf(sf, "  \"live_rodata\": {\"rc\": %llu, \"lh\": %llu},\n",
            (unsigned long long)(load_bias + rc_vaddr), (unsigned long long)(load_bias + lh_vaddr));
    fprintf(sf, "  \"live_got_addrs\": {\"memcpy\": %llu, \"memset\": %llu},\n",
            (unsigned long long)(load_bias + got_memcpy_vaddr), (unsigned long long)(load_bias + got_memset_vaddr));
    fprintf(sf, "  \"live_got_vals\": {\"memcpy\": %llu, \"memset\": %llu},\n",
            (unsigned long long)got_memcpy_val, (unsigned long long)got_memset_val);
    fprintf(sf, "  \"regs_entry\": {\n");
    fprintf(sf, "    \"rax\": %llu, \"rbx\": %llu, \"rcx\": %llu, \"rdx\": %llu,\n",
            (unsigned long long)regs_entry.rax, (unsigned long long)regs_entry.rbx,
            (unsigned long long)regs_entry.rcx, (unsigned long long)regs_entry.rdx);
    fprintf(sf, "    \"rsi\": %llu, \"rdi\": %llu, \"rbp\": %llu, \"rsp\": %llu,\n",
            (unsigned long long)regs_entry.rsi, (unsigned long long)regs_entry.rdi,
            (unsigned long long)regs_entry.rbp, (unsigned long long)regs_entry.rsp);
    fprintf(sf, "    \"r8\": %llu, \"r9\": %llu, \"r10\": %llu, \"r11\": %llu,\n",
            (unsigned long long)regs_entry.r8, (unsigned long long)regs_entry.r9,
            (unsigned long long)regs_entry.r10, (unsigned long long)regs_entry.r11);
    fprintf(sf, "    \"r12\": %llu, \"r13\": %llu, \"r14\": %llu, \"r15\": %llu, \"rip\": %llu\n",
            (unsigned long long)regs_entry.r12, (unsigned long long)regs_entry.r13,
            (unsigned long long)regs_entry.r14, (unsigned long long)regs_entry.r15,
            (unsigned long long)regs_entry.rip);
    fprintf(sf, "  },\n");
    fprintf(sf, "  \"pk_hex\": "); write_hex_json(sf, pk, 32); fprintf(sf, ",\n");
    fprintf(sf, "  \"msg_hex\": "); write_hex_json(sf, msg, 32); fprintf(sf, ",\n");
    fprintf(sf, "  \"sig_hex\": "); write_hex_json(sf, sig, 7740); fprintf(sf, "\n");
    fprintf(sf, "}\n");
    fclose(sf);

    printf("TRACED physical x86_64 CPU: load_bias=0x%llx rsp=0x%llx hw_steps=%llu rax=%llu\n",
           (unsigned long long)load_bias, (unsigned long long)regs_entry.rsp,
           (unsigned long long)hw_steps, (unsigned long long)cur.rax);
    return 0;
}
"""


def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def first_pt_load_diff(elf_path):
    data = pathlib.Path(elf_path).read_bytes()
    _, _, _, _, phoff, _, _, _, phentsize, phnum = struct.unpack_from("<HHIQQQIHHH", data, 16)
    for i in range(phnum):
        off = phoff + i * phentsize
        p_type, _, p_offset, p_vaddr = struct.unpack_from("<IIQQ", data, off)
        if p_type == 1:
            return p_vaddr - p_offset
    raise SystemExit(f"no PT_LOAD in {elf_path}")


def main():
    parser = argparse.ArgumentParser(description="Full-instruction differential check: Kraken x86-64 vs physical CPU")
    parser.add_argument("--elf", help="Path to linked x86-64 .so (default: bindings/target/release/liblean_pq_native.so)")
    parser.add_argument("--kat-hex", help="Path to known_answer.hex")
    parser.add_argument("--tamper-offset", type=int, default=-1, help="Flip bit 0 of sig[offset] (-1 for valid)")
    parser.add_argument("--undef-seed", type=int, default=0, help="Seed for Kraken Effects.undefined")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument("--objdump", default=os.environ.get("OBJDUMP", "llvm-objdump"))
    args = parser.parse_args()

    run_dir = pathlib.Path(__file__).resolve().parent
    native_dir = run_dir.parent
    repo_root = native_dir.parents[1]
    elf_path = pathlib.Path(args.elf) if args.elf else repo_root / "bindings/target/release/liblean_pq_native.so"
    kat_path = pathlib.Path(args.kat_hex) if args.kat_hex else repo_root / "crates/lean_sphincs/tests/lean_sphincs/known_answer.hex"
    asm_path = native_dir / "rustc/asm/signatures-x86_64.s"

    cle = load_module(run_dir / "check-linked-elf.py", "check_linked_elf")
    ew = load_module(run_dir / "elf_witness.py", "elf_witness")
    funcs, rodata, got_slots, _ = ew.inspect_elf(cle, "x86_64", asm_path, elf_path, args.clang, args.objdump)
    first_diff = first_pt_load_diff(elf_path)

    run_elf_bin = native_dir / ".lake/build/bin/run-elf-x64"
    if not run_elf_bin.exists():
        subprocess.run(["lake", "build", "run-elf-x64"], cwd=native_dir, check=True)

    with tempfile.TemporaryDirectory() as tmp:
        tmp_p = pathlib.Path(tmp)
        tracer_c = tmp_p / "ptrace_tracer.c"
        tracer_bin = tmp_p / "ptrace_tracer"
        tracer_c.write_text(PTRACE_TRACER_C)
        subprocess.run([args.clang, "-O2", str(tracer_c), "-ldl", "-o", str(tracer_bin)], check=True)

        snap_json = tmp_p / "snap.json"
        trace_bin = tmp_p / "trace.bin"
        layout_json = tmp_p / "layout.json"

        subprocess.run(
            [
                str(tracer_bin),
                str(elf_path.resolve()),
                str(kat_path.resolve()),
                str(args.tamper_offset),
                hex(first_diff),
                hex(funcs["sphincs_verify"][0]),
                hex(funcs["memcpy"][0]),
                hex(funcs["memset"][0]),
                hex(rodata["rc"]),
                hex(rodata["lh"]),
                hex(got_slots["memcpy"]),
                hex(got_slots["memset"]),
                str(snap_json),
                str(trace_bin),
            ],
            check=True,
        )

        snap = json.loads(snap_json.read_text())
        expected_rax = 1 if args.tamper_offset < 0 else 0
        if snap["rax_exit"] != expected_rax:
            raise SystemExit(f"physical CPU returned rax={snap['rax_exit']}, expected {expected_rax}")

        subprocess.run(
            [
                sys.executable,
                str(run_dir / "elf_witness.py"),
                "--arch", "x86_64",
                "--elf", str(elf_path),
                "--snapshot", str(snap_json),
                "--emit-layout-json", str(layout_json),
            ],
            check=True,
        )

        subprocess.run(
            [
                str(run_elf_bin),
                "--layout", str(layout_json),
                "--snapshot", str(snap_json),
                "--trace-bin", str(trace_bin),
                "--undef-seed", str(args.undef_seed),
            ],
            check=True,
        )


if __name__ == "__main__":
    main()
