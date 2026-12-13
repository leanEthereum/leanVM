#!/usr/bin/env python3
"""Single-instruction physical x86-64 silicon deterministic boundary sweep against Kraken `Instr.interp`.

Usage:
  fuzz_kraken_x64.py [--unfuzzed FILE] [--update-forms] [--clang CLANG]

Runs `fuzz-kraken-x64`, which lists the instruction forms (operation, width, operand shape) of the
eight proved `NativeRustcX64` programs and generates deterministic boundary-operand and flag test
vectors, with exact Kraken-expected GPRs and defined status-flag masks (`CF`, `PF`, `AF`, `ZF`, `SF`,
`OF`), for the fuzzed forms. The proved forms that no vector exercises must be exactly the
committed list `--unfuzzed` (default `sites/x64-unfuzzed-forms.txt`); `--update-forms` rewrites it.
Compiles a native C harness that executes every fuzzed instruction directly on physical x86-64
silicon with `pushfq`/`popfq` flag setup and readback, asserting bit-for-bit agreement on `rax` to
`rdx` and every defined status flag.
"""

import argparse
import json
import os
import pathlib
import subprocess
import sys
import tempfile


HARNESS_HEADER = r"""
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

struct State {
    uint64_t rax;
    uint64_t rbx;
    uint64_t rcx;
    uint64_t rdx;
    uint64_t rflags;
};

struct Case {
    uint64_t in_rax, in_rbx, in_rcx, in_rdx, in_fl;
    uint64_t out_rax, out_rbx, out_rcx, out_rdx, fl_mask, out_fl;
};

typedef void (*run_fn_t)(struct State *st);
"""


def emit_instr_fn(idx, asm_str):
    # Pure assembly wrapper preserving callee-saved rbx/rbp and executing the exact target instruction
    # with initial rax/rbx/rcx/rdx and status flags loaded via push/popfq.
    # Input: rdi = struct State *st
    return f"""
__attribute__((naked)) static void run_instr_{idx}(struct State *st) {{
    __asm__ volatile (
        "pushq %%rbx\\n\\t"
        "pushq %%r8\\n\\t"
        "movq %%rdi, %%r8\\n\\t"
        "pushfq\\n\\t"
        "popq %%r9\\n\\t"
        "andq $-2262, %%r9\\n\\t"
        "orq 32(%%r8), %%r9\\n\\t"
        "pushq %%r9\\n\\t"
        "movq 0(%%r8), %%rax\\n\\t"
        "movq 8(%%r8), %%rbx\\n\\t"
        "movq 16(%%r8), %%rcx\\n\\t"
        "movq 24(%%r8), %%rdx\\n\\t"
        "popfq\\n\\t"
        "{asm_str}\\n\\t"
        "pushfq\\n\\t"
        "popq %%r9\\n\\t"
        "movq %%rax, 0(%%r8)\\n\\t"
        "movq %%rbx, 8(%%r8)\\n\\t"
        "movq %%rcx, 16(%%r8)\\n\\t"
        "movq %%rdx, 24(%%r8)\\n\\t"
        "movq %%r9, 32(%%r8)\\n\\t"
        "popq %%r8\\n\\t"
        "popq %%rbx\\n\\t"
        "retq\\n\\t"
        ::: "memory"
    );
}}
"""


def main():
    parser = argparse.ArgumentParser(description="Single-instruction x86-64 silicon differential fuzzer vs Kraken")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument("--unfuzzed", help="Committed list of the proved forms that no vector exercises")
    parser.add_argument("--update-forms", action="store_true", help="Rewrite --unfuzzed instead of checking it")
    args = parser.parse_args()

    run_dir = pathlib.Path(__file__).resolve().parent
    native_dir = run_dir.parent
    unfuzzed_path = pathlib.Path(args.unfuzzed) if args.unfuzzed else run_dir / "sites/x64-unfuzzed-forms.txt"
    fuzz_bin = native_dir / ".lake/build/bin/fuzz-kraken-x64"
    if not fuzz_bin.exists():
        subprocess.run(["lake", "build", "fuzz-kraken-x64"], cwd=native_dir, check=True)

    with tempfile.TemporaryDirectory() as tmp:
        t = pathlib.Path(tmp)
        vec_json = t / "vectors.json"
        subprocess.run([str(fuzz_bin), "--out", str(vec_json)], check=True)
        data = json.loads(vec_json.read_text())
        required = data["required_forms"]
        unfuzzed = sorted(set(required) - set(data["fuzzed_forms"]))
        lines = unfuzzed_path.read_text().splitlines() if unfuzzed_path.exists() else []
        header = [l for l in lines if l.startswith("#")]
        if args.update_forms:
            unfuzzed_path.write_text("".join(f"{l}\n" for l in header + unfuzzed))
            print(f"wrote {len(unfuzzed)} unfuzzed forms to {unfuzzed_path}")
        else:
            want = sorted(l.strip() for l in lines if l.strip() and not l.startswith("#"))
            if not required or unfuzzed != want:
                raise SystemExit(
                    f"unfuzzed forms differ from {unfuzzed_path}:\n"
                    f"  newly unfuzzed: {sorted(set(unfuzzed) - set(want))}\n"
                    f"  newly fuzzed: {sorted(set(want) - set(unfuzzed))}"
                )

        c_parts = [HARNESS_HEADER]
        instrs = data["instructions"]
        for idx, entry in enumerate(instrs):
            # Escape % for GCC/Clang extended inline asm (`%%`)
            escaped = entry["asm"].replace("%", "%%")
            c_parts.append(emit_instr_fn(idx, escaped))
            c_parts.append(f"static const struct Case cases_{idx}[] = {{\n")
            for c in entry["cases"]:
                c_parts.append(
                    f"  {{{c['in_rax']}ULL, {c['in_rbx']}ULL, {c['in_rcx']}ULL, {c['in_rdx']}ULL, {c['in_fl']}ULL, "
                    f"{c['out_rax']}ULL, {c['out_rbx']}ULL, {c['out_rcx']}ULL, {c['out_rdx']}ULL, "
                    f"{c['fl_mask']}ULL, {c['out_fl']}ULL}},\n"
                )
            c_parts.append("};\n")

        c_parts.append("""
int main(void) {
    uint64_t total = 0;
    uint64_t flags_checked = 0;
""")
        for idx, entry in enumerate(instrs):
            asm_c = entry["asm"].replace('"', '\\"')
            nc = len(entry["cases"])
            c_parts.append(f"""
    for (size_t i = 0; i < {nc}; i++) {{
        const struct Case *c = &cases_{idx}[i];
        struct State st = {{c->in_rax, c->in_rbx, c->in_rcx, c->in_rdx, c->in_fl}};
        run_instr_{idx}(&st);
        uint64_t got_fl = st.rflags & c->fl_mask;
        if (st.rax != c->out_rax || st.rbx != c->out_rbx || st.rcx != c->out_rcx || st.rdx != c->out_rdx || got_fl != c->out_fl) {{
            fprintf(stderr,
                "MISMATCH on `%s` case %zu:\\n"
                "  in : rax=0x%016" PRIx64 " rbx=0x%016" PRIx64 " rcx=0x%016" PRIx64 " rdx=0x%016" PRIx64 " fl=0x%03" PRIx64 "\\n"
                "  hw : rax=0x%016" PRIx64 " rbx=0x%016" PRIx64 " rcx=0x%016" PRIx64 " rdx=0x%016" PRIx64 " fl=0x%03" PRIx64 " (raw=0x%03" PRIx64 ")\\n"
                "  kr : rax=0x%016" PRIx64 " rbx=0x%016" PRIx64 " rcx=0x%016" PRIx64 " rdx=0x%016" PRIx64 " fl=0x%03" PRIx64 " (mask=0x%03" PRIx64 ")\\n",
                "{asm_c}", i,
                c->in_rax, c->in_rbx, c->in_rcx, c->in_rdx, c->in_fl,
                st.rax, st.rbx, st.rcx, st.rdx, got_fl, (uint64_t)(st.rflags & UINT64_C(0x8d5)),
                c->out_rax, c->out_rbx, c->out_rcx, c->out_rdx, c->out_fl, c->fl_mask);
            return 1;
        }}
        total++;
        flags_checked += (uint64_t)__builtin_popcountll(c->fl_mask);
    }}
""")
        c_parts.append(f"""
    printf("OK x86_64 physical silicon instruction fuzzer: instructions=%zu vectors=%" PRIu64 " defined_flag_checks=%" PRIu64 " fuzzed_forms=%d/%d mismatches=0\\n",
           (size_t){len(instrs)}, total, flags_checked, {len(required) - len(unfuzzed)}, {len(required)});
    return 0;
}}
""")

        harness_c = t / "fuzz_harness.c"
        harness_bin = t / "fuzz_harness"
        harness_c.write_text("".join(c_parts))
        subprocess.run([args.clang, "-O2", str(harness_c), "-o", str(harness_bin)], check=True)
        subprocess.run([str(harness_bin)], check=True)


if __name__ == "__main__":
    main()
