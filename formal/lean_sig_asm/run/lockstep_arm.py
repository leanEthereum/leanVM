#!/usr/bin/env python3
"""Lockstep of Kraken's AArch64 `step1` against the Unicorn emulator on a linked ELF.

Usage:
  lockstep_arm.py [--scheme sphincs|xmss] --elf ELF --unexecuted FILE [--update-sites] [--kat-hex PATH]

`ELF` must hold the proved `sphincs_verify` without wrappers (`check-linked-elf-arm --no-wrappers`
accepts it), or with `--scheme xmss` the proved `xmss_verify`
(`check-linked-elf-xmss-arm --no-wrappers` accepts it). For each input (the valid known answer, the signature with one bit flipped, the public
key with one bit flipped, and for leanXMSS the leaf index with one bit flipped), runs `lockstep-arm`, which executes the proved programs with Kraken's
`Directives.interp` at the ELF's addresses, and Unicorn on the ELF's bytes from the same entry
state, and compares, after every instruction, the PC, `X0` to `X30`, `SP` and `NZCV`; then, at
return, the stack region. Fails on the first difference. The inputs run in parallel
processes. Their lines print in this order. The instruction sites of the proved functions that no
input executes must be exactly the committed list `--unexecuted` (`symbol+0xoffset` per line);
`--update-sites` rewrites it.
"""

import argparse
import concurrent.futures
import ctypes
import json
import os
import pathlib
import struct
import subprocess
import sys
import tempfile

from unicorn import UC_ARCH_ARM64, UC_HOOK_CODE, UC_MODE_ARM, Uc
from unicorn import arm64_const as A64
# Unicorn 2.1.4's ctypes binding, the version that `sig-asm-proofs.yml` pins.
from unicorn.unicorn_py3.unicorn import uclib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import linked_layout  # noqa: E402

# The entry state of `cli/LockstepArm.lean`.
STACK_TOP = 0x70000000
STACK_REGION = 0x10000
PK, MSG, SIG = 0x10000000, 0x10001000, 0x10002000
RET = 0x12345000
# leanXMSS's leaf index, the known answer's, in `X3` below garbage in its upper 32 bits, which the
# ABI leaves unspecified for a `u32` argument and the statement ignores. leanSPHINCS takes none.
LEAF = 0xA5C37E19
X3 = {"sphincs": 0, "xmss": 0xDEADBEEF00000000 | LEAF}
CALLEE_SAVED = [0x1919191919191919 + k for k in range(11)]

REGS = [getattr(A64, f"UC_ARM64_REG_X{i}") for i in range(29)] + [
    A64.UC_ARM64_REG_X29, A64.UC_ARM64_REG_X30, A64.UC_ARM64_REG_SP, A64.UC_ARM64_REG_NZCV]
NAMES = ["pc"] + [f"x{i}" for i in range(31)] + ["sp", "nzcv"]
RECORD = struct.Struct("<34Q")
PAGE = 0x1000


def new_emulator(elf_bytes, pk, msg, sig, x3):
    """Unicorn with the ELF's `PT_LOAD` segments mapped and the entry state of `lockstep-arm`."""
    mu = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
    _, _, _, _, phoff, _, _, _, phentsize, phnum = struct.unpack_from("<HHIQQQIHHH", elf_bytes, 16)
    segs = []
    for i in range(phnum):
        p_type, _, p_offset, p_vaddr, _, p_filesz, p_memsz, _ = struct.unpack_from(
            "<IIQQQQQQ", elf_bytes, phoff + i * phentsize)
        if p_type == 1:
            segs.append((p_vaddr, p_offset, p_filesz, p_memsz))
    mapped_end = 0
    for vaddr, _, _, memsz in sorted(segs):
        lo = max(vaddr & ~(PAGE - 1), mapped_end)
        hi = (vaddr + memsz + PAGE - 1) & ~(PAGE - 1)
        if hi > lo:
            mu.mem_map(lo, hi - lo)
            mapped_end = hi
    for vaddr, offset, filesz, _ in segs:
        mu.mem_write(vaddr, elf_bytes[offset:offset + filesz])
    mu.mem_map(STACK_TOP - STACK_REGION, 2 * STACK_REGION)
    mu.mem_write(STACK_TOP - STACK_REGION, b"\xa5" * STACK_REGION)
    mu.mem_map(RET, PAGE)
    mu.mem_map(PK, 0x5000)
    mu.mem_write(PK, pk)
    mu.mem_write(MSG, msg)
    mu.mem_write(SIG, sig)
    for i in range(31):
        mu.reg_write(getattr(A64, f"UC_ARM64_REG_X{i}"), 0)
    for k, v in enumerate(CALLEE_SAVED):
        mu.reg_write(getattr(A64, f"UC_ARM64_REG_X{19 + k}"), v)
    mu.reg_write(A64.UC_ARM64_REG_SP, STACK_TOP)
    mu.reg_write(A64.UC_ARM64_REG_X0, PK)
    mu.reg_write(A64.UC_ARM64_REG_X1, MSG)
    mu.reg_write(A64.UC_ARM64_REG_X2, SIG)
    mu.reg_write(A64.UC_ARM64_REG_X3, x3)
    mu.reg_write(A64.UC_ARM64_REG_X30, RET)
    mu.reg_write(A64.UC_ARM64_REG_NZCV, 0)
    return mu


def register_reader(mu):
    """A function from the PC to the compared state: `REGS` through one `uc_reg_read_batch` call into
    buffers built once, with `NZCV` reduced to its four flags."""
    n = len(REGS)
    ids = (ctypes.c_int * n)(*REGS)
    vals = (ctypes.c_uint64 * n)()
    ptrs = (ctypes.c_void_p * n)(*(ctypes.addressof(vals) + 8 * i for i in range(n)))
    count = ctypes.c_int(n)
    handle = mu._uch
    read = uclib.uc_reg_read_batch

    def state(pc):
        if read(handle, ids, ptrs, count) != 0:
            raise SystemExit("uc_reg_read_batch failed")
        v = vals[:]
        return (pc, *v[:-1], (v[-1] >> 28) & 0xF)

    return state


def describe(step, kraken, emu):
    diffs = [f"{n}: kraken={k:#x} unicorn={u:#x}" for n, k, u in zip(NAMES, kraken, emu) if k != u]
    return f"state differs after step {step}: " + ", ".join(diffs)


def lockstep(lockstep_bin, scheme, layout_json, elf_bytes, entry, label, pk, msg, sig, x3, expected, tmp):
    """Runs one input in lockstep. Returns its steps, the sites it executed and its report line."""
    executed = set()
    paths = []
    for name, data in (("pk", pk), ("msg", msg), ("sig", sig)):
        p = tmp / f"{label}.{name}"
        p.write_bytes(data)
        paths.append(str(p))
    proc = subprocess.Popen(
        [str(lockstep_bin), "--scheme", scheme, "--layout", str(layout_json), "--pk", paths[0], "--msg", paths[1],
         "--sig", paths[2], "--x3", str(x3), "--expect", str(expected)],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=1 << 20,
    )
    out = proc.stdout
    state = {"step": 0, "error": None}

    def next_record():
        raw = out.read(RECORD.size)
        if len(raw) != RECORD.size:
            return None
        return RECORD.unpack(raw)

    def compare(mu, pc):
        kraken = next_record()
        if kraken is None:
            state["error"] = f"Kraken trace ended before step {state['step']}"
            mu.emu_stop()
            return
        emu = read_state(pc)
        if kraken != emu:
            state["error"] = describe(state["step"], kraken, emu)
            mu.emu_stop()
            return
        executed.add(pc)
        state["step"] += 1

    mu = new_emulator(elf_bytes, pk, msg, sig, x3)
    read_state = register_reader(mu)
    wrapped = mu.reg_read_batch(REGS)
    if read_state(entry)[1:] != (*wrapped[:-1], (wrapped[-1] >> 28) & 0xF):
        raise SystemExit(f"{label}: the raw register read differs from reg_read_batch")
    mu.hook_add(UC_HOOK_CODE, lambda uc, addr, size, ud: compare(uc, addr))
    mu.emu_start(entry, RET, count=6_000_000)
    if state["error"] is None:
        pc = mu.reg_read(A64.UC_ARM64_REG_PC)
        if pc != RET:
            state["error"] = f"Unicorn stopped at {pc:#x}, not at the return address"
        else:
            compare(mu, RET)
            executed.discard(RET)
    if state["error"] is None:
        tail = out.read(STACK_REGION)
        if tail != bytes(mu.mem_read(STACK_TOP - STACK_REGION, STACK_REGION)):
            state["error"] = "stack region differs at return"
        elif out.read(1):
            state["error"] = "Kraken trace continues after the return"
    proc.stdout.close()
    if state["error"]:
        proc.kill()
    rc = proc.wait()
    err = proc.stderr.read().decode()
    if state["error"] is not None:
        raise SystemExit(f"{label}: {state['error']}\n{err}")
    if rc != 0:
        raise SystemExit(f"{label}: lockstep-arm exited {rc}\n{err}")
    x0 = mu.reg_read(A64.UC_ARM64_REG_X0)
    if x0 != expected:
        raise SystemExit(f"{label}: Unicorn returned X0={x0}, expected {expected}")
    steps = state["step"] - 1
    return steps, executed, f"{label}: steps={steps} X0={x0} (Kraken and Unicorn agree at every step)"


def main():
    parser = argparse.ArgumentParser(description="Kraken AArch64 step1 vs Unicorn lockstep")
    parser.add_argument("--scheme", choices=sorted(linked_layout.SCHEMES), default="sphincs")
    parser.add_argument("--elf", required=True, help="Linked AArch64 ELF with the scheme's proved verifier")
    parser.add_argument("--unexecuted", required=True, help="Committed list of the sites no input executes")
    parser.add_argument("--update-sites", action="store_true", help="Rewrite --unexecuted instead of checking it")
    parser.add_argument("--kat-hex", help="Path to known_answer.hex")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument("--objdump", default=os.environ.get("OBJDUMP", "llvm-objdump"))
    args = parser.parse_args()

    pkg = pathlib.Path(__file__).resolve().parents[1]
    crate = f"lean_{args.scheme}"
    kat = pathlib.Path(args.kat_hex) if args.kat_hex else pkg.parents[1] / f"crates/{crate}/tests/{crate}/known_answer.hex"
    lockstep_bin = pkg / ".lake/build/bin/lockstep-arm"
    elf_path = pathlib.Path(args.elf)
    funcs, rodata, _, _, _, _ = linked_layout.inspect_elf(
        "aarch64", elf_path, args.clang, args.objdump,
        ["--no-wrappers"], scheme=args.scheme
    )
    lines = [l.strip() for l in kat.read_text().splitlines() if l.strip()]
    pk, sig = bytes.fromhex(lines[0]), bytes.fromhex(lines[1])
    msg = bytes((7 * i + 3) & 0xFF for i in range(40))

    def flip(data, i):
        out = bytearray(data)
        out[i] ^= 1
        return bytes(out)

    sig_bit = {"sphincs": 3000, "xmss": 600}[args.scheme]
    # leanSPHINCS: the last byte of the public key is in its root, so verification runs in full and
    # fails at the end. leanXMSS: the public key enters the message digest, so a changed key fails
    # the digest's target-sum check and the verifier returns early; the tampered signature runs in full.
    inputs = [
        ("valid", pk, sig, 1),
        (f"tampered-sig-{sig_bit}", pk, flip(sig, sig_bit), 0),
        ("tampered-pk-39", flip(pk, 39), sig, 0),
    ]
    inputs = [(label, p, s, X3[args.scheme], expected) for label, p, s, expected in inputs]
    if args.scheme == "xmss":
        # The leaf index enters the digest, so a signature moved to another index fails its target sum.
        inputs.append(("tampered-leaf", pk, sig, X3["xmss"] ^ 1, 0))
    elf_bytes = elf_path.read_bytes()
    executed = set()
    total = 0
    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td)
        layout_json = tmp / "layout.json"
        layout_json.write_text(json.dumps({
            "funcs": {name: {"vaddr": va} for name, (va, _) in funcs.items()},
            "rodata": rodata,
        }))
        entry = funcs[linked_layout.SCHEMES[args.scheme]["entry"]][0]
        with concurrent.futures.ProcessPoolExecutor(max_workers=len(inputs)) as pool:
            runs = [pool.submit(lockstep, lockstep_bin, args.scheme, layout_json, elf_bytes, entry, label,
                                p, msg, s, x3, expected, tmp) for label, p, s, x3, expected in inputs]
            for run in runs:
                steps, ran, line = run.result()
                print(line, flush=True)
                total += steps
                executed |= ran
    sites = linked_layout.site_names(funcs, {}, "aarch64")
    linked_layout.check_sites(args.unexecuted, sites, executed, args.update_sites)
    print(f"OK aarch64 Kraken vs Unicorn lockstep: inputs={len(inputs)} steps={total} mismatches=0")


if __name__ == "__main__":
    main()
