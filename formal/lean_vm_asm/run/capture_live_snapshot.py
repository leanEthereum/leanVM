#!/usr/bin/env python3
"""Capture the x86-64 leanvm_verify ABI and exact checked layout under GDB."""

import argparse
import importlib.util
import json
import os
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SIG_RUN = HERE.parent.parent / "lean_sig_asm/run"
sys.path.insert(0, str(SIG_RUN))
spec = importlib.util.spec_from_file_location("sig_snapshot", SIG_RUN / "capture_live_snapshot.py")
sig_snapshot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sig_snapshot)
linked_layout = sig_snapshot.linked_layout


def expected_rodata(elf_path, tables):
    """The file bytes of the read-only ranges accepted by the Lean checker."""
    with elf_path.open("rb") as elf:
        hdr = elf.read(64)
        phoff, = struct.unpack_from("<Q", hdr, 32)
        phentsize, phnum = struct.unpack_from("<HH", hdr, 54)
        elf.seek(phoff)
        headers = elf.read(phentsize * phnum)
        loads = []
        for i in range(phnum):
            typ, _, off, va, _, size = struct.unpack_from("<IIQQQQ", headers, i * phentsize)
            if typ == 1:
                loads.append((va, size, off))
        out = {}
        for name, (addr, size) in tables.items():
            for va, extent, off in loads:
                if va <= addr and addr + size <= va + extent:
                    elf.seek(off + addr - va)
                    out[name] = (addr, elf.read(size).hex())
                    break
            else:
                raise SystemExit(f"{name} at {addr:#x} is not backed by a PT_LOAD")
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--budgets", required=True, type=Path, help="JSON from check-stack-budget.py")
    parser.add_argument("--checker", type=Path, help="path to check-linked-elf-vm-x64")
    parser.add_argument("--checker-arg", action="append", default=[])
    parser.add_argument("--expected", type=int, choices=(0, 1), default=1)
    parser.add_argument("--gdb", default=os.environ.get("GDB", "gdb"))
    parser.add_argument("cmd", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    cmd = args.cmd[1:] if args.cmd[:1] == ["--"] else args.cmd
    if not cmd:
        parser.error("pass the command to run after --")

    elf = args.elf.resolve()
    etype, machine, first_load_diff = linked_layout.elf_type(elf)
    if sig_snapshot.MACHINE_ARCH.get(machine) != "x86_64":
        raise SystemExit(f"{elf}: VM snapshots require x86-64")
    budgets = json.loads(args.budgets.read_text())
    with tempfile.TemporaryDirectory() as tmp:
        layout_path = Path(tmp) / "layout.json"
        code, tables, got = linked_layout.checked_layout(
            "x86_64", elf, [*args.checker_arg, "--layout-json", str(layout_path)], vm=True, checker=args.checker)
        layout = json.loads(layout_path.read_text())
        if (list(code.values()) != layout["codeAddrs"] or
                [addr for addr, size in tables.values()] != layout["rodataAddrs"] or
                got != dict(layout["gotAddrs"])):
            raise SystemExit("checker text and layout JSON disagree")
        out_path = Path(tmp) / "live.json"
        cfg = {
            "mode": "vm",
            "capture_script": str(HERE / "gdb_snapshot.py"),
            "out_path": str(out_path),
            "elf_path": str(elf),
            "is_dyn": etype == sig_snapshot.ET_DYN,
            "first_load_diff": first_load_diff,
            "entry_vaddr": code["leanvm_verify"],
            "expected_rax": args.expected,
            "rodata": expected_rodata(elf, tables),
            "got": {symbol: (addr, code[symbol]) for symbol, addr in got.items()},
            "layout": layout,
            "budgets": budgets,
        }
        sig_snapshot.run_gdb(args.gdb, cfg, cmd, tmp)
        args.out.write_bytes(out_path.read_bytes())


if __name__ == "__main__":
    main()
