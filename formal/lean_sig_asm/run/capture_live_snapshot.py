#!/usr/bin/env python3
"""Capture a live runtime snapshot at `sphincs_verify` entry under GDB (Linux x86-64).

Usage:
  capture_live_snapshot.py --elf PATH --out SNAPSHOT.json [--expected {0,1}] -- CMD [ARGS...]

Locates `sphincs_verify` inside the live process (supporting ASLR on ET_DYN shared libraries /
PIE executables and fixed-base ET_EXEC binaries, even when `sphincs_verify` is STV_HIDDEN),
records exact runtime section load bias, registers, return address, stack VMA coverage, live
`.rodata` bytes, live post-dlopen GOT slot values, and input buffers `(pk, msg, sig)`, then
continues to `*ret_addr` and checks the live ABI postcondition (`rax`, `rsp`, callee-saved regs,
and unchanged input/GOT/return-address memory).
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


def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def first_pt_load_base(elf_path):
    """Return (etype, first_load_vaddr - first_load_offset) from ELF program headers."""
    data = pathlib.Path(elf_path).read_bytes()
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise SystemExit(f"not a 64-bit little-endian ELF: {elf_path}")
    etype, _, _, _, phoff, _, _, _, phentsize, phnum = struct.unpack_from("<HHIQQQIHHH", data, 16)
    for i in range(phnum):
        off = phoff + i * phentsize
        p_type, _p_flags, p_offset, p_vaddr = struct.unpack_from("<IIQQ", data, off)
        if p_type == 1:  # PT_LOAD
            return etype, p_vaddr - p_offset
    raise SystemExit(f"no PT_LOAD segment in {elf_path}")


GDB_SCRIPT_TEMPLATE = r"""
import gdb
import json
import os
import resource
import struct

CFG = json.loads(open({cfg_path!r}).read())
OUT_PATH = CFG["out_path"]
ELF_REAL = os.path.realpath(CFG["elf_path"])
ELF_BASE = os.path.basename(ELF_REAL)
IS_DYN = CFG["is_dyn"]
FIRST_LOAD_DIFF = CFG["first_load_diff"]
ENTRY_VADDR = CFG["entry_vaddr"]
FUNCS = CFG["funcs"]
RODATA = CFG["rodata"]
GOT_SLOTS = CFG["got_slots"]
EXPECTED_RC = bytes.fromhex(CFG["expected_rc_hex"])
EXPECTED_LH = bytes.fromhex(CFG["expected_lh_hex"])
EXPECTED_RAX = CFG["expected_rax"]
ALLOW_GROWABLE = CFG["allow_growable"]
STACK_SIZE = 22304

gdb.execute("set pagination off")
gdb.execute("set confirm off")
gdb.execute("set disable-randomization off")

def find_load_bias(pid):
    if not IS_DYN:
        return 0
    best = None
    with open(f"/proc/{{pid}}/maps") as f:
        for line in f:
            parts = line.strip().split(None, 5)
            if len(parts) < 6:
                continue
            path = parts[5].strip()
            if path.endswith(" (deleted)"):
                path = path[:-10]
            try:
                if os.path.realpath(path) != ELF_REAL:
                    continue
            except OSError:
                continue
            addr_range, perms, file_off = parts[0], parts[1], int(parts[2], 16)
            start = int(addr_range.split("-")[0], 16)
            bias = start - file_off - FIRST_LOAD_DIFF
            if best is None or file_off < best[0]:
                best = (file_off, bias, start, perms)
    return None if best is None else best[1]

def check_stack_mapped(pid, rsp):
    low = rsp - STACK_SIZE
    high = rsp + 8
    vmas = []
    with open(f"/proc/{{pid}}/maps") as f:
        for line in f:
            parts = line.strip().split(None, 5)
            s, e = (int(x, 16) for x in parts[0].split("-"))
            perms = parts[1]
            name = parts[5] if len(parts) >= 6 else ""
            vmas.append((s, e, perms, name))
    for i, (s, e, perms, name) in enumerate(vmas):
        if s <= rsp < e:
            if "r" not in perms or "w" not in perms:
                raise RuntimeError(f"stack VMA not rw: {{perms}}")
            if low >= s and high <= e:
                return {{"vma_start": s, "vma_end": e, "perms": perms, "name": name, "growable": False}}
            if ALLOW_GROWABLE and name == "[stack]" and high <= e:
                soft_limit, _ = resource.getrlimit(resource.RLIMIT_STACK)
                prev_end = vmas[i - 1][1] if i > 0 else 0
                if low >= prev_end and (soft_limit == resource.RLIM_INFINITY or (e - low) <= soft_limit):
                    return {{"vma_start": s, "vma_end": e, "perms": perms, "name": name, "growable": True}}
            raise RuntimeError(f"stack range [{{low:#x}}, {{high:#x}}) exceeds mapped VMA [{{s:#x}}, {{e:#x}}) ({{name}})")
    raise RuntimeError(f"rsp {{rsp:#x}} not found in /proc/{{pid}}/maps")

def read_regs():
    names = ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp",
             "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15", "rip"]
    out = {{}}
    for n in names:
        out[n] = int(gdb.parse_and_eval(f"${{n}}")) & 0xFFFFFFFFFFFFFFFF
    return out

def read_mem(addr, size):
    return bytes(gdb.selected_inferior().read_memory(addr, size))

if IS_DYN:
    gdb.execute("set stop-on-solib-events 1")
    gdb.execute("starti")
    pid = gdb.selected_inferior().pid
    bias = find_load_bias(pid)
    while bias is None:
        gdb.execute("continue")
        pid = gdb.selected_inferior().pid
        bias = find_load_bias(pid)
    gdb.execute("set stop-on-solib-events 0")
else:
    gdb.execute("starti")
    pid = gdb.selected_inferior().pid
    bias = 0

live_entry = bias + ENTRY_VADDR
bp = gdb.Breakpoint(f"*{{live_entry:#x}}", internal=True)
gdb.execute("continue")

if not gdb.selected_thread() or not gdb.selected_thread().is_valid():
    raise RuntimeError("target exited before hitting sphincs_verify")

regs_entry = read_regs()
if regs_entry["rip"] != live_entry:
    raise RuntimeError(f"stopped at {{regs_entry['rip']:#x}}, expected sphincs_verify entry {{live_entry:#x}}")

bp.delete()

rsp = regs_entry["rsp"]
rdi = regs_entry["rdi"]
rsi = regs_entry["rsi"]
rdx = regs_entry["rdx"]
ret_addr = struct.unpack("<Q", read_mem(rsp, 8))[0]
stack_vma = check_stack_mapped(pid, rsp)

pk_bytes = read_mem(rdi, 32)
msg_bytes = read_mem(rsi, 32)
sig_bytes = read_mem(rdx, 7740)

live_rc_addr = bias + RODATA["rc"]
live_lh_addr = bias + RODATA["lh"]
live_rc = read_mem(live_rc_addr, 192)
live_lh = read_mem(live_lh_addr, 24)
if live_rc != EXPECTED_RC:
    raise RuntimeError(f"live roundConstants at {{live_rc_addr:#x}} mismatch")
if live_lh != EXPECTED_LH:
    raise RuntimeError(f"live layerHeights at {{live_lh_addr:#x}} mismatch")

live_got_addrs = {{}}
live_got_vals = {{}}
for sym in ("memcpy", "memset"):
    gaddr = bias + GOT_SLOTS[sym]
    gval = struct.unpack("<Q", read_mem(gaddr, 8))[0]
    expected_target = bias + FUNCS[sym][0]
    if gval != expected_target:
        raise RuntimeError(
            f"live GOT slot {{sym}} at {{gaddr:#x}} holds {{gval:#x}}, expected {{expected_target:#x}} "
            f"(possible interposition or bad relocation)"
        )
    live_got_addrs[sym] = gaddr
    live_got_vals[sym] = gval

# Continue to return address and verify ABI postcondition live on hardware.
ret_bp = gdb.Breakpoint(f"*{{ret_addr:#x}}", internal=True)
gdb.execute("continue")
regs_exit = read_regs()
ret_bp.delete()

if regs_exit["rip"] != ret_addr:
    raise RuntimeError(f"stopped at {{regs_exit['rip']:#x}}, expected ret_addr {{ret_addr:#x}}")
if regs_exit["rsp"] != ((rsp + 8) & 0xFFFFFFFFFFFFFFFF):
    raise RuntimeError(f"exit rsp {{regs_exit['rsp']:#x}} != entry rsp + 8 {{rsp + 8:#x}}")
for cs in ("rbx", "rbp", "r12", "r13", "r14", "r15"):
    if regs_exit[cs] != regs_entry[cs]:
        raise RuntimeError(f"callee-saved register {{cs}} changed: {{regs_entry[cs]:#x}} -> {{regs_exit[cs]:#x}}")
if EXPECTED_RAX is not None and regs_exit["rax"] != EXPECTED_RAX:
    raise RuntimeError(f"live rax={{regs_exit['rax']}}, expected {{EXPECTED_RAX}}")

if read_mem(rdi, 32) != pk_bytes:
    raise RuntimeError("pk buffer modified by sphincs_verify")
if read_mem(rsi, 32) != msg_bytes:
    raise RuntimeError("msg buffer modified by sphincs_verify")
if read_mem(rdx, 7740) != sig_bytes:
    raise RuntimeError("sig buffer modified by sphincs_verify")
if struct.unpack("<Q", read_mem(rsp, 8))[0] != ret_addr:
    raise RuntimeError("return address slot modified by sphincs_verify")
for sym in ("memcpy", "memset"):
    gval_after = struct.unpack("<Q", read_mem(live_got_addrs[sym], 8))[0]
    if gval_after != live_got_vals[sym]:
        raise RuntimeError(f"GOT slot {{sym}} modified by sphincs_verify")

snapshot = {{
    "arch": "x86_64",
    "elf_path": ELF_REAL,
    "is_dyn": IS_DYN,
    "load_bias": bias,
    "entry_vaddr_live": live_entry,
    "regs_entry": regs_entry,
    "regs_exit": regs_exit,
    "ret_addr": ret_addr,
    "stack_vma": stack_vma,
    "live_rodata": {{"rc": live_rc_addr, "lh": live_lh_addr}},
    "live_got_addrs": live_got_addrs,
    "live_got_vals": live_got_vals,
    "pk_hex": pk_bytes.hex(),
    "msg_hex": msg_bytes.hex(),
    "sig_hex": sig_bytes.hex(),
    "rax_exit": regs_exit["rax"],
}}
with open(OUT_PATH, "w") as f:
    json.dump(snapshot, f, indent=2)

print(
    f"CAPTURED live snapshot: load_bias={{bias:#x}} rsp={{rsp:#x}} "
    f"rdi={{rdi:#x}} rsi={{rsi:#x}} rdx={{rdx:#x}} ret={{ret_addr:#x}} "
    f"rax={{regs_exit['rax']}} got_memcpy={{live_got_addrs['memcpy']:#x}}->{{live_got_vals['memcpy']:#x}}"
)
gdb.execute("kill")
gdb.execute("quit 0")
"""


def main():
    parser = argparse.ArgumentParser(description="Capture live runtime snapshot at sphincs_verify entry")
    parser.add_argument("--elf", required=True, help="Linked ELF containing sphincs_verify (.so, .node, or exe)")
    parser.add_argument("--out", required=True, help="Output JSON snapshot path")
    parser.add_argument("--expected", type=int, choices=(0, 1), default=None, help="Expected RAX return value")
    parser.add_argument("--allow-growable", action="store_true", help="Allow unmapped [stack] growth within RLIMIT_STACK")
    parser.add_argument("--asm", help="Path to signatures-x86_64.s")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument("--objdump", default=os.environ.get("OBJDUMP", "llvm-objdump"))
    parser.add_argument("--gdb", default=os.environ.get("GDB", "gdb"))
    parser.add_argument("cmd", nargs=argparse.REMAINDER, help="Command to run under GDB (after --)")
    args = parser.parse_args()

    cmd = args.cmd
    if cmd and cmd[0] == "--":
        cmd = cmd[1:]
    if not cmd:
        raise SystemExit("usage: capture_live_snapshot.py --elf ELF --out OUT -- CMD [ARGS...]")

    run_dir = pathlib.Path(__file__).resolve().parent
    repo_root = run_dir.parents[2]
    asm_path = pathlib.Path(args.asm) if args.asm else repo_root / "formal/lean_sig_asm/rustc/asm/signatures-x86_64.s"

    cle = load_module(run_dir / "check-linked-elf.py", "check_linked_elf")
    ew = load_module(run_dir / "elf_witness.py", "elf_witness")

    elf_path = pathlib.Path(args.elf).resolve()
    funcs, rodata, got_slots, _ = ew.inspect_elf(cle, "x86_64", asm_path, elf_path, args.clang, args.objdump)

    # Extract exact expected .rodata bytes from the reference object via check-linked-elf.
    with tempfile.TemporaryDirectory() as tmp:
        ref_obj = pathlib.Path(tmp) / "ref.o"
        subprocess.run(
            [args.clang, "--target=x86_64-unknown-linux-musl", "-c", str(asm_path), "-o", str(ref_obj)],
            check=True,
        )
        ref = cle.Elf(ref_obj)
        rc_bytes = lh_bytes = None
        for s in ref.secs:
            if len(s["data"]) == 24 and struct.unpack("<3Q", s["data"]) == (8, 8, 10):
                lh_bytes = s["data"]
            if len(s["data"]) == 192 and struct.unpack_from("<Q", s["data"], 0)[0] == 1:
                rc_bytes = s["data"]
        if rc_bytes is None or lh_bytes is None:
            raise SystemExit("failed to extract reference .rodata bytes")

        etype, first_load_diff = first_pt_load_base(elf_path)
        out_path = pathlib.Path(args.out).resolve()
        out_path.parent.mkdir(parents=True, exist_ok=True)
        cfg = {
            "out_path": str(out_path),
            "elf_path": str(elf_path),
            "is_dyn": etype == cle.ET_DYN,
            "first_load_diff": first_load_diff,
            "entry_vaddr": funcs["sphincs_verify"][0],
            "funcs": {k: list(v) for k, v in funcs.items()},
            "rodata": rodata,
            "got_slots": got_slots,
            "expected_rc_hex": rc_bytes.hex(),
            "expected_lh_hex": lh_bytes.hex(),
            "expected_rax": args.expected,
            "allow_growable": args.allow_growable,
        }
        cfg_path = pathlib.Path(tmp) / "cfg.json"
        cfg_path.write_text(json.dumps(cfg))
        gdb_py = pathlib.Path(tmp) / "capture.py"
        gdb_py.write_text(GDB_SCRIPT_TEMPLATE.format(cfg_path=str(cfg_path)))

        gdb_cmd = [args.gdb, "--batch", "-nx", "-ex", "set python print-stack full", "-x", str(gdb_py), "--args"] + cmd
        res = subprocess.run(gdb_cmd, text=True, capture_output=True)
        if res.stdout:
            print(res.stdout, end="")
        if res.returncode != 0 or not out_path.exists():
            if res.stderr:
                print(res.stderr, file=sys.stderr, end="")
            raise SystemExit(f"GDB snapshot capture failed (rc={res.returncode})")


if __name__ == "__main__":
    main()
