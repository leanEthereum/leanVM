#!/usr/bin/env python3
"""Capture a live runtime snapshot at `sphincs_verify` entry under GDB (Linux x86-64), or count the
entries of the proved code (Linux x86-64 and AArch64).

Usage:
  capture_live_snapshot.py --elf PATH --out SNAPSHOT.json [--expected {0,1}] -- CMD [ARGS...]
  capture_live_snapshot.py --elf PATH --assert-entry [--checker-arg=OPTION]... -- CMD [ARGS...]

Both modes check `PATH` with `check-linked-elf-{x64,arm}` first and read the addresses of the
proved code from it. Locates the proved code inside the live process (supporting ASLR on ET_DYN
shared libraries / PIE executables and fixed-base ET_EXEC binaries, even when `sphincs_verify` is
STV_HIDDEN).

The snapshot mode records exact runtime section load bias, registers, return address, stack VMA
coverage, live `.rodata` bytes, live post-dlopen GOT slot values, and input buffers
`(pk, msg, sig)`, then continues to `*ret_addr` and checks the live ABI postcondition (`rax`, `rsp`,
callee-saved regs, and unchanged input/GOT/return-address memory).

The `--assert-entry` mode counts the entries of each wrapper that the checker selects (with
`--wrappers none`, of `sphincs_verify`) while `CMD` runs, and exits 0 only if `CMD` exits 0 and the
count is at least 1.
Use `--vm` to count `leanvm_verify` entries instead. `--checker PATH` overrides the executable.
"""

import argparse
import json
import os
import pathlib
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import linked_layout  # noqa: E402

ET_DYN = 3
MACHINE_ARCH = {0x3E: "x86_64", 0xB7: "aarch64"}

GDB_SCRIPT_TEMPLATE = r"""
import gdb
import json
import os
import resource
import struct

CFG = json.loads(open({cfg_path!r}).read())
OUT_PATH = CFG["out_path"]
ELF_REAL = os.path.realpath(CFG["elf_path"])
IS_DYN = CFG["is_dyn"]
FIRST_LOAD_DIFF = CFG["first_load_diff"]

gdb.execute("set pagination off")
gdb.execute("set confirm off")
gdb.execute("set disable-randomization off")
gdb.execute("set debuginfod enabled off")
for name, value in CFG["inferior_env"].items():
    gdb.selected_inferior().set_env(name, value)

def find_load_bias(pid):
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
        if pid == 0:
            raise RuntimeError(f"the program exited without loading {{ELF_REAL}}")
        bias = find_load_bias(pid)
    gdb.execute("set stop-on-solib-events 0")
else:
    gdb.execute("starti")
    pid = gdb.selected_inferior().pid
    bias = 0
    if CFG.get("vm") or CFG["mode"] == "vm":
        if find_load_bias(pid) != 0:
            raise RuntimeError(f"the inferior is not running the checked executable {{ELF_REAL}}")

if CFG["mode"] == "entries":
    # Count each entry without stopping; signals go to the program, as without a debugger.
    gdb.execute("handle all nostop noprint pass")

    class Counter(gdb.Breakpoint):
        def __init__(self, name, addr):
            super().__init__(f"*{{addr:#x}}", internal=True)
            self.name = name
            self.hits = 0

        def stop(self):
            self.hits += 1
            return False

    counters = [Counter(name, bias + va) for name, va in CFG["entries"].items()]
    gdb.execute("continue")
    code = gdb.parse_and_eval("$_exitcode")
    exit_code = None if code.type.code == gdb.TYPE_CODE_VOID else int(code)
    with open(OUT_PATH, "w") as f:
        json.dump({{"hits": {{c.name: c.hits for c in counters}}, "exit_code": exit_code}}, f)
    gdb.execute("quit 0")
if CFG["mode"] == "vm":
    with open(CFG["capture_script"]) as f:
        exec(compile(f.read(), f.name, "exec"))
    gdb.execute("quit 0")


ENTRY_VADDR = CFG["entry_vaddr"]
FUNCS = CFG["funcs"]
RODATA = CFG["rodata"]
GOT_SLOTS = CFG["got_slots"]
EXPECTED_RC = bytes.fromhex(CFG["expected_rc_hex"])
EXPECTED_RAX = CFG["expected_rax"]
ALLOW_GROWABLE = CFG["allow_growable"]
STACK_SIZE = CFG["stack_size"]
PK_LEN, MSG_LEN, SIG_LEN = CFG["pk_len"], CFG["msg_len"], CFG["sig_len"]

live_entry = bias + ENTRY_VADDR
bp = gdb.Breakpoint(f"*{{live_entry:#x}}", internal=True)
gdb.execute("continue")

if not gdb.selected_thread() or not gdb.selected_thread().is_valid():
    raise RuntimeError("target exited before hitting sphincs_verify")

regs_entry = read_regs()
if regs_entry["rip"] != live_entry:
    raise RuntimeError(f"stopped at {{regs_entry['rip']:#x}}, expected sphincs_verify entry {{live_entry:#x}}")
if int(gdb.parse_and_eval("$eflags")) & 0x400:
    raise RuntimeError("the direction flag is set at the entry: the proved code requires it clear")

bp.delete()

rsp = regs_entry["rsp"]
rdi = regs_entry["rdi"]
rsi = regs_entry["rsi"]
rdx = regs_entry["rdx"]
ret_addr = struct.unpack("<Q", read_mem(rsp, 8))[0]
stack_vma = check_stack_mapped(pid, rsp)

pk_bytes = read_mem(rdi, PK_LEN)
msg_bytes = read_mem(rsi, MSG_LEN)
sig_bytes = read_mem(rdx, SIG_LEN)

live_rc_addr = bias + RODATA["rc"]
live_rc = read_mem(live_rc_addr, 192)
if live_rc != EXPECTED_RC:
    raise RuntimeError(f"live roundConstants at {{live_rc_addr:#x}} mismatch")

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

if read_mem(rdi, PK_LEN) != pk_bytes:
    raise RuntimeError("pk buffer modified by sphincs_verify")
if read_mem(rsi, MSG_LEN) != msg_bytes:
    raise RuntimeError("msg buffer modified by sphincs_verify")
if read_mem(rdx, SIG_LEN) != sig_bytes:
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
    "live_rodata": {{"rc": live_rc_addr}},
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


def is_interpreter_var(name):
    """Whether `name` (`LD_LIBRARY_PATH`, `PYTHON*`) can change which Python GDB embeds or how it
    starts. Under an interpreter outside the system (`actions/setup-python`, uv), `LD_LIBRARY_PATH`
    names that interpreter's library directory: GDB would load that build's `libpython` with the
    system's standard library, which can lack a module (`_struct`) that the system's build holds."""
    return name == "LD_LIBRARY_PATH" or name.startswith("PYTHON")


def run_gdb(gdb, cfg, cmd, tmp):
    # GDB starts without these variables, and the program under test gets them back (`set_env`).
    cfg["inferior_env"] = {n: v for n, v in os.environ.items() if is_interpreter_var(n)}
    gdb_env = {n: v for n, v in os.environ.items() if not is_interpreter_var(n)}
    cfg_path = pathlib.Path(tmp) / "cfg.json"
    cfg_path.write_text(json.dumps(cfg))
    gdb_py = pathlib.Path(tmp) / "capture.py"
    gdb_py.write_text(GDB_SCRIPT_TEMPLATE.format(cfg_path=str(cfg_path)))
    gdb_cmd = [gdb, "--batch", "-nx", "-ex", "set python print-stack full", "-x", str(gdb_py), "--args"] + cmd
    res = subprocess.run(gdb_cmd, text=True, capture_output=True, env=gdb_env)
    if res.stdout:
        print(res.stdout, end="")
    if res.returncode != 0 or not pathlib.Path(cfg["out_path"]).exists():
        if res.stderr:
            print(res.stderr, file=sys.stderr, end="")
        raise SystemExit(f"GDB run failed (rc={res.returncode})")


def assert_entry(args, cmd, elf_path):
    etype, machine, first_load_diff = linked_layout.elf_type(elf_path)
    if machine not in MACHINE_ARCH:
        raise SystemExit(f"{elf_path}: unsupported e_machine {machine:#x}")
    arch = MACHINE_ARCH[machine]
    if args.vm:
        code, _, _ = linked_layout.checked_layout(
            arch, elf_path, args.checker_arg, vm=True, checker=args.checker)
        entries = {"leanvm_verify": code["leanvm_verify"]}
    else:
        cfg_scheme = linked_layout.SCHEMES[args.scheme]
        code, _, _ = linked_layout.checked_layout(
            arch, elf_path, args.checker_arg, scheme=args.scheme, checker=args.checker)
        entries = {n: code[n] for n in cfg_scheme["wrappers"] if n in code} or {
            cfg_scheme["entry"]: code[cfg_scheme["entry"]]}
    with tempfile.TemporaryDirectory() as tmp:
        out_path = pathlib.Path(tmp) / "entries.json"
        cfg = {
            "mode": "entries",
            "vm": args.vm,
            "out_path": str(out_path),
            "elf_path": str(elf_path),
            "is_dyn": etype == ET_DYN,
            "first_load_diff": first_load_diff,
            "entries": entries,
        }
        run_gdb(args.gdb, cfg, cmd, tmp)
        result = json.loads(out_path.read_text())
    hits = result["hits"]
    summary = ", ".join(f"{n}={h}" for n, h in hits.items())
    if result["exit_code"] != 0:
        raise SystemExit(f"FAIL {elf_path}: command exited {result['exit_code']} (entries: {summary})")
    if sum(hits.values()) < 1:
        raise SystemExit(f"FAIL {elf_path}: the command never entered the proved code (entries: {summary})")
    print(f"OK {elf_path}: proved code entered ({summary})")


def main():
    parser = argparse.ArgumentParser(description="Capture live runtime snapshot at sphincs_verify entry")
    parser.add_argument("--elf", required=True, help="Linked ELF containing sphincs_verify (.so, .node, or exe)")
    parser.add_argument("--out", help="Output JSON snapshot path (snapshot mode)")
    parser.add_argument("--expected", type=int, choices=(0, 1), default=None, help="Expected RAX return value")
    parser.add_argument("--allow-growable", action="store_true", help="Allow unmapped [stack] growth within RLIMIT_STACK")
    parser.add_argument("--assert-entry", action="store_true", help="Count wrapper entries instead of a snapshot")
    parser.add_argument("--scheme", choices=sorted(linked_layout.SCHEMES), default="sphincs",
                        help="With --assert-entry: the scheme whose checker and entries to use")
    parser.add_argument("--vm", action="store_true", help="Count leanvm_verify entries")
    parser.add_argument("--checker", help="Path to the linked-ELF checker (entry counting)")
    parser.add_argument("--checker-arg", action="append", default=[],
                        help="Option for check-linked-elf-{x64,arm} (repeatable), such as --wrappers=bool")
    parser.add_argument("--asm", help="Path to signatures-x86_64.s")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument("--objdump", default=os.environ.get("OBJDUMP", "llvm-objdump"))
    parser.add_argument("--gdb", default=os.environ.get("GDB", "gdb"))
    parser.add_argument("cmd", nargs=argparse.REMAINDER, help="Command to run under GDB (after --)")
    args = parser.parse_args()

    cmd = args.cmd
    if cmd and cmd[0] == "--":
        cmd = cmd[1:]
    if not cmd or (not args.assert_entry and not args.out):
        raise SystemExit(__doc__)
    if not args.assert_entry and (args.vm or args.checker):
        parser.error("--vm and --checker require --assert-entry")
    elf_path = pathlib.Path(args.elf).resolve()
    if args.assert_entry:
        assert_entry(args, cmd, elf_path)
        return

    funcs, rodata, got_slots, _, _, tables = linked_layout.inspect_elf(
        "x86_64", elf_path, args.clang, args.objdump, args.checker_arg, args.asm
    )
    etype, _, first_load_diff = linked_layout.elf_type(elf_path)
    sizes = linked_layout.statement_sizes("x86_64")
    out_path = pathlib.Path(args.out).resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    cfg = {
        "mode": "snapshot",
        "out_path": str(out_path),
        "elf_path": str(elf_path),
        "is_dyn": etype == ET_DYN,
        "first_load_diff": first_load_diff,
        "entry_vaddr": funcs["sphincs_verify"][0],
        "funcs": {k: list(v) for k, v in funcs.items()},
        "rodata": rodata,
        "got_slots": got_slots,
        "expected_rc_hex": tables["rc"].hex(),
        "stack_size": sizes["stack"],
        "pk_len": sizes["pk"],
        "msg_len": sizes["msg"],
        "sig_len": sizes["sig"],
        "expected_rax": args.expected,
        "allow_growable": args.allow_growable,
    }
    with tempfile.TemporaryDirectory() as tmp:
        run_gdb(args.gdb, cfg, cmd, tmp)


if __name__ == "__main__":
    main()
