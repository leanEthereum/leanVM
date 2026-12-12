"""VM snapshot body run inside GDB by the shared capture_live_snapshot.py."""

STACK_SIZE = CFG["budgets"]["stack_x64"]
WORK_BYTES = 8 * CFG["budgets"]["work_words"]
ALLOW_GROWABLE = False
DF = 1 << 10


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def capture(addr, size, name, writable=False):
    need(0 <= addr and addr + size <= 1 << 64, f"{name} wraps the address space")
    end = addr + size
    with open(f"/proc/{pid}/maps") as maps:
        for line in maps:
            if addr == end:
                break
            interval, perms, *_ = line.split()
            lo, hi = (int(s, 16) for s in interval.split("-"))
            if lo <= addr < hi and "r" in perms and (not writable or "w" in perms):
                addr = min(hi, end)
    need(addr == end, f"{name} range misses an {'rw' if writable else 'r'} mapping at {addr:#x}")
    return read_mem(end - size, size) if size else b""


def vector_regs():
    frame = gdb.selected_frame()
    names = {reg.name for reg in frame.architecture().registers()}
    # Use the widest view of each register the CPU exposes, not guesses about its ISA tier.
    out = {}
    for i in range(32):
        for prefix, lanes in (("zmm", 8), ("ymm", 4), ("xmm", 2)):
            name = f"{prefix}{i}"
            if name in names:
                words = frame.read_register(name)[f"v{lanes}_int64"]
                out[name] = b"".join(struct.pack("<Q", int(words[j]) & ((1 << 64) - 1))
                                     for j in range(lanes)).hex()
                break
    need(len(out) >= 16, "GDB did not expose the x86-64 vector registers")
    return out


gdb.execute("set print thread-events off")
entry = bias + CFG["entry_vaddr"]
bp = gdb.Breakpoint(f"*{entry:#x}", internal=True)
gdb.execute("continue")
need(gdb.selected_thread() is not None, "inferior exited without entering leanvm_verify")
regs_entry = read_regs()
need(regs_entry["rip"] == entry, f"expected leanvm_verify at {entry:#x}")
bp.delete()
thread = gdb.selected_thread().global_num

rsp, ctx = regs_entry["rsp"], regs_entry["rdi"]
flags_entry = int(gdb.parse_and_eval("$eflags"))
zmm_entry = vector_regs()
need(rsp % 16 == 8 and flags_entry & DF == 0, "argument stack alignment or DF violates SysV ABI")
stack_vma = check_stack_mapped(pid, rsp)
stack = read_mem(rsp - STACK_SIZE, STACK_SIZE + 8)
ret_addr, = struct.unpack_from("<Q", stack, STACK_SIZE)
ctx_data = capture(ctx, 8 * CFG["budgets"]["ctx_words"], "context")
ctx_words = struct.unpack("<10Q", ctx_data)
proof, proof_len, program, program_words, p0, p1, p2, p3, work, work_words = ctx_words
need(ctx != 0 and ctx % 8 == 0 and proof + proof_len < 1 << 64, "invalid context or proof address")
need(proof_len < 1 << 32 and program_words < 1 << 32, "VM proof/program count out of range")
need((proof != 0 or proof_len == 0) and program != 0 and program % 8 == 0 and work != 0 and work % 8 == 0,
     "invalid proof/program/work pointer")
need(work_words * 8 == WORK_BYTES, f"bindings allocate {work_words * 8} work bytes; Lean budget is {WORK_BYTES}")

readonly = {
    "context": (ctx, ctx_data),
    "proof": (proof, capture(proof, proof_len, "proof")),
    "program": (program, capture(program, program_words * 8, "program")),
    "return": (rsp, stack[-8:]),
}
regions = {"stack": (rsp - STACK_SIZE, stack[:-8]), "work": (work, capture(work, WORK_BYTES, "work", True))}
for name, (addr, expected) in CFG["rodata"].items():
    addr += bias
    expected = bytes.fromhex(expected)
    actual = capture(addr, len(expected), name)
    need(actual == expected, f"live {name} table disagrees with checked ELF")
    readonly[name] = (addr, actual)
for name, (slot, target) in CFG["got"].items():
    slot, target = slot + bias, target + bias
    actual = capture(slot, 8, name)
    need(actual == struct.pack("<Q", target), f"live {name} GOT slot does not point to checked code")
    readonly[name] = (slot, actual)
regions.update(readonly)

span = sorted((addr, addr + len(buf), name) for name, (addr, buf) in regions.items() if buf)
for (_, end, name), (start, _, other) in zip(span, span[1:]):
    need(end <= start, f"overlapping {name} and {other} regions")

ret_bp = gdb.Breakpoint(f"*{ret_addr:#x}", internal=True)
ret_bp.thread = thread
gdb.execute("continue")
need(gdb.selected_thread() is not None, "inferior exited without returning from leanvm_verify")
regs_exit = read_regs()
ret_bp.delete()
flags_exit = int(gdb.parse_and_eval("$eflags"))
zmm_exit = vector_regs()
need(regs_exit["rip"] == ret_addr and regs_exit["rsp"] == rsp + 8, "VM did not pop and return to the captured address")
need(regs_exit["rax"] == CFG["expected_rax"], f"VM returned {regs_exit['rax']}, expected {CFG['expected_rax']}")
for reg in ("rbx", "rbp", "r12", "r13", "r14", "r15"):
    need(regs_exit[reg] == regs_entry[reg], f"VM clobbered nonvolatile {reg}")
need(flags_exit & DF == flags_entry & DF and zmm_exit == zmm_entry, "VM clobbered DF or a vector register")
for name, (addr, buf) in readonly.items():
    need(capture(addr, len(buf), name) == buf, f"VM modified the {name} region")
capture(work, WORK_BYTES, "work", True)
capture(rsp - STACK_SIZE, STACK_SIZE, "stack", True)

# Prove-and-decode smoke code must also see success, not just the stopped verifier call.
gdb.execute("continue")
code = gdb.parse_and_eval("$_exitcode")
need(code.type.code != gdb.TYPE_CODE_VOID and int(code) == 0, "aggregate caller did not exit successfully")
snapshot = {
    "elf_path": ELF_REAL,
    "arch": "x86_64",
    "load_bias": bias,
    "layout": CFG["layout"],
    "budgets": CFG["budgets"],
    "entry_vaddr_live": entry,
    "regs_entry": regs_entry,
    "regs_exit": regs_exit,
    "eflags_entry": flags_entry,
    "eflags_exit": flags_exit,
    "vectors_entry": zmm_entry,
    "vectors_exit": zmm_exit,
    "ret_addr": ret_addr,
    "stack_vma": stack_vma,
    "ctx_words": ctx_words,
    "regions": {name: {"addr": addr, "hex": buf.hex()} for name, (addr, buf) in regions.items()},
}
with open(OUT_PATH, "w") as f:
    json.dump(snapshot, f)
print(f"CAPTURED leanvm_verify at {entry:#x}: {proof_len} proof bytes, {program_words} prepared words, "
      f"{WORK_BYTES} working bytes, result {regs_exit['rax']}, ABI preserved")
