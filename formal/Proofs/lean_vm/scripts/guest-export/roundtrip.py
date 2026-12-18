"""Check the exported Lean bytecode against leanVM's own disassembly of the deployed guest.

Usage: python3 -I roundtrip.py <lean_vm dir> <disasm.txt>, the dump from
`DBG_DISASM=<disasm.txt> guest-export <lean_vm dir> --check`; `regen-guest.sh`'s export step runs it.

Parses `Spec/Data/Bytecode*.lean` (every block, and the statement's `blocks`) and
`LeanVM/Guest/Data/Functions.lean` (the function table over them), checks that the statement's blocks are
the functions' in layout order, reassembles the padded program, renders it in `zkdsl_compiler::disassemble`'s format (g-powers of `K`,
`x^64 = x^4 + x^3 + x + 1`) and compares line by line with the `DBG_DISASM` dump the Rust
`compile_guest` wrote, function boundaries included. Independent of the exporter's own code.
"""

import re
import sys
from pathlib import Path

data, disasm = Path(sys.argv[1]), Path(sys.argv[2])


def offset_form(line):
    """The statement's `LeanIsaInstruction.xor (a i) (a j) (a l)`, `LeanIsaInstruction.setConstant (a o) (k k0 k1 k2)`,
    ... in offset syntax: `.xor i j l`, `.set o k0 k1 k2`, ...; a `KECCAK` as `.keccak m0 … m3 tail b8 cap out x0 x1 f`,
    `f` the flags set, comma-separated, as the exporter names them (`odd`, `place=c`, ...; `-` for none)."""
    m = re.fullmatch(r"LeanIsaInstruction\.keccak \(quad \(a (\d+)\) \(a (\d+)\) \(a (\d+)\) \(a (\d+)\)\) "
                     r"\(a (\d+)\) \(a (\d+)\) \(a (\d+)\) \(a (\d+)\) \(pair \(a (\d+)\) \(a (\d+)\)\) "
                     r"\(KeccakFlags\.mk \{ ?(.*?) ?\} rfl\)", line)
    if m:
        g = m.groups()
        flags = []
        for f in filter(None, (x.strip() for x in g[10].split(","))):
            k, v = (x.strip() for x in f.split(":="))
            flags.append(k if v == "true" else f"{k}={v.removeprefix('some ')}")
        return " ".join([".keccak", *g[:10], ",".join(flags) or "-"])
    line = re.sub(r"\b(?:LeanIsaInstruction|DerefMode)\.", ".", line)
    line = re.sub(r"\((?:a|k) ([\d ]+)\)", r"\1", line)
    return line.replace(".mulNative ", ".mul ").replace(".setConstant ", ".set ")


bc = data / "../../Spec/Data"

chunks = {}
fns = []
for path in sorted(bc.glob("Bytecode*.lean")):
    text = path.read_text()
    for m in re.finditer(r"def (f\d+c\d+) : List LeanIsaInstruction := \[\n(.*?)\]\n", text, re.S):
        chunks[m.group(1)] = [offset_form(l.strip().rstrip(",")) for l in m.group(2).splitlines() if l.strip()]
ftext = (data / "LeanVM/Guest/Data/Functions.lean").read_text()
for m in re.finditer(r'def f(\d+) : CompiledFunction :=\n  data% CompiledFunction.mk "([A-Za-z0-9_]*)" (\d+) (\d+) \[([^\]]*)\]', ftext):
    fns.append((int(m.group(1)), m.group(2), int(m.group(3)), int(m.group(4)),
                [c.strip().removeprefix("Offsets.") for c in m.group(5).split(",") if c.strip()]))
table = ftext
blocks = re.findall(r"f\d+c\d+", re.search(r"def blocks : List \(List LeanIsaInstruction\) := \[(.*?)\]",
                    (bc / "Bytecode.lean").read_text(), re.S).group(1))
log_size = int(re.search(r"def logSize : Nat := (\d+)", table).group(1))
code_len = int(re.search(r"def codeLen : Nat := (\d+)", table).group(1))
order = re.findall(r"f(\d+)", re.search(r"def functions : List CompiledFunction := data% \[(.*?)\]", table, re.S).group(1))
fns.sort()
assert [str(i) for i, *_ in fns] == order, "function table order"
assert blocks == [c for *_, cs in fns for c in cs], "the statement's blocks are not the functions' chunks in order"

prog = []
for i, name, entry, length, cs in fns:
    assert entry == len(prog), (name, entry, len(prog))
    code = [op for c in cs for op in chunks[c]]
    assert len(code) == length, (name, len(code), length)
    assert all(len(chunks[c]) == 2048 for c in cs[:-1]), name
    prog.extend(code)
assert len(prog) == code_len
prog.extend([".set 0 0 0 0"] * ((1 << log_size) - code_len))

# g-powers of K, as the disassembler indexes them.
gmap = {}
acc = 1
for j in range(len(prog) + 512):
    gmap.setdefault(acc, j)
    carry = acc >> 63
    acc = ((acc << 1) & (2**64 - 1)) ^ (0x1B * carry)


def kfmt(c0, c1, c2):
    if c1 == 0 and c2 == 0:
        return f"g^{gmap[c0]}" if c0 in gmap else f"0x{c0:016x}"
    return f"0x{c2:016x}{c1:016x}{c0:016x}"


def render(op):
    t = op.split()
    k = t[0]
    n = lambda s: int(s)
    if k == ".set":
        return f"SET    fp[{t[1]}] = {kfmt(n(t[2]), n(t[3]), n(t[4]))}"
    if k == ".xor":
        return f"XOR    fp[{t[3]}] = fp[{t[1]}] ^ fp[{t[2]}]"
    if k == ".mul":
        return f"MUL    fp[{t[3]}] = fp[{t[1]}] * fp[{t[2]}]"
    if k == ".deref":
        mode = t[4].lstrip(".")
        src = {"cell": f"fp[{t[3]}]", "pc": "g²·pc", "fp": "fp"}[mode]
        return f"DEREF  *(fp[{t[1]}]·g^{t[2]}) = {src}  [{mode.capitalize()}]"
    if k == ".jump":
        return f"JUMP   if fp[{t[1]}]≠0: pc=fp[{t[2]}], fp=fp[{t[3]}]"
    if k == ".keccak":
        m, tail, b8, cap, out, x = t[1:5], t[5], t[6], t[7], t[8], t[9:11]
        set_ = {} if t[11] == "-" else dict((f.split("=") + ["true"])[:2] for f in t[11].split(","))
        b = lambda key: "true" if key in set_ else "false"
        # `place=c` is a placed write at byte `2c`, the Rust's `place: Some(2c)`
        place = f"Some({2 * int(set_['place'])})" if "place" in set_ else "None"
        flags = (f"KeccakFlags {{ in_odd: {b('odd')}, out_odd: {b('outOdd')}, val: {b('val')}, "
                 f"state: {b('state')}, two: {b('two')}, place: {place} }}")
        # a placed write at byte `o` writes the cells holding its bytes `o` to `o + 19` (`placed_cells`)
        written = (13 if "state" in set_ else 2 if "two" in set_
                   else (2 * int(set_["place"]) + 20 + 15) // 16)
        return (f"KECCAK fp[{out}..+{written}] = keccak_f({','.join(f'fp[{v}]' for v in m)}, tail=fp[{tail}..+4], "
                f"b8=fp[{b8}], cap=fp[{cap}..+4], x=fp[{x[0]}..+2],fp[{x[1]}..+2]) {flags}")
    raise ValueError(op)


rust_fns, rust_ops = [], []
for line in disasm.read_text().splitlines():
    if line.startswith("# fn "):
        m = re.match(r"# fn +(\d+)\.\.(\d+) +(\S+)", line)
        rust_fns.append((m.group(3), int(m.group(1)), int(m.group(2)) - int(m.group(1))))
    else:
        pc, ins = line.strip().split("  ", 1)
        assert int(pc.replace(",", "")) == len(rust_ops)
        rust_ops.append(ins)
# the table names no function (`Data.functions` is unnamed): the ranges alone
assert [r[1:] for r in rust_fns] == [(entry, length) for _, _, entry, length, _ in fns], "function ranges"
assert len(rust_ops) == len(prog), (len(rust_ops), len(prog))
bad = [(pc, r, render(op)) for pc, (r, op) in enumerate(zip(rust_ops, prog)) if r != render(op)]
for b in bad[:10]:
    print("MISMATCH", *b)
counts = {}
for op in prog:
    counts[op.split()[0]] = counts.get(op.split()[0], 0) + 1
print(f"{len(fns)} functions, codeLen {code_len}, 2^{log_size} slots, {len(bad)} mismatches; {counts}")
sys.exit(1 if bad else 0)
