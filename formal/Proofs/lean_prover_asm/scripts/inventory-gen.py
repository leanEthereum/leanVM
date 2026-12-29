#!/usr/bin/env python3
"""Writes the functions and the read-only tables of the pinned prover assembly as Lean lists, with their proofs.

`ProverAsm.Statement.X64` lists the functions (`proverFunctions`, and `proverFunctionsMore` in a list of its own) and the
tables (`proverRodata`, `proverRelroLocals`) that the ingestion of `Bridge/` reads from `prover-x86v3clmul.s`. This script
reads the same file again, with a parser of its own, and writes the lists `parsed`, `parsedMore` and `tables` and the
modules in which the kernel proves that both readers found the same: `parsed_eq : proverFunctions = parsed`,
`parsedMore_eq : proverFunctionsMore = parsedMore` and `tables_eq : proverRodata ++ proverRelroLocals = tables`.
A wrong byte or operand in one reader makes a module fail, unless the other reader has the same one.

It writes `ProverAsm/Inventory/Parsed/`, which git ignores: run it before building `ProverAsmInventory`.

- `Code<k>.lean`: the directives, at most `LIMIT` in a module. They import only Kraken's syntax.
- `CodeEq<k>.lean`: the ingested code is the directives of `Code<k>.lean`.
- `Functions.lean`, `FunctionsEq.lean`: `parsed` and `parsed_eq`.
- `CodeMore<k>.lean`, `CodeEqMore<k>.lean`, `FunctionsMore.lean`, `FunctionsMoreEq.lean`: the same for the second list.
- `Tables.lean`, `TablesEq<k>.lean`, `TablesEq.lean`: `tables`, the lists that `proverRodata` joins, and `tables_eq`.

The functions are read with a table of the AT&T forms that the assembly has: an unknown form is an error. The bytes of
the tables, and which alignments pad no byte, come from the object file that clang makes of the assembly. The script
uses neither the ingestion's parser nor Kraken's, and neither `prover-x86_64.aligns` nor `dump-tables`.

Both readers share: the Lean types of the terms; the names of the functions and the cut labels (`prover-names.txt`);
the order of the functions (`StatementX64/Functions.lean`, `StatementX64/FunctionsMore.lean`); the labels of the tables and their order
(`inventory.json`); the rule that names local labels, which `function` and `read_functions` state; and `clang`, whose
object file shows both which alignments pad no byte.

  inventory-gen.py           write the modules
  inventory-gen.py --check   fail unless the modules are what the script writes, no file more and no file less
  --dir DIR                  use DIR in place of `ProverAsm/Inventory/Parsed/`
"""

import argparse
import collections
import hashlib
import itertools
import json
import pathlib
import re
import struct
import subprocess
import sys
import tempfile
import textwrap

PKG = pathlib.Path(__file__).resolve().parent.parent
FORMAL = PKG.parent.parent
PIN = FORMAL / "Bridge/rustc_prover"
ASM = PIN / "shim/asm/prover-x86v3clmul.s"
NAMES = PIN / "ingest/prover-names.txt"
TABLES = PIN / "ingest/inventory.json"
FUNCTIONS = FORMAL / "Bridge/ProverAsm/StatementX64/Functions.lean"
FUNCTIONS_MORE = FORMAL / "Bridge/ProverAsm/StatementX64/FunctionsMore.lean"
GEN = PKG / "ProverAsm/Inventory/Parsed"
MODULE = "ProverAsm.Inventory.Parsed"

LIMIT = 1000          # directives in one module
WEIGHT = 1600         # their weight (`weight`), so that its check stays within the memory of a CI process
CHUNK = 100           # directives in one list literal: a longer one exceeds the elaborator's recursion depth
BYTES = 128           # bytes, or places, in one list literal
LIST_BYTES = 4096     # bytes of the tables that one `TablesEq<k>.lean` compares, unless one list has more

W = {"b": ".W8", "w": ".W16", "l": ".W32", "q": ".W64"}
BITS = {".W8": 8, ".W16": 16, ".W32": 32, ".W64": 64}
LANE = {"b": ".W8", "w": ".W16", "d": ".W32", "q": ".W64"}
UNPACK = {"bw": ".W8", "wd": ".W16", "dq": ".W32", "qdq": ".W64"}
FP = {"s": ".W32", "d": ".W64"}
CC = {"o": "o", "no": "no", "b": "c", "ae": "nc", "e": "z", "ne": "nz", "be": "be", "a": "a", "s": "s", "ns": "ns",
      "p": "p", "np": "np", "l": "l", "ge": "ge", "le": "le", "g": "g"}

REGS = {}
for i, (r, h) in enumerate(zip(["rax", "rbx", "rcx", "rdx"], "abcd")):
    REGS |= {r: (r, ".W64"), "e" + r[1:]: (r, ".W32"), r[1:]: (r, ".W16"), h + "l": (r, ".W8"),
             h + "h": (None, ".W8")}
for r in ["rsi", "rdi", "rsp", "rbp"]:
    REGS |= {r: (r, ".W64"), "e" + r[1:]: (r, ".W32"), r[1:]: (r, ".W16"), r[1:] + "l": (r, ".W8")}
for n in range(8, 16):
    REGS |= {f"r{n}": (f"r{n}", ".W64"), f"r{n}d": (f"r{n}", ".W32"), f"r{n}w": (f"r{n}", ".W16"),
             f"r{n}b": (f"r{n}", ".W8")}


class Bad(Exception):
    """An input that the script does not read."""


def need(ok, why):
    if not ok:
        raise Bad(why)


def num(s):
    v = int(s, 0)
    need(-2**63 <= v < 2**64, f"number {s}")
    v = v - 2**64 if v >= 2**63 else v
    return f"(.int64 ({v}))" if v < 0 else f"(.int64 {v})"


IDENT = r"[A-Za-z_.$][A-Za-z0-9_.$@]*"


def lab(s):
    need(re.fullmatch(IDENT, s), f"label {s}")
    return f'(.label "{s}")'


def const(s):
    if re.fullmatch(r"-?(0x[0-9a-f]+|\d+)", s):
        return num(s)
    m = re.fullmatch(rf"({IDENT})(?:([+-])(\d+))?", s)
    need(m, f"constant {s}")
    if not m[2]:
        return lab(m[1])
    return f"(.{'add' if m[2] == '+' else 'sub'} {lab(m[1])} {num(m[3])})"


def split_ops(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        depth += (ch == "(") - (ch == ")")
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


class Op:
    """One operand: kind `r` (general register), `v` (vector register), `m` (memory), `i` (immediate), `l` (label)."""

    def __init__(self, s):
        self.s = s
        if s.startswith("$"):
            self.k, self.t = "i", const(s[1:])
        elif s.startswith("%"):
            n = s[1:]
            if n in REGS:
                r, self.w = REGS[n]
                self.k, self.t = "r", f"(.low .{r} {self.w})" if r else f".{n}"
            else:
                m = re.fullmatch(r"([xyz])mm(\d+)", n)
                need(m and int(m[2]) < 32, f"register {s}")
                self.k, self.w = "v", {"x": ".W128", "y": ".W256", "z": ".W512"}[m[1]]
                self.t = f"(.{m[1]}mm .mm{m[2]})"
        elif s.endswith(")"):
            self.k = "m"
            disp, _, inner = s[:-1].partition("(")
            parts = [p.strip() for p in inner.split(",")]
            need(len(parts) <= 3, f"address {s}")
            base = "none"
            if parts[0] == "%rip":
                need(len(parts) == 1 and disp, f"address {s}")
                self.t = f"(.mk (some .rip) none (.sub {const(disp)} .after_current_instruction))"
                return
            if parts[0]:
                r, w = REGS[parts[0][1:]]
                need(w == ".W64", f"address {s}")
                base = f"(some (.reg .{r}))"
            idx = "none"
            if len(parts) > 1:
                r, w = REGS[parts[1][1:]]
                sc = {"1": ".W8", "2": ".W16", "4": ".W32", "8": ".W64"}[parts[2] if len(parts) == 3 else "1"]
                need(w == ".W64" and r != "rsp", f"address {s}")
                idx = f"(some (.mk .{r} {sc}))"
            self.t = f"(.mk {base} {idx} {const(disp) if disp else num('0')})"
        else:
            self.k, self.t = "l", s

    def rm(self, w):
        """As a `RegOrMem w`."""
        if self.k == "r":
            need(self.w == w, f"width of {self.s}")
            return f"(.reg {self.t})"
        need(self.k == "m", f"operand {self.s}")
        return f"(.mem {self.t})"

    def reg(self, w):
        need(self.k == "r" and self.w == w, f"register {self.s}")
        return self.t

    def any(self, w):
        """As an `Operand w`."""
        return f"(.imm {self.t})" if self.k == "i" else f"(.regOrMem {self.rm(w)})"

    def imm(self):
        need(self.k == "i", f"immediate {self.s}")
        return self.t

    def vec(self, w):
        need(self.k == "v" and self.w == w, f"vector register {self.s}")
        return self.t

    def vm(self, w):
        """As an `AvxRegOrMem w`."""
        return f"(.avx {self.vec(w)})" if self.k == "v" else f"(.mem {self.mem()})"

    def mem(self):
        need(self.k == "m", f"memory {self.s}")
        return self.t


def gi(w, op):
    return f"(.instr (.regular .W64 {w} {op}))"


def ai(w, op):
    return f"(.instr (.avx .W64 {w} {op}))"


TWO = "mov add adc sub sbb cmp test and or xor bt bts btr btc".split()
ONE = "neg inc dec not mul div idiv".split()
SHIFT = "shl shr sar rol ror".split()
RMREG = "tzcnt lzcnt bsf bsr popcnt blsr".split()
VMOVE = "vmovups vmovaps vmovdqa vmovdqu vmovupd vmovapd vmovntdq".split()
V3 = "vpand vpandn vpor vpxor vpshufb vpermd vpsadbw vpmuludq vsubpd".split()
V3I = "vpalignr vpclmulqdq vperm2i128 vperm2f128".split()
VRI = "vpermq vpermpd vpshufd vpsrldq".split()
SD = "vaddsd vsubsd vmulsd vdivsd".split()
PLAIN = {"retq": "ret", "ud2": "ud2", "pause": "pause"}


def count(o):
    if o.k == "r":
        need(o.s == "%cl", f"count {o.s}")
        return ".cl"
    return f"(.imm8 {o.imm()})"


def width(ops):
    """The width of a vector operation: that of its last vector register."""
    ws = [o.w for o in ops if o.k == "v"]
    need(ws, "no vector register")
    return ws[-1]


def instr(mn, rest):
    if mn == "lock":
        mn, _, rest = rest.replace("\t", " ").partition(" ")
        ops = [Op(s) for s in split_ops(rest)]
        m = re.fullmatch(r"(inc|dec|xadd|cmpxchg)([bwlq])", mn)
        need(m, f"lock {mn}")
        w = W[m[2]]
        if m[1] in ("inc", "dec"):
            return gi(w, f"(.lock .{m[1]} {ops[0].mem()})")
        return gi(w, f"(.lock (.{m[1]} {ops[0].reg(w)}) {ops[1].mem()})")
    if mn == "rep":  # `rep bsf` is `tzcnt`'s encoding
        mn, _, rest = rest.replace("\t", " ").partition(" ")
        m = re.fullmatch(r"bsf([lq])", mn)
        need(m, f"rep {mn}")
        mn = "tzcnt" + m[1]
    if mn in PLAIN:
        need(not rest, mn)
        return gi(".W64", "." + PLAIN[mn])
    if mn == "sfence":
        return gi(".W64", "(.fence .s)")
    if mn == "vzeroupper":
        return ai(".W128", ".vzeroupper")
    if mn in ("callq", "jmpq", "jmp"):
        o = "call" if mn == "callq" else "jmp"
        if rest.startswith("*"):
            t = Op(rest[1:])
            return gi(".W64", f"(.{o} (.{'reg' if t.k == 'r' else 'mem'} {t.reg('.W64') if t.k == 'r' else t.mem()}))")
        return gi(".W64", f"(.{o} (.rel (.sub {lab(rest)} .after_current_instruction)))")
    if mn[0] == "j" and mn[1:] in CC:
        need(re.fullmatch(IDENT, rest), rest)
        return gi(".W64", f'(.jcc .{CC[mn[1:]]} "{rest}")')
    ops = [Op(s) for s in split_ops(rest)]
    if mn[0] != "v":
        return scalar(mn, ops)
    return vector(mn, ops)


def scalar(mn, ops):
    n = len(ops)
    if mn.startswith("set") and mn[3:] in CC:
        return gi(".W8", f"(.setcc .{CC[mn[3:]]} {ops[0].rm('.W8')})")
    if mn == "movabsq":
        return gi(".W64", f"(.mov {ops[1].rm('.W64')} {ops[0].any('.W64')})")
    m = re.fullmatch(r"mov([sz])([bwl])([wlq])", mn)
    if m:
        a, b = W[m[2]], W[m[3]]
        need(BITS[a] < BITS[b], mn)
        return gi(b, f"(.mov{m[1]}x (w' := {a}) {ops[1].rm(b)} {ops[0].rm(a)})")
    m = re.fullmatch(r"cmov(" + "|".join(sorted(CC, key=len, reverse=True)) + r")([wlq])", mn)
    if m:
        w = W[m[2]]
        return gi(w, f"(.cmovcc .{CC[m[1]]} {ops[1].reg(w)} {ops[0].rm(w)})")
    s, w = mn[:-1], W.get(mn[-1])
    need(w, f"mnemonic {mn}")
    if s in TWO and n == 2:
        return gi(w, f"(.{s} {ops[1].rm(w)} {ops[0].any(w)})")
    if s in ONE and n == 1:
        return gi(w, f"(.{s} {ops[0].rm(w)})")
    if s in SHIFT and n in (1, 2):  # one operand: by one
        c = count(ops[0]) if n == 2 else f"(.imm8 {num('1')})"
        return gi(w, f"(.{s} {ops[-1].rm(w)} {c})")
    if s in ("shld", "shrd") and n == 3:
        return gi(w, f"(.{s} {ops[2].rm(w)} {ops[1].reg(w)} {count(ops[0])})")
    if s in RMREG and n == 2:
        return gi(w, f"(.{s} {ops[1].reg(w)} {ops[0].rm(w)})")
    if s == "imul" and n == 2:
        return gi(w, f"(.imul none {ops[1].rm(w)} {ops[0].any(w)})")
    if s == "imul" and n == 3:
        need(ops[2].k == "r", mn)
        return gi(w, f"(.imul (some {ops[2].rm(w)}) {ops[1].rm(w)} {ops[0].any(w)})")
    if s == "lea":
        return gi(w, f"(.lea {ops[1].reg(w)} {ops[0].mem()})")
    if s == "push":
        return gi(w, f"(.push {ops[0].any(w)})")
    if s == "pop":
        return gi(w, f"(.pop {ops[0].rm(w)})")
    if s == "bswap":
        return gi(w, f"(.bswap {ops[0].reg(w)})")
    if s == "xchg":
        need(ops[0].k == "r", mn)
        return gi(w, f"(.xchg {ops[1].rm(w)} {ops[0].reg(w)})")
    if s == "rorx":
        return gi(w, f"(.rorx {ops[2].reg(w)} {ops[1].rm(w)} {ops[0].imm()})")
    if s in ("shlx", "shrx", "sarx", "bzhi"):
        return gi(w, f"(.{s} {ops[2].reg(w)} {ops[1].rm(w)} {ops[0].reg(w)})")
    if s in ("andn", "pdep", "pext"):
        return gi(w, f"(.{s} {ops[2].reg(w)} {ops[1].reg(w)} {ops[0].rm(w)})")
    if s == "mulx":  # AT&T: source, low, high
        return gi(w, f"(.mulx {ops[2].reg(w)} {ops[1].reg(w)} {ops[0].rm(w)})")
    raise Bad(f"form {mn} with {n} operands")


def vector(mn, ops):
    n = len(ops)
    if mn in ("vmovd", "vmovq"):
        g = W["l" if mn == "vmovd" else "q"]
        a, b = ops
        if a.k == "v" and b.k == "v":
            need(mn == "vmovq", mn)
            return ai(".W128", f"(.vmovq {b.vec('.W128')} {a.vec('.W128')})")
        if b.k == "v":
            return ai(".W128", f"(.vmovIn {g} {b.vec('.W128')} {a.rm(g)})")
        return ai(".W128", f"(.vmovOut {g} {b.rm(g)} {a.vec('.W128')})")
    if mn in ("vmovsd", "vmovss"):
        g = FP[mn[-1]]
        if n == 3:
            return ai(".W128", f"(.vmovsMerge {g} {ops[2].vec('.W128')} {ops[1].vec('.W128')} {ops[0].vec('.W128')})")
        if ops[1].k == "v":
            return ai(".W128", f"(.vmovsLoad {g} {ops[1].vec('.W128')} {ops[0].mem()})")
        return ai(".W128", f"(.vmovsStore {g} {ops[1].mem()} {ops[0].vec('.W128')})")
    if mn == "vmovlps" and n == 2:
        return ai(".W128", f"(.vmovlpsStore {ops[1].mem()} {ops[0].vec('.W128')})")
    m = re.fullmatch(r"vmovmskp([sd])", mn)
    if m or mn == "vpmovmskb":
        w = width(ops)
        return ai(w, f"(.vmovmsk {FP[m[1]] if m else '.W8'} {ops[1].reg('.W32')} {ops[0].vec(w)})")
    if mn in ("vextracti128", "vextractf128"):
        w = ops[1].w
        return ai(w, f"(.{mn} {ops[2].vm('.W128')} {ops[1].vm(w)} {ops[0].imm()})")
    m = re.fullmatch(r"vpextr([bwdq])", mn)
    if m or mn == "vextractps":
        lane = LANE[m[1]] if m else None
        dw = ops[2].w if ops[2].k == "r" else (lane or ".W32")
        c = f".vpextr {lane}" if m else ".vextractps"
        return ai(".W128", f"({c} (dw := {dw}) {ops[2].rm(dw)} {ops[1].vec('.W128')} {ops[0].imm()})")
    m = re.fullmatch(r"vpinsr([bwdq])", mn)
    if m:
        sw = ops[1].w if ops[1].k == "r" else LANE[m[1]]
        return ai(".W128", f"(.vpinsr {LANE[m[1]]} (sw := {sw}) {ops[3].vec('.W128')} {ops[2].vec('.W128')} "
                           f"{ops[1].rm(sw)} {ops[0].imm()})")
    if mn == "vcvttsd2si":
        return ai(".W128", f"(.vcvttsd2si {ops[1].w} {ops[1].reg(ops[1].w)} {ops[0].vm('.W128')})")
    if mn in SD:
        return ai(".W128", f"(.{mn} {ops[2].vec('.W128')} {ops[1].vec('.W128')} {ops[0].vm('.W128')})")
    if mn == "vroundsd":
        return ai(".W128", f"(.vroundsd {ops[3].vec('.W128')} {ops[2].vec('.W128')} {ops[1].vm('.W128')} "
                           f"{ops[0].imm()})")
    if mn == "vucomisd":
        return ai(".W128", f"(.vucomisd {ops[1].vec('.W128')} {ops[0].vm('.W128')})")
    w = width(ops)
    d = ops[-1]
    if mn in VMOVE and n == 2:
        return ai(w, f"(.{mn} {d.vm(w)} {ops[0].vm(w)})")
    if mn == "vptest":
        return ai(w, f"(.vptest {d.vm(w)} {ops[0].vm(w)})")
    if mn in ("vmovddup", "vphminposuw"):
        need(w == ".W128", mn)
        return ai(w, f"(.{mn} {d.vm(w)} {ops[0].vm(w)})")
    if mn in ("vbroadcasti128", "vbroadcastsd"):
        return ai(w, f"(.{mn} {d.vm(w)} {ops[0].vm('.W128')})")
    m = re.fullmatch(r"vpbroadcast([bwdq])", mn)
    if m:
        return ai(w, f"(.vpbroadcast {LANE[m[1]]} {d.vm(w)} {ops[0].vm('.W128')})")
    m = re.fullmatch(r"vpmov([sz])x([bwd])([wdq])", mn)
    if m:
        a, b = LANE[m[2]], LANE[m[3]]
        vb = {".W128": 128, ".W256": 256, ".W512": 512}[w]
        sw = ".W128" if vb // BITS[b] * BITS[a] <= 128 else ".W256"
        return ai(w, f"(.vpmov{m[1]}x {a} {b} (sw := {sw}) {d.vec(w)} {ops[0].vm(sw)})")
    m = re.fullmatch(r"vpmaskmov([dq])", mn)
    if m:
        if d.k == "v":
            return ai(w, f"(.vpmaskmovLoad {LANE[m[1]]} {d.vec(w)} {ops[1].vec(w)} {ops[0].mem()})")
        return ai(w, f"(.vpmaskmovStore {LANE[m[1]]} {d.mem()} {ops[1].vec(w)} {ops[0].vec(w)})")
    if mn in ("vinserti128", "vinsertf128"):
        return ai(w, f"(.{mn} {d.vm(w)} {ops[2].vm(w)} {ops[1].vm('.W128')} {ops[0].imm()})")
    m = re.fullmatch(r"vblendvp([sd])", mn)
    if m:
        return ai(w, f"(.vblendvp {FP[m[1]]} {d.vm(w)} {ops[2].vm(w)} {ops[1].vm(w)} {ops[0].vec(w)})")
    if n == 3 and ops[0].k != "i":
        a, b = ops[1], ops[0]
        name = None
        if mn in V3 or mn == "vmovlhps":
            name = f".{mn}"
        for pat, tab, c in ((r"vpunpckl(bw|wd|dq|qdq)", UNPACK, ".vpunpckl"),
                            (r"vpunpckh(bw|wd|dq|qdq)", UNPACK, ".vpunpckh"),
                            (r"vpackss(wb|dw)", {"wb": ".W8", "dw": ".W16"}, ".vpackss"),
                            (r"vpackus(wb|dw)", {"wb": ".W8", "dw": ".W16"}, ".vpackus"),
                            (r"vpadd([bwdq])", LANE, ".vpadd"), (r"vpsub([bwdq])", LANE, ".vpsub"),
                            (r"vpcmpeq([bwdq])", LANE, ".vpcmpeq"), (r"vpcmpgt([bwdq])", LANE, ".vpcmpgt"),
                            (r"vpmaxu([bwd])", LANE, ".vpmaxu"), (r"vpminu([bwd])", LANE, ".vpminu"),
                            (r"vpmull([wd])", LANE, ".vpmull"), (r"vpsllv([dq])", LANE, ".vpsllv"),
                            (r"vpsrlv([dq])", LANE, ".vpsrlv"), (r"vandp([sd])", FP, ".vandp"),
                            (r"vxorp([sd])", FP, ".vxorp"), (r"vunpcklp([sd])", FP, ".vunpcklp"),
                            (r"vunpckhp([sd])", FP, ".vunpckhp")):
            m = re.fullmatch(pat, mn)
            if m:
                name = f"{c} {tab[m[1]]}"
        need(name, f"form {mn} with 3 operands")
        return ai(w, f"({name} {d.vm(w)} {a.vm(w)} {b.vm(w)})")
    if n == 3:
        m = re.fullmatch(r"vps(ll|rl|ra)([wdq])", mn)
        if m:
            return ai(w, f"(.vps{m[1]} {LANE[m[2]]} {d.vm(w)} {ops[1].vm(w)} (.imm8 {ops[0].imm()}))")
        need(mn in VRI, f"form {mn} with an immediate")
        return ai(w, f"(.{mn} {d.vm(w)} {ops[1].vm(w)} {ops[0].imm()})")
    if n == 4:
        a, b, i = ops[2], ops[1], ops[0].imm()
        name = f".{mn}" if mn in V3I else None
        for pat, tab, c in ((r"vpblend([wd])", LANE, ".vpblend"), (r"vblendp([sd])", FP, ".vblendp"),
                            (r"vshufp([sd])", FP, ".vshufp")):
            m = re.fullmatch(pat, mn)
            if m:
                name = f"{c} {tab[m[1]]}"
        need(name, f"form {mn} with 4 operands")
        return ai(w, f"({name} {d.vm(w)} {a.vm(w)} {b.vm(w)} {i})")
    raise Bad(f"form {mn} with {n} operands")


def label_of(s):
    m = re.fullmatch(r"([A-Za-z0-9_.$]+):", s)
    return m[1] if m else None


def function(lines, start, sym, prefix, cut, pads):
    """The directives of the function `sym`, as Lean terms, up to its end or to the label `cut`.

    A local label `.LBB<n>_<k>` becomes `.L<prefix>_<k>`. `.Ltmp<k>` becomes `.L<prefix>_tmp<k>` if an instruction names
    it, and is dropped otherwise. An alignment that pads no byte is dropped: a Kraken program has no place for it."""
    kept, end, done = [], False, False
    for i in range(start, len(lines)):
        s = re.split(r"#", lines[i], maxsplit=1)[0].strip().replace("\t", " ")
        if s.startswith(".Lfunc_end"):
            end = True
            break
        need(i == start or not (label_of(s) and not s.startswith(".")), f"{sym}: next symbol before its end")
        if not s or re.match(r"\.(cfi_\w+|loc|file)\b", s):
            continue
        if s.startswith(".p2align"):
            m = re.fullmatch(r"\.p2align (\d+)", s)
            need(m, s)
            if pads(i):
                kept.append((i, "align", 2 ** int(m[1])))
        elif label_of(s):
            kept.append((i, "label", label_of(s)))
        else:
            need(s[0] != ".", f"{sym}: directive {s}")
            kept.append((i, "instr", s))
        if cut and s == cut + ":":
            done = True
            break
    need(done if cut else end, f"{sym}: no end")
    named = {t for _, k, s in kept if k == "instr" for t in re.findall(r"\.L[A-Za-z0-9_.$]*", s)}
    ren = {}
    for _, k, s in kept:
        if k == "label" and s.startswith(".L"):
            m = re.fullmatch(r"\.LBB\d+_(\w+)", s)
            t = re.fullmatch(r"\.Ltmp(\d+)", s)
            need(m or t or s.startswith(".Lfunc_begin"), f"{sym}: label {s}")
            need(s not in ren, f"{sym}: label {s} twice")
            ren[s] = f".L{prefix}_{m[1]}" if m else f".L{prefix}_tmp{t[1]}" if t and s in named else None
            need(ren[s] or s not in named, f"{sym}: {s} is named")
    out = []
    for i, k, s in kept:
        if k == "align":
            out.append(f"(.align {s} (some 0x90))")
        elif k == "label":
            s = ren.get(s, s)
            if s:
                out.append(f'(.label "{s}")')
        else:
            s = re.sub(r"\.L[A-Za-z0-9_.$]*", lambda m: ren.get(m[0], m[0]), s)
            mn, _, rest = s.partition(" ")
            try:
                out.append(instr(mn, rest.strip()))
            except (Bad, KeyError, IndexError, ValueError) as e:
                raise Bad(f"{sym}: line {i + 1}: {s}: {e!r}") from e
    return out


DATA = {"byte": 1, "short": 2, "value": 2, "long": 4, "quad": 8, "octa": 16}


def pool_size(lines, n):
    """The bytes of a label without `.size`: those its data directives emit up to the next label or section."""
    i = lines.index(n + ":") + 1
    k = 0
    while i < len(lines):
        s = lines[i].split("#")[0].strip()
        i += 1
        if not s:
            continue
        m = re.fullmatch(r"\.(byte|short|value|long|quad|zero|octa)\s+(.*)", s)
        if not m:
            need(s.endswith(":") or s.startswith((".section", ".text", ".p2align", ".size", ".type", ".globl")),
                 f"{n}: {s} after its data")
            break
        need(m[1] == "zero" or "," not in m[2], f"{n}: more than one value in {s}")
        k += int(m[2].split(",")[0]) if m[1] == "zero" else DATA[m[1]]
    need(k, f"{n}: no data")
    return k


# --- The object file ------------------------------------------------------------------------------------------------

Section = collections.namedtuple("Section", "name type flags addr offset size link info align entsize")


class Assembled:
    """The assembly as clang lays it out, with a symbol before and after each alignment and one at each table."""

    def __init__(self, lines, labels):
        want = {n: k for k, n in enumerate(labels)}
        need(len(want) == len(labels), "a table's label twice")
        src, seen = [], set()
        for i, line in enumerate(lines):
            s = line.strip()
            if s.startswith(".p2align"):
                src += [f"inventory.before.{i}:", line, f"inventory.after.{i}:"]
                continue
            if s.endswith(":") and s[:-1] in want:
                need(s[:-1] not in seen, f"{s} defined twice")
                seen.add(s[:-1])
                src.append(f"inventory.table.{want[s[:-1]]}:")
            src.append(line)
        need(seen == set(labels), f"tables not defined: {sorted(set(labels) - seen)[:5]}")
        with tempfile.TemporaryDirectory() as tmp:
            asm, obj = pathlib.Path(tmp, "a.s"), pathlib.Path(tmp, "a.o")
            asm.write_text("\n".join(src), encoding="utf-8")
            subprocess.run(["clang", "--target=x86_64-unknown-linux-gnu", "-c", asm, "-o", obj], check=True)
            self.data = obj.read_bytes()
        shoff, = struct.unpack_from("<Q", self.data, 40)
        shnum, = struct.unpack_from("<H", self.data, 60)
        self.sections = [Section._make(struct.unpack_from("<IIQQQQIIQQ", self.data, shoff + 64 * i))
                         for i in range(shnum)]
        self.symbols, self.relocations = {}, collections.defaultdict(list)
        for s in self.sections:
            if s.type == 2:  # SHT_SYMTAB
                names = self.sections[s.link].offset
                for o in range(s.offset, s.offset + s.size, 24):
                    name, _, _, section, value, _ = struct.unpack_from("<IBBHQQ", self.data, o)
                    text = self.data[names + name:self.data.index(b"\0", names + name)].decode()
                    if text.startswith("inventory."):
                        self.symbols[text] = (section, value)
            if s.type == 4:  # SHT_RELA
                self.relocations[s.info] += [struct.unpack_from("<Q", self.data, o)[0]
                                             for o in range(s.offset, s.offset + s.size, 24)]

    def pads(self, i):
        """The bytes that the alignment of line `i` pads."""
        return self.symbols[f"inventory.after.{i}"][1] - self.symbols[f"inventory.before.{i}"][1]

    def table(self, k, label, size):
        """The `size` bytes of table `k`, which must lie in read-only data and hold no relocation."""
        section, at = self.symbols[f"inventory.table.{k}"]
        s = self.sections[section]
        need(s.type == 1 and s.flags & 2 and not s.flags & 5, f"{label}: a section of type {s.type}, flags {s.flags}")
        need(at + size <= s.size, f"{label}: its size passes the end of its section")
        need(not any(at <= r < at + size for r in self.relocations[section]), f"{label}: a relocation in its bytes")
        return self.data[s.offset + at:s.offset + at + size]


# --- The inputs -----------------------------------------------------------------------------------------------------

Function = collections.namedtuple("Function", "dir name symbol program")


def assembly():
    data = ASM.read_bytes()
    pinned = [line.split()[0] for line in (PIN / "SHA256SUMS").read_text().splitlines()
              if line.split()[1:] == [str(ASM.relative_to(PIN))]]
    need(pinned == [hashlib.sha256(data).hexdigest()], f"{ASM.name} is not the pinned one: run rustc_prover/build.sh")
    return data.decode().split("\n")


def read_functions(lines, pads):
    """The functions of the statement's two lists, each in its order. Together they are the ingested ones.

    The prefix of a function's local labels is its Lean name, after its directory if the directory is `Std`, or if
    another directory outside `Std` has a function of that name. A function that is cut at a label keeps its name
    alone."""
    rows = [line.split() for line in NAMES.read_text().splitlines() if line and not line.startswith("#")]
    dirs = collections.defaultdict(set)
    for row in rows:
        if row[2] != "Std":
            dirs[row[1]].add(row[2])
    info = {}
    for row in rows:
        if row[3] == "1":
            need((row[2], row[1]) not in info, f"prover-names.txt: {row[2]}.{row[1]} twice")
            info[row[2], row[1]] = row[0], row[4] if len(row) > 4 else None
    first, more = (re.findall(r"\(ProverX64V3Clmul\.(\w+)\.(\w+)\.entryLabel,", p.read_text())
                   for p in (FUNCTIONS, FUNCTIONS_MORE))
    order = first + more
    need(len(order) == len(set(order)) and set(order) == set(info),
         "the functions of StatementX64/Functions.lean and FunctionsMore.lean are not those of prover-names.txt")
    start = {}
    for i, line in enumerate(lines):
        if label_of(line) and line[0] != ".":
            need(line[:-1] not in start, f"{line} twice")
            start[line[:-1]] = i
    out = []
    for d, f in order:
        symbol, cut = info[(d, f)]
        prefix = d + f if not cut and (d == "Std" or len(dirs[f]) > 1) else f
        out.append(Function(d, f, symbol, function(lines, start[symbol], symbol, prefix, cut, pads)))
    return out[:len(first)], out[len(first):]


def read_tables(lines, asm, labels):
    """The bytes of each table: as many as its `.size` says, or up to the next label for a pool constant."""
    size = dict(re.findall(r"^\s*\.size\s+([^,\s]+),\s*(\d+)", "\n".join(lines), re.M))
    return [(n, asm.table(k, n, int(size[n]) if n in size else pool_size(lines, n))) for k, n in enumerate(labels)]


# --- The modules ----------------------------------------------------------------------------------------------------

def module(title, imports, body, exposed):
    """A generated module."""
    return ("module\n\n" + "".join(f"public import {i}\n" for i in imports)
            + f"\n/-!\n# {title}\n\n`scripts/inventory-gen.py` writes this file.\n-/\n\n"
            + ("@[expose] " if exposed else "") + f"public section\n\nnamespace {MODULE}\n\n" + body
            + f"\nend {MODULE}\n")


def wrap(text, indent="    "):
    """`text` on lines of at most 120 characters, where its strings allow it (they hold no space)."""
    return f"\n{indent}".join(textwrap.wrap(text, 115, break_long_words=False, break_on_hyphens=False))


def chain(proofs):
    """The proof that two lists with equal elements are equal, from the elements' proofs."""
    return ("(congr (congrArg List.cons " + ")\n    (congr (congrArg List.cons ".join(proofs) + ") rfl"
            + ")" * len(proofs))


def weight(terms):
    """The memory that the kernel needs to compare `terms`: a label is a string and costs more than the rest."""
    return sum(1 + t.count('"') for t in terms)


def cut_program(program):
    """The places where the parts of a function start and end."""
    ends, size, w = [0], 0, 0
    for i, t in enumerate(program):
        if size == LIMIT or w + weight([t]) > WEIGHT:
            ends.append(i)
            size, w = 0, 0
        size, w = size + 1, w + weight([t])
    return ends + [len(program)]


Part = collections.namedtuple("Part", "function index start end terms")


def code_modules(functions, tag=""):
    """The modules `Code<tag><k>` and `CodeEq<tag><k>` of the functions, the number of parts of each function, and the
    number of modules."""
    out, groups, parts_of = {}, [[]], {}
    for f in functions:
        ends = cut_program(f.program)
        parts_of[f.dir, f.name] = len(ends) - 1
        for p, (a, b) in enumerate(zip(ends, ends[1:])):
            part = Part(f, p, a, b, f.program[a:b])
            held = [t for q in groups[-1] for t in q.terms]
            if held and (len(held) + b - a > LIMIT or weight(held) + weight(part.terms) > WEIGHT):
                groups.append([])
            groups[-1].append(part)
    for k, group in enumerate(groups):
        code, checks = [], []
        for f, p, a, b, terms in group:
            name, spec = f"{f.dir}_{f.name}_{p}", f"ProverX64V3Clmul.{f.dir}.{f.name}.code"
            lists = [terms[i:i + CHUNK] for i in range(0, len(terms), CHUNK)]
            for i, xs in enumerate(lists):
                code.append(f"def {name}_{i} : List Directive := [\n  " + ",\n  ".join(map(wrap, xs)) + "]\n")
            code.append(f"def {name} : List Directive := "
                        + wrap("List.flatten [" + ", ".join(f"{name}_{i}" for i in range(len(lists))) + "]") + "\n")
            side = f"{spec}.drop {a}" if parts_of[f.dir, f.name] > 1 else spec
            if b < len(f.program):
                side = f"({side}).take {b - a}"
            checks.append(f"theorem {name}_eq : {side} =\n    {name} := by decide +kernel\n")
        out[f"Code{tag}{k}.lean"] = module("Directives of the pinned assembly", ["Kraken.X64.Syntax"], "\n".join(code), True)
        out[f"CodeEq{tag}{k}.lean"] = module(
            "The ingested code is the assembly's",
            [f"{MODULE}.Code{tag}{k}"] + list(dict.fromkeys(
                f"Bridge.ProverX64V3Clmul.Code.{q.function.dir}.{q.function.name}" for q in group)),
            "\n".join(checks), False)
    return out, parts_of, len(groups)


def joined(f, count):
    """The definition of a function's program from its `count` parts, and the proof that its entry label and its ingested
    code are the assembly's."""
    name, spec = f"{f.dir}_{f.name}", f"ProverX64V3Clmul.{f.dir}.{f.name}"
    parts = [f"{name}_{p}" for p in range(count)]
    code = f"def {name} : Program := " + wrap(" ++ (".join(parts) + ")" * (len(parts) - 1)) + "\n"
    proof = f"{parts[-1]}_eq"
    if len(parts) > 1:
        for part in reversed(parts[:-1]):
            proof = f"drop_step {part}_eq ({proof})"
        proof = f"List.drop_zero.symm.trans ({proof})"
    return name, code, [f"theorem {name}_code : {spec}.code = {name} :=\n  {wrap(proof)}\n",
                        f"theorem {name}_eq : ({spec}.entryLabel, {spec}.code) =\n    (\"{f.symbol}\", {name}) :=\n"
                        f"  congr (congrArg Prod.mk rfl) {name}_code\n"]


def more_modules(functions):
    """The modules of `proverFunctionsMore`."""
    out, parts_of, count = code_modules(functions, "More")
    defs, checks, rows = [], [], []
    for f in functions:
        name, code, proofs = joined(f, parts_of[f.dir, f.name])
        defs.append(code)
        checks += proofs
        rows.append((f'("{f.symbol}", {name})', f"{name}_eq"))
    defs.append("/-- The functions of `proverFunctionsMore` in the pinned assembly, in its order. -/\n"
                "def parsedMore : List (Label × Program) := [\n  " + ",\n  ".join(row for row, _ in rows) + "]\n")
    checks.append("/-- **The functions of the statement's second list are those of the assembly.** -/\n"
                  f"theorem parsedMore_eq : proverFunctionsMore = parsedMore :=\n    {chain([p for _, p in rows])}\n")
    out["FunctionsMore.lean"] = module("More functions of the pinned assembly",
                                       [f"{MODULE}.CodeMore{k}" for k in range(count)], "\n".join(defs), True)
    out["FunctionsMoreEq.lean"] = module(
        "The functions of the statement's second list are the assembly's",
        ["Bridge.ProverAsm.StatementX64.FunctionsMore", "ProverAsm.Inventory.Join", f"{MODULE}.FunctionsMore"]
        + [f"{MODULE}.CodeEqMore{k}" for k in range(count)],
        "open ProverAsm.Statement.X64\n\n" + "\n".join(checks), False)
    return out


def function_modules(functions):
    out, parts_of, count = code_modules(functions)
    defs, checks, dirs = [], [], collections.defaultdict(list)
    for f in functions:
        name, code, proofs = joined(f, parts_of[f.dir, f.name])
        defs.append(code)
        checks += proofs
        need(f.dir not in dirs or list(dirs)[-1] == f.dir, f"the functions of {f.dir} are not together")
        dirs[f.dir].append((f'("{f.symbol}", {name})', f"{name}_eq"))
    for d, rows in dirs.items():
        fns = d[0].lower() + d[1:] + "Fns"
        defs.append(f"def parsed{d} : List (Label × Program) := [\n  " + ",\n  ".join(row for row, _ in rows) + "]\n")
        checks.append(f"theorem {fns}_eq : {fns} = parsed{d} :=\n    {chain([p for _, p in rows])}\n")
    defs.append("/-- The functions of the pinned assembly, in the order of `proverFunctions`. -/\n"
                "def parsed : List (Label × Program) := " + wrap(
                    "List.flatten [" + ", ".join(f"parsed{d}" for d in dirs) + "]") + "\n")
    checks.append("/-- **The functions of the statement are those of the assembly.** -/\n"
                  "theorem parsed_eq : proverFunctions = parsed :=\n  congrArg List.flatten\n    "
                  + chain([f"{d[0].lower() + d[1:]}Fns_eq" for d in dirs]) + "\n")
    out["Functions.lean"] = module("The functions of the pinned assembly",
                                   [f"{MODULE}.Code{k}" for k in range(count)], "\n".join(defs), True)
    out["FunctionsEq.lean"] = module(
        "The functions of the statement are the assembly's",
        ["Bridge.ProverAsm.StatementX64.Functions", "ProverAsm.Inventory.Join", f"{MODULE}.Functions"]
        + [f"{MODULE}.CodeEq{k}" for k in range(count)],
        "open ProverAsm.Statement.X64\n\n" + "\n".join(checks), False)
    return out


def label_key(label):
    """`NativeRustc.ElfWitness.labelKey`, on which the kernel compares labels as numbers."""
    k = 0
    for b in reversed(label.encode()):
        k = 257 * k + b + 1
    return k


def table_modules(lists, tables, places):
    """`lists`: the lists that `proverRodata` joins, their names and labels. `places`: how many tables they have."""
    literal = lambda xs: "[" + "\n      ".join(textwrap.wrap(", ".join(map(str, xs)), 100)) + "]"
    pieces = lambda xs: [xs[i:i + BYTES] for i in range(0, len(xs), BYTES)]
    defs, long = [], {}
    for _, data in tables:
        if len(data) > BYTES and data not in long:
            long[data] = f"bytes{len(long)}"
            parts = pieces(data)
            defs += [f"def {long[data]}_{i} : List UInt8 :=\n    {literal(p)}\n" for i, p in enumerate(parts)]
            defs.append(f"def {long[data]} : List UInt8 := " + wrap(
                "List.flatten [" + ", ".join(f"{long[data]}_{i}" for i in range(len(parts))) + "]") + "\n")
    rows = [f'("{n}",\n    {long.get(data) or literal(data)})' for n, data in tables]
    blocks = [rows[i:i + 32] for i in range(0, len(rows), 32)]
    defs += [f"def tables{i} : List (Label × List UInt8) := [\n  " + ",\n  ".join(b) + "]\n"
             for i, b in enumerate(blocks)]
    defs.append("/-- The read-only tables of the pinned assembly: first those of `proverRodata`, then those of\n"
                "`proverRelroLocals`. -/\ndef tables : List (Label × List UInt8) := "
                + wrap("List.flatten [" + ", ".join(f"tables{i}" for i in range(len(blocks))) + "]") + "\n")
    defs.append("/-- The tables of `tables` at the given places. -/\n"
                "def pick (places : List Nat) : List (Label × List UInt8) :=\n"
                "  places.map fun i => tables.getD i (\"\", [])\n")
    out = {"Tables.lean": module("The read-only tables of the pinned assembly", ["Kraken.X64.Syntax"],
                                 "\n".join(defs), True)}

    at, size = {n: i for i, (n, _) in enumerate(tables)}, {n: len(data) for n, data in tables}
    groups = [[]]
    for name, labels in lists:
        n = sum(size[label] for label in labels)
        if groups[-1] and sum(m for _, _, m in groups[-1]) + n > LIST_BYTES:
            groups.append([])
        groups[-1].append((name, labels, n))
    ident = lambda name: name.replace(".", "_")
    header = "open ProverAsm.Statement ProverAsm.Statement.X64\n\n"
    for k, group in enumerate(groups):
        body = []
        for name, labels, _ in group:
            parts = pieces([at[label] for label in labels])
            text = ",\n    ".join(map(literal, parts))
            body.append(f"def at_{ident(name)} : List Nat := {text if len(parts) == 1 else f'List.flatten [{text}]'}\n")
            body.append(f"theorem eq_{ident(name)} : {name} = pick at_{ident(name)} := by decide +kernel\n")
        out[f"TablesEq{k}.lean"] = module(
            "Lists of the statement's tables are the assembly's",
            ["Bridge.ProverAsm.StatementX64.Rodata", f"{MODULE}.Tables"], header + "\n".join(body), True)
    names = [name for name, _ in lists]
    keys = [label_key(n) for n, _ in tables]
    modulus = next(m for m in itertools.count(len(keys)) if len({k % m for k in keys}) == len(keys))
    bits = sum(i << 16 * (k % modulus) for i, k in enumerate(keys))
    body = [
        "def places : List Nat := " + wrap("List.flatten [" + ", ".join(f"at_{ident(n)}" for n in names) + "]") + "\n",
        f"/-- The place of each table, 16 bits wide, at its label's key modulo {modulus}. -/\n"
        f"def placeOf : Nat := {bits:#x}\n",
        f"theorem labels_nodup : (tables.map fun t => t.1).Nodup :=\n  nodup_of_places (n := {len(tables)}) "
        f"(g := fun k => placeOf / 65536 ^ (k % {modulus}) % 65536) (by decide +kernel)\n",
        "theorem places_lt : ∀ i ∈ places, i < tables.length := by decide +kernel\n",
        f"theorem places_dedup : places.eraseDups = List.range {places} := by decide +kernel\n",
        f"theorem locals_eq : proverRelroLocals = tables.drop {places} := by decide +kernel\n",
        f"theorem pick_range : pick (List.range {places}) = tables.take {places} :=\n"
        "  map_getD_range (by decide +kernel)\n",
        f"theorem rodata_eq : proverRodata = pick (List.range {places}) := by\n"
        "  have h : " + wrap("List.flatten [" + ", ".join(names) + "]", "      ") + " =\n      pick places := by\n"
        f"    refine (congrArg List.flatten\n    {chain([f'eq_{ident(n)}' for n in names])}).trans ?_\n"
        "    simp only [pick, places, List.map_flatten, List.map_cons, List.map_nil]\n"
        "  rw [proverRodata, h, pick, eraseDups_at labels_nodup places_lt, places_dedup]\n  rfl\n",
        "/-- **The tables of the statement are those of the assembly.** -/\n"
        "theorem tables_eq : proverRodata ++ proverRelroLocals = tables := by\n"
        "  rw [rodata_eq, pick_range, locals_eq, List.take_append_drop]\n"]
    out["TablesEq.lean"] = module(
        "The tables of the statement are the assembly's",
        ["ProverAsm.Inventory.Join"] + [f"{MODULE}.TablesEq{k}" for k in range(len(groups))],
        header + "\n".join(body), False)
    return out


def generate():
    """The files of `GEN`: their names and texts."""
    config = json.loads(TABLES.read_text())
    lists = [(x["name"], x["labels"]) for x in config["lists"]]
    lists += [("proverConstants", config["constants"]), ("proverRelroTargets", config["relro_targets"])]
    first = list(dict.fromkeys(label for _, labels in lists for label in labels))
    lines = assembly()
    asm = Assembled(lines, first + config["relro_locals"])
    functions, more = read_functions(lines, asm.pads)
    tables = read_tables(lines, asm, first + config["relro_locals"])
    print(f"{len(functions)} functions with {sum(len(f.program) for f in functions)} directives, "
          f"{len(more)} more with {sum(len(f.program) for f in more)} directives, "
          f"{len(tables)} tables with {sum(len(data) for _, data in tables)} bytes")
    return function_modules(functions) | more_modules(more) | table_modules(lists, tables, len(first))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="compare the modules with what the script writes")
    ap.add_argument("--dir", type=pathlib.Path, default=GEN, help="the directory of the modules")
    args = ap.parse_args()
    files = generate()
    there = {str(p.relative_to(args.dir)): p for p in args.dir.rglob("*") if p.is_file()} if args.dir.is_dir() else {}
    if args.check:
        wrong = ([f"{n} is missing" for n in sorted(files.keys() - there.keys())]
                 + [f"{n} is not one of the script's" for n in sorted(there.keys() - files.keys())]
                 + [f"{n} differs" for n in sorted(files.keys() & there.keys()) if there[n].read_text() != files[n]])
        need(not wrong, f"{args.dir}: {len(wrong)} files are stale, run the script: {'; '.join(wrong[:5])}")
        print(f"{len(files)} modules are up to date")
        return
    args.dir.mkdir(parents=True, exist_ok=True)
    for n in there.keys() - files.keys():
        there[n].unlink()
    for n, text in files.items():  # an unchanged file keeps its time, so that Lake does not hash it again
        if n not in there or there[n].read_text() != text:
            (args.dir / n).write_text(text)
    print(f"{len(files)} modules in {args.dir}")


if __name__ == "__main__":
    try:
        main()
    except (Bad, OSError, subprocess.CalledProcessError) as e:
        sys.exit(f"inventory-gen.py: {e}")
