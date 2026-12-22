#!/usr/bin/env python3
"""Writes a Lean module for each inlined `F192 * F192` and `F192x4 * F192x4` product of the pinned assembly.

`field-sites.py` finds the product sites of `prover-x86v3clmul.s`. For each reduced single product of the shapes
`E mul` and `F192x4 mul`, this script:

1. cuts the site's program from the assembly: the lines of the site's data flow, the instructions above them that
   build their operands (up to a label, a jump, a memory access or another site), and the stores of the result;
2. runs the program on symbolic values (the `xor` sums of the registers and stack slots it reads before it writes
   them) to find the operands of each carry-less product;
3. finds which coefficient form (`a.c0`, `b.c1 ^^^ b.c2`, ...) each input holds, as the solution of the linear
   systems that make the six products Karatsuba's: `c0 c0'`, `c1 c1'`, `c2 c2'` and the three sums;
4. runs the program on random values with those forms, and keeps the mapping whose result is the product (the
   reference is the model of `FieldE/Model.lean`, written again here); the registers or slots that hold the result
   come out of this run too;
5. writes the module of `FieldLanes64/Sites/`: the program, the mapping as hypotheses, and one `field_e` or
   `field_x4` call.

A site the pass cannot handle gets a reason. The pass does not handle sites that accumulate into memory, that
multiply by constants, that load through a pointer, or that run through control flow.

The modules go to `FieldLanes64/Sites/Gen/`, which git ignores: run this script before building
`ProverAsmFieldLanes64Gen`. The modules of `FieldLanes64/Sites/` that are committed (the regression set) are not
written again; `--check-known` regenerates them in memory and fails unless each equals its file.

  field-site-gen.py                 write every handled site that has no committed module
  field-site-gen.py --check-known   fail unless the committed modules are what the pass writes for their sites
  field-site-gen.py --report        also print the sites by reason
"""

import argparse
import collections
import importlib.util
import itertools
import pathlib
import random
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("field_sites", HERE / "field-sites.py")
fs = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fs)

SITES = fs.SPECS / "Sites"
GEN = SITES / "Gen"
M64 = (1 << 64) - 1
MASKS = [1, 2, 4, 3, 5, 6]            # Karatsuba's six products, as masks of coefficient indices
GSPILL16 = fs.G_SPILL


class Unhandled(Exception):
    """The reason the pass cannot handle a site."""


# --- Operands --------------------------------------------------------------------------------------------

MEM = re.compile(r"^(-?\d+|\.\w+)?\((%\w+)?(?:,(%\w+)(?:,(\d))?)?\)$")


def vreg(op):
    m = fs.VEC.fullmatch(op)
    return (m.group(1), int(m.group(2))) if m else None


def greg(op):
    m = re.fullmatch(r"%(\w+)", op)
    if m and m.group(1) in fs.GPR and not vreg(op):
        return fs.GPR[m.group(1)]
    return None


def mem(op):
    """(displacement or label, base, index, scale) of a memory operand."""
    m = MEM.match(op)
    if not m:
        return None
    disp, base, index, scale = m.groups()
    return disp, base[1:] if base else None, index[1:] if index else None, int(scale or 1)


def imm(op):
    return int(op[1:], 0) if op.startswith("$") else None


def barrier(mn, ops):
    return mn == "label" or mn.startswith(("j", "call", "ret")) or any(
        "(" in o and not o.startswith("$") for o in ops)


# --- The interpreter --------------------------------------------------------------------------------------

class Machine:
    """Runs a program over a value domain `dom`: symbolic `xor` sums, or 64-bit integers.

    A vector register is a sparse map of qword lanes; a lane read before it is written is the domain's
    `livein` value. `xmm` and `ymm` writes clear the lanes above, as VEX does."""

    def __init__(self, dom, consts):
        self.dom, self.consts = dom, consts
        self.gpr, self.vec = {}, {}
        self.written_g, self.written_v = {}, {}
        self.reads = []          # first reads, in order: ("v", reg, lane) or ("g", reg)
        self.stores = []         # (offset, lanes)
        self.stack_loads = {}    # offset -> byte width
        self.rips = {}           # label -> byte width
        self.step = 0

    # -- registers
    def rg(self, name):
        if name not in self.gpr:
            self.reads.append(("g", name))
            self.gpr[name] = self.dom.livein(("in", "g", name))
        return self.gpr[name]

    def wg(self, name, val):
        self.gpr[name] = val
        self.written_g[name] = self.step

    def rv(self, reg, lane):
        lanes = self.vec.setdefault(reg, {})
        if lane not in lanes:
            self.reads.append(("v", reg, lane))
            lanes[lane] = self.dom.livein(("in", "v", reg, lane))
        return lanes[lane]

    def wv(self, reg, vals):
        """Write `vals` (2 or 4 lanes); the lanes above are cleared."""
        n = len(vals)
        self.vec[reg] = {k: (vals[k] if k < n else self.dom.zero()) for k in range(4)}
        self.written_v[reg] = self.step

    def operand_lanes(self, op, n):
        """The `n` qword lanes an operand reads: a register or a memory operand of `rsp` or `rip`."""
        v = vreg(op)
        if v:
            return [self.rv(v[1], k) for k in range(n)]
        m = mem(op)
        if m is None:
            raise Unhandled("operand " + op)
        disp, base, index, _ = m
        if base == "rip" and disp and disp.startswith(".LCPI") and index is None:
            self.rips[disp] = 8 * n
            return [self.dom.rip(disp, k) for k in range(n)]
        if base == "rsp" and index is None and disp and not disp.startswith("."):
            off = int(disp)
            self.stack_loads[off] = 8 * n
            return [self.dom.stack(off, k) for k in range(n)]
        raise Unhandled("memory operand through a pointer")

    # -- instructions
    def run(self, body):
        for self.step, (no, mn, ops) in enumerate(body):
            getattr(self, "i_" + re.sub(r"\W", "_", mn), self.unsupported)(mn, ops)

    def unsupported(self, mn, ops):
        if mn.startswith(("j", "call", "ret")):
            raise Unhandled("control flow")
        raise Unhandled("instruction " + mn)

    def width(self, op):
        v = vreg(op)
        return {"x": 2, "y": 4}[v[0]]

    def i_label(self, mn, ops):
        raise Unhandled("control flow")

    def vec3(self, f):
        def go(mn, ops):
            n = self.width(ops[-1])
            s1 = self.operand_lanes(ops[1], n)
            s2 = self.operand_lanes(ops[0], n)
            self.wv(vreg(ops[-1])[1], [f(s1[k], s2[k]) for k in range(n)])
        return go

    def i_vpxor(self, mn, ops):
        self.vec3(self.dom.xor)(mn, ops)

    def i_vpaddq(self, mn, ops):
        self.vec3(self.dom.add)(mn, ops)

    def i_vmovdqa(self, mn, ops):
        src, dst = ops
        if vreg(dst):
            self.wv(vreg(dst)[1], self.operand_lanes(src, self.width(dst)))
            return
        m = mem(dst)
        if m is None or m[1] != "rsp" or m[2] is not None or not vreg(src):
            raise Unhandled("memory operand through a pointer")
        n = self.width(src)
        self.stores.append((int(m[0] or 0), n, [self.rv(vreg(src)[1], k) for k in range(n)]))

    i_vmovdqu = i_vmovdqa

    def i_vpbroadcastq(self, mn, ops):
        src, dst = ops
        val = self.operand_lanes(src, 1)[0]
        self.wv(vreg(dst)[1], [val] * self.width(dst))

    def i_vmovq(self, mn, ops):
        src, dst = ops
        if vreg(dst) and greg(src):
            self.wv(vreg(dst)[1], [self.rg(greg(src))] + [self.dom.zero()])
        elif vreg(src) and greg(dst):
            self.wg(greg(dst), self.rv(vreg(src)[1], 0))
        else:
            raise Unhandled("vmovq operands")

    def i_vpinsrq(self, mn, ops):
        i, g, s1, d = ops
        n = self.width(d)
        lanes = [self.rv(vreg(s1)[1], k) for k in range(n)]
        lanes[imm(i)] = self.rg(greg(g))
        self.wv(vreg(d)[1], lanes)

    def i_vpextrq(self, mn, ops):
        i, s, g = ops
        self.wg(greg(g), self.rv(vreg(s)[1], imm(i)))

    def unpack(self, high):
        def go(mn, ops):
            n = self.width(ops[-1])
            s1 = self.operand_lanes(ops[1], n)
            s2 = self.operand_lanes(ops[0], n)
            out = []
            for j in range(n // 2):
                k = 2 * j + (1 if high else 0)
                out += [s1[k], s2[k]]
            self.wv(vreg(ops[-1])[1], out)
        return go

    def i_vpunpcklqdq(self, mn, ops):
        self.unpack(False)(mn, ops)

    def i_vpunpckhqdq(self, mn, ops):
        self.unpack(True)(mn, ops)

    def shift(self, f):
        def go(mn, ops):
            k, s, d = ops
            n = self.width(d)
            src = self.operand_lanes(s, n)
            self.wv(vreg(d)[1], [f(x, imm(k)) for x in src])
        return go

    def i_vpsrlq(self, mn, ops):
        self.shift(self.dom.shr)(mn, ops)

    def i_vpsllq(self, mn, ops):
        self.shift(self.dom.shl)(mn, ops)

    def i_vpshufd(self, mn, ops):
        k, s, d = ops
        n = self.width(d)
        src = self.operand_lanes(s, n)
        out = []
        for j in range(n // 2):
            dw = [(imm(k) >> (2 * t)) & 3 for t in range(4)]
            if dw[0] % 2 or dw[2] % 2 or dw[1] != dw[0] + 1 or dw[3] != dw[2] + 1:
                raise Unhandled("vpshufd that splits a qword")
            out += [src[2 * j + dw[0] // 2], src[2 * j + dw[2] // 2]]
        self.wv(vreg(d)[1], out)

    def i_vpshufb(self, mn, ops):
        idx_op, tab_op, d = ops
        n = self.width(d)
        tab = self.operand_lanes(tab_op, n)
        idx = self.operand_lanes(idx_op, n)
        out = []
        for j in range(n // 2):
            out += self.dom.shufb(tab[2 * j:2 * j + 2], idx[2 * j:2 * j + 2])
        self.wv(vreg(d)[1], out)

    def i_vpclmulqdq(self, mn, ops):
        i, s2, s1, d = ops
        n = self.width(d)
        a = self.operand_lanes(s1, n)
        b = self.operand_lanes(s2, n)
        out = []
        for j in range(n // 2):
            x, y = a[2 * j + (imm(i) & 1)], b[2 * j + ((imm(i) >> 4) & 1)]
            out += list(self.dom.clmul(x, y, imm(i), j))
        self.wv(vreg(d)[1], out)

    # general registers
    def i_xorq(self, mn, ops):
        s, d = ops
        x = self.rg(greg(s))
        self.wg(greg(d), self.dom.xor(self.rg(greg(d)), x))

    def i_xorl(self, mn, ops):
        s, d = ops
        if greg(s) is None or greg(s) != greg(d):
            raise Unhandled("instruction xorl")
        self.wg(greg(d), self.dom.zero())

    def i_movq(self, mn, ops):
        s, d = ops
        if greg(s) and greg(d):
            self.wg(greg(d), self.rg(greg(s)))
        elif imm(s) is not None and greg(d):
            self.wg(greg(d), self.dom.const(imm(s) & M64))
        else:
            raise Unhandled("memory operand through a pointer")

    def i_leaq(self, mn, ops):
        src, dst = ops
        m = mem(src)
        disp, base, index, scale = m
        if disp is not None and not re.fullmatch(r"-?\d+", disp):
            raise Unhandled("leaq of a label")
        b = self.rg(fs.GPR[base]) if base else self.dom.zero()
        x = self.rg(fs.GPR[index]) if index else self.dom.zero()
        self.wg(greg(dst), self.dom.lea(b, x, scale, int(disp or 0)))


# --- The two value domains ---------------------------------------------------------------------------------

class Sym:
    """Values are `xor` sums of atoms (frozensets, `None` once any other operation has touched them)."""

    def __init__(self):
        self.products = []     # (src1 sum, src2 sum, imm)
        self.tables = []       # the lanes of each `vpshufb` table operand

    def livein(self, atom):
        return frozenset([atom])

    def zero(self):
        return frozenset()

    def const(self, v):
        return frozenset([("imm", v)])

    def rip(self, label, lane):
        return frozenset([("rip", label, lane)])

    def stack(self, off, lane):
        return frozenset([("mem", off, lane)])

    def xor(self, x, y):
        return None if x is None or y is None else x ^ y

    def add(self, x, y):
        return None

    def shl(self, x, k):
        return None

    shr = shl

    def lea(self, b, x, scale, disp):
        return None

    def shufb(self, tab, idx):
        self.tables.append(tab)
        return [None, None]

    def clmul(self, x, y, imm_, j):
        self.products.append((x, y, imm_))
        return None, None


def clmul64(x, y):
    r = 0
    while y:
        if y & 1:
            r ^= x
        x <<= 1
        y >>= 1
    return r


class Conc:
    """Values are 64-bit integers; `init` gives the live-in atoms' values."""

    def __init__(self, init, consts):
        self.init, self.consts = init, consts

    def livein(self, atom):
        return self.init(atom)

    def zero(self):
        return 0

    def const(self, v):
        return v

    def rip(self, label, lane):
        return int.from_bytes(bytes(self.consts[label][8 * lane:8 * lane + 8]), "little")

    def stack(self, off, lane):
        return self.init(("mem", off, lane))

    def xor(self, x, y):
        return x ^ y

    def add(self, x, y):
        return (x + y) & M64

    def shl(self, x, k):
        return (x << k) & M64

    def shr(self, x, k):
        return x >> k

    def lea(self, b, x, scale, disp):
        return (b + x * scale + disp) & M64

    def shufb(self, tab, idx):
        tb = b"".join(t.to_bytes(8, "little") for t in tab)
        ib = b"".join(i.to_bytes(8, "little") for i in idx)
        out = bytes(0 if i & 0x80 else tb[i & 15] for i in ib)
        return [int.from_bytes(out[:8], "little"), int.from_bytes(out[8:], "little")]

    def clmul(self, x, y, imm_, j):
        p = clmul64(x, y)
        return p & M64, p >> 64


# --- The reference product -----------------------------------------------------------------------------------

def gspill_of(n):
    s = n ^ (n >> 1) ^ (n >> 3)
    return s ^ (s << 1) ^ (s << 3) ^ (s << 4)


def reduce_lane(lo, hi):
    """`reduceLanes128` of one lane: `lo ^ z ^ (gs ^ z << 3)` with `z = hi ^ hi << 1`."""
    z = (hi ^ (hi << 1)) & M64
    return (lo ^ z ^ gspill_of(hi >> 60) ^ ((z << 3) & M64)) & M64


def ref_mul(a, b):
    """`FieldE.mul` of the coefficient triples `a` and `b`."""
    p = [clmul64(a[i], b[i]) for i in range(3)]
    s = {k: clmul64(a[i] ^ a[j], b[i] ^ b[j]) for k, (i, j) in {"01": (0, 1), "02": (0, 2), "12": (1, 2)}.items()}
    q = p[0] ^ s["12"]
    d = [q ^ p[1] ^ p[2], q ^ s["01"], p[0] ^ p[1] ^ s["02"]]
    lo = lambda x: x & M64
    hi = lambda x: x >> 64
    return (reduce_lane(lo(d[0]), hi(d[0])), reduce_lane(lo(d[1]), hi(d[1])), reduce_lane(lo(d[2]), hi(d[2])))


# --- Cutting the program --------------------------------------------------------------------------------------

def reads_writes(mn, ops):
    """The locations (`fs.loc`) an instruction reads before it writes, and the ones it writes."""
    locs = [fs.loc(o) for o in ops]
    dst = locs[-1] if ops else None
    srcs = [l for l in locs[:-1] if l]
    if fs.TWO_OPERAND_SOURCE_DEST.match(mn) and not mn.startswith("v") and dst:
        srcs.append(dst)
    if mn in ("vpxor", "xorl", "xorq") and len(set(locs)) == 1:
        srcs = []
    if mn.startswith("vmovdq") and dst and dst.startswith("m:"):
        dst = None
    return srcs, ({dst} if dst and not dst.startswith("m:") else set())


def live_in(body):
    seen, defined = set(), set()
    for _, mn, ops in body:
        r, w = reads_writes(mn, ops)
        seen |= {x for x in r if x not in defined}
        defined |= w
    return seen


def reduction_lines(body, k0):
    """The lines of the basic block above `k0` that depend on a product or on a table lookup: the reduction of
    another product, whose result an operand of this one may be."""
    start = max([k for k in range(k0) if body[k][1] == "label" or body[k][1].startswith("call")] or [-1]) + 1
    taint, out = set(), set()
    for k in range(start, k0):
        no, mn, ops = body[k]
        reads, _ = reads_writes(mn, ops)
        dst = fs.loc(ops[-1]) if ops else None
        hot = mn in ("vpclmulqdq", "pclmulqdq", "vpshufb", "pshufb") or any(x in taint for x in reads)
        if hot:
            out.add(no)
        if dst:
            (taint.add if hot else taint.discard)(dst)
    return out


# The instructions that build a product's operands from the coefficients, in vector registers.
PREP = ("vpbroadcastq", "vpinsrq", "vpxor", "vmovq")


def prep_of_reduction(mn, ops):
    """Whether a line that depends on another product's reduction is still the start of this product."""
    return mn in PREP and vreg(ops[-1]) is not None


def cut(funcs, fi, lo, hi, others, sums, shape):
    """The instructions of the program of a site: its data flow's lines, the instructions above that build
    their operands, and for `F192x4` the stores of the result below."""
    body = funcs[fi][1]
    pos = {no: k for k, (no, _, _) in enumerate(body)}
    k0, k1 = pos[lo], pos[hi]
    if shape == "F192x4 mul":
        while k1 + 1 < len(body):
            no, mn, ops = body[k1 + 1]
            if (mn.startswith("vmovdq") and len(ops) == 2 and vreg(ops[0]) and "(" in ops[1]
                    and no not in others):
                k1 += 1
            else:
                break
    # An `F192x4` product's operands are whole registers (sums of them are computed in the site); only an `E`
    # product's operands, a coefficient pair and a coefficient, are built from the coefficients.
    skipped = 0
    hot = reduction_lines(body, k0)
    while shape == "E mul" and k0 > 0 and skipped <= 2:
        no, mn, ops = body[k0 - 1 - skipped]
        if barrier(mn, ops) or no in others or no in sums or (no in hot and not prep_of_reduction(mn, ops)):
            break
        r, w = reads_writes(mn, ops)
        if w & live_in(body[k0:k1 + 1]):
            k0 = k0 - 1 - skipped
            skipped = 0
        else:
            skipped += 1
    return body[k0:k1 + 1]


# --- Solving the forms ---------------------------------------------------------------------------------------------

def gf2_solutions(rows, nvars):
    """Every solution of `rows` (each (mask of variables, bit)) as a list of bits, or [] when inconsistent."""
    pivots = {}
    for m, b in rows:
        for p, (pm, pb) in pivots.items():
            if m >> p & 1:
                m ^= pm
                b ^= pb
        if m == 0:
            if b:
                return []
            continue
        p = m.bit_length() - 1
        for q in list(pivots):
            pm, pb = pivots[q]
            if pm >> p & 1:
                pivots[q] = (pm ^ m, pb ^ b)
        pivots[p] = (m, b)
    free = [v for v in range(nvars) if v not in pivots]
    if len(free) > 4:
        raise Unhandled("underdetermined operand forms")
    out = []
    for assign in range(1 << len(free)):
        fv = {v: assign >> i & 1 for i, v in enumerate(free)}
        sol = [0] * nvars
        for v, bit in fv.items():
            sol[v] = bit
        for p, (m, b) in pivots.items():
            bit = b
            for v, x in fv.items():
                if m >> v & 1:
                    bit ^= x
            sol[p] = bit
        out.append(sol)
    return out


def grow(g, prods, node):
    """Extend the sides `g` (of nodes) over every product that touches it."""
    changed = True
    while changed:
        changed = False
        for x, y in prods:
            for s, t in ((x, y), (y, x)):
                known = {g[node(v)] for v in s if node(v) in g}
                if len(known) > 1:
                    raise Unhandled("operands of one side mix")
                if known:
                    mine = next(iter(known))
                    for group, want in ((s, mine), (t, 1 - mine)):
                        for v in group:
                            if g.get(node(v), want) != want:
                                raise Unhandled("operands of one side mix")
                            if node(v) not in g:
                                g[node(v)] = want
                                changed = True


def candidates(prods, rank):
    """The assignments of a coefficient mask to each variable, for which the products are Karatsuba's, and the
    side (0 for `a`, 1 for `b`) of each variable; the side of the first product's first operand is 0."""
    keys = sorted({v for x, y in prods for v in x | y}, key=lambda v: rank.get(v, len(rank)))
    idx = {v: i for i, v in enumerate(keys)}

    def node(v):
        """The lanes of a register are of one side."""
        return v[:3] if v[0] == "in" and v[1] == "v" else v

    # Sides, up to a flip of each group of operands that no product joins to the first: the products of a group
    # put one side's registers against the other's.
    first = {node(v): 0 for v in prods[0][0]}
    first.update({node(v): 1 for v in prods[0][1]})
    grow(first, prods, node)
    groups, assigned = [first], set(first)
    for v in keys:
        if node(v) not in assigned:
            g = {node(v): 0}
            grow(g, prods, node)
            groups.append(g)
            assigned |= set(g)
    sides = []
    for flips in itertools.product((0, 1), repeat=len(groups) - 1):
        sd = dict(groups[0])
        for g, fl in zip(groups[1:], flips):
            sd.update({k: v ^ fl for k, v in g.items()})
        sides.append({v: sd[node(v)] for v in keys})
    n = len(keys)
    sols = []
    for perm in itertools.permutations(MASKS):
        planes = []
        for bit in range(3):
            rows = []
            for (x, y), m in zip(prods, perm):
                for s in (x, y):
                    rows.append((sum(1 << idx[v] for v in s), m >> bit & 1))
            planes.append(gf2_solutions(rows, n))
        if not all(planes):
            continue
        for combo in itertools.product(*planes):
            masks = [sum(combo[bit][i] << bit for bit in range(3)) for i in range(n)]
            cost = (sum(10 if m == 0 else bin(m).count("1") for m in masks), masks)
            sols.append((cost, dict(zip(keys, masks))))
    if not sols:
        raise Unhandled("the products are not Karatsuba's")
    sols.sort(key=lambda t: t[0])
    return [f for _, f in sols], sides


# --- One site -----------------------------------------------------------------------------------------------------

class Site:
    """A product site: its shape, the program cut from the assembly and the root of its data flow."""

    def __init__(self, shape, body, root):
        self.shape, self.body, self.root = shape, body, root


def varkey(atom, x4):
    """The variable an atom belongs to: a register's lane for `E`, the whole register or slot for `F192x4`."""
    if atom[0] == "in" and atom[1] == "v" and x4:
        return ("in", "v", atom[2])
    if atom[0] == "mem" and x4:
        return ("mem", atom[1])
    return atom


def analyse_site(site, consts, rng):
    x4 = site.shape == "F192x4 mul"
    sym = Sym()
    m = Machine(sym, consts)
    m.run(site.body)
    tables = set()      # ("v", reg) of a live-in register, or ("rip", label)
    for lanes in sym.tables:
        for lane in lanes:
            atoms = list(lane) if lane is not None else []
            if len(atoms) != 1 or atoms[0][0] not in ("in", "rip") or (atoms[0][0] == "in" and atoms[0][1] != "v"):
                raise Unhandled("a table that is computed")
            a = atoms[0]
            if a[0] == "rip":
                want = GSPILL16 * (2 if x4 else 1)
                if bytes(consts[a[1]])[:len(want)] != want:
                    raise Unhandled("a table that is not G_SPILL")
                tables.add(("rip", a[1]))
            else:
                tables.add(("v", a[2]))
    prods = []
    for x, y, _ in sym.products:
        if x is None or y is None:
            raise Unhandled("a product of a computed value")
        if any(a[0] in ("imm", "rip") for a in x | y) or not x or not y:
            raise Unhandled("constant operand")
        pair = (frozenset(varkey(a, x4) for a in x), frozenset(varkey(a, x4) for a in y))
        if pair not in prods:
            prods.append(pair)
    if len(prods) != 6:
        raise Unhandled(f"{len(prods)} distinct products, not six")
    for kx, ky in prods:
        if any(v[0] == "in" and v[1] == "v" and ("v", v[2]) in tables for v in kx | ky):
            raise Unhandled("a table is a product operand")
    sols, sides = candidates(prods, {v: i for i, v in enumerate(livein_vars(m, x4))})
    if x4 and (len(m.stores) != 3 or any(st[1] != 4 for st in m.stores)):
        raise Unhandled("stores other than the three result slots")
    if not x4 and (m.stores or m.stack_loads):
        raise Unhandled("a stack slot in an E site")
    for side in sides:
        for f in sols:
            res = simulate(site, f, side, tables, consts, rng, x4)
            if res is not None:
                return finish(site, f, side, tables, m, res, x4, consts)
    inputs = {k for k in livein_vars(m, x4) if not (k[0] == "in" and k[1] == "v" and ("v", k[2]) in tables)}
    if any(not known_input(k, sols[0], x4) for k in inputs):
        raise Unhandled("the product is added to a value the program reads")
    raise Unhandled("no mapping reproduces the product")


def known_input(k, f, x4):
    """Whether an input is a product operand, or a lane whose other lane is one."""
    if k in f:
        return True
    return k[0] == "in" and k[1] == "v" and not x4 and ("in", "v", k[2], 1 - k[3]) in f


def livein_vars(m, x4):
    """The inputs the program reads: register lanes, gprs and stack slots, in first-read order, as variables."""
    out = []
    for r in m.reads:
        if r[0] == "g":
            k = ("in", "g", r[1])
        else:
            k = varkey(("in", "v", r[1], r[2]), x4)
        if k not in out:
            out.append(k)
    return out


def simulate(site, f, side, tables, consts, rng, x4):
    """Run the program on random coefficients; the result's place if every trial matches, else None."""
    lanes = 4 if x4 else 1
    found = None
    for trial in range(4):
        coef = [[[rng.getrandbits(64) for _ in range(lanes)] for _ in range(3)] for _ in range(2)]
        junk = {}

        def init(atom):
            if atom[0] == "mem":
                key = ("mem", atom[1]) if x4 else atom
                lane = atom[2] if x4 else 0
            elif atom[0] == "in" and atom[1] == "v":
                key = varkey(atom, x4)
                lane = atom[3] if x4 else 0
                if ("v", atom[2]) in tables:
                    data = GSPILL16 * 2
                    return int.from_bytes(data[8 * (atom[3] % 2):8 * (atom[3] % 2) + 8], "little")
            else:
                key, lane = atom, 0
            if key in f:
                return form_value(f[key], side[key], coef, lane)
            v = partner_value(key, f, side, coef, lane, x4)
            if v is None:
                v = junk.setdefault((key, lane), rng.getrandbits(64))
            return v

        dom = Conc(init, consts)
        mm = Machine(dom, consts)
        mm.run(site.body)
        ref = [ref_mul([coef[0][i][e] for i in range(3)], [coef[1][i][e] for i in range(3)])
               for e in range(lanes)]
        if x4:
            res = x4_result(mm, ref)
        else:
            res = e_result(mm, ref[0])
        if res is None:
            return None
        if found is not None and found != res:
            return None
        found = res
    return found


def form_value(mask, side, coef, lane):
    v = 0
    for i in range(3):
        if mask >> i & 1:
            v ^= coef[side][i][lane]
    return v


def partner_value(key, f, side, coef, lane, x4):
    """A live-in that no product reads: the other lane's form (a dead lane), else `None`."""
    if key[0] == "in" and key[1] == "v" and not x4:
        other = ("in", "v", key[2], 1 - key[3])
        if other in f:
            return form_value(f[other], side[other], coef, lane)
    return None


def e_result(mm, ref):
    best = None
    for reg in mm.written_v:
        lanes = mm.vec[reg]
        for g in mm.written_g:
            if (lanes.get(0), lanes.get(1), mm.gpr[g]) == ref:
                score = mm.written_v[reg] + mm.written_g[g]
                if best is None or score > best[0]:
                    best = (score, reg, g)
    return None if best is None else (best[1], best[2])


def x4_result(mm, ref):
    if len(mm.stores) != 3:
        return None
    out = []
    for k, (off, n, lanes) in enumerate(mm.stores):
        if n != 4 or lanes != [ref[e][k] for e in range(4)]:
            return None
        out.append(off)
    if len(set(out)) != 3 or any(abs(a - b) < 32 for a in out for b in out if a != b):
        return None
    return tuple(out)


# --- Writing the module -------------------------------------------------------------------------------------------

def coef_str(mask, side, paren=False):
    name = "ab"[side]
    parts = [f"{name}.c{i}" for i in range(3) if mask >> i & 1]
    if not parts:
        return "0#64"
    s = " ^^^ ".join(parts)
    return f"({s})" if paren and len(parts) > 1 else s


def vec_str(mask, side, paren=False):
    name = "ab"[side]
    parts = [f"{name} {i}" for i in range(3) if mask >> i & 1]
    s = " ^^^ ".join(parts)
    return f"({s})" if paren and len(parts) > 1 else s


def reg_name(kind, n, width=None):
    return f"%{'xmm' if width == 2 else 'ymm'}{n}" if kind == "v" else f"%{n}"


def finish(site, f, side, tables, m, res, x4, consts):
    """The data of the module: the inputs by side, the tables, the result's place."""
    order = livein_vars(m, x4)
    tab_regs = sorted(t[1] for t in tables if t[0] == "v")
    rips = sorted(t[1] for t in tables if t[0] == "rip")
    if x4:
        mems = sorted(((f[k], side[k], k) for k in f if k[0] == "mem"), key=lambda t: (t[1], t[0], t[2]))
        regs = [(f[k], side[k], k) for k in order if k in f and k[0] == "in"]
        items = sorted(regs + mems, key=lambda t: (t[1], t[0], order.index(t[2]) if t[2] in order else 1000 + t[2][1]))
        return dict(x4=True, items=items, tab_regs=tab_regs, rips=rips, res=res, m=m, consts=consts)
    avec, agpr, bvec, bgpr = [], [], [], []
    seen_regs = set()
    for k in order:
        if k[0] == "in" and k[1] == "v":
            if k[2] in {t for t in tab_regs}:
                continue
            if k[2] in seen_regs:
                continue
            seen_regs.add(k[2])
            masks = []
            sd = None
            for lane in (0, 1):
                key = ("in", "v", k[2], lane)
                if key in f:
                    masks.append(f[key])
                    sd = side[key]
                else:
                    masks.append(None)
            if sd is None:
                continue
            if masks[0] is None:
                masks[0] = masks[1]
            if masks[1] is None:
                masks[1] = masks[0]
            (avec if sd == 0 else bvec).append((k[2], masks[0], masks[1], sd))
        elif k[0] == "in" and k[1] == "g":
            if k not in f:
                continue
            (agpr if side[k] == 0 else bgpr).append((k[2], f[k], side[k]))
    agpr.sort(key=lambda t: t[1])
    bgpr.sort(key=lambda t: t[1])
    return dict(x4=False, avec=avec, agpr=agpr, bvec=bvec, bgpr=bgpr, tab_regs=tab_regs, rips=rips, res=res,
                m=m, consts=consts)


def prog_text(body):
    return "\n".join("  " + mn + (" " + ", ".join(ops) if ops else "") for _, mn, ops in body)


def clobbers(m):
    gs = sorted(m.written_g)
    vs = sorted(m.written_v)
    return gs, vs


def render(site, data, ns_prefix):
    x4 = data["x4"]
    start, end = site.body[0][0], site.body[-1][0]
    n = len(site.body)
    tag = f"{'X4' if x4 else 'E'}_{start}"
    pname = f"{'s' if x4 else 'e'}{start}Prog"
    tname = f"{'s' if x4 else 'e'}{start}_spec"
    gs, vs = clobbers(data["m"])
    out = []
    ap = out.append
    thm = []
    ap("module\n")
    ap("public import ProverAsm.FieldLanes64.Tactic\n")
    kind = "F192x4 * F192x4" if x4 else "F192 * F192"
    tac = "field_x4" if x4 else "field_e"
    ap(f"/-! A variant of `{kind}` of the pinned assembly, proved by `{tac}`. -/\n")
    ap(f"namespace {ns_prefix}.{tag}\n")
    if x4:
        ap("open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes\n"
           "  ProverAsm.FieldLanes64.Tactic Kraken.Stack\n")
    else:
        ap("open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE\n"
           "  ProverAsm.FieldLanes64.Tactic\n")
    ap("@[expose] public section\n")
    ap(f"/-- Lines {start} to {end} of the pinned `prover-x86v3clmul.s`. -/\n"
       f"def {pname} : Program := ⸨prog|\n{prog_text(site.body)}⸩\n")
    hn = []   # hypothesis names for the call
    hy = []   # hypothesis text
    if x4:
        cnt = [0, 0]
        for mask, sd, key in data["items"]:
            nm = f"h{'ab'[sd]}{cnt[sd]}"
            cnt[sd] += 1
            if key[0] == "in":
                hy.append(f"({nm} : s.zmms.get (⸨reg| %ymm{key[2]} ⸩) = {vec_str(mask, sd)})")
            else:
                hy.append(f"({nm} : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + {key[1]}) 32 = "
                          f"some ({vec_str(mask, sd)}).toInt)")
            hn.append(nm)
        for r in data["tab_regs"]:
            nm = f"hT{r}" if len(data["tab_regs"]) > 1 else "hT"
            hy.append(f"({nm} : s.zmms.get (⸨reg| %ymm{r} ⸩) = gSpill256)")
            hn.append(nm)
    else:
        i = 0

        def add(text):
            nonlocal i
            hy.append(f"(h{i} : {text})")
            hn.append(f"h{i}")
            i += 1
        for r, m0, m1, sd in data["avec"]:
            add(f"s.zmms.get (⸨reg| %xmm{r} ⸩) = pair {coef_str(m0, sd, True)} {coef_str(m1, sd, True)}")
        for g, mask, sd in data["agpr"]:
            add(f"s.regs.get (⸨reg| %{g} ⸩) = {coef_str(mask, sd)}")
        for r, m0, m1, sd in data["bvec"]:
            add(f"s.zmms.get (⸨reg| %xmm{r} ⸩) = pair {coef_str(m0, sd, True)} {coef_str(m1, sd, True)}")
        for g, mask, sd in data["bgpr"]:
            add(f"s.regs.get (⸨reg| %{g} ⸩) = {coef_str(mask, sd)}")
        for r in data["tab_regs"]:
            add(f"s.zmms.get (⸨reg| %xmm{r} ⸩) = FieldE.gSpill")
    for t, label in enumerate(data["rips"]):
        w = 32 if x4 else 16
        suf = "" if t == 0 else str(t + 1)
        gname = "gSpill256" if x4 else "FieldE.gSpill"
        hy.append(f"(ht{suf} : Mem.loadInt s.dmem (Kraken.label! \"{label}\").toBitVec {w} = "
                  f"some {gname}.toInt)")
        hy.append(f"(htal{suf} : isAligned {w} (Kraken.label! \"{label}\").toBitVec = true)")
        hn += [f"ht{suf}", f"htal{suf}"]
    mm_line = "(∀ r : RegMm, " + " → ".join(f"r ≠ .mm{v}" for v in vs) + " → z.get512 r = s.zmms.get512 r)"
    thm.append((f"set_option maxHeartbeats {HEARTBEATS} in\n" if n > LONG else "") + f"theorem {tname} [Kraken.Labels] (n : Fin {n} → Nat) (s : MachineData) (pc : Int64)\n"
       f"    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) "
       + ("(a b : Fin 3 → BitVec 256)\n    (R : Mem 64 → Prop) (hal : s.regs.rsp.toBitVec.toNat % 32 = 0)\n"
          if x4 else "(a b : F192)\n"))
    for h in hy:
        thm.append(f"    {h}\n")
    if x4:
        offs = data["res"]
        thm.append(f"    (hmem : Owned3 (s.regs.rsp.toBitVec + {offs[0]}) (s.regs.rsp.toBitVec + {offs[1]}) "
           f"(s.regs.rsp.toBitVec + {offs[2]}) R s.dmem)\n")
        thm.append("    (hpost : ∀ (z : RegZmms) (v : Fin 3 → BitVec 256), v = (F192x4.mul ⟨a⟩ ⟨b⟩).regs →\n"
           f"      {mm_line} →\n"
           "      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)\n"
           "        { s with zmms := z, dmem := (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem "
           f"(s.regs.rsp.toBitVec + {offs[0]}) 32 (v 0).toInt) (s.regs.rsp.toBitVec + {offs[1]}) 32 (v 1).toInt) "
           f"(s.regs.rsp.toBitVec + {offs[2]}) 32 (v 2).toInt) }}).All post) :\n")
        call = f"  {tac} {pname} hpost hmem hal [{', '.join(hn)}]\n"
    else:
        reg, gp = data["res"]
        gl = " → ".join(f"r ≠ .{g}" for g in gs)
        thm.append("    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),\n"
           f"      (∀ r : Reg64, {gl} → regs.get64 r = s.regs.get64 r) →\n"
           f"      {mm_line} →\n"
           f"      F192.toE ⟨(z.get (⸨reg| %xmm{reg} ⸩)).lane 64 0, (z.get (⸨reg| %xmm{reg} ⸩)).lane 64 1,\n"
           f"        regs.get (⸨reg| %{gp} ⸩)⟩ = a.toE * b.toE →\n"
           "      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)\n"
           "        { s with regs, zmms := z, status := st }).All post) :\n")
        call = f"  {tac} {pname} hpost [{', '.join(hn)}]\n"
    thm.append(f"    (Directives.interp (List.zipWith Kraken.Sized.mk {pname} (List.ofFn n)) s pc ret).All post := by\n")
    thm.append(call)
    ap("".join(thm))
    ap("end\n")
    ap(f"end {ns_prefix}.{tag}\n")
    text = "\n".join(out)
    return tag, text


# --- The sites ----------------------------------------------------------------------------------------------------

NS = "ProverAsm.FieldLanes64.Sites"

# Sites the pass handles whose module `Tactic.lean` does not prove yet, with what fails. `--with-gaps` writes them.
TACTIC_GAPS = {
    "E_113654": "field_e: the reduction's `xor` sum is not closed by `ac_rfl` (the table lookup of the `y^2` coefficient "
                "comes before the other coefficients' reduction)",
    "E_132243": "field_e: the reduction's `xor` sum is not closed by `ac_rfl` (the `y^2` coefficient is reduced before "
                "the others)",
    "X4_149241": "field_x4: the program does not run to its end with the sums `a 0 ^^^ a 1`, `a 0 ^^^ a 2` and "
                 "`a 1 ^^^ a 2` as inputs",
}

# A program over this many instructions needs more than Lean's default heartbeats for the tactic's stepping.
LONG = 66
HEARTBEATS = 400000


def find_sites(lines):
    """Every reduced single product of the two shapes: (shape, program, error)."""
    funcs, consts = fs.read_asm(lines)
    sites = fs.analyse(funcs, consts)
    line_root = {}
    for r in sites.lines:
        if sites.find(r) == r:
            for l in sites.lines[r]:
                line_root[l] = r
    where = {no: (fi, k) for fi, (_, body) in enumerate(funcs) for k, (no, _, _) in enumerate(body)}
    out = []
    for root, prods in sites.clmuls.items():
        if sites.find(root) != root:
            continue
        shape = fs.classify(prods, root in sites.karatsuba)
        if not shape or shape[0] not in ("E mul", "F192x4 mul") or shape[1] != 1:
            continue
        if not sites.lookups[root] and not any(r for _, _, _, r, _ in prods):
            continue
        ls = sorted(sites.lines[root])
        lo, hi = ls[0], ls[-1]
        if where[lo][0] != where[hi][0]:
            continue
        body = cut(funcs, where[lo][0], lo, hi, {l for l, r in line_root.items() if r != root}, sites.sums, shape[0])
        out.append(Site(shape[0], body, root))
    return out, consts, line_root


def generate(lines, rng):
    """Each site's tag, program and either its module's data or the reason it is not handled."""
    sites, consts, line_root = find_sites(lines)
    results = []
    for site in sites:
        try:
            others = [no for no, _, _ in site.body if line_root.get(no, site.root) != site.root]
            if others:
                raise Unhandled("interleaved with another site")
            results.append((site, analyse_site(site, consts, rng), None))
        except Unhandled as e:
            results.append((site, None, str(e)))
    return results


def kind_of(site):
    return "X4" if site.shape == "F192x4 mul" else "E"


def committed():
    return {p.stem: p for p in sorted(SITES.glob("*.lean"))}


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check-known", action="store_true",
                    help="fail unless the committed modules are what the pass writes for their sites")
    ap.add_argument("--report", action="store_true", help="print the sites by reason")
    ap.add_argument("--site", type=int, help="print the outcome for the sites that hold this line")
    ap.add_argument("--with-gaps", action="store_true", help="also write the sites of `TACTIC_GAPS`")
    ap.add_argument("--asm", type=pathlib.Path, default=fs.ASM, help="the pinned assembly")
    args = ap.parse_args()
    if not args.asm.exists():
        raise SystemExit(f"{args.asm}: missing; run formal/Bridge/rustc_prover/build.sh")
    if args.asm == fs.ASM and fs.sha256(args.asm) != fs.pinned_hash():
        raise SystemExit(f"{args.asm}: SHA-256 is not the pinned one")
    lines = args.asm.read_text().splitlines()
    results = generate(lines, random.Random(0))
    if args.site:
        for site, data, err in results:
            if site.body and site.body[0][0] <= args.site <= site.body[-1][0] + 8:
                print(site.shape, site.body[0][0], site.body[-1][0], err or "handled")
        return 0
    known = committed()
    failed = collections.Counter()
    handled = []
    for site, data, err in results:
        if data is None:
            failed[(site.shape, err)] += 1
            continue
        tag, text = render(site, data, NS)
        if tag in TACTIC_GAPS and not args.with_gaps:
            failed[(site.shape, "the tactic fails: " + TACTIC_GAPS[tag].split(":")[0])] += 1
            continue
        handled.append((site, tag, data))
    if args.check_known:
        bad = 0
        tags = {t: (s, d) for s, t, d in handled}
        for name, path in known.items():
            if name not in tags:
                print(f"{name}: the pass does not handle this site", file=sys.stderr)
                bad += 1
                continue
            site, data = tags[name]
            text = render(site, data, NS)[1]
            if text != path.read_text():
                (pathlib.Path("/tmp") / f"{name}.generated").write_text(text)
                print(f"{name}: differs from {path} (written to /tmp/{name}.generated)", file=sys.stderr)
                bad += 1
        return 1 if bad else 0
    GEN.mkdir(parents=True, exist_ok=True)
    for old in GEN.glob("*.lean"):
        old.unlink()
    written = 0
    for site, tag, data in handled:
        if tag in known or (tag in TACTIC_GAPS and not args.with_gaps):
            continue
        (GEN / f"{tag}.lean").write_text(render(site, data, NS + ".Gen")[1])
        written += 1
    total = collections.Counter(s.shape for s, _, _ in results)
    ok = collections.Counter(s.shape for s, _, _ in handled)
    print(f"{written} modules written to {GEN.relative_to(fs.REPO)}; "
          f"{sum(1 for _, t, _ in handled if t in known)} handled sites have a committed module")
    for shape in total:
        print(f"  {shape}: {ok[shape]} of {total[shape]} sites handled")
    if args.report:
        for (shape, err), n in sorted(failed.items(), key=lambda kv: (kv[0][0], -kv[1])):
            print(f"  {shape}: {n} x {err}")
        if args.report:
            seen = collections.defaultdict(list)
            for site, data, err in results:
                if data is None:
                    seen[(site.shape, err)].append(site.body[0][0])
            for (shape, err), ls in sorted(seen.items()):
                print(f"    {shape}, {err}: {ls[:6]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
