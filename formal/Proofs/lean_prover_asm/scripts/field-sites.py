#!/usr/bin/env python3
"""The inlined field products of the pinned `x86v3clmul` prover assembly, by shape.

Reads `formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s` (built by `rustc_prover/build.sh`, checked
against its `SHA256SUMS`), groups its `vpclmulqdq` instructions into product sites by data flow, classifies
each site by the products it holds, and finds the Kraken programs of `ProverAsm/FieldLanes64/Seq*.lean`
and `ProverAsm/FieldLanes64/Sites/*.lean` in
the assembly. Writes `ProverAsm/FieldLanes64/SITES.md`; with `--check`, fails unless that file is what this
script writes.

A site is a set of carry-less products joined by data flow: values flow through vector and general
registers and through stack slots, in program order within a function (control flow is not followed;
a call clears every register). A product's result joins the products it is combined with; a product
whose operand is an already reduced value starts a new site, so a chain of field products is a chain of
sites. A value is reduced once it is combined with a byte lookup (`vpshufb`) into a reduction table:
`G_SPILL_256` (`gf2_64x3.rs`, `E`'s reduction) or `SPILL` (`gf2_64.rs`, `K`'s); a sum of reduced values
joins nothing. Unreduced products that read one operand value are one site too (`F192::mul_base`
reduces its coefficients apart, `Mixed4::add` keeps six accumulators), except a `K` product's fold by
`0x1B` and ymm products reduced in their own site.

A site's shape is the multiset of its products' (width, immediate): an instance of a shape, or `n`
summed. Karatsuba's shapes also need one product of a sum of coefficients that the site's other
products multiply; without one, twelve ymm products with immediates `0x00` and `0x11` are two
`Mixed4::add`, not an `F192x4` product.
"""

import argparse
import collections
import hashlib
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
PKG = HERE.parent
REPO = PKG.parent.parent.parent
PIN = REPO / "formal/Bridge/rustc_prover"
ASM = PIN / "shim/asm/prover-x86v3clmul.s"
SPECS = PKG / "ProverAsm/FieldLanes64"
OUT = SPECS / "SITES.md"

# The reduction tables, by their first 16 bytes.
G_SPILL = (0xC3D8EEF59982B4AF6C77415A362D1B00).to_bytes(16, "little")
SPILL = bytes((n ^ (n << 1) ^ (n << 3) ^ (n << 4)) & 0xFF for n in range(16))

# Shapes: the products one instance holds, as (width, immediate) counts; `x` is xmm, `y` ymm.
SHAPES = [
    ("E mul", "`F192 * F192` (`gf2_64x3.rs` `x86_64::karatsuba`): six xmm products",
     {("x", 0x00): 3, ("x", 0x11): 3}),
    ("E mul_base", "`F192::mul_base` (`x86_64::mul_base_unreduced`): three xmm products",
     {("x", 0x00): 2, ("x", 0x01): 1}),
    ("K mul", "`F64 * F64` (`gf2_64.rs` `x86_64::mul`): the product and its fold by `0x1B`",
     {("x", 0x00): 1, ("x", 0x01): 1}),
    ("K clmul", "`gf2_64::clmul`, one 64-bit carry-less product", {("x", 0x00): 1}),
    ("F64x4 mul", "`F64x4 * F64x4` (`x4.rs`) and the NTT's `mul_xor`: two ymm products",
     {("y", 0x00): 1, ("y", 0x11): 1}),
    ("F192x4 mul", "`F192x4 * F192x4` (`x4.rs`): Karatsuba, twelve ymm products",
     {("y", 0x00): 6, ("y", 0x11): 6}),
    ("F192x4 mul_base",
     "`F192x4 * F64x4` (`Mixed4::add`, `x4.rs`, and the NTT on `F192` words): six ymm products",
     {("y", 0x00): 3, ("y", 0x11): 3}),
    ("mul_vec2", "`mul_vec2` (`gf2_64x3.rs` `karatsuba_vec2`): six ymm products, immediate 0",
     {("y", 0x00): 6}),
    ("F192x8 mul_base on AVX2", "`mul_by_pairs_ymm` (`gf2_64x3.rs`): six ymm products",
     {("y", 0x00): 2, ("y", 0x01): 1, ("y", 0x10): 1, ("y", 0x11): 2}),
]

# Shapes whose products include one of two sums of coefficients: told apart from sums of smaller
# products with the same immediates by that.
KARATSUBA = ("E mul", "F192x4 mul", "mul_vec2")

SQUARE_NOTE = (
    "`F192::square` and `F64::square` square each coefficient with `square_wide`, BMI2's `pdep` on\n"
    "this tier, and `F192::frobenius` is a coefficient shuffle and one `xor`: neither holds a\n"
    "`vpclmulqdq`, so neither has a site here."
)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pinned_hash():
    for line in (PIN / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        if name == "shim/asm/prover-x86v3clmul.s":
            return digest
    raise SystemExit("SHA256SUMS does not pin prover-x86v3clmul.s")


# --- Names -----------------------------------------------------------------------------------------

class Demangler:
    """Paths of v0-mangled Rust symbols, generic arguments and impl details dropped."""

    def __init__(self, sym):
        self.s, self.i = sym, 2
        self.seen = []

    def peek(self):
        return self.s[self.i] if self.i < len(self.s) else ""

    def take(self):
        c = self.peek()
        self.i += 1
        return c

    def base62(self):
        if self.peek() == "_":
            self.i += 1
            return 0
        n = 0
        while (c := self.take()) != "_":
            n = n * 62 + "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ".index(c)
        return n + 1

    def disambiguator(self):
        if self.peek() == "s":
            self.i += 1
            self.base62()

    def ident(self):
        if self.peek() == "u":
            self.i += 1
        j = self.i
        while self.s[self.i].isdigit():
            self.i += 1
        n = int(self.s[j:self.i])
        if self.peek() == "_":
            self.i += 1
        name = self.s[self.i:self.i + n]
        self.i += n
        return name

    def backref(self, parse):
        target = self.base62() + 2
        here, self.i = self.i, target
        out = parse()
        self.i = here
        return out

    def path(self):
        c = self.take()
        if c == "C":
            self.disambiguator()
            return [re.sub(r"_x86v3clmul$", "", self.ident())]
        if c == "N":
            ns = self.take()
            parent = self.path()
            self.disambiguator()
            name = self.ident()
            out = parent + ["{closure}" if ns == "C" else "{shim}" if ns.isupper() else name]
            self.seen.append(out)
            return out
        if c == "M":
            self.disambiguator()
            self.path()
            return self.type_()
        if c in "XY":
            if c == "X":
                self.disambiguator()
                self.path()
            ty = self.type_()
            self.path()
            return ty
        if c == "I":
            out = self.path()
            while self.peek() != "E":
                self.generic_arg()
            self.i += 1
            return out
        if c == "B":
            return self.backref(self.path)
        raise ValueError(c)

    def generic_arg(self):
        if self.peek() == "L":
            self.i += 1
            self.base62()
        elif self.peek() == "K":
            self.i += 1
            self.const()
        else:
            self.type_()

    def const(self):
        c = self.peek()
        if c == "B":
            self.i += 1
            return self.backref(self.const)
        if c == "p":
            self.i += 1
            return
        self.type_()
        if self.peek() == "n":
            self.i += 1
        self.i = self.s.index("_", self.i) + 1

    def binder(self):
        if self.peek() == "G":
            self.i += 1
            self.base62()

    def type_(self):
        c = self.peek()
        if c.islower() and c not in "u":
            self.i += 1
            return [c]
        if c == "u" and not self.s[self.i + 1].isdigit():
            self.i += 1
            return ["u"]
        self.i += 1
        if c in "RQ":
            if self.peek() == "L":
                self.i += 1
                self.base62()
            return self.type_()
        if c in "PO":
            return self.type_()
        if c == "A":
            self.type_()
            self.const()
            return ["[]"]
        if c == "S":
            return self.type_()
        if c == "T":
            while self.peek() != "E":
                self.type_()
            self.i += 1
            return ["()"]
        if c == "F":
            self.binder()
            if self.peek() == "U":
                self.i += 1
            if self.peek() == "K":
                self.i += 1
                if self.peek() == "C":
                    self.i += 1
                else:
                    self.ident()
            while self.peek() != "E":
                self.type_()
            self.i += 1
            self.type_()
            return ["fn"]
        if c == "D":
            self.binder()
            while self.peek() != "E":
                self.path()
                while self.peek() == "p":
                    self.i += 1
                    self.ident()
                    self.type_()
            self.i += 1
            self.take()
            self.base62()
            return ["dyn"]
        if c == "B":
            return self.backref(self.type_)
        self.i -= 1
        return self.path()


CRATES = ("lean_vm_core", "keccak_gkr", "pcs", "primitives")


def demangle(sym):
    """The path of a v0-mangled Rust symbol; the symbol itself when it is not one. A generic function
    of another crate (`parallel`'s drivers) is followed by the prover closure its arguments name."""
    if not sym.startswith("_R"):
        return sym
    d = Demangler(sym)
    try:
        main = d.path()
    except (ValueError, IndexError):
        # Grammar this reader skips: the first path read stands for the symbol.
        main = d.seen[0] + ["…"] if d.seen else [sym]
    if main[0] in CRATES:
        return "::".join(main)
    local = [p for p in d.seen if p[0] in CRATES]
    closures = [p for p in local if p[-1] == "{closure}"]
    if not local:
        return "::".join(main)
    return "::".join(main) + " [" + "::".join(max(closures or local, key=len)) + "]"


# --- Parsing ---------------------------------------------------------------------------------------

GPR = {}
for base in "abcd":
    for name in (f"r{base}x", f"e{base}x", f"{base}x", f"{base}l", f"{base}h"):
        GPR[name] = f"r{base}x"
for base in ("si", "di", "sp", "bp"):
    for name in (f"r{base}", f"e{base}", base, f"{base}l"):
        GPR[name] = f"r{base}"
for k in range(8, 16):
    for suffix in ("", "d", "w", "b"):
        GPR[f"r{k}{suffix}"] = f"r{k}"

VEC = re.compile(r"%([xyz])mm(\d+)")
REG = re.compile(r"%(\w+)")
RIP = re.compile(r"(\.LCPI\d+_\d+)\(%rip\)")


def split_operands(text):
    ops, depth, cur = [], 0, ""
    for ch in text:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            ops.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        ops.append(cur.strip())
    return ops


def loc(op):
    """The location an operand names: a vector register, a general register, a memory slot, or None."""
    m = VEC.fullmatch(op)
    if m:
        return "v" + m.group(2)
    m = re.fullmatch(r"%(\w+)", op)
    if m and m.group(1) in GPR:
        return GPR[m.group(1)]
    if "(" in op and not op.startswith("$"):
        return "m:" + op
    return None


def read_asm(lines):
    """Functions as lists of (line, mnemonic, operands), and the bytes of every `.LCPI` constant."""
    funcs, consts = [], {}
    cur, const = None, None
    for no, raw in enumerate(lines, 1):
        s = raw.split("#")[0].strip()
        if not s:
            continue
        if s.endswith(":") and not raw[0].isspace():
            name = s[:-1]
            if name.startswith(".LCPI"):
                const = consts.setdefault(name, bytearray())
            elif not name.startswith("."):
                cur = (name, [])
                funcs.append(cur)
                const = None
            else:
                const = None
                if cur is not None:
                    cur[1].append((no, "label", [name]))
            continue
        if s.startswith("."):
            m = re.match(r"\.(byte|short|long|quad|zero)\s+(.*)", s)
            if const is not None and m:
                size = {"byte": 1, "short": 2, "long": 4, "quad": 8}.get(m.group(1))
                if size is None:
                    const.extend(bytes(int(m.group(2).split(",")[0], 0)))
                else:
                    for v in m.group(2).split(","):
                        const.extend((int(v, 0) % (1 << (8 * size))).to_bytes(size, "little"))
            continue
        const = None
        if cur is None:
            continue
        parts = s.split(None, 1)
        cur[1].append((no, parts[0], split_operands(parts[1]) if len(parts) > 1 else []))
    return funcs, consts


def table_kind(data):
    if data[:16] == G_SPILL:
        return "gspill"
    if data[:16] == SPILL:
        return "spill"
    if len(data) >= 8 and int.from_bytes(data[:8], "little") == 0x1B:
        return "r64"
    return None


# --- Data flow -------------------------------------------------------------------------------------

class Sites:
    def __init__(self):
        self.parent = []
        self.clmuls = collections.defaultdict(list)   # root -> [(line, width, imm)]
        self.lookups = collections.defaultdict(list)  # root -> [(line, table)]
        self.lines = collections.defaultdict(set)     # root -> lines written by the site
        self.karatsuba = set()                        # roots holding a Karatsuba product
        self.sums = set()                             # lines that only add reduced values

    def new(self):
        self.parent.append(len(self.parent))
        return len(self.parent) - 1

    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, xs):
        roots = sorted({self.find(x) for x in xs})
        if not roots:
            return None
        r = roots[0]
        for o in roots[1:]:
            self.parent[o] = r
            self.clmuls[r] += self.clmuls.pop(o, [])
            self.lookups[r] += self.lookups.pop(o, [])
            self.lines[r] |= self.lines.pop(o, set())
        return r


TWO_OPERAND_SOURCE_DEST = re.compile(
    r"^(xor|or|and|add|sub|adc|sbb|shl|shr|sar|rol|ror|shld|shrd|imul|neg|not|bts|btr|btc|inc|dec|"
    r"cmov\w+|sal)[bwlq]?$")
NO_DEST = re.compile(r"^(cmp|test|bt|vptest|ptest|vucomis|ucomis|push)\w*$|^j\w+$")


def analyse(funcs, consts):
    sites = Sites()
    for fname, body in funcs:
        taint = {}   # location -> (site, reduced)
        const = {}   # location -> table kind
        ver = {}     # location -> the id of the value it holds
        xsrc = {}    # value -> the values it is the `xor` of
        shared = collections.defaultdict(set)  # operand value -> xmm sites reading it
        for no, mn, ops in body:
            if mn == "label":
                continue
            if mn.startswith("call") or mn.startswith("ret"):
                taint.clear()
                const.clear()
                ver.clear()
                continue
            if NO_DEST.match(mn):
                continue
            if not ops:
                continue
            locs = [loc(o) for o in ops]
            dst = locs[-1]
            srcs = [l for l in locs[:-1] if l]
            if TWO_OPERAND_SOURCE_DEST.match(mn) and not mn.startswith("v") and dst:
                srcs.append(dst)
            # Zero idioms read nothing.
            if mn in ("vpxor", "vxorps", "vxorpd", "xorl", "xorq", "pxor") and len(set(locs)) == 1:
                srcs = []
            values = [ver.setdefault(l, (no, l)) for l in srcs]
            if dst:
                ver[dst] = (no, dst)
                if re.match(r"v?p?xor", mn) and len(set(values)) >= 2:
                    xsrc[ver[dst]] = set(values)
            rip = [RIP.search(o) for o in ops[:-1]]
            kinds = [table_kind(consts.get(m.group(1), b"")) for m in rip if m]
            imm = [int(o[1:], 0) for o in ops if o.startswith("$") and re.fullmatch(r"\$-?\w+", o)]
            if mn in ("vpclmulqdq", "pclmulqdq"):
                width = VEC.search(ops[-1]).group(1)
                ins = [taint[l] for l in srcs if l in taint]
                folds_r64 = any(const.get(l) == "r64" for l in srcs) or "r64" in kinds
                site = sites.new()
                # An unreduced operand is part of this product; a reduced one is an input.
                joined = [s for s, red in ins if not red]
                site = sites.union([site] + joined)
                sites.clmuls[site].append((no, width, imm[0], folds_r64, tuple(values)))
                sites.lines[site].add(no)
                if not folds_r64:
                    for v in values:
                        shared[(width, v)].add(site)
                if dst:
                    taint[dst] = (site, False)
                    const.pop(dst, None)
                continue
            if mn in ("vpshufb", "pshufb"):
                table = [const.get(l) for l in srcs] + kinds
                tab = next((t for t in table if t in ("gspill", "spill")), None)
                ins = [taint[l] for l in srcs if l in taint]
                if tab and ins:
                    site = sites.union([s for s, _ in ins])
                    sites.lookups[site].append((no, tab))
                    sites.lines[site].add(no)
                    taint[dst] = (site, True)
                    const.pop(dst, None)
                    continue
            ins = [taint[l] for l in srcs if l in taint]
            if dst is None:
                continue
            if ins:
                # Reduced values only: a sum of field elements, not of products.
                if all(r for _, r in ins):
                    sites.sums.add(no)
                    taint[dst] = ins[-1]
                else:
                    site = sites.union([s for s, _ in ins])
                    sites.lines[site].add(no)
                    taint[dst] = (site, any(r for _, r in ins))
                const.pop(dst, None)
                continue
            taint.pop(dst, None)
            # Table constants, from memory or an immediate `0x1B`.
            if kinds and kinds[0]:
                const[dst] = kinds[0]
            elif srcs and all(const.get(l) for l in srcs) and mn.startswith(("vmov", "vpbroadcast", "mov")):
                const[dst] = const[srcs[0]]
            elif imm == [0x1B] and mn.startswith("mov"):
                const[dst] = "r64"
            else:
                const.pop(dst, None)
        # The products of one `F192::mul_base` are reduced coefficient by coefficient and never
        # combined, and `Sum4::add` adds each of its six to its own accumulator: they are one site
        # through their shared operand. A `K` product's fold by `0x1B` is not a shared operand, and
        # ymm products that are reduced in their site (the NTT's twiddle products) stay apart.
        for (width, _), group in shared.items():
            xs = [x for x in group
                  if not any(r for _, _, _, r, _ in sites.clmuls[sites.find(x)])
                  and (width == "x" or not sites.lookups[sites.find(x)])]
            if len(xs) > 1:
                sites.union(xs)
        # A Karatsuba product multiplies sums of the coefficients the site's other products multiply.
        for root, products in sites.clmuls.items():
            if sites.find(root) == root and root not in sites.karatsuba:
                operands = {v for *_, vs in products for v in vs}
                if any(xsrc.get(v, set()) & operands for *_, vs in products for v in vs):
                    sites.karatsuba.add(root)
    return sites


def classify(products, karatsuba):
    """The shape and the number of instances whose products these are, or None."""
    count = collections.Counter((w, i) for _, w, i, _, _ in products)
    for name, _, shape in sorted(SHAPES, key=lambda s: -sum(s[2].values())):
        keys = set(shape)
        if name in KARATSUBA and not karatsuba:
            continue
        if set(count) != keys:
            continue
        n = count[next(iter(keys))] // shape[next(iter(keys))]
        if n and all(count[k] == n * shape[k] for k in keys):
            return name, n
    return None


# --- Specs -----------------------------------------------------------------------------------------

PROG = re.compile(r"def (\w+) : Program := ⸨prog\|(.*?)⸩", re.S)


def norm(ins):
    return re.sub(r"\s+", " ", ins.strip())


def find_specs(lines):
    """Each Kraken program of the `Seq*.lean` and `Sites/*.lean` files, with the asm lines it matches."""
    text = [norm(l.split("#")[0]) for l in lines]
    specs = []
    for path in sorted(SPECS.glob("Seq*.lean")) + sorted(SPECS.glob("Sites/*.lean")):
        src = path.read_text()
        ns = re.search(r"namespace ([\w.]+)", src).group(1)
        for m in PROG.finditer(src):
            prog = [norm(l) for l in m.group(2).splitlines() if norm(l)]
            first = [k for k, t in enumerate(text) if t == prog[0]]
            hits = [k + 1 for k in first if text[k:k + len(prog)] == prog]
            if len(hits) != 1:
                raise SystemExit(f"{path.name}: {m.group(1)} matches the assembly {len(hits)} times")
            specs.append((f"{ns}.{m.group(1)}", str(path.relative_to(SPECS)), hits[0],
                          hits[0] + len(prog) - 1))
    return specs


# --- Report ----------------------------------------------------------------------------------------

def variant(lines, nos):
    """A site's instructions up to register names, memory operands and constants' labels."""
    names, out = {}, []
    for no in sorted(nos):
        ins = norm(lines[no - 1].split("#")[0])
        ins = RIP.sub("T", ins)
        ins = re.sub(r"-?\w*\(%[^)]*\)", "M", ins)

        def rename(m):
            reg = m.group(1)
            v = VEC.fullmatch("%" + reg)
            key = ("v", v.group(2)) if v else ("g", GPR.get(reg, reg))
            names.setdefault(key, f"{key[0]}{sum(k[0] == key[0] for k in names)}")
            return (v.group(1) + "mm" if v else "%") + names[key]

        out.append(re.sub(r"%(\w+)", rename, ins))
    return tuple(out)


def report(lines):
    funcs, consts = read_asm(lines)
    sites = analyse(funcs, consts)
    owner = {}
    for fname, body in funcs:
        for no, _, _ in body:
            owner[no] = fname
    specs = find_specs(lines)
    rows = collections.defaultdict(list)
    for root, products in sites.clmuls.items():
        if sites.find(root) != root:
            continue
        lo, hi = min(sites.lines[root]), max(sites.lines[root])
        shape = classify(products, root in sites.karatsuba)
        reduced = bool(sites.lookups[root]) or any(r for _, _, _, r, _ in products)
        name, n = shape if shape else ("unclassified", 1)
        covered = [(s[0], sum(s[2] <= no <= s[3] for no, *_ in products)) for s in specs]
        rows[name].append(dict(lo=lo, hi=hi, n=n, reduced=reduced, func=demangle(owner[lo]),
                               products=products, covered=[c for c in covered if c[1]],
                               variant=variant(lines, sites.lines[root])))
    for rs in rows.values():
        spec_variants = {r["variant"] for r in rs if r["covered"]}
        for r in rs:
            r["spec_variant"] = r["variant"] in spec_variants
    return rows, specs


def short(spec):
    return ".".join(spec.split(".")[-2:])


def render(rows, specs, digest):
    out = ["# Inlined field products of the pinned assembly", "",
           "Generated by `scripts/field-sites.py` from `prover-x86v3clmul.s` (SHA-256",
           f"`{digest}`); do not edit. `scripts/field-sites.py --check` fails when this file is",
           "stale.", "",
           "A *site* is a set of `vpclmulqdq` joined by data flow (see the script's header): one product,",
           "or a sum of `n` products before one reduction (`×n`). *Reduced* sites end in a table lookup",
           "(`G_SPILL_256` for `E`; `SPILL` and the fold by `0x1B` for `K`); the others are reduced",
           "elsewhere, or summed into an accumulator. A *variant* is a site's instruction sequence up to",
           "register names, memory operands and constants' labels. *Spec'd* sites hold a product of a",
           "program of `Seq*.lean` or `Sites/*.lean`; *same variant* counts the sites whose variant is a",
           "spec'd site's, which that spec covers after renaming. Line numbers are the assembly's.", "",
           SQUARE_NOTE, "", "## Summary", "",
           "| Shape | Sites | Reduced | Sums (`×n`) | Products | Variants | Functions | Spec'd "
           "| Same variant |",
           "|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    order = [s[0] for s in SHAPES] + ["unclassified"]
    for name in order:
        rs = rows.get(name, [])
        out.append(f"| {name} | {len(rs)} | {sum(r['reduced'] for r in rs)} | "
                   f"{sum(r['n'] > 1 for r in rs)} | {sum(len(r['products']) for r in rs)} | "
                   f"{len({r['variant'] for r in rs})} | {len({r['func'] for r in rs})} | "
                   f"{sum(bool(r['covered']) for r in rs)} | {sum(r['spec_variant'] for r in rs)} |")
    out += ["", "## Specs", "", "| Program | File | Lines | Shape |", "|---|---|---|---|"]
    for spec, path, lo, hi in specs:
        shape = next((n for n in order for r in rows.get(n, []) for c, _ in r["covered"] if c == spec), "")
        out.append(f"| `{spec}` | `{path}` | {lo}–{hi} | {shape} |")
    for name in order:
        rs = rows.get(name, [])
        if not rs:
            continue
        desc = next((d for n, d, _ in SHAPES if n == name), "Products that match no shape above")
        out += ["", f"## {name}", "", desc + ".", "",
                "| Function | Sites | Reduced | Lines |", "|---|---:|---:|---|"]
        by_func = collections.defaultdict(list)
        for r in rs:
            by_func[r["func"]].append(r)
        for func, frs in sorted(by_func.items(), key=lambda kv: (-len(kv[1]), kv[0])):
            cells = []
            for r in sorted(frs, key=lambda r: r["lo"]):
                cell = f"{r['lo']}–{r['hi']}"
                if r["n"] > 1:
                    cell += f" ×{r['n']}"
                if name == "unclassified":
                    cnt = collections.Counter(f"{w}{i:#04x}" for _, w, i, _, _ in r["products"])
                    cell += " (" + " ".join(f"{k}:{v}" for k, v in sorted(cnt.items())) + ")"
                for spec, k in r["covered"]:
                    part = "" if k == len(r["products"]) else f" {k}/{len(r['products'])}"
                    cell += f" **{short(spec)}{part}**"
                if r["spec_variant"] and not r["covered"]:
                    cell += " *(same variant)*"
                cells.append(cell)
            out.append(f"| `{func}` | {len(frs)} | {sum(r['reduced'] for r in frs)} | "
                       + ", ".join(cells) + " |")
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="fail unless SITES.md is up to date")
    ap.add_argument("--asm", type=pathlib.Path, default=ASM, help="the pinned assembly")
    args = ap.parse_args()
    if not args.asm.exists():
        raise SystemExit(f"{args.asm}: missing; run formal/Bridge/rustc_prover/build.sh")
    digest = sha256(args.asm)
    if digest != pinned_hash():
        raise SystemExit(f"{args.asm}: SHA-256 {digest} is not the pinned one")
    lines = args.asm.read_text().splitlines()
    text = render(*report(lines), digest)
    if args.check:
        if not OUT.exists() or OUT.read_text() != text:
            print(f"{OUT.relative_to(REPO)} is stale: run {pathlib.Path(__file__).name}", file=sys.stderr)
            return 1
        return 0
    OUT.write_text(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
