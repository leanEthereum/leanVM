"""Placement checks of section 35 (dereference targets, locals and pointers of the order pairs).

Replays the prototype's placement rules (doc/zk/recursion/prototype/src/plan.rs, plan/joint.rs, wide.rs, memory.rs)
and reads the bus blocks and the column stack from the verifier itself (deref_layout.rs, run against
crates/verifier; the flush order of DEREF and MUL is parsed from layout.rs). The replay is cross-checked against the
prototype's own program by deref_dump_check.py. It checks:
  - the 584768 call-order columns of plan::joint and the program order of their DEREF rows (wide.rs Calls::interval,
    Reads::push), the fifteen reserved DEREF groups and the 512 auxiliary pairs (Reads::new);
  - which reserved groups lie in each half of the DEREF table, and that no order row is a reserved row;
  - the bus position of the DEREF pointer, target and local flushes and of C, D in the last table sector;
  - the stack position of the DEREF columns (lanes 57 to 59) and their visibility at the queries (Lemma 2.4);
  - the memory blocks of the reserved targets and locals, and the graph groups of every active memory quarter;
  - the four-shift product charge of the reserved groups, the result and addition pairs (Lemma 35.8a), the
    distinct-shift test.
Run: python3 -I deref_targets.py layout.txt layout.rs
(layout.txt from deref_layout.rs, layout.rs the verifier source; deref_dump_check.py checks the prototype run.)
"""

from fractions import Fraction as F
from math import log2

M = 1 << 22
B = 1 << 16
QUARTER = M // 4
L = 4 * M
PRIVATE_PACK = 7 * 256  # plan.rs PRIVATE, in packs of 16 calls of the second quarter
SHARED = 9 * 4096 + PRIVATE_PACK
FIRST = [0, 4, 9, 12, 17, 20, 24, 28]
SECOND = [1, 5, 7, 11, 21, 23, 29]
DEREF_ROWS = M // 2
q = 2**192


def check(name, cond, val=""):
    print(("ok  " if cond else "FAIL"), name, val)
    assert cond


def mask(cols):
    m = 0
    for c in cols:
        m |= 1 << c
    return m


# ---------------------------------------------------------------- plan.rs counts() and joint_counts()
def joint_swaps():
    full = [False] * (M // 16)
    swaps = [0] * (M // 2)

    def order(pos, cols):
        assert pos % 2 == 0 and swaps[pos // 2] & cols == 0 and cols & (15 << 13) == 0
        swaps[pos // 2] |= cols

    first, second = mask(FIRST), mask(SECOND)
    others = ((1 << 30) - 1) & ~(first | second | (15 << 13))
    assert bin(others).count("1") == 11

    def mark(b, j, n, do_order):
        assert j + n <= B and j % 2 == 0 and n % 2 == 0
        i = QUARTER + b * B + j
        for p in range(i // 16, -(-(i + n) // 16)):
            full[p] = True
        if do_order:
            for p in range(i, i + n, 2):
                order(p, first)

    for j in range(4096):
        mark(1, 16 * j, 2, True)
        if j < 320:
            for k in (2, 4, 8):
                mark(1, 16 * j + k, 2, True)
    for b, s, n, m in [(0, 4, 1, 800), (2, 16, 2, 400), (3, 64, 8, 100), (4, 256, 32, 25), (5, 1024, 56, 14)]:
        for h in range(4 * m):
            mark(b, h * s, 2 * n, True)
            if s == 4:
                mark(b, h * s + 2, 2, False)
            else:
                mark(b, h * s + s // 4, 6, False)
        mark(b, B - 2048, 1536, True)
    for b, s in [(6, 4096), (7, 16384), (8, 16384), (12, 16384)]:
        for h in range(12 if b == 6 else 4):
            mark(b, h * s, 1024, True)
            mark(b, h * s + s // 4, 1024, True)
    mark(6, 12 * 4096, 1536, True)
    assert sum(full[B:2 * B]) * 16 == 190272
    for j in range(4992):
        order(QUARTER + 2 * j, (second | others) if j < 1344 else 1 << 8)
    for b in (1, 2, 3, 4, 8, 12):
        n = 0
        for j in range(0, B, 2):
            i = QUARTER + b * B + j
            if swaps[i // 2] & first:
                order(i, second)
                n += 1
                if n == 1344:
                    break
        assert n == 1344
    for qq in (0, 2, 3):
        for p in range(SHARED, SHARED + 144):
            full[qq * B + p] = True
            for i in range(0, 16, 2):
                order(qq * QUARTER + 16 * p + i, first | second)
    for b in (1, 5, 13):
        for j in range(576):
            for i in (2, 10):
                order(b * B + 16 * j + i, 1 << 17)
    assert sum(bin(x).count("1") for x in swaps) == 540992
    # joint_counts: rotations, then the enlarged groups
    full = full[2 * B:] + full[:2 * B]
    swaps = swaps[QUARTER:] + swaps[:QUARTER]
    extra = mask([0, 4, 12, 20, 24, 28])
    for p in range(SHARED, SHARED + 600):
        for i in range(0, 16, 2):
            swaps[8 * p + i // 2] |= extra
            swaps[8 * (p + B) + i // 2] |= extra
    return swaps


swaps = joint_swaps()
total = sum(bin(x).count("1") for x in swaps)
check("call-order columns (plan::joint)", total == 584768, total)
private = QUARTER + 16 * PRIVATE_PACK
check("private interval starts at call 1077248", private == 1077248)
check("no order column in the private interval", all(swaps[j] == 0 for j in range(private // 2, (private + 4096) // 2)))
check("no order column on a value-slot column 13..16", all(x & (15 << 13) == 0 for x in swaps))

# ---------------------------------------------------------------- wide.rs Reads::new
blocks = {0}
for i in (0, 5, 40):
    start = M // 4 + i
    end = start ^ (M // 2 - 1)
    for j in range(21):
        blocks.add((start ^ ((1 << j) - 1)) // 256)
    for j in range(4):
        blocks.add((end ^ j) // 256)
blocks = sorted(blocks)
check("fifteen reserved DEREF groups", len(blocks) == 15, blocks)
reserved = [None] * DEREF_ROWS
for k, b in enumerate(blocks):
    for j in range(256):
        reserved[b * 256 + j] = ("group", k, j)
for i in range(256, 1280, 2):
    for j in range(2):
        assert reserved[i + j] is None
        reserved[i + j] = ("aux", (i - 256) // 2, j)
half = DEREF_ROWS // 2
in_half = [[b for b in blocks if (b * 256) // half == h] for h in (0, 1)]
check("half 0 holds complete reserved groups", in_half[0] == [0, 4095], in_half[0])
check("half 1 holds complete reserved groups", len(in_half[1]) == 13, in_half[1])
check("every reserved group is an aligned block of 256 inside one half",
      all((b * 256) // half == (b * 256 + 255) // half for b in blocks))

# ---------------------------------------------------------------- wide.rs Calls::interval and Reads::push
rows = []  # per DEREF row: tag
nxt = 0
before_after = []  # (pair index, column, before row, after row)


def push(tag):
    global nxt
    while reserved[nxt] is not None:
        rows.append(reserved[nxt])
        nxt += 1
    rows.append(tag)
    r = nxt
    nxt += 1
    return r


for j in range(M // 2):
    cols = swaps[j]
    if not cols:
        continue
    bs = []
    c = cols
    while c:
        col = (c & -c).bit_length() - 1
        c &= c - 1
        bs.append((col, push(("before", j, col))))
    for col, rb in bs:
        ra = push(("after", j, col))
        before_after.append((j, col, rb, ra))
last_order = nxt - 1
while nxt < DEREF_ROWS:
    rows.append(reserved[nxt] if reserved[nxt] is not None else ("filler",))
    nxt += 1
check("DEREF table has 2^21 rows", len(rows) == DEREF_ROWS)
n_filler = sum(1 for t in rows if t[0] == "filler")
check("fillers 922752 (section 40, Proposition 4.11)", n_filler == 922752, n_filler)
check("2 * 584768 order rows", len(before_after) == 584768)
check("no order row is reserved", all(reserved[rb] is None and reserved[ra] is None for _, _, rb, ra in before_after))
check("before row precedes after row", all(rb < ra for _, _, rb, ra in before_after))
lo = min(rb for _, _, rb, _ in before_after)
check("order rows lie in [1280, 2^21)", lo == 1280 and last_order < DEREF_ROWS, (lo, last_order))
per_half = [sum((rb < half) + (ra < half) for _, _, rb, ra in before_after),
            sum((rb >= half) + (ra >= half) for _, _, rb, ra in before_after)]
check("order rows per half 1047040, 122496", per_half == [1047040, 122496], per_half)
check("last order row 1173375", last_order == 1173375, last_order)
straddle = sum(1 for _, _, rb, ra in before_after if rb < half <= ra)
check("no pair has its two rows in different halves", straddle == 0)
gap = max(ra - rb for _, _, rb, ra in before_after)
check("the two rows of a pair are at most 271 apart", gap == 271, gap)
# every group's rows hold exactly the group's 256 reserved reads
check("each reserved group's 256 rows hold only its reads",
      all(rows[b * 256 + j] == ("group", k, j) for k, b in enumerate(blocks) for j in range(256)))

# ---------------------------------------------------------------- bus layout and stack, from the verifier itself
# argv[1]: output of deref_layout.rs (verifier's stack_offsets, tables(), stacked_placements);
# argv[2]: crates/verifier/src/layout.rs, for the opcode numbers and the flush order of DEREF and MUL.
import re
import sys

src = open(sys.argv[2]).read()
OP = {m.group(1): int(m.group(2)) for m in re.finditer(r"pub const OP_(\w+): usize = (\d+);", src)}
check("opcode numbers from layout.rs", [OP[t] for t in ("XOR", "MUL", "SET", "DEREF", "JUMP", "KECCAK")] == list(range(6)))


def flush_order(fn):
    body = src[src.index(f"fn {fn}("):]
    body = body[:body.index("\n}\n")]
    return re.findall(r"flushes\.(state_step|bytecode|memory_cols|memory)\((prod\(\w+, \w+|\w+)", body)


deref_order = flush_order("flushes_deref")
check("flushes_deref order: state, bytecode, pointer (fp,o1), target (ptr,o2), local (fp,o3)",
      deref_order == [("state_step", "pc"), ("bytecode", "pc"), ("memory_cols", "prod(fp, o1"),
                      ("memory", "prod(ptr, o2"), ("memory_cols", "prod(fp, o3")], deref_order)
arith_order = flush_order("flushes_arith")
check("flushes_arith order: state, bytecode, A (o_a), B (o_b), C (o_c)",
      arith_order == [("state_step", "pc"), ("bytecode", "pc"), ("memory_cols", "prod(fp, o_a"),
                      ("memory_cols", "prod(fp, o_b"), ("memory", "prod(fp, o_c")], arith_order)
bus, cols = [], {}
for line in open(sys.argv[1]):
    t = line.split()
    if t[0] == "DEPTH":
        depth = int(t[1])
    elif t[0] == "BUS":
        bus.append((int(t[1]), int(t[2]), int(t[4]), int(t[5])))
    elif t[0] == "STACK":
        clog, clanes = int(t[1]), int(t[2])
    elif t[0] == "COL":
        cols[(int(t[1]), t[2])] = (int(t[4]), int(t[5]))
check("push tree depth 29", depth == 29)
sector = lambda o: o // L
entry = {(tb, fl): ((o % L) >> 20, sector(o), sz) for tb, fl, sz, o in bus}
DE = OP["DEREF"]
deref_sector = entry[(DE, 0)][1]
check("the DEREF flushes lie in sector 17", deref_sector == 17 and all(entry[(DE, k)][1] == 17 for k in range(5)))
check("DEREF pointer flush is entries 4, 5 (Q_0, Q_1)", entry[(DE, 2)] == (4, 17, 21))
check("DEREF target flush is entries 6, 7 (T_0, T_1)", entry[(DE, 3)] == (6, 17, 21))
check("DEREF local flush is entries 8, 9 (H_0, H_1)", entry[(DE, 4)] == (8, 17, 21))
MU, XO = OP["MUL"], OP["XOR"]
check("MUL A, B, C are entries 12, 13, 14", [entry[(MU, k)] for k in (2, 3, 4)] == [(12, 17, 20), (13, 17, 20), (14, 17, 20)])
d_blocks = sorted((tb, fl) for (tb, fl), (e, sc, sz) in entry.items() if sc == 17 and e == 15)
check("entry 15 (D) holds exactly the XOR, SET, JUMP flushes and the framework state",
      {tb for tb, _ in d_blocks} == {-1, XO, OP["SET"], OP["JUMP"]} and (-1, 0) in d_blocks, d_blocks)
check("no KECCAK or memory block in sector 17",
      all(not (sc == 17 and tb in (OP["KECCAK"],)) for (tb, fl), (e, sc, sz) in entry.items()) and entry[(-1, 1)][1] == 0)
check("memory occupies sectors 0..7, KECCAK flushes sectors 9..16",
      entry[(-1, 1)][2] == 27 and {sc for (tb, fl), (e, sc, sz) in entry.items() if tb == OP["KECCAK"]} == set(range(9, 17)))
check("stack log 30, 61 lanes", (clog, clanes) == (30, 61))
lane = lambda o: o >> 24
DEREF_COLUMNS = [n for (tb, n) in cols if tb == DE]
deref = {c: (lane(cols[(DE, c)][1]), F(cols[(DE, c)][1] % L, M)) for c in DEREF_COLUMNS}
print("     DEREF columns (lane, offset in units of M):", {c: (l, str(o)) for c, (l, o) in deref.items()})
KE = OP["KECCAK"]
check("count column i at (200+i)M", all(cols[(KE, f"cnt_{i}")][1] == (200 + i) * M for i in range(30)))
lane57 = sorted((F(o % L, M), tb, n) for (tb, n), (sz, o) in cols.items() if lane(o) == 57)
print("     lane 57:", [(str(o), tb, n) for o, tb, n in lane57])
check("lane 57 holds KECCAK cnt_28, cnt_29, cnt_bc (hash-sector data) and DEREF pc, fp (public)",
      [n for _, _, n in lane57] == ["cnt_28", "cnt_29", "cnt_bc", "pc", "fp"])
check("ptr, v3_0, v3_1 in lane 58 at 2.5M, 3M, 3.5M",
      deref["ptr"] == (58, F(5, 2)) and deref["v3_0"] == (58, 3) and deref["v3_1"] == (58, F(7, 2)))
check("v3_2 in lane 59 at offset 0", deref["v3_2"] == (59, 0))
check("lane 58 lower half: o1, o2, o3, f_pc (public)",
      [c for c in DEREF_COLUMNS if deref[c][0] == 58 and deref[c][1] < 2] == ["o1", "o2", "o3", "f_pc"])
check("lane 59 below 2.5M: v3_2 and the four counts", [c for c in DEREF_COLUMNS if deref[c][0] == 59] ==
      ["v3_2", "cnt_ptr", "cnt_target", "cnt_local", "cnt_bc"])
mul_start = min(o for (tb, n), (sz, o) in cols.items() if tb == MU)
check("MUL columns start at lane 59 offset 2.5M", mul_start == 59 * L + 5 * M // 2)

def visible(c, ell):  # Lemma 2.4: entry at lane offset c is visible at x with floor(log2 x) = ell
    return c < 1 << (ell + 1)


# lane 58 upper half [2M, 4M): visible iff ell >= 23, for every entry
check("lane 58 upper half visible exactly at ell >= 23",
      all(visible(c, e) == (e >= 23) for c in (2 * M, 4 * M - 1) for e in range(17, 28)))
# masks of lane 58: v3_0, v3_1 of group 0 at 3M + j, 3.5M + j; disjoint bits so phi factors
check("phi_(3M + j) = phi_(3M) phi_j for j < 256 (disjoint bits)", all((3 * M) & j == 0 and (7 * M // 2) & j == 0 for j in range(256)))
# lane 59: v3_2 of group 0 rows 0..255 always visible (ell >= 17)
check("group 0 entries of v3_2 visible at every query", all(visible(j, 17) for j in range(256)))

# ---------------------------------------------------------------- memory.rs: reserved target and local blocks, graph groups
ALIGNED = M // 4 + M // 8
PRIVATE = M // 4 + 1024
tblocks = [ALIGNED + 256 * (3 + 2 * k) for k in range(15)]
lblocks = [t + 256 for t in tblocks]
check("target blocks are Uniform(3) blocks 3,5,..,31 of ALIGNED", [(t - ALIGNED) // 256 for t in tblocks] == list(range(3, 32, 2)))
check("local blocks are Computed blocks 4,6,..,32 of ALIGNED", [(t - ALIGNED) // 256 for t in lblocks] == list(range(4, 33, 2)))
check("all reserved target and local blocks aligned, in memory sector 0 quarter 0",
      all(b % 256 == 0 and b + 256 <= M for b in tblocks + lblocks))
check("ALIGNED region avoids the private child region", PRIVATE < ALIGNED and ALIGNED >= M // 4 and ALIGNED + 33 * 256 <= M // 2)

GROUPS = M // 1024


def groups():
    group = [None] * GROUPS
    for v in range(3):
        start = 0 if v == 0 else 1 << 20
        paths = set()
        for c in range(4):
            x = max(start, c * M)
            for j in range(10, 22, 2):
                base = x // (4 << j) * (4 << j)
                for i in range(4):
                    b = base + (i << j)
                    if b >= start:
                        paths.add(b)
        assert len(paths) <= 76
        rest = (i for i in range(start, L, 1024) if i not in paths and not (M // 4 <= i < M // 2))
        sites = iter(sorted(paths) + list(rest))
        for i in range(v, GROUPS, 3):
            group[i] = v * L + next(sites)
    return group


g = groups()
check("graph groups distinct", len(set(g)) == GROUPS)
quarters = {(b // L, (b % L) // M) for b in g}
check("every quarter of memory sectors 0, 1, 2 holds a graph group",
      quarters == {(v, c) for v in range(3) for c in range(4)})
overlap = lambda b, lo, hi: b < hi and lo < b + 1024
check("no graph group meets the child region or the ALIGNED blocks",
      all(not overlap(b, PRIVATE, ALIGNED) and not overlap(b, ALIGNED, ALIGNED + 33 * 256) for b in g))

# ---------------------------------------------------------------- the four shifted products of a reserved group
# per row: |E chi_1(F) chi_2(F+d) chi_3(F+u) chi_4(F+u+d)| <= 6 q^(-1/4) (section 30 Proposition 10.4), or
# <= (3 sqrt q + 4)/q (Weil, zero convention); Lemma 3.1 on (E*)^4 with 256 independent rows
for name, lg_row in [("6 q^(-1/4)", log2(6) - 48), ("(3 sqrt q + 4)/q", log2(3 * 2**96 + 4) - 192)]:
    lg_tv = -1 + 0.5 * (4 * 192 + 512 * lg_row)
    check(f"four-product distance per group with {name}", lg_tv < -11243, f"2^{lg_tv:.1f}")
lg_tv = -1 + 0.5 * (4 * 192 + 512 * (log2(6) - 48))
check("fifteen groups below 2^-11239", log2(15) + lg_tv < -11239, f"2^{log2(15) + lg_tv:.1f}")
shift_fail = F(2 + 2 * 15 * 256, q)
check("distinct-shift test failure (3842/q) below 2^-180", log2(shift_fail.numerator) - 192 < -180,
      f"2^{log2(shift_fail.numerator) - 192:.2f}")
# Lemma 35.8a: the result pair of the 64 copy rows, per row (sqrt q + 2)/q (Lemma 3.5(1), zero convention), and the
# addition pair of the 256 XOR rows, per row 6 q^(-1/4) + 2/q (Proposition 10.4's estimate, averaged over the second
# operand); Lemma 3.1 on (E*)^2: (1/2) q (per row)^n
lg_c = -1 + 192 + 64 * (log2(2**96 + 2) - 192)
check("result pair of the 64 copies within 2^-5952", lg_c < -5952, f"2^{lg_c:.1f}")
lg_d = -1 + 192 + 256 * log2(6 * 2**-48 + 2 * 2**-192)
check("addition pair of the 256 XOR rows within 2^-11434", lg_d < -11434, f"2^{lg_d:.1f}")
print("all checks passed")
