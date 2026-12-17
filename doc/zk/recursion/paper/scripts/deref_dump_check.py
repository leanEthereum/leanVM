"""Section 35: checks on the prototype's own program (cross-check of deref_targets.py and Lemma 35.3).

Input: the dump written by `wide::place` of a copy of the prototype with a private hook (env DEREF_DUMP), produced by
`DEREF_DUMP=dump.txt hint-wrapper --wide-layout 376` (hook: deref_dump_hook.py). Lines: one per instruction in program order
(`X a b c`, `M a b c`, `S o`, `D o1 o2 o3`, `J oc od of`, `K m0 m1 m2 m3 tail b8 cap out x0 x1 state`), then
`R start length kind` runs of `Memory::slots` (F free, C computed, P supplied, U<n> uniform), then
`O p0 p1 a0 a1` for `Advice::orders` (the 512 auxiliary pairs first, then the call-order pairs in program order).
Run: python3 -I deref_dump_check.py dump.txt
"""

import sys

M = 1 << 22
L = 4 * M
MEM = 3 * L
ALIGNED = M // 4 + M // 8
ZERO, ONE = 2, 4
HALF = M // 4  # DEREF rows per half


def check(name, cond, val=""):
    print(("ok  " if cond else "FAIL"), name, val)
    assert cond


ops = {"X": [], "M": [], "S": [], "D": [], "J": [], "K": []}
runs, orders = [], []
with open(sys.argv[1]) as f:
    for line in f:
        t = line.split()
        if t[0] == "R":
            runs.append((int(t[1]), int(t[2]), t[3]))
        elif t[0] == "O":
            orders.append(tuple(map(int, t[1:])))
        else:
            ops[t[0]].append(tuple(map(int, t[1:])))
check("rows per table", [len(ops[c]) for c in "XMSDJK"] == [131072, 1048576, 2048, 2097152, 8192, 4194304],
      [len(ops[c]) for c in "XMSDJK"])
check("585280 orders, the first 512 auxiliary", len(orders) == 585280)

KCODE = {"F": 0, "C": 1, "P": 2, "U1": 3, "U2": 4, "U3": 5}
kind = bytearray(MEM)
for s, n, k in runs:
    kind[s:s + n] = bytes([KCODE[k]]) * n
check("kind runs cover [0, 3L)", sum(n for _, n, _ in runs) == MEM)

# references of every cell by an instruction operand (saturating at 255)
refs = bytearray(MEM)
krefs = bytearray(MEM)


def ref(c, table=refs):
    assert 0 <= c < MEM, c
    if table[c] < 255:
        table[c] += 1


for a, b, c in ops["X"] + ops["M"]:
    ref(a), ref(b), ref(c)
for (o,) in ops["S"]:
    ref(o)
for oc, od, of in ops["J"]:
    ref(oc), ref(od), ref(of)
for o1, o2, o3 in ops["D"]:
    ref(o1), ref(o3)
for m0, m1, m2, m3, tail, b8, cap, out, x0, x1, state in ops["K"]:
    cells = [m0, m1, m2, m3, tail, tail + 1, tail + 2, tail + 3, b8, cap, cap + 1, cap + 2, cap + 3,
             x0, x0 + 1, x1, x1 + 1] + [out + i for i in range(13 if state else 2)]
    for c in cells:
        ref(c, krefs)
check("every DEREF has middle offset zero", all(o2 == 0 for _, o2, _ in ops["D"]))

# ---------------------------------------------------------------- the reserved groups, auxiliary pairs, fillers
blocks = {0}
for i in (0, 5, 40):
    start = M // 4 + i
    end = start ^ (M // 2 - 1)
    blocks |= {(start ^ ((1 << j) - 1)) // 256 for j in range(21)} | {(end ^ j) // 256 for j in range(4)}
blocks = sorted(blocks)
D = ops["D"]
ok = True
for k, b in enumerate(blocks):
    tau = ALIGNED + 256 * (3 + 2 * k)
    for j in range(256):
        o1, _, o3 = D[256 * b + j]
        ok &= o3 == tau + 256 + j and kind[o3] == KCODE["C"] and refs[o3] == 1 and kind[o1] == KCODE["P"]
        ok &= kind[tau + j] == KCODE["U3"] and refs[tau + j] == 0 and krefs[tau + j] == 0 and refs[o1] == 1
check("reserved rows: target U3 read only through its pointer, local C used once, pointer used once", ok)
fill = [r for r, (o1, _, o3) in enumerate(D) if o3 == ZERO]
check("922752 filler rows, all through one pointer", len(fill) == 922752 and len({D[r][0] for r in fill}) == 1)

row_of = {}
for r, (o1, _, _) in enumerate(D):
    if kind[o1] == KCODE["P"] and refs[o1] == 1:
        row_of[o1] = r


def outside_masks(c):
    v, off = divmod(c, L)
    return (not (v in (1, 2) and off < 1 << 20) and not 640 <= c < 768
            and not ALIGNED <= c < ALIGNED + 33 * 256)


ok = True
for k, (p0, p1, t0, t1) in enumerate(orders[:512]):
    r0, r1 = row_of[p0], row_of[p1]
    ok &= (r0, r1) == (256 + 2 * k, 257 + 2 * k)
    for t in (t0, t1):
        ok &= kind[t] == KCODE["P"] and refs[t] == 0 and krefs[t] == 0
    for r in (r0, r1):
        o3 = D[r][2]
        ok &= kind[o3] == KCODE["C"] and refs[o3] == 1 and krefs[o3] == 0 and outside_masks(o3)
    ok &= outside_masks(p0) and outside_masks(p1)
check("auxiliary pairs at rows 256+2k, 257+2k; zero targets touched only by them; pointers, locals used once", ok)

# ---------------------------------------------------------------- call-order pairs
ok, dist, per_half, straddle, last = True, 0, [0, 0], 0, 0
sectors = set()
for p0, p1, a0, a1 in orders[512:]:
    rb, ra = row_of[p0], row_of[p1]
    ok &= rb < ra and rb >= 1280
    dist, last = max(dist, ra - rb), max(last, ra)
    straddle += (rb // HALF) != (ra // HALF)
    per_half[rb // HALF] += 1
    per_half[ra // HALF] += 1
    for p, r in ((p0, rb), (p1, ra)):
        o3 = D[r][2]
        ok &= kind[o3] == KCODE["C"] and refs[o3] == 1 and krefs[o3] == 0 and outside_masks(o3)
        ok &= refs[p] == 1 and krefs[p] == 0 and outside_masks(p)
        sectors |= {p // L, o3 // L}
    for a in (a0, a1):  # a target: one KECCAK access, one DEREF read (through a pointer), nothing else
        ok &= krefs[a] == 1 and refs[a] == 0 and kind[a] in (KCODE["U1"], KCODE["U2"], KCODE["C"])
check("call-order pairs: pointers and locals used once and outside every mask, targets touched by one KECCAK only", ok)
check("pointer and local cells lie in memory sectors 0, 1, 2", sectors <= {0, 1, 2}, sorted(sectors))
check("order rows per half 1047040, 122496", per_half == [1047040, 122496], per_half)
check("last order row 1173375", last == 1173375, last)
check("no pair straddles the two halves", straddle == 0)
check("the two rows of a pair are at most 271 apart", dist == 271, dist)

# ---------------------------------------------------------------- multiplication: graph edges, copies, complete parents
U3 = KCODE["U3"]
Mul = ops["M"]
a_edge = [kind[a] == U3 and refs[a] == 1 and krefs[a] == 0 for a, b, c in Mul]
b_edge = [kind[b] == U3 and refs[b] == 1 and krefs[b] == 0 for a, b, c in Mul]
per_block_a = [sum(a_edge[256 * i:256 * i + 256]) for i in range(M // 4 // 256)]
per_block_b = [sum(b_edge[256 * i:256 * i + 256]) for i in range(M // 4 // 256)]
check("every 256-block of MUL rows has single-access uniform A reads", min(per_block_a) >= 15, min(per_block_a))
check("every 256-block of MUL rows has single-access uniform B reads", min(per_block_b) >= 15, min(per_block_b))
for s in (256, 1024, 4096, 16384, 65536, 262144):
    complete = all(any(a_edge[i:i + s]) and any(b_edge[i:i + s]) for i in range(0, M // 4, s))
    check(f"height {s}: every child of the A and B entries holds an edge (2 complete parents per side)", complete)
copies = [r for r, (a, b, c) in enumerate(Mul) if b == ONE and a_edge[r] and kind[c] == KCODE["C"] and refs[c] == 1
          and krefs[c] == 0]
check("64 copy rows MUL u ONE c, u and c single-access, u uniform", len(copies) == 64, (copies[:1], copies[-1:]))
quarters = {(x // L, (x % L) // M) for (a, b, c), ea, eb in zip(Mul, a_edge, b_edge) for x, e in ((a, ea), (b, eb)) if e}
check("multiplication edges reach every quarter of memory sectors 0, 1, 2",
      quarters >= {(v, c) for v in range(3) for c in range(4)}, sorted(quarters)[:3])

# ---------------------------------------------------------------- addition group
X = ops["X"]
ok = all(X[j] == (ALIGNED + j, ALIGNED + 256 + j, ALIGNED + 512 + j) for j in range(256))
ok &= all(kind[ALIGNED + j] == U3 and kind[ALIGNED + 256 + j] == U3 and kind[ALIGNED + 512 + j] == KCODE["C"]
          for j in range(256))
ok &= all(refs[ALIGNED + j + 256 * t] == 1 and krefs[ALIGNED + j + 256 * t] == 0 for j in range(256) for t in range(3))
check("addition group: XOR rows 0..255 on blocks 0, 1, 2 of ALIGNED, each cell used once", ok)
print("all checks passed")
