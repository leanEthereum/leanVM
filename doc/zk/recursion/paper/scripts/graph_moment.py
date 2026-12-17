"""Finite checks for paper/36-graph-moment.md (GAP 3a to 3c of section 34).

Everything here is recomputed by an implementation written for this section and then compared
with the notes' certificate (`compressed.py --cut`, which calls `shared.py`):

1. Embedding products over F2 (section 36, Lemma 3.1). The binary polynomials e_i of RMFE_EMBED, read
   from crates/verifier/src/keccak.rs, and their 120 products e_i e_k (i < k), as elements of
   F2[X] of degree at most 46: all nonzero; rank 31; the 36 products on the nine slots of
   PROTECTED (read from prototype/src/plan.rs) distinct, nonzero, of rank 24; removing one of
   the nine slots leaves rank at least 21, removing one of the sixteen at least 30.
2. Miss counts (Theorems 2.4 and 2.6). `threshold(n)`, the largest miss count over threshold graphs,
   equals the notes' `profiles(n)` for n = 9, 16, and, by the C helper graph_miss.c, the largest
   miss count over all graphs for every n <= 7 (8 with --eight) and every edge count. The bound
   `centre_matching(n, e, star)` equals the notes' `miss_bound` on all inputs used, and bounds the
   largest miss count of non-star graphs exhaustively for n <= 7 (8) and on sampled graphs for
   n = 9 and 16.
3. Label prices (Theorem 3.4). The configuration prices equal the notes'; at every index
   i <= 96 the number of descriptions is at most 2^(64 i + 5), counted exactly.
4. Hit table (Theorem 3.7). An independent `hit_tables` equals the notes' `hits` entry by entry.
5. Integer rows (Theorem 4.3). An independent `min_weight_tables` (a dynamic program over
   multiplicities) equals the notes' `min_weights` for the three tables; each row of `graphRows`
   in GraphTable.lean is implied by them, entry by entry over its price interval; the means of
   `score` equal `signNumerator` of the normalized weights.

Run from this directory: python3 -I graph_moment.py [--eight]
"""

import os
import re
import subprocess
import sys
from fractions import Fraction as F
from itertools import combinations
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
NOTES = os.path.normpath(os.path.join(HERE, "..", ".."))
ROOT = os.path.normpath(os.path.join(NOTES, "..", "..", ".."))
KECCAK = os.path.join(ROOT, "crates", "verifier", "src", "keccak.rs")
PLAN = os.path.join(NOTES, "prototype", "src", "plan.rs")
TABLE = os.path.join(ROOT, "formal", "Proofs", "lean_vm", "LeanVM", "Privacy", "GraphTable.lean")
HELPER = os.environ.get("GRAPH_MISS", os.path.join(HERE, "graph_miss"))
sys.path.insert(0, NOTES)


def check(name, cond, val=""):
    print(("ok  " if cond else "FAIL"), name, val)
    assert cond


class Stop(Exception):
    pass


def run_compressed():
    """Execute compressed.py --cut and keep its globals (it exits after the product count)."""
    path = os.path.join(NOTES, "compressed.py")
    argv, exit_ = sys.argv, sys.exit
    sys.argv = ["compressed.py", "--cut"]

    def stop(code=0):
        raise Stop(code)

    sys.exit = stop
    g = {"__name__": "compressed", "__file__": path}
    try:
        exec(compile(open(path).read(), path, "exec"), g)
    except Stop:
        pass
    finally:
        sys.argv, sys.exit = argv, exit_
    return g


# ------------------------------------------------------------------ 1. embedding products over F2
def read_embedding():
    text = open(KECCAK).read()
    body = text[text.index("pub const RMFE_EMBED"):]
    body = body[body.index("[", body.index("=")) + 1:body.index("];")]
    return [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", body)]


def read_protected():
    text = open(PLAN).read()
    m = re.search(r"const PROTECTED: \[usize; 9\] = \[([0-9, ]+)\]", text)
    return tuple(int(x) for x in m.group(1).split(","))


def clmul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        b >>= 1
    return c


def f2_rank(vectors):
    basis = []
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


embed = read_embedding()
protected = read_protected()
check("sixteen embedding polynomials of degree at most 23", len(embed) == 16 and max(embed) < 2**24)
check("PROTECTED is the slot set of the notes", protected == (2, 3, 5, 7, 8, 10, 11, 13, 14), protected)
prod = {(i, k): clmul(embed[i], embed[k]) for i, k in combinations(range(16), 2)}
check("the 120 products are nonzero, degree at most 46",
      all(0 < v < 2**47 for v in prod.values()))
check("the 120 products span 31 dimensions over F2", f2_rank(prod.values()) == 31)
restricted = [prod[i, k] for i, k in combinations(protected, 2)]
check("the 36 restricted products are distinct and nonzero",
      len(set(restricted)) == 36 and all(restricted))
check("the 36 restricted products span 24 dimensions", f2_rank(restricted) == 24)
rest_del = {c: f2_rank(prod[i, k] for i, k in combinations([j for j in protected if j != c], 2))
            for c in protected}
full_del = {c: f2_rank(prod[i, k] for i, k in combinations([j for j in range(16) if j != c], 2))
            for c in range(16)}
check("deleting one restricted slot leaves rank at least 21", min(rest_del.values()) == 21, rest_del)
check("deleting one of sixteen slots leaves rank at least 30", min(full_del.values()) == 30, full_del)
dups = len(prod) - len(set(prod.values()))
print("     coinciding full products:", dups)


# ------------------------------------------------------------------ 2. miss counts
def threshold(n):
    """Largest number of missing colorings over threshold graphs on n vertices, by edge count."""
    best = {0: 1}
    for j in range(1, n + 1):
        new = {}
        for e, c in best.items():
            new[e] = max(new.get(e, 0), 4 * c)                      # isolated vertex j
            new[e + j - 1] = max(new.get(e + j - 1, 0), c + 3 * 2**(j - 1))  # vertex j joined to all
        best = new
    m = n * (n - 1) // 2
    assert sorted(best) == list(range(m + 1))
    return [best[e] for e in range(m + 1)]


def centre_matching(n, e, star, table):
    """Upper bound on the miss probability of a graph on n vertices with e edges (Theorem 2.6)."""
    a = [F(c, 4**n) for c in table]
    if star or e == 0:
        return a[e]
    best = F(0)
    for d in range(1, min(n, e)):
        centre = a[e - d] / 4 + F(3, 4) * F(1, 2**d) * a[max(0, e - d * d)]
        matching = F(5, 8)**(-(-e // (2 * d - 1)))
        best = max(best, min(centre, matching))
    return min(a[e], best)


g = run_compressed()
miss, miss_bound = g["miss"], g["miss_bound"]
tables = {n: threshold(n) for n in (9, 16)}
for n in (9, 16):
    check(f"threshold({n}) equals profiles({n})", [F(c, 4**n) for c in tables[n]] == miss[n])
    check(f"threshold({n}) is nonincreasing", all(x >= y for x, y in zip(tables[n], tables[n][1:])))
    check(f"complete graph on {n}: 3*2^n - 2 misses", tables[n][-1] == 3 * 2**n - 2)

for n, e_max in ((9, 36), (16, 120)):
    ok = True
    for e in range(e_max + 1):
        for star in g["stars"](n, e):
            if not star and e < 2:
                continue
            ok &= centre_matching(n, e, star, tables[n]) == miss_bound(n, e, star)
    check(f"centre_matching({n}, .) equals miss_bound({n}, .)", ok)

if os.path.exists(HELPER):
    top = 9 if "--eight" in sys.argv else 8
    for n in range(2, top):
        out = subprocess.run([HELPER, "all", str(n)], capture_output=True, text=True, check=True).stdout
        rows = [tuple(map(int, line.split())) for line in out.strip().splitlines()]
        t = threshold(n)
        check(f"n = {n}: the threshold maxima are the maxima over all graphs",
              [r[1] for r in rows] == t)
        bound_ok = all(r[2] <= centre_matching(n, r[0], False, t) * 4**n
                       for r in rows if r[0] >= 2)
        check(f"n = {n}: centre_matching bounds every non-star graph", bound_ok)
    for n, k, seed in ((9, 20000, 1), (16, 400, 2)):
        out = subprocess.run([HELPER, "sample", str(n), str(k), str(seed)],
                             capture_output=True, text=True, check=True).stdout
        rows = [tuple(map(int, line.split())) for line in out.strip().splitlines()]
        bad = [r for r in rows if F(r[2], 4**n) > centre_matching(n, r[0], bool(r[1]), tables[n])]
        check(f"n = {n}: {k} sampled graphs within miss_bound", not bad,
              f"edge counts {min(r[0] for r in rows)}..{max(r[0] for r in rows)}")
else:
    print("skip exhaustive checks: build graph_miss.c (cc -O2 -fopenmp -o graph_miss graph_miss.c)")


# ------------------------------------------------------------------ 3. label prices
def clog(x):
    """Smallest c with x <= 2^c, for x >= 1."""
    return (x - 1).bit_length()


def support(n, e):
    """Bits for a support of at most e among n edges and its entries in E."""
    return 192 * e + clog(sum(comb(n, i) for i in range(e + 1)))


def zeros(e):
    return (36 - e).bit_length()


def method_costs(e, f, x, y):
    """Costs of the methods applicable to a parity map with restricted e, full f edges."""
    r = zeros(e)
    costs = {"full": 31 * 192, "lift": 7 * 192 + support(36, e),
             "zeros": (31 - r) * 192 + clog(comb(36, r)), "all": support(120, f)}
    if x:
        costs["rstar"] = 10 * 192 + 4
    if y:
        costs["fstar"] = 192 + 4
    return costs


def star_flags(n, e):
    if e == 0 or e >= n:
        return [False]
    return [True] if e == 1 else [False, True]


def configs():
    for e in range(37):
        for f in range(e, 121):
            for x in star_flags(9, e):
                for y in star_flags(16, f):
                    if y and e and not x:
                        continue
                    yield e, f, x, y


ok = True
for e, f, x, y in configs():
    mine = min(method_costs(e, f, x, y).values())
    notes = min(g["core_cost"](e) - 192, g["small"](120, f))
    if x:
        notes = min(notes, 10 * 192 + 4)
    if y:
        notes = min(notes, 192 + 4)
    ok &= mine == notes and (mine == 0) == (f == 0)
check("configuration prices equal the notes' (and vanish exactly on the zero graph)", ok)

# Descriptions per family and parameter: (cost, exact number of descriptions).
families = [(31 * 192, 2**(31 * 192))]
families += [(7 * 192 + support(36, e), sum(comb(36, j) << (192 * j) for j in range(e + 1)) << (7 * 192))
             for e in range(37)]
families += [((31 - r) * 192 + clog(comb(36, r)), comb(36, r) << (192 * (31 - r))) for r in range(7)]
families += [(support(120, f), sum(comb(120, j) << (192 * j) for j in range(f + 1))) for f in range(121)]
families += [(10 * 192 + 4, 9 << (10 * 192)), (192 + 4, 16 << 192)]
check("every description count is at most two to its cost", all(n <= 2**c for c, n in families))
check("every configuration price with its endpoint is at most 96 * 64",
      max(min(method_costs(*c).values()) for c in configs()) + 192 <= 96 * 64)
# Descriptions of index above 96 are left out of the code set: none is ever needed.
per_index = [0] * 97
for cost, n in families:
    for extra, mult in ((0, 1), (192, 2**192 - 1)):        # endpoint coefficient zero or not
        i = -(-(cost + extra) // 64)
        if i <= 96:
            per_index[i] += 2 * n * mult                   # two parities
check("LabelPrices: at most 2^(64 i + 5) descriptions at index i",
      all(per_index[i] <= 2**(64 * i + 5) for i in range(97)),
      "largest log2 excess " + str(max((per_index[i].bit_length() - 1 - 64 * i) for i in range(97) if per_index[i])))


# ------------------------------------------------------------------ 4. hit tables
SCALE, UNIT, TOP = 2**20, 64, 96


def hit_tables():
    low = [SCALE] * (TOP + 1)
    full = [SCALE] * (TOP + 1)
    low[0] = full[0] = 0
    for e, f, x, y in configs():
        price = min(method_costs(e, f, x, y).values())
        for nonzero in (False, True):
            i = -(-(price + 192 * nonzero) // UNIT)
            for table, n, k, star in ((low, 9, e, x), (full, 16, f, y)):
                h = 1 - centre_matching(n, k, star, tables[n])
                if nonzero:
                    h = max(h, (1 - F(tables[n][-1], 4**n)) / 2)
                table[i] = min(table[i], int(SCALE * h))
    for table in (low, full):
        for i in reversed(range(TOP)):
            table[i] = min(table[i], table[i + 1])
    return low, full


shared = sys.modules.get("shared")
if shared is None:
    import shared
low, full = hit_tables()
nlow, nfull = shared.hits(miss, miss_bound, g["core_cost"], g["small"], g["stars"])
check("hit tables equal the notes' hits entry by entry", (low, full) == (nlow, nfull))
check("hit tables are nondecreasing in the index", all(t[i] <= t[i + 1] for t in (low, full) for i in range(TOP)))
print("     restricted table at 1, 3, 10, 30, 96:", [low[i] for i in (1, 3, 10, 30, 96)])
print("     full table at 1, 3, 10, 30, 96:      ", [full[i] for i in (1, 3, 10, 30, 96)])


# ------------------------------------------------------------------ 5. integer rows
def min_weight_tables(table, vals):
    """Least sum of increments times hit bounds over twelve indices in nonincreasing order, per total.

    Indices are taken value by value from 96 down to 0 with multiplicities, so this is a different
    recursion from the notes' `min_weights`."""
    inf = 1 << 62
    width = 12 * TOP + 1
    best = [[inf] * width for _ in range(13)]   # best[k][s]: k positions filled, total s
    best[0][0] = 0
    for v in range(TOP, -1, -1):
        new = [row[:] for row in best]
        for k in range(13):
            for s in range(width):
                c = best[k][s]
                if c >= inf:
                    continue
                for m in range(1, 13 - k):
                    t = s + m * v
                    if t >= width:
                        break
                    cost = c + table[v] * (vals[k + m] - vals[k])
                    if cost < new[k + m][t]:
                        new[k + m][t] = cost
        best = new
    assert max(best[12]) < inf
    return [x // SCALE for x in best[12]]


env15, env16 = shared.envelope(15), shared.envelope(16)
wide = min_weight_tables(low, env16)
first = min_weight_tables(low, env15)
second = min_weight_tables(full, env15)
check("min_weight_tables equals the notes' min_weights (three tables)",
      wide == shared.min_weights(low, env16) and first == shared.min_weights(low, env15)
      and second == shared.min_weights(full, env15))


def sign_numerator(a):
    return 2**24 - 511 * a


ok = True
for t in range(1, 12 * TOP + 1):
    for w, n, a in ((wide[t], 16, wide[t]), (first[t], 15, 2 * first[t]), (second[t], 15, 2 * second[t])):
        size = 1 << n
        mean = 2**24 - 2**24 * 2 * w * 511 // (512 * size)
        ok &= mean == sign_numerator(a) > 0
check("score's rounded mean is signNumerator of w (length 2^16) and of 2w (length 2^15)", ok)

text = open(TABLE).read()
body = text[text.index("def graphRows"):text.index("def signNumerator")]
rows = [tuple(map(int, m)) for m in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+), (\d+)⟩", body)]
check("graphRows parsed: 33 rows covering 1..1152 without gaps",
      len(rows) == 33 and rows[0][0] == 1 and rows[-1][1] == 1152
      and all(a[1] + 1 == b[0] for a, b in zip(rows, rows[1:])))
print("     lo    hi | Lean first second | wide  2*first 2*second (minima over the interval) | form")
ok = True
for lo, hi, f1, f2, saving in rows:
    ts = range(lo, hi + 1)
    mw = min(wide[t] for t in ts)
    m1 = min(2 * first[t] for t in ts)
    m2 = min(2 * second[t] for t in ts)
    whole = f1 == f2 and mw >= f1
    split = m1 >= f1 and m2 >= f2
    form = "whole" if whole else "split" if split else "NONE"
    ok &= whole or split
    print(f"  {lo:5d} {hi:5d} | {f1:6d} {f2:6d}     | {mw:5d} {m1:6d} {m2:6d}"
          f"{'':38s}| {form}{' (also split)' if whole and split else ''}")
check("every row of graphRows is implied by the certificate's minimum weights", ok)
tight = [(lo, hi) for lo, hi, f1, f2, _ in rows
         if (f1 == f2 and min(wide[t] for t in range(lo, hi + 1)) == f1)
         or (min(2 * first[t] for t in range(lo, hi + 1)) == f1
             and min(2 * second[t] for t in range(lo, hi + 1)) == f2)]
print("     rows equal to the derived minima:", len(tight), "of", len(rows))
print("all checks passed")
