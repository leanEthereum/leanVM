"""Checks for paper/31-unused-memory.md.

Run with `python3 -I unused_memory.py` (pure Python, no dependencies). Part A
recomputes every constant of section 31 by exact enumeration over child types,
in base-two logarithms with explicit margins. Part B draws random challenges in
the real fields K = GF(2^64), E = K[Y]/(Y^3+Y+1) and checks the algebraic
conditions of section 31 that are public tests (a pass at one point shows the
polynomial is nonzero). Part B also recomputes the lane-sumcheck coefficients by
brute force over the 64 lanes, independently of the closed forms of the text,
and compares them with the closed forms behind the tests M7, M8 and M10.
Part C checks the degree bound of every cleared test polynomial of Definition
31.26 along a random line. Part D adds the failure probabilities of T_mem
(Proposition 31.29) and compares the total with section 30's allowance.
A nonzero value at one point proves a polynomial nonzero; only with the degree
bound does it give a failure probability (Lemma 3.4 of section 30).
"""

from itertools import product, combinations
from math import comb, log2, lgamma, log
import random
import sys

Q = 192.0  # log2 q
out = []


def check(name, ok, detail=""):
    out.append((name, ok, detail))
    print(("ok  " if ok else "FAIL") + f" {name} {detail}")
    if not ok:
        sys.exit(1)


def lsum(xs):
    """log2 of a sum of numbers given by their log2."""
    m = max(xs)
    return m + log2(sum(2 ** (x - m) for x in xs))


# ---------------------------------------------------------------- Part A
# Local bounds (Lemma 31.3.3): zero quartic test, per sector-pair, B(a) <=
# (8/q)^min(a,2). Nonzero quartic test: 32/q if a <= 1, 2 q^-1.5 if a >= 2.
LB = 3.0  # log2 8

# Child types for a block of n sectors. Each entry: (name, log2 count,
# active set or None when unknown, minimum number of active sectors).


def types_zero(n):
    t = [("Z", 0.0, frozenset(), 0), ("F", 2 * Q, frozenset(range(n)), n)]
    for v in range(n):
        t.append((f"O{v}", Q, frozenset(range(n)) - {v}, n - 1))
    return t


def types_res(n, xmin):
    """Child with nonzero residual: exceptional (<= C(n,2) choices, >= xmin
    active, positions unknown), one-zero, full."""
    t = [("X", log2(comb(n, 2)), None, xmin), ("F", 2 * Q, frozenset(range(n)), n)]
    for v in range(n):
        t.append((f"O{v}", Q, frozenset(range(n)) - {v}, n - 1))
    return t


def exponent(children, n):
    """Lower bound on E = sum_v min(a_v, 2). Exact when every active set is
    known; otherwise the sum of the two largest minimum activities."""
    if all(c[2] is not None for c in children):
        a = [sum(1 for c in children if v in c[2]) for v in range(n)]
        return sum(min(x, 2) for x in a)
    m = sorted((c[3] for c in children), reverse=True)
    return m[0] + m[1]


def block_sum(per_child, n, include):
    """log2 of sum over child type assignments (filtered by include) of
    count * (8/q)^E."""
    terms = []
    for ch in product(*per_child):
        if not include(ch):
            continue
        e = exponent(ch, n)
        terms.append(sum(c[1] for c in ch) + e * (LB - Q))
    return lsum(terms)


# N7, N5: untwisted block sums minus the zero choice.
N7 = block_sum([types_zero(7)] * 4, 7, lambda ch: any(c[0] != "Z" for c in ch))
N5 = block_sum([types_zero(5)] * 4, 5, lambda ch: any(c[0] != "Z" for c in ch))
check("N7 - 1 <= 2^32 q^-5", N7 <= 32 - 5 * Q, f"2^{N7 + 5*Q:.2f} q^-5")
check("N5 - 1 <= 2^31 q^-2", N5 <= 31 - 2 * Q, f"2^{N5 + 2*Q:.2f} q^-2")

# f: failing block (some child has nonzero residual, exceptional >= 1 active).
f_terms = []
for k in range(1, 5):  # number of children with nonzero residual
    per = [types_res(7, 1)] * k + [types_zero(7)] * (4 - k)
    f_terms.append(log2(comb(4, k)) + block_sum(per, 7, lambda ch: True))
F = lsum(f_terms)
check("failing block f <= 2^10/q", F <= 10 - Q, f"2^{F + Q:.2f}/q")

# f0: block 0 with nonzero pi residual: children 0 and 1 nonzero residual with
# every choice >= 2 active, children 2 and 3 zero residual.
F0 = block_sum([types_res(7, 2)] * 2 + [types_zero(7)] * 2, 7, lambda ch: True)
check("block-0 residual f0 <= 2^22 q^-4", F0 <= 22 - 4 * Q, f"2^{F0 + 4*Q:.2f} q^-4")

# Nonzero quartic on a prefix block, any twist: children L (<= 22 choices,
# activity >= 0 unknown), O, F. Per sector 32/q if a<=1, 2q^-1.5 if a>=2;
# n2 >= |A1|+|A2|-7 for the two largest.
def types_any(n):
    t = [("L", log2(1 + comb(n, 2)), None, 0), ("F", 2 * Q, None, n)]
    t.append(("O", Q + log2(n), None, n - 1))
    return t


mu_terms = []
for ch in product(*([types_any(7)] * 4)):
    m = sorted((c[3] for c in ch), reverse=True)
    n2 = max(0, m[0] + m[1] - 7)
    lt = sum(c[1] for c in ch) + (7 - n2) * (5 - Q) + n2 * (1 - 1.5 * Q)
    mu_terms.append(lt)
MU = lsum(mu_terms)
check("prefix block with quartic test <= 2^12 q^-2.5", MU <= 12 - 2.5 * Q, f"2^{MU + 2.5*Q:.2f} q^-2.5")

# C_ord: block 0 for the leaf guess, some child among 1..3 ordinary. Children:
# L (<= 21 choices, activity >= 0), O (7q, 6), F (q^2, 7); child 0 any.
def types_guess(n):
    return [("L", log2(comb(n, 2)), None, 0), ("O", Q + log2(n), None, n - 1), ("F", 2 * Q, None, n)]


cord = []
for ch in product(*([types_guess(7)] * 4)):
    if all(c[0] == "L" for c in ch[1:]):
        continue
    m = sorted((c[3] for c in ch), reverse=True)
    cord.append(sum(c[1] for c in ch) + (m[0] + m[1]) * (LB - Q))
CORD = lsum(cord)
check("C_ord <= 2^37 q^-5", CORD <= 37 - 5 * Q, f"2^{CORD + 5*Q:.2f} q^-5")
# Exceptional children 1..3 (<= 21^3) and child 0 averaged over theta:
# q^2 (9/q)^7 per choice of the three.
EXC = 3 * log2(21) + 2 * Q + 7 * (log2(9) - Q)
B0 = lsum([CORD, EXC])
check("E_theta S_0 <= 2^38 q^-5", B0 <= 38 - 5 * Q, f"2^{B0 + 5*Q:.2f} q^-5")

# ---- Fold 1, Proposition 31.4 (Phi_1).
blocks7, blocks5 = 2**17, 2**21 - 2**17
# prod (1 + x_b) - 1 <= 2 sum x_b while sum x_b < 1/2
excess_N = 1 + lsum([log2(blocks7) + N7, log2(blocks5) + N5])
check("prod N_b - 1 <= 2^52 q^-2", excess_N <= 52 - 2 * Q, f"2^{excess_N + 2*Q:.2f} q^-2")
# Lines (log2 of count, runs).
lines = {"line 1": (357 * Q, 1023), "line 2": ((57 + 5 * 40 + 15) * Q, 511), "line 3": ((57 + 5 * 14 + 15) * Q, 255)}
for name, (cnt, runs) in lines.items():
    v = cnt + runs * F
    check(f"fold-1 {name} < 2^-10000", v < -10000, f"2^{v:.0f}")
rest_pi = 2 * Q + F0  # |R| <= q^2 times f0
mu_part = 360 * Q + blocks7 * MU
check("quartic terms negligible", mu_part < -10000, f"2^{mu_part:.0f}")
Phi1 = lsum([excess_N, rest_pi + 1])  # factor 2 covers prod N on the pi term
check("Phi_1 <= 2^53 q^-2", Phi1 <= 53 - 2 * Q, f"2^{Phi1 + 2*Q:.2f} q^-2")
TV1 = -1 + Phi1 / 2
check("fold-1 distance <= 2^-165", TV1 <= -165, f"2^{TV1:.2f}")

# ---- Fold 2 (Phi_2): classes failing queries or z: q^72 (8/q)^127; pi-only
# classes q (8/q)^10; quartic at fold 2 negligible.
fq = 72 * Q + 127 * (LB - Q)
fpi = Q + 10 * (LB - Q)
Phi2 = lsum([fq, fpi])
check("Phi_2 <= 2^31 q^-9", Phi2 <= 31 - 9 * Q, f"2^{Phi2 + 9*Q:.2f} q^-9")

# ---- Bus folds and zeros (Lemma 31.8, Proposition 31.4 total).
leaves = 7 * 2**20 + 5 * (2**24 - 2**20)
zeros = log2(2 * leaves) - Q + 1  # leaves, folded entries at every fold and size (geometric)
pairs = log2(2 * leaves / 8 * 4 / 3) - Q  # pair replacements over all folds and sizes, 1/(2q) each, doubled
total = lsum([zeros, pairs, TV1, -1 + Phi2 / 2, 12 - Q])  # 2^12/q covers endpoints, F_s, Q_j
check("H0 -> H1 total < 2^-160", total < -160, f"2^{total:.2f}")

# ---------------------------------------------------- Proposition 31.10 (guess)
# E_theta a_theta <= q^-5 (1+Phi_1) + 2 q^2 E_theta S_0 + tails.
Ea = lsum([-5 * Q + 0.01, 1 + 2 * Q + B0])
check("E_theta a_theta <= 2^40 q^-3", Ea <= 40 - 3 * Q, f"2^{Ea + 3*Q:.2f} q^-3")
guess = Ea / 2
check("guess bound <= 2^-250 given at most 64 degenerate blocks", guess <= -250, f"2^{guess:.2f}")
# Degenerate blocks: per prefix block 7*8 leaves + 7*4 first-fold entries,
# each zero with probability 1/q.
pblk = log2(84) - Q
nblk = 17
# Pr[|D| >= 65] <= C(2^17, 65) pblk^65 <= (2^17 pblk)^65 / 65!
lfact = lgamma(66) / log(2)
tail = 65 * (nblk + pblk) - lfact
check("Pr[more than 64 degenerate prefix blocks] < 2^-10000", tail < -10000, f"2^{tail:.0f}")
# Runs lost: 64 at most, so line 3 keeps 191 runs and the others more.
for name, (cnt, runs) in lines.items():
    v = cnt + (runs - 64) * F
    check(f"guess {name} with 64 lost runs < 2^-1000", v < -1000, f"2^{v:.0f}")
check("y >= 2^17 failing theta: q^2 f^191 tiny", 2 * Q + 191 * F < -10000, "")
omega0 = log2(84) - Q + 1e-9
check("Pr[Omega_0] = 84/q < 2^-185", omega0 < -185, f"2^{omega0:.2f}")
native = lsum([omega0, 58 + 28 + max(guess, tail)])
check("native guessing total < 2^-180", native < -180, f"2^{native:.2f}")
omega_full = log2(1.5 * leaves) - Q
print(f"info: a global zero event over all passive leaves and first-fold entries would be 2^{omega_full:.2f}")

# ---------------------------------------------------------------- Part B
POLY = (1 << 64) | 0b11011
M64 = (1 << 64) - 1


def kmul(a, b):
    """Product in K: carry-less multiplication with 4-bit windows, then reduction by x^64 = x^4+x^3+x+1."""
    t = [0] * 16
    t[1] = a
    for i in range(2, 16):
        t[i] = t[i >> 1] << 1 if i % 2 == 0 else t[i - 1] ^ a
    r = 0
    for shift in range(60, -1, -4):
        r = (r << 4) ^ t[(b >> shift) & 15]
    hi = r >> 64
    r = (r & M64) ^ hi ^ (hi << 1) ^ (hi << 3) ^ (hi << 4)
    hi = r >> 64
    return (r & M64) ^ hi ^ (hi << 1) ^ (hi << 3) ^ (hi << 4)


def kinv(a):
    """Inverse in K by the extended Euclidean algorithm in GF(2)[x]."""
    assert a
    u, v, g1, g2 = a, POLY, 1, 0
    while u != 1:
        j = u.bit_length() - v.bit_length()
        if j < 0:
            u, v, g1, g2, j = v, u, g2, g1, -j
        u ^= v << j
        g1 ^= g2 << j
    return g1


def emul(x, y):
    a0, a1, a2 = x
    b0, b1, b2 = y
    c = [0] * 5
    for i, ai in enumerate(x):
        for j, bj in enumerate(y):
            c[i + j] ^= kmul(ai, bj)
    # Y^3 = Y + 1, Y^4 = Y^2 + Y
    c0, c1, c2, c3, c4 = c
    return (c0 ^ c3, c1 ^ c3 ^ c4, c2 ^ c4)


def eadd(x, y):
    return (x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2])


ZERO, ONE = (0, 0, 0), (1, 0, 0)


def epow(x, n):
    r = ONE
    while n:
        if n & 1:
            r = emul(r, x)
        x = emul(x, x)
        n >>= 1
    return r


def conj(x):
    return (x[0], x[2], x[1] ^ x[2])


def einv(x):
    """x^-1 = x^(1) x^(2) / N(x), the norm N(x) = x x^(1) x^(2) lying in K."""
    assert x != ZERO
    x1 = conj(x)
    x2 = conj(x1)
    y = emul(x1, x2)
    n = emul(x, y)
    assert n[1] == 0 and n[2] == 0
    m = kinv(n[0])
    return (kmul(y[0], m), kmul(y[1], m), kmul(y[2], m))


def conjn(x, n):
    for _ in range(n % 3):
        x = conj(x)
    return x


def rnd():
    return (random.getrandbits(64), random.getrandbits(64), random.getrandbits(64))


def rank(rows):
    m = [list(r) for r in rows]
    if not m:
        return 0
    ncol = len(m[0])
    r = 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(m)) if m[i][c] != ZERO), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = einv(m[r][c])
        m[r] = [emul(inv, x) for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != ZERO:
                f = m[i][c]
                m[i] = [eadd(x, emul(f, y)) for x, y in zip(m[i], m[r])]
        r += 1
        if r == len(m):
            break
    return r


def solve(a_rows, b):
    """Solve sum_j x_j a_rows[j] = b (vectors), return x or None."""
    n = len(a_rows)
    L = len(b)
    # columns = unknowns; rows = coordinates
    m = [[a_rows[j][i] for j in range(n)] + [b[i]] for i in range(L)]
    r, pivcols = 0, []
    for c in range(n):
        piv = next((i for i in range(r, L) if m[i][c] != ZERO), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = einv(m[r][c])
        m[r] = [emul(inv, x) for x in m[r]]
        for i in range(L):
            if i != r and m[i][c] != ZERO:
                f = m[i][c]
                m[i] = [eadd(x, emul(f, y)) for x, y in zip(m[i], m[r])]
        pivcols.append(c)
        r += 1
    for i in range(r, L):
        if m[i][n] != ZERO:
            return None
    x = [ZERO] * n
    for i, c in enumerate(pivcols):
        x[c] = m[i][n]
    return x


def eqw(point, idx):
    r = ONE
    for j, p in enumerate(point):
        r = emul(r, p if (idx >> j) & 1 else eadd(ONE, p))
    return r


def kernel(rows_as_functionals, n):
    """Kernel of the map gamma -> (sum_k gamma_k f_k[i])_i, f_k = rows."""
    # matrix with rows = equations i, cols = k
    L = len(rows_as_functionals[0])
    m = [[rows_as_functionals[k][i] for k in range(n)] for i in range(L)]
    r, piv = 0, []
    for c in range(n):
        p = next((i for i in range(r, L) if m[i][c] != ZERO), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        inv = einv(m[r][c])
        m[r] = [emul(inv, x) for x in m[r]]
        for i in range(L):
            if i != r and m[i][c] != ZERO:
                f = m[i][c]
                m[i] = [eadd(x, emul(f, y)) for x, y in zip(m[i], m[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for fc in free:
        v = [ZERO] * n
        v[fc] = ONE
        for i, c in enumerate(piv):
            v[c] = m[i][fc]
        basis.append(v)
    return basis


def fold(arr, t):
    return [eadd(arr[2 * m], emul(t, eadd(arr[2 * m], arr[2 * m + 1]))) for m in range(len(arr) // 2)]


def coefficients(W, t, j, zero_bit):
    """Coefficient of stack lane l in Q_j (zero_bit False) or P_j (True)."""
    Wj = W
    for i in range(j):
        Wj = fold(Wj, t[i])
    co = []
    for l in range(64):
        if zero_bit and (l >> j) & 1:
            co.append(ZERO)
            continue
        co.append(emul(Wj[l >> j], eqw(t[:j], l & ((1 << j) - 1))))
    return co


def kE(x):
    return (x, 0, 0)


def det(rows):
    """Determinant over E (characteristic two, so no signs), by elimination."""
    m = [list(r) for r in rows]
    n = len(m)
    d = ONE
    for c in range(n):
        piv = next((i for i in range(c, n) if m[i][c] != ZERO), None)
        if piv is None:
            return ZERO
        m[c], m[piv] = m[piv], m[c]
        d = emul(d, m[c][c])
        inv = einv(m[c][c])
        for i in range(c + 1, n):
            if m[i][c] != ZERO:
                f = emul(m[i][c], inv)
                m[i] = [eadd(x, emul(f, y)) for x, y in zip(m[i], m[c])]
    return d


def eprod(xs):
    r = ONE
    for x in xs:
        r = emul(r, x)
    return r


def adjugate3(a):
    """adj with a . adj = det(a) I (characteristic two: cofactors without signs)."""
    def minor(i, j):
        rr = [r for k, r in enumerate(a) if k != i]
        cc = [[x for l, x in enumerate(r) if l != j] for r in rr]
        return eadd(emul(cc[0][0], cc[1][1]), emul(cc[0][1], cc[1][0]))
    return [[minor(j, i) for j in range(3)] for i in range(3)]


def matvec(m, v):
    return [eadd(eadd(emul(m[i][0], v[0]), emul(m[i][1], v[1])), emul(m[i][2], v[2])) for i in range(3)]


M6_COLUMNS = {}  # f -> the six sectors (of 1..7) of a 6x6 minor of M6 found nonzero in part B


def cleared(ch):
    """Every memory test of Definition 31.26 as the cleared polynomial whose nonvanishing it is.

    ch: alpha[3], t[6], zeta2, rzeta[3] (zeta[24..27]), zp[6] (z[24..30]), rho, chi2, r[3] (r[0..3]),
    r24[4] (r[24..28]). Conjugates enter through conj, which is K-linear in the base coordinates.
    """
    al, t, Z2 = ch["alpha"], ch["t"], [conjn(ch["zeta2"], k) for k in range(3)]
    Am = [[conjn(al[l], tau) for tau in range(3)] for l in range(3)]
    detA = det(Am)
    adj = adjugate3(Am)
    b = [eqw(t[3:6], h) for h in (2, 3, 4)]
    ehat = [matvec(adj, [conjn(x, rh) for x in b]) for rh in range(3)]
    dhat = matvec(adj, [ZERO, ZERO, b[2]])
    c = [eqw(t[:3], v) for v in range(8)]
    crho = [[conjn(c[v + 1], rh) for v in range(7)] for rh in range(3)]
    out = {"detA": detA, "ehat": ehat, "dhat": dhat}
    out["M1 (i)"] = detA
    out["M1 (ii)"] = det([[conjn(b[h], tau) for tau in range(3)] for h in range(3)])
    out["M3"] = emul(eadd(Z2[0], Z2[1]), eprod(ehat[0]))
    for v1, v2 in combinations(range(7), 2):
        rows = []
        for rh in range(3):
            rows.append([emul(emul(crho[rh][v], ehat[rh][tau]), eadd(ONE, Z2[tau])) for v in (v1, v2) for tau in range(3)])
            rows.append([emul(emul(crho[rh][v], ehat[rh][tau]), Z2[tau]) for v in (v1, v2) for tau in range(3)])
        out[f"M4 {v1 + 1},{v2 + 1}"] = det(rows)
    for tri in combinations(range(7), 3):
        out[f"M5 {tri}"] = det([[crho[rh][v] for rh in range(3)] for v in tri])
    for name, rf in (("zeta", ch["rzeta"]), ("z", ch["zp"][:3])):
        sw = [[eqw(t[:j] + list(rf[j:3]), v) for v in range(1, 8)] for j in range(3)]
        full6 = sw + crho
        out[f"M6 {name} rows"] = full6
        if name in M6_COLUMNS:
            cols = M6_COLUMNS[name]
            out[f"M6 {name}"] = det([[r[v - 1] for v in cols] for r in full6])
    # M7: the two factors of the five-scalar determinant, cleared (r = r_zeta, y = r_z).
    r, y = ch["rzeta"], ch["zp"][:3]
    one = lambda x: eadd(ONE, x)
    N1 = eadd(eprod([one(r[0]), r[0], eadd(y[0], t[0]), one(eadd(y[0], t[0]))]),
              eprod([one(y[0]), y[0], eadd(r[0], t[0]), one(eadd(r[0], t[0]))]))
    N2 = eadd(eprod([one(r[1]), r[1], eadd(y[1], t[1]), one(eadd(y[1], t[1])), eadd(r[2], t[2]),
                     eadd(eadd(y[2], t[2]), emul(one(y[2]), t[2]))]),
              eprod([one(y[1]), y[1], eadd(r[1], t[1]), one(eadd(r[1], t[1])), eadd(y[2], t[2]),
                     eadd(eadd(r[2], t[2]), emul(one(r[2]), t[2]))]))
    out["M7 N1"], out["M7 N2"] = N1, N2
    out["M7"] = emul(N1, N2)
    # M8: closed forms of the four numbers' limb functionals, common factors removed.
    t3 = t[3]
    def kappas(u):
        w41 = eadd(emul(one(t3), u[0]), emul(t3, u[1]))
        w42 = eadd(emul(one(t3), u[2]), emul(t3, u[3]))
        return {"Q3": [u[0], u[1], u[2]], "P3": [u[0], ZERO, u[2]],
                "Q4": [emul(one(t3), w41), emul(t3, w41), emul(one(t3), w42)],
                "P4": [ZERO, ZERO, emul(one(t3), w42)]}
    rho = ch["rho"]
    kz = kappas([eqw(ch["zp"][3:6], h) for h in (2, 3, 4, 5)])
    kp = kappas([ONE, rho, emul(rho, rho), ZERO])
    out["kappa"] = (kz, kp)
    rows8 = [kz[n] + kp[n] for n in ("Q3", "P3", "Q4", "P4")] + [b + [ZERO] * 3, [ZERO] * 3 + b]
    out["M8"] = det(rows8)
    # M10: endpoint scalars. Row tau of the cleared projection matrix is multiplied by (1 + zeta_2^(tau)).
    colE = [emul(one(Z2[tau]), ehat[0][tau]) for tau in range(3)]
    colSE = [emul(Z2[tau], ehat[0][tau]) for tau in range(3)]
    Ah = det([[colE[tau], colSE[tau], emul(one(Z2[tau]), dhat[tau])] for tau in range(3)])
    Bh = det([[colE[tau], colSE[tau], emul(Z2[tau], dhat[tau])] for tau in range(3)])
    out["Ahat"], out["Bhat"] = Ah, Bh
    out["M10 chi"] = eadd(emul(Ah, ch["chi2"]), emul(Bh, one(ch["chi2"])))
    out["M10 A w4 + B w0"] = eadd(emul(Ah, eqw(ch["r"], 4)), emul(Bh, eqw(ch["r"], 0)))
    out["M10 L0"] = eprod([eadd(one(t[u]), ch["r24"][u]) for u in range(4)])
    return out


def run_algebra(seed):
    random.seed(seed)
    t = [rnd() for _ in range(6)]
    zeta = [rnd() for _ in range(27)]
    z = [rnd() for _ in range(30)]
    rho = rnd()
    alpha = [rnd() for _ in range(3)]
    pi = rnd()
    rz, rzeta = z[24:27], zeta[24:27]
    c = [eqw(t[:3], v) for v in range(8)]
    b = [eqw(t[3:6], h) for h in (2, 3, 4)]
    s = emul(zeta[2], einv(eadd(ONE, zeta[2])))
    S = [conjn(s, k) for k in range(3)]
    # A[l][tau] = alpha_l^tau; e_rho = A^{-1}(b^rho)
    A = [[conjn(alpha[l], tau) for tau in range(3)] for l in range(3)]
    e = []
    for rh in range(3):
        brh = [conjn(b[l], rh) for l in range(3)]
        x = solve([[A[l][tau] for l in range(3)] for tau in range(3)], brh)
        assert x is not None
        e.append(x)
    check(f"[{seed}] alpha, b, u K-bases", all(
        rank([[conjn(v[l], k) for l in range(3)] for k in range(3)]) == 3
        for v in (alpha, b, [ONE, rho, emul(rho, rho)])))
    check(f"[{seed}] alpha, u independent over E", rank([alpha, [ONE, rho, emul(rho, rho)]]) == 2)
    check(f"[{seed}] entries of e nonzero", all(x != ZERO for col in e for x in col))
    crho = [[conjn(c[v], rh) for v in range(1, 8)] for rh in range(3)]
    # (b) any three rows of C independent
    ok = all(rank([[crho[rh][v] for rh in range(3)] for v in tri]) == 3 for tri in combinations(range(7), 3))
    check(f"[{seed}] any three sector rows of c independent", ok)
    # H + SH vectors as 21-vectors indexed (v, tau)
    def vec(rh, Sk):
        return [emul(crho[rh][v], emul(Sk[tau], e[rh][tau])) for v in range(7) for tau in range(3)]
    ones = [ONE] * 3
    gens = [vec(rh, ones) for rh in range(3)] + [vec(rh, S) for rh in range(3)]
    check(f"[{seed}] dim(H+SH) = 6", rank(gens) == 6)
    ok = True
    for v1, v2 in combinations(range(7), 2):
        sub = [[g[3 * v1 + k] for k in range(3)] + [g[3 * v2 + k] for k in range(3)] for g in gens]
        ok &= rank(sub) == 6
    check(f"[{seed}] H+SH projects onto every two sectors", ok)
    # query passing space: (w+S)^-1(H+SH) with sector 7 zero has dim 3
    w = (random.getrandbits(64), 0, 0)
    inv = [einv(eadd(w, S[tau])) for tau in range(3)]
    pre = [[emul(g[3 * v + tau], inv[tau]) for v in range(7) for tau in range(3)] for g in gens]
    # intersect with sector 7 = 0: rank of pre restricted to sector 7 is 3
    check(f"[{seed}] query passing space has dimension 3", rank([p[18:21] for p in pre]) == 3)
    # (d) rank six for zeta and z
    for name, r in (("zeta", rzeta), ("z", rz)):
        sw = [[eqw(t[:j] + r[j:3], v) for v in range(1, 8)] for j in range(3)]
        check(f"[{seed}] rank six for {name}", rank(sw + crho) == 6)
    # lane weights for the brute force
    u_zeta = {h: epow(rho, h - 1) for h in (2, 3, 4, 5)}
    Wzeta = [ZERO] * 64
    Wz = [ZERO] * 64
    Wpi = [ZERO] * 64
    for lane in range(64):
        h, v = lane >> 3, lane & 7
        if h in u_zeta:
            Wzeta[lane] = emul(u_zeta[h], eqw(rzeta, v))
        Wz[lane] = eqw(z[24:30], lane)
        if h in (2, 3, 4) and v == 0:
            Wpi[lane] = epow(rho, 10 + h)
    W = {"zeta": Wzeta, "z": Wz, "pi": Wpi}
    u = {"zeta": [u_zeta[h] for h in (2, 3, 4)], "z": [eqw(z[27:30], h) for h in (2, 3, 4)],
         "pi": [epow(rho, 10 + h) for h in (2, 3, 4)]}
    five = [("P0", 0, True), ("P1", 1, True), ("P2", 2, True), ("Q1", 1, False), ("Q2", 2, False)]

    def passive_matrix(f, j, zb):
        co = coefficients(W[f], t, j, zb)
        return [[co[8 * h + v] for h in (2, 3, 4)] for v in range(1, 8)]

    # sector vectors Gamma_k^f(v) with coefficient Gamma(v) u_f
    beta = {}
    gam = {}
    for f in ("zeta", "z", "pi"):
        for name, j, zb in five:
            M = passive_matrix(f, j, zb)
            G = [emul(M[v][0], einv(u[f][0])) for v in range(7)]
            for v in range(7):
                for hh in range(3):
                    assert M[v][hh] == emul(G[v], u[f][hh]), "rank one"
            gam[(f, name)] = G
    check(f"[{seed}] five scalars: coefficients factor as sector vector times limb weights", True)
    for f, r in (("zeta", rzeta), ("z", rz)):
        sw = [[eqw(t[:j] + r[j:3], v) for v in range(1, 8)] for j in range(4)]
        for name, _, _ in five:
            x = solve(sw, gam[(f, name)])
            assert x is not None, "in span of switch vectors"
            beta[(f, name)] = x
    check(f"[{seed}] five scalars' sector vectors lie in the span of the four switch vectors", True)
    eqs = []
    for f in ("zeta", "z"):
        for jj in (1, 2):
            eqs.append([beta[(f, name)][jj] for name, _, _ in five])
    # functionals: for each equation, list over k -> we need map gamma -> eqs
    funcs = [[eqs[i][k] for i in range(4)] for k in range(5)]
    ker = kernel(funcs, 5)
    check(f"[{seed}] beta_1, beta_2 conditions leave a one-dimensional kernel", len(ker) == 1)
    g = ker[0]
    pv = [ZERO] * 7
    for k, (name, _, _) in enumerate(five):
        pv = [eadd(a, emul(g[k], x)) for a, x in zip(pv, gam[("pi", name)])]
    check(f"[{seed}] kernel pi-part supported on sectors 1..3, nonzero on 2 and 3",
          all(x == ZERO for x in pv[3:]) and pv[1] != ZERO and pv[2] != ZERO)
    # four numbers: Q3, P3, Q4, P4
    four = [("Q3", 3, False), ("P3", 3, True), ("Q4", 4, False), ("P4", 4, True)]
    kap = {}
    for f in ("z", "pi"):
        for name, j, zb in four:
            M = passive_matrix(f, j, zb)
            K3 = [emul(M[0][hh], einv(c[1])) for hh in range(3)]
            for v in range(7):
                for hh in range(3):
                    assert M[v][hh] == emul(c[v + 1], K3[hh]), "Y-type"
            kap[(f, name)] = K3
    rows = [kap[("z", n)] + kap[("pi", n)] for n, _, _ in four]
    rows += [b + [ZERO] * 3, [ZERO] * 3 + b]
    check(f"[{seed}] limb test: four numbers independent modulo b on Y_z, Y_pi", rank(rows) == 6)

    # ---- Definition 31.26: the cleared polynomials, compared with the brute force above, and witnesses.
    ch = {"alpha": alpha, "t": t, "zeta2": zeta[2], "rzeta": rzeta, "zp": z[24:30], "rho": rho,
          "chi2": rnd(), "r": [rnd() for _ in range(3)], "r24": [rnd() for _ in range(4)]}
    for name, r in (("zeta", rzeta), ("z", rz)):
        sw = [[eqw(t[:j] + r[j:3], v) for v in range(1, 8)] for j in range(3)]
        for drop in range(1, 8):
            cols = [v for v in range(1, 8) if v != drop]
            if det([[row[v - 1] for v in cols] for row in sw + crho]) != ZERO:
                M6_COLUMNS.setdefault(name, cols)
                break
        check(f"[{seed}] M6 {name}: the 6x6 minor on sectors {M6_COLUMNS[name]} is nonzero",
              det([[row[v - 1] for v in M6_COLUMNS[name]] for row in sw + crho]) != ZERO)
    cl = cleared(ch)
    detA = cl["detA"]
    check(f"[{seed}] ehat = det(A) e for the three components",
          all(cl["ehat"][rh][tau] == emul(detA, e[rh][tau]) for rh in range(3) for tau in range(3)))
    nonzero = ["M1 (i)", "M1 (ii)", "M3", "M7", "M8", "M10 chi", "M10 A w4 + B w0", "M10 L0"]
    nonzero += [k for k in cl if k.startswith("M4 ") or k.startswith("M5 ")] + ["M6 zeta", "M6 z"]
    check(f"[{seed}] every cleared polynomial of Definition 31.26 is nonzero here ({len(nonzero)})",
          all(cl[k] != ZERO for k in nonzero))
    # M7: closed forms of the five scalars' switch coordinates (Lemma 31.11 proof) against the brute force.
    t0, t1, t2 = t[:3]
    frac = lambda num, den: emul(num, einv(den))
    one = lambda x: eadd(ONE, x)
    for f, (r0, r1, r2) in (("zeta", rzeta), ("z", rz)):
        D1 = eadd(one(t0), r0)
        D2 = emul(D1, eadd(one(t1), r1))
        exp_ = {"P0": [frac(emul(one(r0), t0), eadd(t0, r0)), frac(emul(one(r0), r0), eadd(t0, r0)), ZERO, ZERO],
                "P1": [ZERO, emul(D1, frac(emul(one(r1), t1), eadd(t1, r1))), emul(D1, frac(emul(one(r1), r1), eadd(t1, r1))), ZERO],
                "P2": [ZERO, ZERO, emul(D2, frac(emul(one(r2), t2), eadd(t2, r2))), emul(D2, frac(emul(one(r2), r2), eadd(t2, r2)))],
                "Q1": [ZERO, D1, ZERO, ZERO], "Q2": [ZERO, ZERO, D2, ZERO]}
        check(f"[{seed}] M7 closed forms of the switch coordinates for {f}",
              all(beta[(f, n)] == exp_[n] for n, _, _ in five))
    bb = lambda v, y: frac(emul(one(v), v), emul(eadd(v, y), one(eadd(v, y))))
    aa = lambda v, y: frac(emul(one(v), y), eadd(v, y))
    m5 = []
    for (r0, r1, r2) in (rzeta, rz):
        m5.append([bb(r0, t0), aa(r1, t1), ZERO, ONE, ZERO])
        m5.append([ZERO, bb(r1, t1), aa(r2, t2), ZERO, ONE])
    check(f"[{seed}] M7: the normalized 4x5 matrix kills the brute-force kernel vector",
          all(eadd(eadd(eadd(emul(row[0], g[0]), emul(row[1], g[1])), eadd(emul(row[2], g[2]), emul(row[3], g[3]))),
                   emul(row[4], g[4])) == ZERO for row in m5))
    gsum = eadd(g[2], g[4])
    D2pi = emul(one(t0), one(t1))
    check(f"[{seed}] M7: the kernel's pi part on sectors 2, 3 is (g_P2 + g_Q2) D2 (1+t0) t1, (g_P2 + g_Q2) D2 t0 t1",
          pv[1] == eprod([gsum, D2pi, one(t0), t1]) and pv[2] == eprod([gsum, D2pi, t0, t1]) and gsum != ZERO)
    den = eprod([eadd(rzeta[0], t0), one(eadd(rzeta[0], t0)), eadd(rz[0], t0), one(eadd(rz[0], t0)),
                 eadd(rzeta[1], t1), one(eadd(rzeta[1], t1)), eadd(rz[1], t1), one(eadd(rz[1], t1)),
                 eadd(rzeta[2], t2), eadd(rz[2], t2)])
    check(f"[{seed}] M7: det of the 4x5 matrix with g_P2 + g_Q2 adjoined is N1 N2 / Den",
          emul(det(m5 + [[ZERO, ZERO, ONE, ZERO, ONE]]), den) == cl["M7"])
    den1 = eprod([eadd(rzeta[0], t0), one(eadd(rzeta[0], t0)), eadd(rz[0], t0), one(eadd(rz[0], t0))])
    proto1 = eadd(bb(rzeta[0], t0), bb(rz[0], t0))
    a1, a2 = aa(rzeta[2], t2), aa(rz[2], t2)
    proto2 = det([[bb(rzeta[1], t1), bb(rz[1], t1), ZERO], [ONE, ONE, ONE], [a1, a2, ONE]])
    check(f"[{seed}] M7: N1, N2 are the prototype's two determinants (filter.rs::passive) cleared",
          emul(proto1, den1) == cl["M7 N1"] and emul(proto2, emul(den, einv(den1))) == cl["M7 N2"])
    # M8: closed forms of the four numbers' limb functionals against the brute force.
    kz, kp = cl["kappa"]
    # and the prototype's limb test (endpoint.rs::limb_test): det6 = b_0^2 (1+t_3)^4 xdet ydet.
    od = frac(t[3], one(t[3]))
    dd = frac(b[2], b[0])
    uz = [eqw(z[27:30], h) for h in (2, 3, 4, 5)]
    up = [ONE, rho, emul(rho, rho), ZERO]
    det2 = lambda m: eadd(emul(m[0][0], m[1][1]), emul(m[0][1], m[1][0]))
    xdet = det2([[eadd(emul(od, u[0]), u[1]), emul(od, u[0])] for u in (uz, up)])
    ydet = det2([[eadd(u[2], emul(od, u[3])), emul(dd, eadd(u[0], emul(od, u[1])))] for u in (uz, up)])
    check(f"[{seed}] M8 is the prototype's limb test: det = b_0^2 (1+t_3)^4 xdet ydet",
          cl["M8"] == eprod([b[0], b[0], epow(one(t[3]), 4), xdet, ydet]) and xdet != ZERO and ydet != ZERO)
    D3z = eprod([eadd(one(t[i]), rz[i]) for i in range(3)])
    D3p = emul(eprod([one(t[i]) for i in range(3)]), epow(rho, 12))
    check(f"[{seed}] M8 closed forms: kappa_z = D3 kz, kappa_pi = D3 rho^12 kp",
          all(kap[("z", n)] == [emul(D3z, x) for x in kz[n]] and kap[("pi", n)] == [emul(D3p, x) for x in kp[n]]
              for n, _, _ in four))
    # M10: the cleared endpoint scalars against the uncleared A, B of endpoint.rs::projection.
    cols3 = [[A[l][tau] for l in range(3)] for tau in range(3)]
    d0 = solve(cols3, [ZERO, ZERO, b[2]])
    e0 = e[0]
    Au = det([[e0[tau], emul(S[tau], e0[tau]), d0[tau]] for tau in range(3)])
    Bu = det([[e0[tau], emul(S[tau], e0[tau]), emul(S[tau], d0[tau])] for tau in range(3)])
    scale = emul(epow(detA, 3), eprod([one(conjn(zeta[2], tau)) for tau in range(3)]))
    check(f"[{seed}] M10: Ahat = A det(A)^3 prod(1 + zeta_2^(tau)), same for B",
          cl["Ahat"] == emul(Au, scale) and cl["Bhat"] == emul(Bu, scale))
    return ch


# ---------------------------------------------------------------- Part C
# Degree bounds of Definition 31.26, checked along a random line x = a + lam b (lam in K, so every conjugate
# is affine in lam): the values at deg+1 nodes must determine the values at all other nodes.
DEGREES = {"M1 (i)": 3, "M1 (ii)": 9, "M3": 16, "M6 zeta": 18, "M6 z": 18, "M7": 11, "M8": 22,
           "M10 chi": 19, "M10 A w4 + B w0": 21, "M10 L0": 4}
for v1, v2 in combinations(range(7), 2):
    DEGREES[f"M4 {v1 + 1},{v2 + 1}"] = 54
for tri in combinations(range(7), 3):
    DEGREES[f"M5 {tri}"] = 9


def line(ch0, ch1, lam):
    def go(a, b):
        if isinstance(a, list):
            return [go(x, y) for x, y in zip(a, b)]
        return eadd(a, (kmul(lam, b[0]), kmul(lam, b[1]), kmul(lam, b[2])))
    return {k: go(ch0[k], ch1[k]) for k in ch0}


def degree_checks(ch0, ch1):
    n = max(DEGREES.values()) + 6
    nodes = []
    while len(nodes) < n:
        x = random.getrandbits(64)
        if x and x not in nodes:
            nodes.append(x)
    vals = [cleared(line(ch0, ch1, lam)) for lam in nodes]
    bad = []
    for name, d in DEGREES.items():
        ys = [v[name] for v in vals]
        if all(y == ZERO for y in ys):
            bad.append(name + " (zero on the line)")
            continue
        base = nodes[: d + 1]
        for xs, ystar in zip(nodes[d + 1:], ys[d + 1:]):
            acc = ZERO
            for i, xi in enumerate(base):
                num, den = 1, 1
                for j, xj in enumerate(base):
                    if j != i:
                        num = kmul(num, xs ^ xj)
                        den = kmul(den, xi ^ xj)
                w = kmul(num, kinv(den))
                acc = eadd(acc, (kmul(w, ys[i][0]), kmul(w, ys[i][1]), kmul(w, ys[i][2])))
            if acc != ystar:
                bad.append(name)
                break
    check(f"degrees along a random line: all {len(DEGREES)} cleared polynomials have the stated degree bound",
          not bad, ", ".join(bad))


# ---------------------------------------------------------------- Part D
# Failure probability of T_mem (Proposition 31.29): sum of degree/k over the cleared polynomials (Lemma 3.4 of
# section 30), the two stages of Lemma 31.28 per run, and the exact items.
def failure_table():
    from fractions import Fraction as Fr
    k, q = 2**64, 2**192
    def lgf(x):
        return log2(x.numerator) - log2(x.denominator)
    rows = [
        ("M1 (i) det A", 1, 3), ("M1 (ii) det b", 1, 9), ("M3", 1, 16), ("M4 (21 pairs)", 21, 54),
        ("M5 (35 triples)", 35, 9), ("M6 (zeta, z)", 2, 18), ("M7", 1, 11), ("M8", 1, 22),
        ("M9 truncation minor, three bits", 1, 12 * 7), ("M9 minor, four bits", 1, 6 * 7),
        ("M10 tail selectors, 1023 runs", 1023, 511 + 5 + 12), ("M10 chi scalar", 1, 19),
        ("M10 runs, stage 0: L_0", 1, 4), ("M10 runs, stage 0: A w_4 + B w_0", 1, 21),
        ("M10 runs, stage 0: minor M", 1, 16 * 7), ("M10 runs, stages g and f", 1023, 2 + 2),
    ]
    total = Fr(0)
    for name, count, deg in rows:
        p = Fr(count * deg, k)
        total += p
        print(f"    {name:<40} {count:5d} x degree {deg:4d}   2^{lgf(p):8.3f}")
    exact = Fr(1, k * k) + Fr(1, q * q) + Fr(28, q)  # rho in K; alpha in E u_zeta; r_i in {0,1}, i in [10,24)
    total += exact
    print(f"    {'exact items (M1 (iii), M2, r_i)':<40}                     2^{lgf(exact):8.3f}")
    check("Pr[T_mem fails] < 2^-44.94", lgf(total) < -44.94, f"2^{lgf(total):.3f}")
    nz = Fr(2 * 9 + 15 + 2 * 30 + 12 + 2 * 28 + 6, q)
    check("section 31's T_nz conditions < 2^8/q", nz < Fr(2**8, q), f"2^{lgf(nz):.2f}")
    generic = Fr(2**47, k)
    group = generic + total
    check("T_nz, T_mem, T_ar together < 2^-16.99, inside the allowance 2^-12", lgf(group) < -16.99 and group < Fr(1, 2**12),
          f"2^{lgf(group):.4f}")
    allow = Fr(1, 2**12) + Fr(1, 2**22) + 2 * Fr(1, 2**30) + Fr(2**30, k)
    check("section 30's allowances (2^-12, T_orb, T_ptr, T_cnt, joint ranks) < 2^-11.998", lgf(allow) < -11.998,
          f"2^{lgf(allow):.5f}")
    old = allow + Fr(1, 2**22)
    check("with the former separate T_ring item the sum was not below 2^-11.999", lgf(old) > -11.999, f"2^{lgf(old):.5f}")
    ring_old = Fr(12 * 1024 * (1 + 2**28), k)
    print(f"info: the former T_ring charge 12*1024*(1+2^28)/k = 2^{lgf(ring_old):.2f}; the two stages cost "
          f"2^{lgf(Fr(4 * 1023, k)):.2f}")


def kmul_reference(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> 64:
            a ^= POLY
    return r


if __name__ == "__main__":
    random.seed(0)
    xs = [random.getrandbits(64) for _ in range(200)]
    check("fast K arithmetic agrees with the bitwise reference",
          all(kmul(x, y) == kmul_reference(x, y) for x, y in zip(xs, xs[1:])) and all(kmul(x, kinv(x)) == 1 for x in xs if x))
    ys = [rnd() for _ in range(20)]
    check("E inverse through the norm", all(emul(y, einv(y)) == ONE for y in ys))
    chs = [run_algebra(seed) for seed in (1, 2)]
    random.seed(3)
    direction = {key: ([rnd() for _ in v] if isinstance(v, list) else rnd()) for key, v in chs[0].items()}
    degree_checks(chs[0], direction)
    failure_table()
    print(f"all {len(out)} checks pass")
