"""Checks for paper/31-unused-memory.md.

Run with `python3 -I unused_memory.py` (pure Python, no dependencies). Part A
recomputes every constant of section 31 by exact enumeration over child types,
in base-two logarithms with explicit margins. Part B draws random challenges in
the real fields K = GF(2^64), E = K[Y]/(Y^3+Y+1) and checks the algebraic
conditions of section 31 that are public tests (a pass at one point shows the
polynomial is nonzero). Part B also recomputes the lane-sumcheck coefficients by
brute force over the 64 lanes, independently of the closed forms of the text.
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


def kmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> 64:
            a ^= POLY
    return r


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


def einv(x):
    assert x != ZERO
    return epow(x, (1 << 192) - 2)


def conj(x):
    return (x[0], x[2], x[1] ^ x[2])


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


if __name__ == "__main__":
    for seed in (1, 2):
        run_algebra(seed)
    print(f"all {len(out)} checks pass")
