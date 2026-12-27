"""The core route's functions whose heap certificates need residuals (`CoreMode/CoreRes.lean`): `callc.py`'s check
with calls, on the bodies it does not close without residuals (its own candidates, and the straight-line bodies
the check without calls leaves uncovered or states cell by cell, `leaf_candidates`), with the inference's index rules (`idx`, `rules`) on, each certificate's
residuals of a family the honest instances make true (`CoreMode.resFam`, sound in `EndExecCoreRes.lean`).

`extend(out, why, S)` adds them to `callc.results()`'s."""
import os, re, sys, time, collections, contextlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import infer as I  # noqa: E402
import fnrules as R  # noqa: E402
import heapc  # noqa: E402
from pmap import pmap  # noqa: E402
sys.modules.setdefault('infer', I)

CAPE = 2 ** 62
FEATURES = {'ptr', 'pfr', 'idx', 'rules'}
# each function's own feature sets, tried before the generic ones, which cost most where they fail (its rule file's
# `FEATURES`: these features added to the generic ones, `-f` removing `f`)
VT_FEATS = {k: tuple((FEATURES | {f for f in s if f[0] != '-'}) - {f[1:] for f in s if f[0] == '-'} for s in v)
            for k, v in R.table('FEATURES').items()}


# The core IR's blocks and statements, nested ones included, by `id`: they live as long as the process, so a result
# of a block or statement of theirs is kept by its `id` (`top_atoms`, `has_ret`), each asked of them many times.
_KEPT = None
_TOP, _RET = {}, {}


def _kept():
    global _KEPT
    if _KEPT is None:
        _KEPT = set()

        def block(b):
            _KEPT.add(id(b))
            for s in b:
                _KEPT.add(id(s))
                if s[0] == 'ite':
                    block(s[2])
                    block(s[3])
                elif s[0] == 'match':
                    for arm in s[2]:
                        block(arm)
        for _, body in I.CORE.values():
            block(body)
    return _KEPT


def top_atoms(body):
    """`Res.topAtoms`: the top-level atoms before the first statement that may return."""
    hit = _TOP.get(id(body))
    if hit is not None:
        return list(hit)
    out = []
    for s in body:
        if s[0] == 'a':
            out.append(s[1])
        elif s[0] == 'ret' or has_ret(s):
            break
    if id(body) in _kept():
        _TOP[id(body)] = tuple(out)
    return out


def has_ret(s):
    hit = _RET.get(id(s))
    if hit is None:
        hit = not heapc.noret(s)
        if id(s) in _kept():
            _RET[id(s)] = hit
    return hit


def rc_bound(atoms, v):
    """`Res.rcBound`: the first range check of `v` against a constant `g^(N - 1)` among the atoms, `N`."""
    consts = {}
    for a in atoms:
        if a[0] == 'const' and a[1] not in consts:
            consts[a[1]] = a[2]
    for a in atoms:
        if a[0] == 'rangeCheck' and a[1] == v:
            return _rc_of(consts, a)
    return None


def _rc_of(consts, a):
    """`rc_bound`'s answer at its first range check `a`."""
    c = consts.get(a[5])
    if c is None or c[1] != 0 or c[0] not in I.POWS:
        return None
    e = I.POWS[c[0]]
    return e + 1 if e + 1 <= 2 ** 33 else None


_RCB = {}


def rc_bound_top(body, v):
    """`rc_bound(top_atoms(body), v)`, the atoms' first constants and range checks indexed once for a core IR block
    (`_kept`)."""
    if id(body) not in _kept():
        return rc_bound(top_atoms(body), v)
    t = _RCB.get(id(body))
    if t is None:
        consts, first = {}, {}
        for a in top_atoms(body):
            if a[0] == 'const' and a[1] not in consts:
                consts[a[1]] = a[2]
            elif a[0] == 'rangeCheck' and a[1] not in first:
                first[a[1]] = a
        t = _RCB[id(body)] = (consts, first)
    a = t[1].get(v)
    return None if a is None else _rc_of(t[0], a)


def exp_diff(atoms, x):
    """`CoreMode.expDiff`: `q = b·x` (or `x·b`) with `DEREF`s through `b` and `q` at offset `0` among the atoms."""
    lds = {a[2] for a in atoms if a[0] == 'load' and a[3] == 0}
    return any(a[0] == 'mul' and a[1] in lds and ((a[3] == x and a[2] in lds) or (a[2] == x and a[3] in lds))
               for a in atoms)


# `Res.expFacts`: function, parameter, offset (`None`: its word; `k`: the word at `[parameter]·g^k`), bound;
# `Res.dimFacts`: function, base parameter, bound parameter, pairs `(k, c)`; `CoreMode.expVals`: function, value,
# bound: each function's own (its rule file's)
EXP_FACTS = R.table('EXP_FACTS') or []
DIM_FACTS = R.table('DIM_FACTS') or []
EXP_VALS = R.table('EXP_VALS') or []


def _consts(atoms):
    out = {}
    for a in atoms:
        if a[0] == 'const' and a[1] not in out:
            out[a[1]] = a[2]
    return out


def expq1(k, x):
    """`CoreMode.expQ1`: `x` a listed parameter, or loaded at a listed parameter's `[p]·g^k` by a top-level `load`:
    its fact's bound."""
    params, body = I.CORE[k]
    atoms = top_atoms(body)
    for f, pi, off, b in EXP_FACTS:
        if f != k or pi >= len(params):
            continue
        p = params[pi]
        if off is None and x == p:
            return b
        if off is not None and ('load', x, p, off) in atoms:
            return b
    return None


def deref_at(atoms, p):
    """`CoreMode.derefAt`: a `load` at offset `0` or a `touch` through `p`."""
    return any((a[0] == 'load' and a[2] == p and a[3] == 0) or (a[0] == 'touch' and a[2] == p) for a in atoms)


def mul_of(atoms, x):
    """`CoreMode.mulOf`: the first product `x = a·b`."""
    for a in atoms:
        if a[0] == 'mul' and a[1] == x:
            return a[2], a[3]
    return None


def pow_of(c):
    """`Res.powOf`."""
    return I.POWS.get(c[0]) if c is not None and c[1] == 0 else None


def bit_pow(atoms, x):
    """`CoreMode.bitPow`: `x = 1 + b·w`, `b·b = b`, `w = 1 + g^m`: `m`."""
    cs = _consts(atoms)
    for a in atoms:
        if a[0] == 'add' and a[1] == x and cs.get(a[2]) == (1, 0):
            m = mul_of(atoms, a[3])
            if m is None or ('mul', m[0], m[0], m[0]) not in atoms or m[1] not in cs:
                continue
            c = cs[m[1]]
            e = pow_of((c[0] ^ 1, c[1]))
            if e is not None:
                return e
    return None


EXP_FUEL = 6


def exp_m(atoms, f, x):
    """`CoreMode.expM`: `x = g^e`, `e` at most the result (`addr`)."""
    if f == 0:
        return None
    if deref_at(atoms, x):
        return 2 ** 28 - 1
    m = mul_of(atoms, x)
    if m is not None:
        a, b = exp_m(atoms, f - 1, m[0]), exp_m(atoms, f - 1, m[1])
        return a + b if a is not None and b is not None else None
    e = bit_pow(atoms, x)
    if e is not None:
        return e
    return pow_of(_consts(atoms).get(x))


def _by_fn(f):
    """`f(k, ...)`, a function of the core IR and the rule files alone, found once for each arguments."""
    memo = {}

    def g(*args):
        try:
            return memo[args]
        except KeyError:
            r = memo[args] = f(*args)
            return r
        except TypeError:
            return f(*args)
    g.__doc__ = f.__doc__
    return g


@_by_fn
def addr_bound(k, x):
    """`e(x) < expM + 1` (`addr`)."""
    M = exp_m(top_atoms(I.CORE[k][1]), EXP_FUEL, x)
    return M + 1 if M is not None else None


def expq0(k, x):
    """`CoreMode.expQ0`: `expq1`, or a listed value's bound (`CoreMode.expVal`)."""
    b = expq1(k, x)
    if b is not None:
        return b
    return next((b for f, v, b in EXP_VALS if f == k and v == x), None)


@_by_fn
def expq_bound(k, x):
    """`CoreMode.expQB`: `expq0`, or the first top-level atom defining `x` of a product `x = a·w` of such a value `a`
    and a constant `g^c` (bound plus `c`) or a copy of such a value."""
    b = expq0(k, x)
    if b is not None:
        return b
    b = R.first('exp_bound', k, x)
    if b is not None:
        return b
    atoms = top_atoms(I.CORE[k][1])
    cs = _consts(atoms)
    for a in atoms:
        if a[0] == 'mul' and a[1] == x:
            b1, c = expq0(k, a[2]), cs.get(a[3])
            e = I.POWS.get(c[0]) if c is not None and c[1] == 0 else None
            return b1 + e if b1 is not None and e is not None else None
        if a[0] == 'copy' and a[1] == x:
            return expq0(k, a[2])
    return None


def dim_ok(k, x, t, p, u):
    """`CoreMode.dimLt`: `x` loaded at the listed base parameter's `[kb]·g^j` by a top-level `load`, `p` the listed
    bound parameter, a pair `(j, c)`, `t < c + u`."""
    params, body = I.CORE[k]
    atoms = top_atoms(body)
    for f, kbi, gbi, pairs in DIM_FACTS:
        if f != k or max(kbi, gbi) >= len(params) or params[gbi] != p or not u < 2 ** 33:
            continue
        for j, c in pairs:
            if ('load', x, params[kbi], j) in atoms and t < c + u:
                return True
    return False


def expq_facts(EM):
    """The solver's exponent facts also from the instance's exponent and dimension facts (`expQ`, `dim`): `x·g^c`
    below `g^n`, `g^k` below `x·g^c` (`k < c`), and a loaded `kappa_base` word times `g^t` below `p·g^u`."""
    base = EM.Solver.fact

    def one(c):
        return len(c[0]) == 1 and c[0][0][1] == 1

    def fact(self, st, a, b):
        f = base(self, st, a, b)
        if f is not None:
            return f
        C = EM.C
        if one(a) and C.idxF(st.env, ('val', a[0][0][0])) != ((a[0][0],), 0):
            return None
        if one(b) and C.idxF(st.env, ('val', b[0][0][0])) != ((b[0][0],), 0):
            return None
        if one(a) and not b[0] and b[1] < CAPE:
            B = expq_bound(self.k, a[0][0][0])
            if B is not None and B + a[1] <= b[1]:
                ra = ('val', a[0][0][0]) if a[1] == 0 else ('mono', a)
                return [self.use(('expq', a, b), ('lt', ra, ('num', b[1])))]
        if not a[0] and one(b) and a[1] < b[1]:
            B = expq_bound(self.k, b[0][0][0])
            if B is not None and B + b[1] < CAPE:
                return [self.use(('expq', a, b), ('lt', ('num', a[1]), ('mono', b)))]
        if one(a) and a[1] == 0 and not b[0] and b[1] < CAPE:
            # `addr`: `x = g^e`, `e` at most `expM`
            B = addr_bound(self.k, a[0][0][0])
            if B is not None and B <= b[1]:
                return [self.use(('addr', a, b), ('lt', ('val', a[0][0][0]), ('num', b[1])))]
        if one(a) and a[1] == 0 and one(b) and b[1] == 1 and \
                ('rangeCheck', a[0][0][0], b[0][0][0]) in {(t[0], t[1], t[5]) for t in top_atoms(I.CORE[self.k][1]) if t[0] == 'rangeCheck'}:
            # `rcv`: `x` range checked against `p`
            return [self.use(('rcv', a, b), ('lt', ('val', a[0][0][0]), ('mono', b)))]
        if one(a) and one(b) and dim_ok(self.k, a[0][0][0], a[1], b[0][0][0], b[1]):
            ra = ('val', a[0][0][0]) if a[1] == 0 else ('mono', a)
            return [self.use(('dim', a, b), ('lt', ra, ('mono', b)))]
        return None
    return base, fact


def sub_rc(q, r):
    """`CoreMode.subRC`: a run of constant bounds inside one of the same bases."""
    (qb, qo), S, ql, qh = q
    (rb, ro), S2, rl, rh = r
    if not (ql[0] == qh[0] == rl[0] == rh[0] == 'num'):
        return False
    if not all(x < CAPE for x in (ql[1], qh[1], rl[1], rh[1])):
        return False
    if tuple(qb) != tuple(rb) or not 0 < S2 or S % S2 or not 0 < S or ro > qo or (qo - ro) % S2:
        return False
    k, m = (qo - ro) // S2, S // S2
    if m == 1:
        return rl[1] <= ql[1] + k and qh[1] + k <= rh[1]
    # stride a multiple: cell `j` of `q` is cell `k + m·j` of `r`
    return rl[1] <= k + m * ql[1] and k + m * max(qh[1] - 1, 0) < rh[1]


def nz_atoms(c, body):
    """`CoreMode.nzAtoms`: the top-level atoms of the arm taken when `c` is nonzero (an `ite`'s second) of each top-level
    branch on `c` that does not return, before the first statement that may return."""
    out = []
    for s in body:
        if s[0] == 'ite' and s[1] == c and not has_ret(s):
            out += top_atoms(s[3])
        if s[0] == 'ret' or has_ret(s):
            break
    return out


def z_atoms(c, body):
    """`CoreMode.zAtoms`: `nz_atoms`' of the arm taken when `c` is zero (an `ite`'s first)."""
    out = []
    for s in body:
        if s[0] == 'ite' and s[1] == c and not has_ret(s):
            out += top_atoms(s[2])
        if s[0] == 'ret' or has_ret(s):
            break
    return out


def cond_atoms(body, conds):
    """`CoreMode.condAtoms`: the top-level atoms and those of the arms the branch conditions take."""
    out = list(top_atoms(body))
    for c in conds:
        if c[0] == 'zero':
            out += z_atoms(c[1], body)
        elif c[0] == 'nonzero':
            out += nz_atoms(c[1], body)
    return out


def nz_lo(k, conds, r):
    """`CoreMode.nzLo`: under `c ≠ 0`, `c = x + o` (`o` the constant `1`, so `x ≠ 1`) among the atoms the conditions
    give, `g^j` below `Π x_i^a_i·g^off`, `x` among the bases, `j <= off`, the product's bound `topProd` below `2^62`."""
    if r[0] != 'lt' or r[1][0] != 'num' or r[2][0] not in ('mono', 'val'):
        return False
    j, (bs, off) = r[1][1], (r[2][1] if r[2][0] == 'mono' else (((r[2][1], 1),), 0))
    body = I.CORE[k][1]
    M = top_prod(body, bs)
    if not j <= off or M is None or not M + off < CAPE:
        return False
    atoms = cond_atoms(body, conds)
    for c in conds:
        if c[0] != 'nonzero':
            continue
        for a in atoms:
            if a[0] == 'add' and a[1] == c[1] and const_of(atoms, a[3]) == (1, 0) and \
                    any(x == a[2] and e > 0 for x, e in bs):
                return True
    return False


def const_of(atoms, v):
    """`Res.constOf`: the first constant `v` gets among the atoms."""
    for a in atoms:
        if a[0] == 'const' and a[1] == v:
            return tuple(a[2])
    return None


def neg_pair(body, k, x, v, off, n):
    """`CoreMode.negPair`: `e(x·v·g^off) < n` where `k` is nonzero."""
    top = top_atoms(body)
    if not off < 2 ** 33 or rc_bound(top, x) is None:
        return False
    if not any(a[0] == 'const' and a[1] == v and a[2][1] == 0 and I.gf_mulx(a[2][0], 1) == 1 for a in nz_atoms(k, body)):
        return False
    for a in top:
        if a[0] != 'add' or a[1] != k:
            continue
        y, o = a[2], a[3]
        for b in top:
            if b[0] == 'mul' and b[1] == y and b[2] == x:
                w, w2 = const_of(top, o), const_of(top, b[3])
                N = rc_bound(top, y)
                if w is not None and w == w2 and w == (I.gf_mulx(1, off), 0) and N is not None and N <= n + 1:
                    return True
    return False


@_by_fn
def arm_m(k, c, x):
    """`CoreMode.armM`: `x`'s exponent bound in the arm `c ≠ 0` takes: a range check's `N - 1`, else `exp_m`."""
    at = nz_atoms(c, I.CORE[k][1])
    N = rc_bound(at, x)
    return N - 1 if N is not None else exp_m(at, EXP_FUEL, x)


_EXPM = {}


def exp_m_top(body, x):
    """`exp_m(top_atoms(body), EXP_FUEL, x)`, a core IR block's (`_kept`) found once."""
    if id(body) not in _kept():
        return exp_m(top_atoms(body), EXP_FUEL, x)
    key = (id(body), x)
    if key not in _EXPM:
        _EXPM[key] = exp_m(top_atoms(body), EXP_FUEL, x)
    return _EXPM[key]


def top_prod(body, bs):
    """`CoreMode.topProd`: `Σ a·M` over the bases `(x, a)`, `M` the bound the top-level atoms give (`exp_m`)."""
    t = 0
    for x, a in bs:
        M = exp_m_top(body, x)
        if M is None:
            return None
        t += a * M
    return t


def arm_prod(k, c, bs):
    """`CoreMode.armProd`: `Σ a·armM` over the bases `(x, a)`."""
    t = 0
    for x, a in bs:
        M = arm_m(k, c, x)
        if M is None:
            return None
        t += a * M
    return t


def neg_fam(k, conds, r):
    """`CoreMode.negFam`: under a condition `c ≠ 0`, `e(x·v·g^off) < n`, either base first (`neg_pair`); `e(x) < n` and
    `e(Π x^a·g^off) < n` from the arm `c ≠ 0` takes (`arm_m`, `arm_prod`)."""
    if nz_lo(k, conds, r):
        return True
    if r[0] != 'lt' or r[2][0] != 'num' or not r[2][1] < CAPE:
        return False
    n = r[2][1]
    if r[1][0] == 'val':
        return any(c[0] == 'nonzero' and (lambda M: M is not None and M < n)(arm_m(k, c[1], r[1][1])) for c in conds)
    if r[1][0] != 'mono':
        return False
    (bs, off) = r[1][1]
    if any(c[0] == 'nonzero' and (lambda M: M is not None and M + off < n)(arm_prod(k, c[1], bs)) for c in conds):
        return True
    if len(bs) != 2 or bs[0][1] != 1 or bs[1][1] != 1:
        return False
    body = I.CORE[k][1]
    (a, _), (b, _) = bs
    return any(c[0] == 'nonzero' and (neg_pair(body, c[1], a, b, off, n) or neg_pair(body, c[1], b, a, off, n))
               for c in conds)


def path_atoms(ss, p):
    """`Res.pathAtoms`: the atoms before each step's `ite` on `x` (the first, after statements that do not return), the
    branch `br` names taken, and at the last level those before the first statement that may return."""
    if not p:
        out = []
        for s in ss:
            if has_ret(s):
                break
            if s[0] == 'a':
                out.append(s[1])
        return out
    (x, br), rest = p[0], p[1:]
    i = next((i for i, s in enumerate(ss) if s[0] == 'ite' and s[1] == x), None)
    if i is None or any(has_ret(s) for s in ss[:i]):
        return []
    return [s[1] for s in ss[:i] if s[0] == 'a'] + path_atoms(ss[i][3] if br else ss[i][2], rest)


def cond_path(g):
    """`CoreMode.condPath`: the path branch conditions name, `x = 0` the first branch."""
    out = []
    for c in g:
        if c[0] not in ('zero', 'nonzero'):
            return None
        out.append((c[1], c[0] == 'nonzero'))
    return out


def rc_gen(atoms, x, p):
    """`CoreMode.rcGen`: `x` range checked against `k`, `p = k·w`, `w` the constant `g` (its value's first `const`)."""
    consts = {}
    for a in atoms:
        if a[0] == 'const' and a[1] not in consts:
            consts[a[1]] = a[2]
    ks = {a[5] for a in atoms if a[0] == 'rangeCheck' and a[1] == x}
    return any(a[0] == 'mul' and a[1] == p and a[2] in ks and consts.get(a[3]) == (2, 0) for a in atoms)


def path_rc(k, conds, r):
    """`CoreMode.pathRc`: under branch conditions, `e(x) < e(p)`, `x` range checked against `p·g⁻¹` on the path the
    conditions name, in their order or reversed."""
    if not (r[0] == 'lt' and r[1][0] == 'val' and r[2][0] == 'val'):
        return False
    body = I.CORE[k][1]
    for g in (list(conds), list(reversed(conds))):
        p = cond_path(g)
        if p is not None and rc_gen(path_atoms(body, p), r[1][1], r[2][1]):
            return True
    return False


def xc_cells(k):
    """`Gen/Hc.lean`'s `xcOf`: the frame cells `2 + p` of `k`'s parameters whose exponent bounds below `2^62` every call
    site carries (`FnReg.expCarry`)."""
    if not _XC:
        import termcall
        _XC[None] = set()
        for f, p, _, hi in termcall.carry_list():
            if hi <= 2 ** 62:
                _XC.setdefault(f, set()).add(2 + p)
    return _XC.get(k, set())


_XC = {}


def res_fam(k, r):
    """`CoreMode.resFam` at the cells `xc_cells(k)`: an exponent bound of a range checked value (`rc`), of a parameter
    whose bound its call sites carry and the quotient of two dereferenced addresses (`exp`), `column_selector`'s lowest
    digit in its strided table (`cs`), an exponent bound `p·g` of a value range checked against `p` (`rcv`), a residual
    of a family under branch conditions; a top-level selector's word times `g^c` below `n` (`sel`, the solver's run
    bounds, `sel_facts`); under branch conditions also `e(x) < e(p)` on the path they name (`path`, `path_rc`).
    (Top-level selectors' own `sel` residuals come from `callc`'s own guarantees only.)"""
    import callc
    params, body = I.CORE[k]
    if r[0] == 'under':
        return res_fam(k, r[2]) or neg_fam(k, r[1], r[2]) or path_rc(k, r[1], r[2])
    if r[0] == 'lt' and r[1][0] == 'val' and r[2][0] == 'num':
        x, n = r[1][1], r[2][1]
        if not n < CAPE:
            return False
        N = rc_bound_top(body, x)
        if N is not None and N <= n:
            return True
        if any(x2 == x and m <= n for x2, m in callc.top_sels(body)):
            return True
        B = expq_bound(k, x)
        if B is not None and B <= n:
            return True
        B = addr_bound(k, x)
        if B is not None and B <= n:
            return True
        return 2 ** 28 <= n and x < len(params) and 2 + x in xc_cells(k) and exp_diff(top_atoms(body), x)
    if r[0] == 'lt' and r[1][0] == 'val' and r[2][0] == 'mono':
        # `rcv`: `x` range checked against the value `p`, the bound `p·g`
        c = r[2][1]
        if len(c[0]) == 1 and c[0][0][1] == 1 and dim_ok(k, r[1][1], 0, c[0][0][0], c[1]):
            return True
        if len(c[0]) != 1 or c[0][0][1] != 1 or c[1] != 1:
            return False
        return any(a[0] == 'rangeCheck' and a[1] == r[1][1] and a[5] == c[0][0][0] for a in top_atoms(body))
    if r[0] == 'lt' and r[1][0] == 'mono' and r[2][0] == 'num':
        # `sel` of a selector's word times `g^c`: `e(x·g^c) < n`, `x` a top-level selector of `m` arms, `m + c <= n`
        c, n = r[1][1], r[2][1]
        # `addr` of a product: `Σ a·M` over the bases `(x, a)`, `M` the bound the top-level atoms give (`topProd`)
        M = top_prod(body, c[0])
        if n < CAPE and M is not None and M + c[1] < n:
            return True
        if len(c[0]) != 1 or c[0][0][1] != 1 or not n < CAPE:
            return False
        if any(x == c[0][0][0] and m + c[1] <= n for x, m in callc.top_sels(body)):
            return True
        # `rc` likewise: `x` range checked against `g^(N - 1)`, `N + c <= n`
        N = rc_bound_top(body, c[0][0][0])
        if N is not None and N + c[1] <= n:
            return True
        B = expq_bound(k, c[0][0][0])
        return B is not None and B + c[1] <= n
    if r[0] == 'lt' and r[1][0] == 'num' and r[2][0] == 'mono':
        # `expQ`: `g^j` below `x·g^c`, `j < c`, `x` of an exponent fact of bound `b`, `b + c < 2^62`
        c, j = r[2][1], r[1][1]
        if len(c[0]) != 1 or c[0][0][1] != 1 or not j < c[1]:
            return False
        # `sel`: `x` a top-level selector of `m` arms, `m + c < 2^62`
        if any(x == c[0][0][0] and m + c[1] < CAPE for x, m in callc.top_sels(body)):
            return True
        B = expq_bound(k, c[0][0][0])
        return B is not None and B + c[1] < CAPE
    if r[0] == 'lt' and r[1][0] == 'mono' and r[2][0] == 'mono':
        # `dim`: a loaded `kappa_base` word times `g^t` below `p·g^u`
        a, c = r[1][1], r[2][1]
        return len(a[0]) == 1 and a[0][0][1] == 1 and len(c[0]) == 1 and c[0][0][1] == 1 and \
            dim_ok(k, a[0][0][0], a[1], c[0][0][0], c[1])
    if r[0] == 'lt' and r[1][0] == 'val' and r[2][0] == 'val':
        # `rcn`: `x` range checked against `k = p·w`, `w` the constant `g⁻¹`
        x, p = r[1][1], r[2][1]
        top = top_atoms(body)

        def inv(w):
            c = const_of(top, w)
            return c is not None and c[1] == 0 and I.gf_mulx(c[0], 1) == 1
        return any(a[0] == 'rangeCheck' and a[1] == x and
                   any(b[0] == 'mul' and b[1] == a[5] and b[2] == p and inv(b[3]) for b in top) for a in top)
    if r[0] == 'subR':
        return sub_rc(r[1], r[2])
    return False


def vals(r):
    """`CRes.vals`: the value numbers a residual names."""
    def cell(c):
        return [b for b, _ in c[0]]

    def idx(i):
        return [] if i[0] == 'num' else ([i[1]] if i[0] == 'val' else cell(i[1]))

    def run(q):
        return cell(q[0]) + idx(q[2]) + idx(q[3])
    if r[0] == 'lt':
        return idx(r[1]) + idx(r[2])
    if r[0] == 'sub':
        return cell(r[1]) + run(r[2])
    if r[0] == 'subR':
        return run(r[1]) + run(r[2])
    if r[0] == 'under':
        return [c[1] for c in r[1]] + vals(r[2])
    if r[0] == 'subP':
        return cell(r[1]) + [b for c in r[2] for b in cell(c)]
    return []


# `CoreMode.stLoops`: the loops reading the proof stream past a cursor, by stable name: (caller's cell `D` holding
# the stream, the cursor value `v`, the words `S` read past it an iteration), each its function's own
ST_LOOPS = R.table('ST_LOOPS') or {}


def st_sub(k, c):
    """`CoreMode.stSub`: a stream-cursor loop's read `[v]·g^c`, `c < S`, a cell of the run `[ghost₀]·[0, 4096)`, or
    None."""
    p = ST_LOOPS.get(I.callee(k)) or ST_LOOPS.get(k)
    if p is None or tuple(c[0]) != ((p[1], 1),) or not c[1] < p[2]:
        return None
    return ('sub', c, ((((I.GB, 1),), 0), 1, ('num', 0), ('num', 4096)))


def rc_pts(k, r):
    """`CoreMode.rcPts`: a cell `[B]·[J]·g^o`, `J` range checked below `g^N` at the top level (`Res.rcBound`), one of
    the points `[B]·g^(o + t)`, `t < N`."""
    if r[0] != 'subP' or len(r[1][0]) != 2 or any(e != 1 for _, e in r[1][0]):
        return False
    (a, _), (b, _) = r[1][0]
    atoms = top_atoms(I.CORE[k][1])
    for B, J in ((a, b), (b, a)):
        N = rc_bound(atoms, J)
        if N is not None and N <= 64 and all((((B, 1),), r[1][1] + t) in r[2] for t in range(N)):
            return True
    return False


# `CoreMode.splitsC`: a function's `g`-power `n = q^S·r` split from hinted bits, on every returning path `q` (a
# monomial) names `g^a`, the selector `rv` and the monomial `r` name `g^b`, `a < A`, `b < S`
SPLITS = R.table('SPLITS') or {}


def pow_b(k, bs):
    return tuple((b, k * e) for b, e in bs)


def split_res(sp, cs, r):
    """`CoreMode.splitRes`: under the branch conditions `cs`, an exponent bound of `q^k·g^c` (`k` one or `S`) or of
    `r·g^c` below a constant; `q^S·g^c` below `n` under the arm `j > c` of `rv`; the stride-`S` run `[b·g^i]` over
    `[0, e(q))`, `i < S`, inside `[b]·[0, e(n))`."""
    q, rb, rv, n, S, A = sp
    if r[0] == 'under':
        return split_res(sp, cs + list(r[1]), r[2])
    if r[0] == 'lt' and r[1][0] == 'mono' and r[2][0] == 'num':
        (bs, off), N = r[1][1], r[2][1]
        return N < CAPE and ((bs == q and A - 1 + off < N) or (bs == pow_b(S, q) and S * (A - 1) + off < N) or
                             (bs == rb and S - 1 + off < N))
    if r[0] == 'lt' and r[1][0] == 'mono' and r[2] == ('val', n):
        bs, off = r[1][1]
        return bs == pow_b(S, q) and any(c[0] == 'arm' and c[1] == rv and off < c[2] < CAPE for c in cs)
    if r[0] == 'subR':
        (Q, S1, lo, hi), (R, S2, lo2, hi2) = r[1], r[2]
        return S1 == S and lo == ('num', 0) and hi == ('mono', (q, 0)) and Q[1] < S and R == (Q[0], 0) and \
            S2 == 1 and lo2 == ('num', 0) and hi2 == ('val', n)
    return False


def split_fam(k, r):
    """`CoreMode.splitFam`."""
    sp = SPLITS.get(k)
    return sp is not None and split_res(sp, [], r)


def res_ok(k, res):
    """`CoreMode.resFamG`: a ghost-free residual of a family, generic or the function's own (`fam`), or of a ghost
    family, the stream-cursor loops' (`st_sub`) or the function's own (`ghost`)."""
    return all(((res_fam(k, r) or split_fam(k, r) or rc_pts(k, r) or rc_tab(k, r) or R.some('fam', k, r)) and
                all(v < I.GB for v in vals(r))) or
               (r[0] == 'sub' and st_sub(k, r[1]) == r) or R.some('ghost', k, r) for r in res)


def sel_facts(EM):
    """The solver's exponent facts `(x·g^c, g^n)` also from the `sel` family: `x` a top-level selector of `m` arms,
    `m + c <= n`, stated as the residual `e(x·g^c) < n` (`CoreMode.resFam`)."""
    import callc
    C = EM.C
    base = EM.Solver.fact

    def fact(self, st, a, b):
        f = base(self, st, a, b)
        if f is not None or b[0] or not b[1] < CAPE or len(a[0]) != 1 or a[0][0][1] != 1 or a[1] == 0:
            return f
        x = a[0][0][0]
        if C.idxF(st.env, ('val', x)) != (((x, 1),), 0):
            return None
        for x2, m in callc.top_sels(I.CORE[self.k][1]):
            if x2 == x and m + a[1] <= b[1]:
                return [self.use(('sel', x, a[1], b[1]), ('lt', ('mono', a), ('num', b[1])))]
        return None
    return base, fact


@_by_fn
def tab_of(k, x):
    """`CoreMode.tabOf`: `x` loaded at offset `0` through a top-level product `T·J`, `J` range checked below `g^N`:
    `(T, J, N)`."""
    atoms = top_atoms(I.CORE[k][1])
    p = next((a[2] for a in atoms if a[0] == 'load' and a[1] == x and a[3] == 0), None)
    tj = next((a[2:4] for a in atoms if a[0] == 'mul' and a[1] == p), None) if p is not None else None
    N = rc_bound(atoms, tj[1]) if tj is not None else None
    return None if N is None else (tj[0], tj[1], N)


def tab_k(k, T, t):
    """`CoreMode.tabK`: the exponent of the top-level constant a top-level `load` stores at `T·g^t`."""
    atoms = top_atoms(I.CORE[k][1])
    c = next((a[1] for a in atoms if a[0] == 'load' and a[2] == T and a[3] == t), None)
    w = next((a[2] for a in atoms if a[0] == 'const' and a[1] == c), None) if c is not None else None
    return pow_of(w)


def tab_ev(ev, i):
    """`CoreMode.tabEv`: an index's exponent, each value's by `ev`."""
    if i[0] == 'num':
        return i[1]
    if i[0] == 'val':
        return ev(i[1])
    acc = i[1][1]
    for b, e in i[1][0]:
        x = ev(b)
        if x is None:
            return None
        acc += e * x
    return acc


def tab_row_ev(k, J, t):
    """`CoreMode.tabRowEv`: the index `J`'s exponent `t`, a table read over `J` its table's row `t` entry."""
    def ev(v):
        if v == J:
            return t
        tab = tab_of(k, v)
        if tab is None or tab[1] != J:
            return None
        return tab_k(k, tab[0], t)
    return ev


def ivals(i):
    return [] if i[0] == 'num' else [i[1]] if i[0] == 'val' else [b for b, _ in i[1][0]]


def rc_tab(k, r):
    """`CoreMode.rcTab`: an order over table reads of one index, the index and constants, at every row of the first
    read's table."""
    if r[0] == 'under':
        return rc_tab(k, r[2])
    if r[0] != 'lt':
        return False
    for x in ivals(r[1]) + ivals(r[2]):
        tab = tab_of(k, x)
        if tab is None:
            continue
        _, J, N = tab

        def row(t):
            ev = tab_row_ev(k, J, t)
            u, v = tab_ev(ev, r[1]), tab_ev(ev, r[2])
            return u is not None and v is not None and u < v < CAPE
        if all(row(t) for t in range(N)):
            return True
    return False


def fn_facts(EM):
    """The solver's exponent facts also from the functions' own families (their rule files' `fact`), and the residuals
    it may state there (`res_filter`)."""
    base = EM.Solver.fact
    hooks = [h(EM, base) for h in R.hooks('fact')]
    filters = R.hooks('res_filter')
    EM.RES_FILTER[0] = lambda k, r: all(f(k, r) for f in filters)

    def fact(self, st, a, b):
        f = base(self, st, a, b)
        if f is not None:
            return f
        for h in hooks:
            f = h(self, st, a, b)
            if f is not None:
                return f
        return None
    return base, fact


def fam_facts(EM):
    """With `fam`, the solver's exponent facts, after every other source, also from a top-level range check (`rc`:
    `e(x·g^c) < n`, `x` range checked below `g^N`, `N + c <= n`) and from the function's own families (its rule file's
    `fam`: the order `e(a) < e(b)` stated under the site's path when the family takes it there)."""
    base = EM.Solver.fact
    C = EM.C

    def fact(self, st, a, b):
        f = base(self, st, a, b)
        if f is not None or 'fam' not in I.F:
            return f
        if len(a[0]) == 1 and a[0][0][1] == 1 and not b[0] and b[1] < CAPE and \
                C.idxF(st.env, ('val', a[0][0][0])) == ((a[0][0],), 0):
            N = rc_bound_top(I.CORE[self.k][1], a[0][0][0])
            if N is not None and N + a[1] <= b[1]:
                ra = ('val', a[0][0][0]) if a[1] == 0 else ('mono', a)
                return [self.use(('rc', a, b), ('lt', ra, ('num', b[1])))]
        r = ('lt', self.idx(st, a), self.idx(st, b))
        if C.idxF(st.env, r[1]) != a or C.idxF(st.env, r[2]) != b or not all(v < I.GB for v in vals(r)):
            return None
        g = tuple(dict.fromkeys(self.X.path))
        wr = ('under', g, r) if g else r
        if R.some('fam', self.k, wr):
            return [self.use(('famlt', a, b, g), wr)]
        return None
    return base, fact


@_by_fn
def has_xpre(k):
    """`k` has exempt precondition runs, over ghosts that are values of its body (`sem.xpre`)."""
    import sem
    return bool(sem.xpre(k)[1])


def fam_runs(EM):
    """With `fam`, the solver's needed runs, after every other witness, also inside a run in scope by a residual
    `subR Q R` of the function's own families (its rule file's `fam`; over a ghost, its `ghost`), stated under the
    site's path. A function with exempt runs (`has_xpre`) takes such a run before a witness citing a residual no family
    takes; its run over ghosts, the same run (`CoreMode.vgRunOk`), holds on every path and is stated alone."""
    base = EM.Solver.run1
    C = EM.C

    def fam1(self, st, Q):
        q = (Q[0], Q[1], self.idx(st, Q[2]), self.idx(st, Q[3]))
        if C.runF(st.env, q) != Q:
            return None
        g = tuple(dict.fromkeys(self.X.path))
        for r in sorted(st.rs, reverse=True):
            R2 = st.rs[r]
            Rr = (R2[0], R2[1], self.idx(st, R2[2]), self.idx(st, R2[3]))
            if C.runF(st.env, Rr) != R2:
                continue
            res = ('subR', q, Rr)
            wr = ('under', g, res) if g else res
            if not all(v < I.GB for v in vals(res)):
                # over a ghost: a passed stream's family (`CoreMode.lkSub`), or the same run over ghosts that are body
                # values (`CoreMode.vgSub`), by its rule file's `ghost`
                import sem
                if has_xpre(self.k):
                    gg, wg = (), res
                elif sem.lk_len(self.k) is not None:
                    gg, wg = g, wr
                else:
                    continue
                if not R.some('ghost', self.k, wg):
                    continue
                self.stats['famR'] += 1
                return [('run', r, [self.use(('famR', q, Rr, gg), wg)])]
            if R.some('fam', self.k, wr):
                self.stats['famR'] += 1
                return [('run', r, [self.use(('famR', q, Rr, g), wr)])]
        return None

    def run1(self, st, Q):
        if 'fam' not in I.F:
            return base(self, st, Q)
        if not has_xpre(self.k):
            w = base(self, st, Q)
            return w if w is not None else fam1(self, st, Q)
        s0 = self.snap()
        w = base(self, st, Q)
        if w is None:
            return fam1(self, st, Q)
        cited = []
        for x in w:
            EM.wit_res(x, lambda i: cited.append(i) or i)
        if self.taken(cited):
            return w
        # the family's run first, the residuals of the witness set aside
        s1 = self.snap()
        self.restore(s0)
        w2 = fam1(self, st, Q)
        if w2 is None:
            self.restore(s1)
            return w
        return w2
    return base, run1


def cs_reads(EM):
    """The solver's read witnesses also from the families of reads: a cell of a run in scope by a residual `sub c R`
    of the stream-cursor loops' (`st_sub`) or of the function's own (its rule file's `sub`: `column_selector`'s lowest
    digit, the ghost families, the stream's cursors; as `('under', None, r)`, the residual stated under the site's
    path). With `fam`, after those, a cell of a run in scope over one of its bases by a residual `sub c R` of the
    function's own families (its rule file's `fam`), stated under the site's path, as `fam_runs` does for a run."""
    base = EM.Solver.pt

    def fam_pt(self, st, c):
        g = tuple(dict.fromkeys(self.X.path))
        for n in sorted(st.rs, reverse=True):
            R3 = st.rs[n]
            if not any(b in dict(c[0]) for b, _ in R3[0][0]):
                continue
            Rr = (R3[0], R3[1], self.idx(st, R3[2]), self.idx(st, R3[3]))
            res = ('sub', c, Rr)
            if EM.C.runF(st.env, Rr) != R3 or not all(v < I.GB for v in vals(res)):
                continue
            wr = ('under', g, res) if g else res
            if R.some('fam', self.k, wr):
                return ('run', n, [self.use(('famP', c, Rr, g), wr)])
        return None

    def pt(self, st, c, want=None, depth=0):
        w = base(self, st, c, want, depth)
        if w is not None or want is not None:
            return w
        r = R.first('sub', self.k, c) or st_sub(self.k, c)
        # (`under`: stated under the site's path)
        g = tuple(dict.fromkeys(self.X.path)) if r is not None and r[0] == 'under' else ()
        if r is not None and r[0] == 'under':
            r = r[2]
        if r is None or c != r[1]:
            return fam_pt(self, st, c) if 'fam' in I.F else None
        R2 = EM.C.runF(st.env, r[2])
        for n, R3 in sorted(st.rs.items()):
            if R3 == R2:
                return ('run', n, [self.use(('rd', r, g), ('under', g, r) if g else r)])
        return None
    return base, pt


# ---- values a body pins to powers of `g` (`CoreMode.valExpB`), carried down to callees (`CoreMode.carryExpB`)

def spine_atoms(ss):
    """`Memory.spineE`'s atoms: the top-level atoms up to the first statement that may return."""
    out = []
    for s in ss:
        if s[0] == 'a':
            out.append(s[1])
        elif s[0] in ('call', 'callIf', 'dispatch'):
            continue
        elif s[0] in ('ite', 'match') and heapc.noret(s):
            continue
        else:
            break
    return out


def pow1(c):
    """`Res.powOf1`: the exponent of a constant word `g^e`, `1` at `0`."""
    if c is None or c[1] != 0:
        return None
    return 0 if c[0] == 1 else I.POWS.get(c[0])


def const_exp(v, lo, hi, sp):
    """`CoreMode.constExpS`."""
    return any(a[0] == 'const' and a[1] == v and pow1(a[2]) is not None and lo <= pow1(a[2]) < hi for a in sp)


def copy_exp(v, lo, hi, sp):
    """`CoreMode.copyExpS`."""
    return any(a[0] == 'copy' and a[1] == v and const_exp(a[2], lo, hi, sp) for a in sp)


def arm_exp(v, lo, hi, ss):
    """`CoreMode.armExpB`."""
    for s in ss:
        if s[0] == 'match' and s[2] and all(copy_exp(v, lo, hi, spine_atoms(a)) for a in s[2]):
            return True
        if not heapc.noret(s):
            return False
    return False


def rc_exp(v, lo, hi, sp):
    """`CoreMode.rcExpS`: a range check of `v` against a constant `g^e` of the spine, `e < hi`, no lower bound asked."""
    return lo == 0 and any(a[0] == 'rangeCheck' and a[1] == v and
                           any(c[0] == 'const' and c[1] == a[5] and c[2][1] == 0 and I.POWS.get(c[2][0]) is not None and
                               I.POWS[c[2][0]] < hi and I.POWS[c[2][0]] < 2 ** 33 for c in sp) for a in sp)


def val_exp(body, v, lo, hi):
    """`CoreMode.valExpB`: `v` is `g^e`, `lo <= e < hi`, on every returning path of `body`."""
    return const_exp(v, lo, hi, spine_atoms(body)) or arm_exp(v, lo, hi, body)


def mul_rc_exp(v, lo, hi, sp):
    """`CoreMode.mulRcExpS`: `v` the product, in either order, of a constant `g^c` of the spine, `lo <= c`, and a value the
    spine range checks below `g^(hi - c)`."""
    return any(a[0] == 'mul' and a[1] == v and
               any(c[0] == 'const' and c[1] == k and pow1(c[2]) is not None and lo <= pow1(c[2]) and
                   rc_exp(x, 0, max(0, hi - pow1(c[2])), sp) for x, k in ((a[2], a[3]), (a[3], a[2])) for c in sp)
               for a in sp)


def mul_touch_exp(v, lo, hi, sp):
    """`CoreMode.mulTouchExpS`: `v` a product of two values the spine touches through, `2^33 <= hi`, no lower bound
    asked."""
    touched = {a[2] for a in sp if a[0] == 'touch'}
    return lo == 0 and 2 ** 33 <= hi and any(a[0] == 'mul' and a[1] == v and a[2] in touched and a[3] in touched
                                             for a in sp)


def mul_exp(v, lo, hi, sp):
    """`CoreMode.mulExpS`: `mul_rc_exp` or `mul_touch_exp`."""
    return mul_rc_exp(v, lo, hi, sp) or mul_touch_exp(v, lo, hi, sp)


def val_exp_r(body, v, lo, hi):
    """`CoreMode.valExpRB`: `val_exp`, or `v` range checked on the spine (`rc_exp`), or a product of the spine
    (`mul_exp`)."""
    sp = spine_atoms(body)
    return val_exp(body, v, lo, hi) or rc_exp(v, lo, hi, sp) or mul_exp(v, lo, hi, sp)


def param_exp(L, k, params, v, lo, hi):
    """`CoreMode.paramExpB`: `v` is a parameter of `k` whose own carried bound in `L` is within `lo, hi`."""
    return any(g == k and p < len(params) and params[p] == v and lo <= lo2 and hi2 <= hi for g, p, lo2, hi2 in L)


def carry_misses(L):
    """`CoreMode.carryExpB` over the whole program: the call sites of a listed `(callee, parameter, lo, hi)` whose argument
    its caller neither pins so nor carries so from its own parameter."""
    out = []
    for k, (params, body) in sorted(I.CORE.items()):
        for s in I.stmts(body):
            sites = [(s[1], s[2])] if s[0] == 'call' else [(s[2], s[3])] if s[0] == 'callIf' else \
                [(f, s[3]) for f in s[2]] if s[0] == 'dispatch' else []
            for f, args in sites:
                for g, p, lo, hi in L:
                    if g == f and not (p < len(args) and (val_exp_r(body, args[p], lo, hi) or
                                                           param_exp(L, k, params, args[p], lo, hi))):
                        out.append((k, f, p))
    return out


def straight(body):
    """Atoms, branches and `match`es of atoms (`callc.top_ok`), and one final `ret`."""
    import callc
    return set(callc.kinds(body, collections.Counter())) <= {'a', 'ret', 'ite', 'match'} and \
        all(callc.top_ok(s) for s in body) and sum(1 for s in body if s[0] == 'ret') == 1 and body[-1][0] == 'ret'


# A leaf that guarantees at least this many cells in runs of constant bounds is checked with calls: that check
# covers a run whole (`heaploc.collect`), where the check without calls states each cell (`route.promised`).
RUN_CELLS = 1024


def run_cells(G):
    """The cells of the runs of constant bounds the signature guarantees (`postR`)."""
    return sum(hi[1] - lo[1] for _, lo, hi, _, _ in G['postR'] if lo[0] == 'num' and hi[0] == 'num')


def leaf_candidates():
    """Straight-line bodies the check without calls leaves uncovered, or whose mode signature guarantees
    pointer runs (`postP`), which that check does not state, or long runs of constant bounds (`RUN_CELLS`),
    which it states cell by cell."""
    import heap, route
    S = route.sigs()
    import callc
    return sorted(k for k in heap.scope_fns() if straight(I.CORE[k][1]) and
                  (heap.Fn(k).run().fail is not None or (k in S and (S[k]['postP'] or run_cells(S[k]) >= RUN_CELLS))
                   or callc.has_fa(I.CORE[k][1])))


def feature_sets(k, saved):
    """The feature sets `k`'s certificate is solved under, in order: its rule file's, then these features, then the
    check with calls' own (`saved`: `ptr`, `pfr`), then the arms' growing blocks (`armblock`, `ab`), each with residuals
    of families; `nohs`: no upper bound met by its next's fact, whose residual is of no family; a dispatch's returned
    pointer (`retP`, `retM`: `vp`) with a loop's runs at its conditional entry (`callIfR`); then the range checks' and
    its own families' facts and runs (`fam`), alone and with the arms' blocks; last, the continuations in each branch
    with runs made up from pieces (`dup`, `chain`)."""
    return VT_FEATS.get(k, ()) + (
        FEATURES, saved, FEATURES | {'armblock'}, FEATURES | {'dup'}, FEATURES | {'jt'}, FEATURES | {'dup', 'nohs'},
        FEATURES | {'retP', 'retM', 'callIfR'}, FEATURES | {'fam'}, FEATURES | {'armblock', 'fam'},
        FEATURES | {'dup', 'chain'})


@contextlib.contextmanager
def hooked():
    """`callc`'s solver with the families' hooks (a strided table's reads, the selectors', exponents', range checks' and
    each function's own facts, the runs its own families place) and these features; yields the features before, which
    it restores."""
    import callc
    saved = set(I.F)
    I.F.clear()
    I.F.update(FEATURES)
    EM = callc._em()
    base, EM.Solver.pt = cs_reads(EM)
    basef, EM.Solver.fact = sel_facts(EM)
    _, EM.Solver.fact = expq_facts(EM)
    _, EM.Solver.fact = fn_facts(EM)
    _, EM.Solver.fact = fam_facts(EM)
    baser, EM.Solver.run1 = fam_runs(EM)
    try:
        yield saved
    finally:
        I.F.clear()
        I.F.update(saved)
        EM.Solver.pt = base
        EM.Solver.fact = basef
        EM.Solver.run1 = baser


def solve(k, saved, f):
    """`f()` under `k`'s feature sets in turn (`feature_sets`), inside `hooked`: `(its value, None)` at the first that
    raises no `callc.No`, else `(None, the first failure)`."""
    import callc
    err = None
    try:
        for feats in feature_sets(k, saved):
            I.F.clear()
            I.F.update(feats)
            try:
                return f(), None
            except callc.No as e:
                err = err or e
    finally:
        I.F.clear()
        I.F.update(FEATURES)
    return None, err


def extend(out, why, S, verbose=False):
    """`callc`'s results, with the bodies it closes only with residuals of families."""
    import callc
    saved = set(I.F)
    I.F.clear()
    I.F.update(FEATURES)
    EM = callc._em()
    base, EM.Solver.pt = cs_reads(EM)
    basef, EM.Solver.fact = sel_facts(EM)
    _, EM.Solver.fact = expq_facts(EM)
    _, EM.Solver.fact = fn_facts(EM)
    _, EM.Solver.fact = fam_facts(EM)
    baser, EM.Solver.run1 = fam_runs(EM)
    got, lost = {}, collections.Counter()

    def tries(k):
        return feature_sets(k, saved)

    def attempt(ki):
        # candidate `k` at its `i`-th feature set: its result or why not, and the seconds it took
        k, i = ki
        t = time.monotonic()
        I.F.clear()
        I.F.update(tries(k)[i])
        try:
            r = callc.infer_one(k, S, allow=res_ok)
        except callc.No as e:
            return None, e, time.monotonic() - t
        finally:
            I.F.clear()
            I.F.update(FEATURES)
        return r, None, time.monotonic() - t
    try:
        cands = [k for k in callc.candidates() if k not in out] + [k for k in leaf_candidates() if k not in out]
        # each candidate at its first feature set, then each one left open at each of its others (the slowest
        # candidates' first, by their first attempt, so that the longest attempts do not start last), every attempt on
        # its own in a worker process (`pmap.py`); a candidate takes its first attempt that closes it, as if tried in turn
        att = {(k, 0): x for k, x in zip(cands, pmap(attempt, [(k, 0) for k in cands]))}
        left = sorted((k for k in cands if att[(k, 0)][0] is None), key=lambda k: -att[(k, 0)][2])
        rest = [(k, i) for k in left for i in range(1, len(tries(k)))]
        att.update(zip(rest, pmap(attempt, rest)))
        for k in cands:
            xs = [att[(k, i)] for i in range(len(tries(k))) if (k, i) in att]
            r = next((r for r, _, _ in xs if r is not None), None)
            if r is None:
                lost[str(xs[0][1]).split(':')[0]] += 1
                if verbose == 'why':
                    print(k, 'with residuals:', '; '.join(sorted({str(e) for _, e, _ in xs})))
                continue
            got[k] = r
    finally:
        I.F.clear()
        I.F.update(saved)
        EM.Solver.pt = base
        EM.Solver.fact = basef
        EM.Solver.run1 = baser
    for k, r in got.items():
        out[k] = r
    if verbose:
        print('calls with residuals: %d of %d candidates' % (len(got), len(cands)), dict(lost.most_common()))
    return got


# the core IR's blocks listed at import, before any worker process forks (`pmap.py`)
_kept()
