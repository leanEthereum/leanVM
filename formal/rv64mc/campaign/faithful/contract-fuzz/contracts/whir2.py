# Wave W2's freeze (`Rv64mcFaithful/ProofF/Whir/StackedOpening/{Contract,Cuts}.lean`, `Whir/Callees.lean`,
# `Shared/Contracts/Whir.lean`): `verify_stacked_opening`'s contract `VsoC` and its cut predicates, and its callee
# contracts `ReadOodC`, `NovelEvalC`, `GluedEvalC`, `Closure1C`, each against a Python port of its Model function
# (`Rv64mc/Model/Whir.lean`: `verifyStackedOpeningRust`, `whirLevelsRust`, `readOodRust`, `novelEvalRust`,
# `GluedWeightRust.evaluate`, `StackWeightRust.evaluate`), definition by definition, built on `t2`, `t2b` and `whir`'s
# ports. A cut predicate checks every conjunct of its Lean cut, in the Lean's order, and names the first that fails.
# `MUT` names a deliberate mutation (a negative control):
#   w2-pre-root-apart   `VsoPre` drops the root's apartness from the transcript (a Pre conjunct)
#   w2-stop-nofail      `VsoC`'s stop allows no Model failure (a stop; caught only by a run that stops)
#   w2-stop-room        `VsoC`'s stop's `Room` term `vsoP` zero (a stop; the peak check reads it)
#   w2-pre-claims-len   `VsoPre`'s claims slice one claim longer (a Pre)
#   w2-xs-tag           the `XS` cut (`StackedClaims`, an error cut) expects code 28
#   w2-res-swap         the exit cuts' `Res` swaps `Ok` and `none` (an error cut: `M`, `D0` to `D3`, `XC`, `X`)
#   w2-c4-alphas        the `C4` cut expects one alpha fewer
#   w2-novel-p          `NovelEvalC`'s peak without the reserve's buffers
#   w2-glued-fail       `GluedEvalC`'s failure drops the length test
#   rv-pre-root-cb      `VsoPre` drops the claims' blocks' apartness from the root (the reviewer's; a Pre conjunct)
#   rv-pre-root-slice   `VsoPre` drops the claims' slice's apartness from the root (a Pre conjunct)
#   rv-pre-root-pb      `VsoPre` drops the proof blocks' apartness from the root (a Pre conjunct)
#   w2-c4-al-off        the `C4` cut expects `|alphas| = aBefore + f + 1` (round 4, G1)
#   w2-glued-k-strict   `Lv`'s `GluedFits` asks a `Queries` claim's level `k < ℓ` (round 4, G2: refuted at C10, C10a)
#   w2-glued-len-off    the `C2` cut expects `|glued| = 2 ℓ + 1` (round 5, R4-3)
#   w2-alphas-cap-off   `LcAt` expects `alphas`' capacity `collectCap (|alphas| + ga) + 1` (round 5, R4-3)
#   w2-glued-cap-off    `LcAt` expects `glued`'s capacity `collectCap |glued| + 1` (round 5, R4-3)
#   w2-hp-nogrow        `Lv`'s `Hp` drops `grownP` (round 5, R4-3: the growth spent must be charged)
#   w2-nf-q-off, w2-nf-words-off, w2-nf-row-off, w2-nf-high-off
#                       `NF` expects `|queries| = q + 1`, `|words| = |queries| + 1`, rows of `leafWords + 1`,
#                       `|high| = f + 1` (round 5, R4-1, R4-2)
#   w2-fn-q-off, w2-fn-words-off, w2-fn-row-off
#                       the same three in `FN` (round 5, R4-1, R4-2)
#   w2-gl-q-off         `Gl` expects `|queries| = q + 1` (round 6, R5-1: C10's `GluedFits` reads it)
#   w2-root-len-off     `RootWordsAt` (`ReadsAt`, `Gl`) expects `|next_root| = 33` (round 7)
#   w2-nf-ood-off       `NF` expects `|oodPoint| = logN - |alphas| + 1` (round 7: C9's `x11` at 976)
#   w2-c7a-cap-below    `C7aAt`'s `what` read at its capacity less one, below its length (round 7)
#   w2-qc-below         `FN`'s and `Term`'s queries read at their capacity (`x27`) less one (round 7)
#   w2-tc-below         `Term`'s `tail` read at its capacity (`x22`) less one (round 7)
#   w2-gl-lam-off       `Gl` expects `lambda`'s low limb flipped in `0x10` (round 7: C10a reads `0x8` to `0x28`)
#   w2-row-ptr-off      `ReadsAt`'s and `FN`'s word rows looked up as blocks 8 bytes on (round 7, T7-1: `KSliceAtH`)
# `w2-hp-nogrow` is refuted only in the bound-carrying mode (`fuzz_vso.py --bound`, `contracts.common.bound_cut`).
# Standard library only.
import copy
from contracts.common import Contract, MUT, read_ok, dst_ok, apart, stop_exact, BOT, TOP, ALLOC, ALLOC_SIZE, \
    STACKLIM, STACKTOP, in_window
from contracts.t2 import (read_transcript, sample, next_scalar_ref, grind_ref, Panic, sponge_eq, collect_p, collect_cap,
                          transc_pre, proof_blocks, TRANSCRIPT, PROOF, TR_STREAM, TR_OPENING, TR_CHECKED, M64)
from contracts.t2b import next_scalars, merkle_ref, sumcheck_ref, Err, alloc_p, heap_pre, sumcheck_p
from contracts.whir import (kmul, ksq, emul, eadd, mul_ke, lanes_of_rust, subspace_roots_rust, subspace_at,
                            derive_config_rust, SpongeR, sample_queries_rust, fold_row_rust)
from llff import align_size
import f1model

ONE, ZERO = (1, 0), (0, 0)
VSO_BASE = 0x800056a8
FRAME = 0x380
EQ_TAG, RING_TAG = 1 << 63, (1 << 63) + 1


def L(n):
    return VSO_BASE + 4 * n


class NoneM(Exception):
    """The Model's `none` without a panic (`TM.fail`, an `Err`)."""


# ---- the Model's pure functions ----
def esq(a):
    return emul(a, a)


def powers_m(b, n):
    out, p = [], ONE
    for _ in range(n):
        out.append(p)
        p = emul(p, b)
    return out


def dot_r(xs, ys):
    if len(xs) != len(ys):
        return None
    r = ZERO
    for x, y in zip(xs, ys):
        r = eadd(r, emul(x, y))
    return r


def eq_eval_r(xs, ys):
    if len(xs) != len(ys):
        return None
    r = ONE
    for x, y in zip(xs, ys):
        r = emul(r, eadd(eadd(ONE, x), y))
    return r


def novel_basis_r(what, count):
    basis = [1]
    for v in what:
        if count <= len(basis):
            break
        basis = basis + [kmul(b, v) for b in basis]
    return basis[:count] if count <= len(basis) else None


def novel_eval_r(cs, what):
    b = novel_basis_r(what, len(cs))
    if b is None:
        return None
    r = ZERO
    for p, k in zip(cs, b):
        r = eadd(r, mul_ke(p, k))
    return r


def subspace_new(mu):
    roots = subspace_roots_rust(mu)
    return None if roots is None else (roots, [f1model.kinv(r) for r in roots])


def roots_len(mu):
    roots = subspace_roots_rust(mu)
    return 0 if roots is None else len(roots)


def induced_weight_r(ml, qs, qw, point):
    if len(point) != ml:
        return None
    sub = subspace_new(ml)
    if sub is None:
        return None
    total = ZERO
    for w, q in zip(qw, qs):
        what = subspace_at(sub[0], sub[1], q)
        prod = w
        for c, v in zip(point, what):
            prod = emul(prod, eadd(ONE, mul_ke(c, 1 ^ v)))
        total = eadd(total, prod)
    return total


def glued_eval_r(g, x):
    if g[0] == 'ood':
        return eq_eval_r(g[1], x)
    _, ml, qs, qw = g
    return induced_weight_r(ml, qs, qw, x)


def ring_eval_r(w, rp):
    pt, co = w
    if len(pt) != len(rp):
        return None
    total, fro = ZERO, list(pt)
    for c in co:
        prod = c
        for i, ch in enumerate(rp):
            prod = emul(prod, eadd(eadd(ONE, fro[i]), ch))
            fro[i] = esq(fro[i])
        total = eadd(total, prod)
    return total


def selector_point(sel, length):
    return [((sel >> b) & 1, 0) for b in range(length)]


def eq_above_r(var, idx, point):
    return eq_eval_r(selector_point(idx >> (var % 64), max(0, len(point) - var)), point[var:])


def stack_weight_eval_r(w, x):
    if w[0] == 'eq':
        return eq_eval_r(w[1], x)
    if w[0] == 'ring':
        return ring_eval_r(w[1], x)
    _, (var, idx), rw = w
    above = eq_above_r(var, idx, x)
    v = ring_eval_r(rw, x[:var])
    return None if above is None or v is None else emul(above, v)


def basis_r(cs, scales, point):
    ws = []
    for w, _ in cs:
        v = stack_weight_eval_r(w, point)
        if v is None:
            return None
        ws.append(v)
    return dot_r(scales, ws)


def mle_r(mle, point):
    if not (len(point) < 64 and len(mle) == 1 << len(point)):
        return None
    cur = list(mle)
    for r in point:
        cur = [eadd(cur[2 * i], emul(eadd(cur[2 * i], cur[2 * i + 1]), r)) for i in range(len(cur) // 2)]
    return cur[0] if cur else ZERO


def placed_fits(n, cs):
    return all(w[0] != 'placed' or w[1][0] <= n for w, _ in cs)


# ---- peaks (`Callees.lean`, `Contract.lean`) ----
def powers_p(n):
    return 0 if n == 0 else align_size(16 * n)


def eq_above_p(d):
    return 0 if d == 0 else align_size(16 * d)


def mle_p(t, n):
    if n < 64 and t == 1 << n:
        return align_size(16 * t) + (align_size(16 * 1408) if 256 <= t // 2 else 0)
    return 0


def merkle_p(lw, q):
    return max(alloc_p(8 * lw), alloc_p(16 * q))


def read_ood_p(v):
    return alloc_p(16 * v)


def novel_grow_p(count, what_len, length, cap):
    s = 0
    for _ in range(what_len):
        if count <= length:
            break
        cap2 = max(2 * cap, 2 * length, 4) if cap < 2 * length else cap
        s += alloc_p(8 * length)
        if cap < 2 * length and 'w2-novel-p' not in MUT:
            s += alloc_p(8 * cap2)
        length, cap = 2 * length, cap2
    return s


def novel_p(count, what_len):
    return alloc_p(8) + novel_grow_p(count, what_len, 1, 1)


def subspace_p(mu, q):
    rl = roots_len(mu)
    return (48 * mu + 128) + alloc_p(8 * rl) + q * alloc_p(8 * rl)


def glued_p(g, x):
    if g[0] == 'ood':
        return 0
    _, ml, qs, qw = g
    return subspace_p(ml, min(len(qs), len(qw))) if ml == len(x) else 0


def ring_eval_p(w):
    return alloc_p(16 * len(w[0]))


def stack_weight_p(n, w):
    if w[0] == 'eq':
        return 0
    if w[0] == 'ring':
        return ring_eval_p(w[1])
    return eq_above_p(max(0, n - w[1][0])) + ring_eval_p(w[2])


def closure1_p(n, cs):
    return alloc_p(16 * len(cs)) + sum(stack_weight_p(n, w) for w, _ in cs)


def collect_caps(n):
    from contracts.t2 import collect_caps as cc
    return cc(n)


def grow_glued_p(k):
    return sum(align_size(80 * c) for c in collect_caps(k))


def common_p(f, mu):
    return alloc_p(32 * f) + f * collect_p(4) + subspace_p(mu, 0)


def lanes_bp(f):
    return alloc_p(16 * (1 << (f % 64)))


def leaf_words(level, f):
    return (1 << (f % 64)) if level == 0 else 2 * (1 << (f % 64))


def query_nf_p(f, mu):
    return alloc_p(8 * roots_len(mu)) + novel_p(f, roots_len(mu)) + lanes_bp(f)


def nonfinal_p(level, f, mu, q):
    return (common_p(f, mu) + collect_p(2) + collect_p(f) + read_ood_p(mu) + alloc_p(8 * q) + powers_p(q) +
            merkle_p(leaf_words(level, f), q) + q * query_nf_p(f, mu))


def query_f_p(f, mu):
    return lanes_bp(f) + alloc_p(8 * roots_len(mu)) + novel_p((1 << (mu % 64)) + f, roots_len(mu))


def final_p(cs, level, f, mu, q, a, prev):
    return (common_p(f, mu) + collect_p((1 << (mu % 64)) + f) + alloc_p(8 * q) + merkle_p(leaf_words(level, f), q) +
            q * query_f_p(f, mu) + alloc_p(24 * mu) + sumcheck_p(3, mu) + 2 * alloc_p(16 * (a + mu)) +
            closure1_p(a + mu, cs) + sum(subspace_p(m, qq) for m, qq in prev) + mle_p(1 << (mu % 64), mu))


def level_params(log_n, cfg):
    """Per level: `(level, f, mu, q, a, prev, final)` as `levelsP` walks them."""
    rates, folds, queries = cfg
    out, a, prev = [], 0, []
    for level, (f, _r) in enumerate(zip(folds, rates)):
        mu = max(0, log_n - (a + f))
        q = queries[level] if level < len(queries) else 0
        fin = level == len(folds) - 1
        out.append((level, f, mu, q, a + f, list(prev), fin))
        if fin:
            break
        prev.append((mu, q))
        a += f
    return out


def pre_p(n):
    return alloc_p(16 * n) + powers_p(n) + 256


def base_p(n, cfg):
    _, folds, _ = cfg
    return pre_p(n) + collect_p(sum(folds)) + grow_glued_p(2 * (len(folds) - 1))


def level_cost(cs, lp):
    level, f, mu, q, a, prev, fin = lp
    return final_p(cs, level, f, mu, q, a, prev) if fin else nonfinal_p(level, f, mu, q)


def vso_p(log_n, rate, cs):
    cfg = derive_config_rust(log_n, rate)
    if cfg is None:
        return pre_p(len(cs))
    return base_p(len(cs), cfg) + sum(level_cost(cs, lp) for lp in level_params(log_n, cfg))


def prefix_p(log_n, cfg, cs, level):
    return base_p(len(cs), cfg) + sum(level_cost(cs, lp) for lp in level_params(log_n, cfg)[:level])


# ---- memory readers ----
def evec(e, a, limit=1 << 20):
    cap, ptr, ln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
    if ln > limit or ln > cap:
        return None
    return [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(ln)]


def evec_blocks(e, a, sz=16):
    cap, ptr = e.peek(a), e.peek(a + 8)
    return [(ptr, align_size(sz * cap))] if cap else []


def read_weight(e, a):
    """`StackWeightAtH`: the weight and its blocks (point's, then coefficients')."""
    w0 = e.peek(a)
    if w0 == EQ_TAG:
        return ('eq', evec(e, a + 8)), evec_blocks(e, a + 8)
    if w0 == RING_TAG:
        return ('ring', (evec(e, a + 8), evec(e, a + 32))), evec_blocks(e, a + 8) + evec_blocks(e, a + 32)
    return (('placed', (e.peek(a + 48), e.peek(a + 56)), (evec(e, a), evec(e, a + 24))),
            evec_blocks(e, a) + evec_blocks(e, a + 24))


def read_claims(e, ptr, n, limit=1 << 12):
    if n > limit:
        return None, None
    cs, bs = [], []
    for k in range(n):
        w, b = read_weight(e, ptr + 80 * k)
        cs.append((w, (e.peek(ptr + 80 * k + 64), e.peek(ptr + 80 * k + 72))))
        bs += b
    return cs, bs


def weight_ok(w):
    if w[0] == 'eq':
        return w[1] is not None
    if w[0] == 'ring':
        return None not in w[1]
    return None not in w[2]


def read_glued_weight(e, a):
    if e.peek(a) == M64:
        return ('ood', evec(e, a + 8)), evec_blocks(e, a + 8)
    cap, ptr, ln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
    qs = [e.peek(ptr + 8 * k) for k in range(min(ln, 1 << 16))]
    return (('queries', e.peek(a + 48), qs, evec(e, a + 24)),
            ([(ptr, align_size(8 * cap))] if cap else []) + evec_blocks(e, a + 24))


def read_glued_vec(e, a):
    """`VecAtH 80 GluedClaimAtH` at `a`: the claims `(scalar, fold_start, weight)` and the blocks (the buffer, then
    each claim's)."""
    cap, ptr, ln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
    if ln > cap or ln > 1 << 10:
        return None, None
    out, bs = [], ([(ptr, align_size(80 * cap))] if cap else [])
    for k in range(ln):
        g, b = read_glued_weight(e, ptr + 80 * k)
        out.append(((e.peek(ptr + 80 * k + 56), e.peek(ptr + 80 * k + 64)), e.peek(ptr + 80 * k + 72), g))
        bs += b
    return out, bs


def root_bytes(e, a):
    return bytes(e.get_bytes(a, 32))


def halves_digest(h0, h1):
    return b''.join(w.to_bytes(8, 'little') for w in (h0[0], h0[1], h1[0], h1[1]))


# ---- the Model's `verify_stacked_opening`, recording every cut's state ----
def sponge_obj(t):
    s = t['sponge']
    return SpongeR(s['state'], s['pending'], s['n'], s['ground'])


def sponge_back(t, so):
    t['sponge'] = {'state': list(so.state), 'pending': list(so.pending) + [(0, 0, 0)] * (4 - len(so.pending)),
                   'n': so.n, 'ground': so.ground}


def ns(e, t, n):
    try:
        return next_scalars(e, t, n)
    except Err:
        raise NoneM()


def grind(e, t, bits):
    if grind_ref(e, t, bits) == 'err':
        raise NoneM()


def queries_m(t, bl, count):
    r = sample_queries_rust(sponge_obj(t), bl, count)
    if r is None:
        raise NoneM()
    qs, so = r
    sponge_back(t, so)
    return qs


def snapt(t):
    return copy.deepcopy(t)


def vso_ref(e, t, root, log_n, rate, cs):
    """The Model's run from transcript `t` (mutated), and every intermediate state the cuts name (`rec`)."""
    rec = {'t0': snapt(t), 'levels': [], 'outcome': None}
    try:
        values = [v for _, v in cs]
        if not len(cs) <= 512:
            raise NoneM()
        ch = sample(t['sponge'])
        rec['ch'] = ch
        scales = powers_m(ch, len(cs))
        rec['scales'], rec['t1'] = scales, snapt(t)
        target = dot_r(scales, values)
        if target is None:
            raise Panic()
        rec['target'] = target
        cfg = derive_config_rust(log_n, rate)
        if cfg is None:
            raise NoneM()
        rec['cfg'] = cfg
        rates, folds, queries = cfg
        claim, alphas, glued, cur = target, [], [], root
        zipped = list(zip(folds, rates))
        level = 0
        while True:
            if level >= len(zipped):
                raise NoneM()
            f, r = zipped[level]
            lv = {'level': level, 'f': f, 'r': r, 't': snapt(t), 'claim': claim, 'alphas': list(alphas),
                  'glued': copy.deepcopy(glued), 'root': cur, 'rounds': []}
            rec['levels'].append(lv)
            rounds = []
            for j in range(f):
                st = {'t': snapt(t), 'claim': claim, 'alphas': list(alphas), 'rounds': list(rounds)}
                lv['rounds'].append(st)
                table = ns(e, t, 4)
                u0, w, c0, c1 = table
                grind(e, t, 7)
                alpha = sample(t['sponge'])
                beta = sample(t['sponge'])
                st.update(table=table, alpha=alpha, beta=beta, t3a=snapt(t))
                inner = eadd(eadd(eadd(u0, claim), emul(alpha, w)), emul(beta, eadd(c0, c1)))
                claim = eadd(eadd(u0, emul(beta, c0)), emul(alpha, inner))
                alphas.append(alpha)
                rounds.append((alpha, beta))
            lv.update(claim4=claim, alphas4=list(alphas), rounds4=list(rounds), t4=snapt(t))
            mu = max(0, log_n - len(alphas))
            sub = subspace_new(mu)
            if sub is None:
                raise NoneM()
            bl = (1 << ((mu + r) % 64)) & M64
            lanes = 1 << (f % 64)
            lw = lanes if level == 0 else 2 * lanes
            lv.update(mu=mu, sub=sub, bl=bl, lw=lw)
            q = queries[level] if level < len(queries) else 0
            lv['q'] = q
            if level == len(folds) - 1:
                lv['final'] = True
                folded = ns(e, t, (1 << (mu % 64)) + f)
                grind(e, t, 17)
                qs = queries_m(t, bl, q)
                k, words = merkle_ref(e, t, None, cur, bl, qs, lw)
                if k != 'ok':
                    raise NoneM()
                words = [ws for _, ws in words]
                lv.update(folded=folded, qs=qs, words=words, t12=snapt(t), checks=[])
                if t['checked'] & 1:
                    for x, row in zip(qs, words):
                        value = fold_row_rust(lanes_of_rust(level, row), x, rounds)
                        expected = novel_eval_r(folded, subspace_at(sub[0], sub[1], x))
                        lv['checks'].append((value, expected))
                        if value is None or expected is None:
                            raise Panic()
                        if value != expected:
                            raise NoneM()
                kind, tail, claim2 = sumcheck_ref(e, t, claim, 3, [None] * mu)
                if kind != 'ok':
                    raise NoneM() if kind == 'err' else Panic()
                lv.update(tail=tail, claim15=claim2, t15=snapt(t))
                if not (t['checked'] & 1):
                    rec['outcome'] = 'ok'
                    break
                point = alphas + tail
                lf = folds[0] if folds else 0
                rot = point[lf:] + point[:lf]
                w0 = basis_r(cs, scales, rot)
                lv.update(point=point, rot=rot, w0=w0)
                if w0 is None:
                    raise Panic()
                wt, ws_ = w0, []
                for g in glued:
                    v = glued_eval_r(g[2], point[g[1]:])
                    if g[2][0] == 'ood' and len(g[2][1]) != len(point[g[1]:]):
                        raise Panic()
                    if v is None:
                        raise NoneM()
                    wt = eadd(wt, emul(g[0], v))
                    ws_.append(wt)
                lv.update(w=wt, wsteps=ws_)
                residual = mle_r(folded[:1 << (mu % 64)], tail)
                lv['residual'] = residual
                if residual is None or emul(wt, residual) != claim2:
                    raise NoneM()
                rec['outcome'] = 'ok'
                break
            lv['final'] = False
            nf = folds[level + 1] if level + 1 < len(folds) else 0
            halves = ns(e, t, 2)
            next_root = halves_digest(halves[0], halves[1])
            high = ns(e, t, f)
            grind(e, t, 15)
            z = []
            for _ in range(mu):
                z.append(sample(t['sponge']))
            k, ood_v = next_scalar_ref(e, t)
            if k == 'err':
                raise NoneM()
            t['off'] += 1
            grind(e, t, 17)
            qs = queries_m(t, bl, q)
            lam = sample(t['sponge'])
            qw = powers_m(lam, len(qs))
            k, words = merkle_ref(e, t, None, cur, bl, qs, lw)
            if k != 'ok':
                raise NoneM()
            words = [ws for _, ws in words]
            lv.update(halves=halves, next_root=next_root, high=high, ood=(z, ood_v), qs=qs, lam=lam, qw=qw,
                      words=words, t6=snapt(t))
            batched, bsteps, fcs, whats = ZERO, [ZERO], [], []
            for (x, row), wq in zip(zip(qs, words), qw):
                what = subspace_at(sub[0], sub[1], x)
                corr = novel_eval_r(high, what)
                if corr is None:
                    raise Panic()
                corr = mul_ke(corr, what[mu] if mu < len(what) else 0)
                fo = fold_row_rust(lanes_of_rust(level, row), x, rounds)
                if fo is None:
                    raise Panic()
                batched = eadd(batched, emul(wq, eadd(fo, corr)))
                bsteps.append(batched)
                fcs.append(eadd(fo, corr))
                whats.append(len(what))
            lv.update(batched=batched, bsteps=bsteps, fcs=fcs, whats=whats)
            claim = eadd(claim, emul(lam, ood_v))
            glued.append((lam, len(alphas), ('ood', z)))
            lam2 = emul(lam, lam)
            claim = eadd(claim, emul(lam2, batched))
            glued.append((lam2, len(alphas), ('queries', mu, qs, qw)))
            cur = next_root
            level += 1
        rec['tN'] = snapt(t)
    except NoneM:
        rec['outcome'] = 'err'
    except Panic:
        rec['outcome'] = 'panic'
    return rec


def tr_eq(e, a, want):
    got = read_transcript(e, a)
    for k in ('proof', 'off', 'opening', 'checked'):
        if got[k] != want[k]:
            return 'Tr: %s' % k
    return None if sponge_eq(e, a, want['sponge']) else 'Tr: sponge'


def in_heap_b(b):
    return b[0] % 8 == 0 and BOT <= b[0] and b[0] + b[1] <= TOP


def off_free_c(c, a, n):
    from contracts.t2b import off_free
    return off_free(c, a, n)


# ---- `VsoC` ----
class VsoC(Contract):
    """`verify_stacked_opening`: scoped, two-sided, the exact stop (`Contract.lean`)."""
    name = 'VsoC'
    modules = ('Verifier.VerifyStackedOpening',)
    stops = True
    shape = 'scoped'

    def args(self, c):
        R = c.regs
        cs, cb = read_claims(c.emu, R[14], R[15])
        return cs, cb

    def pre(self, c):
        R, e, sp = c.regs, c.emu, c.sp
        r = transc_pre(c, R[10])
        if r:
            return r
        q = e.peek(R[10] + 328)
        bs = proof_blocks(e, q)
        if any(c.cap.live.get(b, (None,))[0] != s for b, s in bs):
            return 'a proof block not in use'
        if not off_free_c(c, R[10], TRANSCRIPT) or not off_free_c(c, q, PROOF):
            return 'transcript or Proof in the free heap'
        a1 = R[11]
        if a1 % 8 or not read_ok(sp, a1, 32) or not dst_ok(sp, a1, 32) or not off_free_c(c, a1, 32):
            return 'root: aligned, ReadOk, DstOk, OffFree'
        if 'w2-pre-root-apart' not in MUT and not apart(a1, 32, R[10], TRANSCRIPT):
            return 'root meets the transcript'
        if not apart(a1, 32, q, PROOF) or ('rv-pre-root-pb' not in MUT and any(not apart(b, s, a1, 32) for b, s in bs)):
            return 'root meets the Proof or a proof block'
        n = R[15]
        cs, cb = self.args(c) if 'w2-pre-claims-len' not in MUT else read_claims(e, R[14], n + 1)
        if cs is None or any(not weight_ok(w) for w, _ in cs):
            return 'StackClaimsSliceH'
        if R[14] + 80 * n >= 1 << 64:
            return 'claims end'
        if n and (R[14] % 8 or not read_ok(sp, R[14], 80 * n) or not off_free_c(c, R[14], 80 * n) or
                  not apart(R[14], 80 * n, R[10], TRANSCRIPT) or
                  ('rv-pre-root-slice' not in MUT and not apart(R[14], 80 * n, a1, 32))):
            return 'claims slice'
        for b, s in cb:
            if c.cap.live.get(b, (None,))[0] != s or not in_heap_b((b, s)):
                return 'a claim block not in use or not in the heap'
            if not apart(b, s, R[10], TRANSCRIPT) or ('rv-pre-root-cb' not in MUT and not apart(b, s, a1, 32)):
                return 'a claim block meets the transcript or the root'
        return None if placed_fits(R[12], cs) else 'PlacedFits'

    def snap(self, c):
        R, e = c.regs, c.emu
        cs, _ = self.args(c)
        t = read_transcript(e, R[10])
        rec = vso_ref(e, t, root_bytes(e, R[11]), R[12], R[13], cs)
        rec['cs'] = cs
        rec['live0'] = dict(c.cap.live)
        rec['tau'] = c.tau
        return rec

    def P(self, c):
        cs, _ = self.args(c) if c.data is None else (c.data['cs'], None)
        p = vso_p(c.regs[12], c.regs[13], cs)
        return 0 if 'w2-stop-room' in MUT else p

    def stop(self, c, x, mem):
        fail = c.data['outcome'] == 'panic' and 'w2-stop-nofail' not in MUT
        return stop_exact(c, x, self.P(c), fail)

    def post(self, c, r):
        d = c.data
        if d['outcome'] == 'panic':
            return 'returned where it panics (vsoFail)'
        if d['outcome'] != 'ok':
            return None if r[10] != M64 else 'Ok where the Model is none'
        if r[10] != M64:
            return 'not Ok where the Model is some'
        return tr_eq(c.emu, c.regs[10], d['tN'])

    def out(self, c, a):
        R = c.regs
        return R[10] <= a < R[10] + TRANSCRIPT or R[11] <= a < R[11] + 32

    def site(self, c):
        d = c.data
        return 'n %d; log_n %d; rate %d; %s' % (c.regs[15], c.regs[12], c.regs[13], d['outcome'] if d else '-')


# ---- the callees ----
class ReadOodC(Contract):
    """`read_ood(slot, transcript, vars)`: `alloc`, two-sided, the exact stop (`Shared/Contracts/Whir.lean`)."""
    name = 'ReadOodC'
    modules = ('Verifier.ReadOod',)
    stops = True
    shape = 'alloc'

    def pre(self, c):
        return heap_pre(c, c.regs[11], c.regs[10], 40)

    def snap(self, c):
        e, R = c.emu, c.regs
        t = read_transcript(e, R[11])
        try:
            if grind_ref(e, t, 15) == 'err':
                return 'err', None, t
            z = [sample(t['sponge']) for _ in range(R[12])]
            k, v = next_scalar_ref(e, t)
            if k == 'err':
                return 'err', None, t
            t['off'] += 1
            return 'ok', (z, v), t
        except Panic:
            return 'panic', None, t

    def P(self, c):
        return read_ood_p(c.regs[12])

    def D(self, c):
        return read_ood_p(c.regs[12])

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), c.data[0] == 'panic')

    def post(self, c, r):
        kind, val, t = c.data
        e, res, a = c.emu, c.regs[10], c.regs[11]
        if kind == 'panic':
            return 'returned where absorb panics'
        if kind == 'err':
            return None if e.peek(res) == M64 else 'Err niche'
        z, v = val
        if e.peek(res) != c.regs[12]:
            return 'capacity not vars'
        if evec(e, res) != z:
            return 'z differs'
        if (e.peek(res + 24), e.peek(res + 32)) != v:
            return 'value differs'
        return tr_eq(e, a, t)

    def bufs(self, c, r):
        e, res = c.emu, c.regs[10]
        if c.data[0] != 'ok' or e.peek(res) == 0:
            return []
        return [(e.peek(res + 8), align_size(16 * e.peek(res)))]

    def out(self, c, a):
        R = c.regs
        return R[10] <= a < R[10] + 40 or R[11] <= a < R[11] + TRANSCRIPT


def kept(c, a, n):
    """`KeptH env live [] sp a n`: no byte in the callee's write set without `Out` (stack below `sp`, the static, a
    free hole)."""
    if n == 0:
        return True
    if a < c.sp and STACKLIM < a + n:
        return False
    if a < ALLOC + ALLOC_SIZE and ALLOC < a + n:
        return False
    lo, hi = max(a, BOT), min(a + n, TOP)
    while lo < hi:
        b = c.cap.block_at(lo)
        if b is None:
            return False
        lo = b[0] + b[1]
    return True


def eslice_ok(c, ptr, n):
    return n == 0 or (ptr % 8 == 0 and in_window(ptr, 16 * n) and (ptr + 16 * n <= STACKLIM or c.sp <= ptr))


def eslice(e, ptr, n):
    return [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(n)]


class NovelEvalC(Contract):
    name = 'NovelEvalC'
    modules = ('Verifier.Whir.NovelEval',)
    stops = True
    shape = 'scoped'

    def pre(self, c):
        R = c.regs
        if R[11] > 1 << 20 or R[13] > 1 << 12:
            return 'lengths'
        if not eslice_ok(c, R[10], R[11]) or not kept(c, R[10], 16 * R[11]):
            return 'coefficients'
        if R[13] and (R[12] % 8 or not in_window(R[12], 8 * R[13]) or
                      not (R[12] + 8 * R[13] <= STACKLIM or c.sp <= R[12])) or not kept(c, R[12], 8 * R[13]):
            return 'what'
        return None

    def snap(self, c):
        e, R = c.emu, c.regs
        cs = eslice(e, R[10], R[11])
        what = [e.peek(R[12] + 8 * k) for k in range(R[13])]
        return novel_eval_r(cs, what)

    def P(self, c):
        return novel_p(c.regs[11], c.regs[13])

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), c.data is None)

    def post(self, c, r):
        if c.data is None:
            return 'returned where the Model fails'
        return None if (r[10], r[11]) == c.data else 'value differs'


class GluedEvalC(Contract):
    name = 'GluedEvalC'
    modules = ('Verifier.Whir.GluedWeight.Evaluate',)
    stops = True
    shape = 'scoped'

    def pre(self, c):
        R, e = c.regs, c.emu
        if R[10] % 8 or not in_window(R[10], 24) or not (c.sp <= R[10] and R[10] + 24 <= STACKTOP or any(
                b <= R[10] and R[10] + 24 <= b + s for b, (s, _q) in c.cap.live.items())):
            return 'SlotH'
        if R[11] % 8 or not read_ok(c.sp, R[11], 56) or not kept(c, R[11], 56):
            return 'weight header'
        g, gb = read_glued_weight(e, R[11])
        if (g[0] == 'ood' and g[1] is None) or (g[0] == 'queries' and g[3] is None):
            return 'GluedWeightAtH'
        if any(c.cap.live.get(b, (None,))[0] != s or not in_heap_b((b, s)) for b, s in gb):
            return 'weight blocks'
        if R[13] > 1 << 12 or not eslice_ok(c, R[12], R[13]) or not kept(c, R[12], 16 * R[13]):
            return 'x'
        if not apart(R[10], 24, R[11], 56) or (R[13] and not apart(R[10], 24, R[12], 16 * R[13])):
            return 'slot apart'
        return None

    def snap(self, c):
        e, R = c.emu, c.regs
        g, _ = read_glued_weight(e, R[11])
        x = eslice(e, R[12], R[13])
        fail = g[0] == 'ood' and len(g[1]) != len(x) and 'w2-glued-fail' not in MUT
        return g, x, glued_eval_r(g, x), fail

    def P(self, c):
        g, x, _, _ = c.data
        return glued_p(g, x)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), c.data[3])

    def post(self, c, r):
        g, x, v, fail = c.data
        e, res = c.emu, c.regs[10]
        if v is None:
            if fail:
                return 'returned where eq_eval panics'
            return None if e.peek(res) == 1 else 'Err tag'
        return None if (e.peek(res), e.peek(res + 8), e.peek(res + 16)) == (0,) + v else 'Ok value'

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24


class Closure1C(Contract):
    name = 'Closure1C'
    modules = ('Verifier.VerifyStackedOpening.Closure1',)
    stops = True
    shape = 'scoped'

    def pre(self, c):
        R, e = c.regs, c.emu
        env = R[10]
        if env % 8 or not read_ok(c.sp, env, 24) or not kept(c, env, 24):
            return 'environment'
        cp, n, sr = e.peek(env), e.peek(env + 8), e.peek(env + 16)
        if n:
            if cp % 8 or not read_ok(c.sp, cp, 80 * n) or not kept(c, cp, 80 * n):
                return 'claims slice'
            cs, cb = read_claims(e, cp, n)
            if cs is None or any(not weight_ok(w) for w, _ in cs):
                return 'StackClaimsSliceH'
            if any(c.cap.live.get(b, (None,))[0] != s or not in_heap_b((b, s)) for b, s in cb):
                return 'claim blocks'
        else:
            cs = []
        if sr % 8 or not read_ok(c.sp, sr, 24) or not kept(c, sr, 24):
            return 'scales header'
        sp_, sn = e.peek(sr + 8), e.peek(sr + 16)
        if sn > 1 << 12 or not eslice_ok(c, sp_, sn) or not kept(c, sp_, 16 * sn):
            return 'scales'
        if R[12] > 1 << 12 or not eslice_ok(c, R[11], R[12]) or not kept(c, R[11], 16 * R[12]):
            return 'point'
        return None if placed_fits(R[12], cs) else 'PlacedFits'

    def snap(self, c):
        R, e = c.regs, c.emu
        env = R[10]
        cp, n, sr = e.peek(env), e.peek(env + 8), e.peek(env + 16)
        cs = read_claims(e, cp, n)[0] if n else []
        scales = eslice(e, e.peek(sr + 8), e.peek(sr + 16))
        pt = eslice(e, R[11], R[12])
        return cs, pt, basis_r(cs, scales, pt)

    def P(self, c):
        cs, pt, _ = c.data
        return closure1_p(len(pt), cs)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), c.data[2] is None)

    def post(self, c, r):
        v = c.data[2]
        if v is None:
            return 'returned where the Model fails'
        return None if (r[10], r[11]) == v else 'value differs'


from contracts.whir2_cuts import CUTS  # noqa: E402

CONTRACTS = {'whir2': [VsoC(), ReadOodC(), NovelEvalC(), GluedEvalC(), Closure1C()]}
