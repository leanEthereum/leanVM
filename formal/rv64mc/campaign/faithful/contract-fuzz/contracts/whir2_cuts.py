# The cut predicates of `verify_stacked_opening` (`Rv64mcFaithful/ProofF/Whir/StackedOpening/Cuts.lean`), wave W2's
# freeze. Each `w2-*` cut checks, at every visit of its label in a `VsoC` call, every conjunct of its Lean cut in the
# Lean's order against `VsoC`'s snapshot (`whir2.vso_ref`'s record of the Model's run: each cut's transcript state and
# ghosts), and names the first that fails:
#   `Fr`    sp, the thirteen saved registers (`FrameW` is capture's continuous frame check; `Static`: the config's
#           queries table words as at the entry)
#   `Args`  the slots 0xe0, 0xf8, 0x100, 0x110, 0xf0, 0x120
#   `ValsAt`, `ScAt`, `CfAt`, `Cf1`, `LcAt`, `RdAt`, the subspace, the reads, `Hp` (the function's blocks: the live
#           set less the entry's is exactly the union of the cut's components' blocks; every entry block still in
#           use with its size; the top at most `tau + delta`), `Tr` (the transcript at the cut's Model state), the
#           registers
#   `Rest`  by construction: the snapshot's state at the cut is the Model's on the path the run takes, and the cut's
#           ghosts are the snapshot's, so `X.run = k.run t'` holds of the Python port by its definition
# The visit's level, round and query come from the frame (0xe8, the rounds' length 0x2a0, the bytes left).
# Standard library only.
from contracts.common import MUT, bound_cut
from contracts.t2 import read_transcript, sponge_eq, collect_p, collect_cap, M64
from contracts.t2b import alloc_p, sumcheck_p
from contracts.whir import eadd, emul, fold_row_rust, lanes_of_rust, subspace_at, derive_config_rust
from contracts.field import clmul
from llff import align_size

VSO = 'Verifier.VerifyStackedOpening'
VSO_BASE = 0x800056a8
FRAME = 0x380
ALLOC = 0xa0002008
X7FF8 = 0x7ffffffffffffff8


def L(n):
    return VSO_BASE + 4 * n


def _call(cap):
    f = cap.stack[-1]
    for cc in f.cons or []:
        if cc.con.name == 'VsoC' and cc.data is not None:
            return f, cc.data
    return f, None


class Fail(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Fail(msg)


def W():
    from contracts import whir2
    return whir2


# ---- components ----
def fr(cap, f, d):
    sp = cap.x[2]
    need(sp == f.sp - FRAME, 'Fr: sp')
    saved = [(0x378, 1), (0x370, 8), (0x368, 9), (0x360, 18)] + [(0x358 - 8 * k, 19 + k) for k in range(9)]
    for o, r in saved:
        need(cap.peek(sp + o) == f.regs[r], 'Fr: saved x%d at %x' % (r, o))
    cfg = d.get('cfg')
    if cfg is not None and 'qptr' in d:
        need([cap.peek(d['qptr'] + 8 * k) for k in range(len(cfg[2]))] == list(cfg[2]), 'Fr: Static (queries table)')


def args_e(cap, f, d):
    sp, R, n = cap.x[2], f.regs, f.regs[15]
    need(cap.peek(sp + 0xe0) == R[11] and cap.peek(sp + 0xf8) == R[12] and cap.peek(sp + 0x110) == R[15],
         'ArgsE: a1, a2, a5')
    need(cap.peek(sp + 0xf0) == 16 * n, 'ArgsE: 16 n')


def args(cap, f, d):
    sp, R = cap.x[2], f.regs
    args_e(cap, f, d)
    need(cap.peek(sp + 0x100) == R[10], 'Args: a0')
    need(cap.peek(sp + 0x120) == ALLOC, 'Args: the allocator static')


def body(cap, ptr, capn, sz, xs, read, what):
    """`BodyAtH`: `|xs| <= cap`, the buffer's block in use (none for capacity 0), the elements."""
    need(len(xs) <= capn and ptr + sz * capn < 1 << 64, '%s: length or capacity' % what)
    bl = []
    if sz * capn:
        need(cap.live.get(ptr, (None,))[0] == align_size(sz * capn), '%s: buffer not a block in use' % what)
        bl.append(ptr)
    for k, x in enumerate(xs):
        need(read(ptr + sz * k) == x, '%s: element %d' % (what, k))
    return bl


def eat(cap):
    return lambda a: (cap.peek(a), cap.peek(a + 8))


def slots_vec(cap, sp, c, p, l, sz, xs, read, what):
    capn, ptr = cap.peek(sp + c), cap.peek(sp + p)
    if l is not None:
        need(cap.peek(sp + l) == len(xs), '%s: length slot' % what)
    return body(cap, ptr, capn, sz, xs, read, what)


def vec_at(cap, a, sz, xs, read, what):
    capn, ptr, ln = cap.peek(a), cap.peek(a + 8), cap.peek(a + 16)
    need(ln == len(xs), '%s: length' % what)
    return body(cap, ptr, capn, sz, xs, read, what)


def vals(cap, f, d):
    sp, n = cap.x[2], f.regs[15]
    return body(cap, cap.peek(sp + 0x108), n, 16, [v for _, v in d['cs']], eat(cap), 'ValsAt')


def sc(cap, f, d):
    sp, R = cap.x[2], f.regs
    bl = vec_at(cap, sp + 0x1f0, 16, d['scales'], eat(cap), 'ScAt')
    need(cap.peek(sp + 0x208) == R[14] and cap.peek(sp + 0x210) == R[15] and cap.peek(sp + 0x218) == sp + 0x1f0,
         'ScAt: closure env')
    return bl


def cf(cap, f, d):
    sp = cap.x[2]
    rates, folds, queries = d['cfg']
    Ln = len(folds)
    bl = slots_vec(cap, sp, 0xa0, 0xd8, None, 8, list(rates), cap.peek, 'CfAt: rates')
    bl += slots_vec(cap, sp, 0xd0, 0xb8, 0xb0, 8, list(folds), cap.peek, 'CfAt: folds')
    d['qptr'] = cap.peek(sp + 0x98)
    need([cap.peek(d['qptr'] + 8 * k) for k in range(len(queries))] == list(queries), 'CfAt: queries in data')
    need(cap.peek(sp + 0x88) == min(len(rates), Ln) and cap.peek(sp + 0x60) == (Ln - 1) & M64,
         'CfAt: 0x88 = min(|rates|, |folds|), 0x60 = |folds| - 1')
    need(cap.peek(sp + 0x258) == len(queries) and cap.peek(sp + 0x90) == (len(queries) + 1) & M64,
         'CfAt: 0x258 = |queries|, 0x90 = |queries| + 1')
    return bl


def cf1(cap, d, c0):
    sp = cap.x[2]
    need(cap.peek(sp + 0x78) == X7FF8 and cap.peek(sp + 0x80) == len(d['cfg'][2]) and cap.peek(sp + 0xc0) == c0,
         'Cf1: 0x78, 0x80, 0xc0')


def lc(cap, f, l, alphas, glued, root, ga=0):
    sp = cap.x[2]
    need(cap.peek(sp + 0xe8) == l, 'LcAt: 0xe8 = l')
    bl = vec_at(cap, sp + 0x260, 16, alphas, eat(cap), 'LcAt: alphas')
    off = 1 if 'w2-alphas-cap-off' in MUT else 0
    need(cap.peek(sp + 0x260) == collect_cap(len(alphas) + ga) + off,
         'LcAt: alphas capacity collectCap |alphas| (%d, |alphas| %d)' % (cap.peek(sp + 0x260), len(alphas)))
    off = 1 if 'w2-glued-cap-off' in MUT else 0
    need(cap.peek(sp + 0x278) == collect_cap(len(glued)) + off, 'LcAt: glued capacity collectCap |glued|')
    g, gb = W().read_glued_vec(cap, sp + 0x278)
    need(g is not None and len(g) == len(glued), 'LcAt: glued length')
    for (s, fs, w), (s2, fs2, w2) in zip(g, glued):
        need(s == tuple(s2) and fs == fs2, 'LcAt: glued scalar or fold_start')
        if w2[0] == 'ood':
            need(w == ('ood', list(w2[1])), 'LcAt: glued ood weight')
        else:
            need(w[0] == 'queries' and w[1] == w2[1] and w[2] == list(w2[2]) and w[3] == list(w2[3]),
                 'LcAt: glued queries weight')
    for b, s in gb:
        need(cap.live.get(b, (None,))[0] == s, 'LcAt: a glued block not in use')
    bl += [b for b, _ in gb]
    need(bytes(cap.get_bytes(f.regs[11], 32)) == bytes(root), 'LcAt: the root at a1')
    return bl


def rd(cap, f_, rounds):
    sp = cap.x[2]
    need(cap.peek(sp + 0x290) == f_, 'RdAt: capacity f')
    rr = lambda a: ((cap.peek(a), cap.peek(a + 8)), (cap.peek(a + 16), cap.peek(a + 24)))
    return vec_at(cap, sp + 0x290, 32, [(tuple(a), tuple(b)) for a, b in rounds], rr, 'RdAt')


def rp(cap):
    """`RpAt`: 0x178 holds the rounds' pointer (outside a round's body)."""
    sp = cap.x[2]
    need(cap.peek(sp + 0x178) == cap.peek(sp + 0x298), 'RpAt: 0x178 = the rounds pointer')


def jcopy(cap):
    """`JAt`: 0x130 and 0x138 copy the subspace's inverses' pointer and capacity (the buffer a drop frees)."""
    sp = cap.x[2]
    need(cap.peek(sp + 0x130) == cap.peek(sp + 0x240) and cap.peek(sp + 0x138) == cap.peek(sp + 0x238),
         'JAt: 0x130, 0x138 = the inverses pointer, capacity')
    need(cap.peek(sp + 0x40) == (8 * cap.peek(sp + 0x138)) & M64, 'JAt: 0x40 = 8 cap (the size its drop frees)')


def lvl(cap, lvd, rounds_n=True):
    """`LvlAt`: after the rounds, 0x170 = |alphas|, 0x1d8 = f, 0x40 = 8 (mu + 1), 0x160 = mu."""
    sp = cap.x[2]
    need(cap.peek(sp + 0x170) == len(lvd['alphas4']), 'LvlAt: 0x170 = |alphas|')
    if rounds_n:
        need(cap.peek(sp + 0x1d8) == lvd['f'], 'LvlAt: 0x1d8 = f')
    need(cap.peek(sp + 0x40) == 8 * (lvd['mu'] + 1) and cap.peek(sp + 0x160) == lvd['mu'], 'LvlAt: 0x40, 0x160')


def sub_at(cap, sub):
    sp = cap.x[2]
    roots, invs = sub
    bl = vec_at(cap, sp + 0x220, 8, list(roots), cap.peek, 'SubspaceAtH: roots')
    bl += vec_at(cap, sp + 0x238, 8, list(invs), cap.peek, 'SubspaceAtH: inverses')
    return bl


def hp(cap, d, own, delta):
    live, live0, tau = cap.live, d['live0'], d['tau']
    for b, (z, _q) in live0.items():
        need(b in live and live[b][0] == z, 'Hp: an entry block freed or changed')
    mine = set(b for b in live if b not in live0)
    need(len(own) == len(set(own)), 'Hp: a component block listed twice')
    if mine != set(own):
        extra = sorted(mine - set(own))
        miss = sorted(set(own) - mine)
        raise Fail('Hp: own blocks differ (extra %s, missing %s)' % ([(hex(b), live[b][0]) for b in extra],
                                                                      [hex(b) for b in miss]))
    need(cap.hi <= tau + delta, 'Hp: top %d above tau + delta %d' % (cap.hi - tau, delta))
    r = bound_cut(cap, tau + delta)
    need(r is None, 'Hp: %s' % r)


def tr(cap, f, want):
    need(want is not None, 'Tr: the Model has no state here')
    got = read_transcript(cap, f.regs[10])
    for k in ('proof', 'off', 'opening', 'checked'):
        need(got[k] == want[k], 'Tr: %s' % k)
    need(sponge_eq(cap, f.regs[10], want['sponge']), 'Tr: sponge')


def ereg(cap, lo, hi, e, what):
    need((cap.x[lo], cap.x[hi]) == tuple(e), '%s in x%d, x%d' % (what, lo, hi))


def esl(cap, lo, hi, e, what):
    sp = cap.x[2]
    need((cap.peek(sp + lo), cap.peek(sp + hi)) == tuple(e), '%s in %x, %x' % (what, lo, hi))


def kp(cap, f):
    need(cap.x[23] == ALLOC and cap.x[24] == M64 and cap.x[25] == f.regs[10], 'Kp: x23, x24, x25')


# ---- the budget (`prefixP` and the level's terms; `whir2`'s ports of `Contract.lean`'s peaks) ----
def lp(d, l):
    return W().level_params(d['log_n'], d['cfg'])[l]


def a_before(d, l):
    return sum(d['cfg'][1][:l])


def mu_of(d, k):
    return max(0, d['log_n'] - (a_before(d, k) + d['cfg'][1][k]))


def al_eq(d, l, alphas, extra, what):
    """Round 4's `|al| = aBefore ℓ + extra` (`extra` the rounds done: `j`, or `f` after them)."""
    off = 1 if what == 'C4At' and 'w2-c4-al-off' in MUT else 0
    need(len(alphas) == a_before(d, l) + extra + off, '%s: |alphas| = aBefore + %d' % (what, extra))


def gl_len(l, glued, what):
    """Round 5's `s.glued.length = 2 * ℓ` (the level head's claims: two per earlier level)."""
    off = 1 if what == 'C2At' and 'w2-glued-len-off' in MUT else 0
    need(len(glued) == 2 * l + off, '%s: |glued| = 2 l' % what)


def reads_len(d, l, lvd, what):
    """Round 5's `NF`/`FN` lengths: `|queries| = q_l`, `|words| = |queries|`, every row `leafWordsOf l f` words, and
    (`NF`) `|high| = f`."""
    q, f_ = d['cfg'][2][l], lvd['f']
    m = lambda k: 1 if 'w2-%s-%s-off' % (what.lower(), k) in MUT else 0
    need(len(lvd['qs']) == q + m('q'), '%s: |queries| = q' % what)
    need(len(lvd['words']) == len(lvd['qs']) + m('words'), '%s: |words| = |queries|' % what)
    need(all(len(w) == W().leaf_words(l, f_) + m('row') for w in lvd['words']), '%s: a row of leafWords' % what)
    if what == 'NF':
        need(len(lvd['high']) == f_ + m('high'), 'NF: |high| = f')
        need(len(lvd['ood'][0]) == lvd['mu'] + m('ood'), 'NF: |oodPoint| = logN - |alphas| (C9\'s x11)')


def glued_fits(d, l, glued):
    """Round 4's `GluedFits`' second half: a `Queries` claim is an earlier non-final level `k`'s."""
    _, folds, qn = d['cfg']
    top = l if 'w2-glued-k-strict' in MUT else l + 1
    for g in glued:
        w = g[2]
        if w[0] != 'queries':
            continue
        ok = any(k + 1 < len(folds) and w[1] == mu_of(d, k) and len(w[2]) == qn[k] for k in range(top))
        need(ok, 'Lv: a Queries claim (mu %d, %d queries) of no earlier level' % (w[1], len(w[2])))


def vso_total(d):
    """`vsoP` as `prefixP L` plus the growth constants (`baseP` no longer holds them)."""
    _, folds, _ = d['cfg']
    return (prefix(d, len(W().level_params(d['log_n'], d['cfg']))) + collect_p(sum(folds)) +
            W().grow_glued_p(2 * (len(folds) - 1)))


def tally(site):
    STOPS[site] = STOPS.get(site, 0) + 1


def stop_budget(d, l, alphas, site, k=None, lvd=None, glued=()):
    """Rounds 4 and 5's stop-site arithmetic, from the cut's stated facts only: `mu = logN - |al|` (G1), `|glued| =
    2 l` (so the growth spent is `grownP |al| (2 l)`), `|queries| = q`, `|high| = f`, every row `leafWordsOf l f`
    words, `alphas`' and `glued`'s capacities `collectCap` of their lengths, and (C15) `GluedFits`' `(mu_k, q_k)`. For
    the part after `site`, each stop's `delta + request` (and each growth's next-cut budget) must be at most `vsoP`;
    each request computed from the Model's own vectors must be at most its budget term."""
    w = W()
    total = vso_total(d)
    _, folds, qn = d['cfg']
    _, f_, mu, q, a, prev, fin = lp(d, l)
    na, ng = len(alphas), 2 * l
    g0 = grown(na, ng)
    if site != 'C3b':
        need(max(0, d['log_n'] - na) == mu, '%s: mu from |al| is the level\'s' % site)
    rl = w.roots_len(mu)
    if site == 'C3b':  # A5: alphas' grow_one at 588 (when |al| = its capacity), from collectCap na to (na + 1)
        need(na + 1 <= sum(folds), 'A5: |al| + 1 <= sum folds')
        need(round_p(d, l, k + 1) + grown(na + 1, ng) <= total, 'A5: roundP (j+1) + grownP (|al|+1) <= vsoP')
        need(collect_p(na + 1) - collect_p(na) == (align_size(16 * collect_cap(na + 1))
             if collect_cap(na) == na else 0), 'A5: the grow charges collectP (|al|+1) - collectP |al|')
    elif site == 'C5At':
        need(reads_p(d, l) + g0 <= total, 'C5At: readsP + grownP <= vsoP')
    elif site == 'C7':  # A9/A10: query k's at, novel_eval, lanes_of; then C7 -> C8
        need(k < q, 'C7: k < q')
        need(reads_p(d, l) + (k + 1) * qnf(d, l) + g0 <= total, 'C7: readsP + (k+1) queryNFP + grownP <= vsoP')
        what = subspace_at(lvd['sub'][0], lvd['sub'][1], lvd['qs'][k])
        need(len(what) == rl, 'C7: |what| = rootsLen mu')
        need(w.novel_p(len(lvd['high']), len(what)) <= w.novel_p(f_, rl), 'C7a: novelP |high| what <= novelP f')
        need(alloc_p(16 * len(lanes_of_rust(l, lvd['words'][k]))) <= w.lanes_bp(f_), 'C7: lanesP row <= lanesBP f')
        need(len(lvd['qs']) * qnf(d, l) <= q * qnf(d, l), 'C7 -> C8: |queries| queryNFP <= q queryNFP')
    elif site in ('C8', 'C9'):  # A11/A12: glued grows to 2 l + 1, 2 l + 2
        n = ng + (1 if site == 'C8' else 2)
        need(n <= 2 * (len(folds) - 1), '%s: |glued| after the push <= 2 (L - 1)' % site)
        need(prefix(d, l) + level_cost(d, l) + grown(na, n) <= total, '%s: the glued grow within vsoP' % site)
    elif site == 'C11At':
        need(freads_p(d, l) + g0 <= total, 'C11At: freadsP + grownP <= vsoP')
    elif site == 'C13':  # A16: check k's lanes_of, at, novel_eval(&folded, &what)
        need(k < q, 'C13: k < q')
        need(freads_p(d, l) + (k + 1) * qf(d, l) + g0 <= total, 'C13: freadsP + (k+1) queryFP + grownP <= vsoP')
        what = subspace_at(lvd['sub'][0], lvd['sub'][1], lvd['qs'][k])
        need(len(what) == rl, 'C13: |what| = rootsLen mu')
        need(alloc_p(16 * len(lanes_of_rust(l, lvd['words'][k]))) <= w.lanes_bp(f_), 'C13: lanesP row <= lanesBP f')
        need(w.novel_p(len(lvd['folded']), len(what)) <= w.novel_p((1 << (mu % 64)) + f_, rl),
             'C13: novelP |folded| what <= novelP (2^mu + f)')
        need(len(lvd['qs']) * qf(d, l) <= q * qf(d, l), 'C13 -> C14: |queries| queryFP <= q queryFP')
    elif site == 'C15At':
        for g in glued:
            wt = g[2]
            if wt[0] != 'queries':
                continue
            ks = [kk for kk in range(l + 1) if kk + 1 < len(folds) and wt[1] == mu_of(d, kk) and len(wt[2]) == qn[kk]]
            need(ks and ks[0] < l, 'C15At: a Queries claim of no earlier level (prevOf)')
            need(c15_p(d, l) + w.subspace_p(mu_of(d, ks[0]), qn[ks[0]]) + g0 <= total,
                 'C15At: c15P + gluedP + grownP <= vsoP')
            tally('C15At, a Queries claim')
        return
    tally(site)


STOPS = {}  # stop-site arithmetic checks with a `Queries` claim, by site (the budget mode's tally)


def grown(na, ng):
    """Round 5's `grownP`: `alphas`' and `glued`'s growth spent so far, which `Lv` adds to a cut's `delta`."""
    return collect_p(na) + W().grow_glued_p(ng)


def prefix(d, l):
    """Round 5's `prefixP`: `baseP` (no growth constants) and the earlier levels' terms."""
    return W().pre_p(len(d['cs'])) + sum(level_cost(d, k) for k in range(l))


def level_cost(d, l):
    return W().level_cost(d['cs'], lp(d, l))


def round_p(d, l, j):
    return prefix(d, l) + alloc_p(32 * lp(d, l)[1]) + j * collect_p(4)


def common(d, l):
    _, f_, mu, q, a, prev, fin = lp(d, l)
    return prefix(d, l) + W().common_p(f_, mu)


def reads_p(d, l):
    w = W()
    _, f_, mu, q, a, prev, fin = lp(d, l)
    return (common(d, l) + collect_p(2) + collect_p(f_) + w.read_ood_p(mu) + alloc_p(8 * q) + w.powers_p(q) +
            w.merkle_p(w.leaf_words(l, f_), q))


def freads_p(d, l):
    w = W()
    _, f_, mu, q, a, prev, fin = lp(d, l)
    return common(d, l) + collect_p((1 << (mu % 64)) + f_) + alloc_p(8 * q) + w.merkle_p(w.leaf_words(l, f_), q)


def c15_p(d, l):
    w = W()
    _, f_, mu, q, a, prev, fin = lp(d, l)
    return (freads_p(d, l) + q * w.query_f_p(f_, mu) + alloc_p(24 * mu) + sumcheck_p(3, mu) +
            2 * alloc_p(16 * (a + mu)) + w.closure1_p(a + mu, d['cs']))


# ---- the cuts ----
def level_of(cap, d):
    l = cap.peek(cap.x[2] + 0xe8)
    need(l < len(d['levels']), 'the Model has no level %d' % l)
    return l, d['levels'][l]


def vfr(cap, f, d):
    fr(cap, f, d)
    args(cap, f, d)
    return vals(cap, f, d) + sc(cap, f, d) + cf(cap, f, d)


def lv(cap, f, d, l, alphas, glued, root, more, delta, t, ga=0):
    need(d.get('cfg') is not None and l < len(d['cfg'][1]), 'LvOk')
    need(all(g[1] <= len(alphas) for g in glued), 'Lv: a glued fold_start past |alphas|')
    glued_fits(d, l, glued)
    own = vfr(cap, f, d) + lc(cap, f, l, alphas, glued, root, ga) + more
    hp(cap, d, own, delta + (0 if 'w2-hp-nogrow' in MUT else grown(len(alphas) + ga, len(glued))))
    tr(cap, f, t)


def rf(cap, d, l, lvd):
    cf1(cap, d, l + 1)
    sp = cap.x[2]
    need(cap.peek(sp + 0xa8) == lvd['r'] and cap.peek(sp + 0xc8) == lvd['f'], 'RF: 0xa8 = r, 0xc8 = f')


def cut_c0(cap, f, d):
    need(list(cap.x) == list(f.regs), 'C0At: the entry registers')
    need(cap.hi <= d['tau'] and set(cap.live) == set(d['live0']), 'C0At: the allocator at entry')


def cut_c2(cap, f, d):
    l = cap.x[10] - 1
    need(0 <= l < len(d['levels']), 'C2At: level')
    lvd = d['levels'][l]
    lv(cap, f, d, l, lvd['alphas'], lvd['glued'], lvd['root'], [], prefix(d, l), lvd['t'])
    if l:
        cf1(cap, d, l)
    kp(cap, f)
    ereg(cap, 22, 20, lvd['claim'], 'C2At: claim')
    rates, folds, _ = d['cfg']
    need(cap.x[27] == folds[l] and cap.x[16] == rates[l] and cap.x[13] == 32 * folds[l] and
         cap.x[14] == len(folds) and cap.x[9] == X7FF8, 'C2At: x27, x16, x13, x14, x9')
    al_eq(d, l, lvd['alphas'], 0, 'C2At')
    gl_len(l, lvd['glued'], 'C2At')


def round_of(cap, lvd):
    j = cap.peek(cap.x[2] + 0x2a0)
    need(j < len(lvd['rounds']), 'round %d past f' % j)
    return j, lvd['rounds'][j]


def cut_c3(cap, f, d):
    l, lvd = level_of(cap, d)
    j, st = round_of(cap, lvd)
    more = rd(cap, lvd['f'], st['rounds'])
    lv(cap, f, d, l, st['alphas'], lvd['glued'], lvd['root'], more, round_p(d, l, j), st['t'])
    rf(cap, d, l, lvd)
    kp(cap, f)
    ereg(cap, 22, 20, st['claim'], 'C3At: claim')
    need(cap.x[27] == lvd['f'] - j, 'C3At: x27 = f - j')
    al_eq(d, l, st['alphas'], j, 'C3At')
    gl_len(l, lvd['glued'], 'C3At')
    rp(cap)


def round_in(cap, f, d, ga=0):
    l, lvd = level_of(cap, d)
    j, st = round_of(cap, lvd)
    sp = cap.x[2]
    more = rd(cap, lvd['f'], st['rounds'])
    more += slots_vec(cap, sp, 0x1c0, 0x118, None, 16, list(st['table']), eat(cap), 'RoundIn: table')
    lv(cap, f, d, l, st['alphas'], lvd['glued'], lvd['root'], more, round_p(d, l, j + 1), st['t3a'], ga)
    rf(cap, d, l, lvd)
    esl(cap, 0x1d0, 0x1c8, st['claim'], 'RoundIn: claim')
    esl(cap, 0x1e0, 0x1e8, st['table'][0], 'RoundIn: u0')
    need(cap.peek(sp + 0x178) == st['table'][3][1], 'RoundIn: c1.hi at 0x178')
    need(cap.peek(sp + 0x1b8) == lvd['f'] - j, 'RoundIn: f - j at 0x1b8')
    al_eq(d, l, st['alphas'], j, 'RoundIn')
    gl_len(l, lvd['glued'], 'RoundIn')
    return st


def cut_c3a(cap, f, d):
    st = round_in(cap, f, d)
    sp = cap.x[2]
    ereg(cap, 8, 27, st['alpha'], 'C3aAt: alpha')
    ereg(cap, 23, 9, st['beta'], 'C3aAt: beta')
    ereg(cap, 19, 21, st['table'][1], 'C3aAt: w')
    ereg(cap, 26, 18, st['table'][2], 'C3aAt: c0')
    need(cap.peek(sp + 0x190) == st['table'][3][0], 'C3aAt: c1.lo at 0x190')
    need(cap.x[24] == M64 and cap.x[25] == f.regs[10], 'C3aAt: x24, x25')


def inner_of(st):
    u0, w, c0, c1 = st['table']
    a, b = st['alpha'], st['beta']
    return eadd(eadd(eadd(u0, st['claim']), emul(a, w)), emul(b, eadd(c0, c1)))


def kara_sl(cap, a, b, lo, hi, mid, what):
    """The three carry-less products of a Karatsuba `a * b`: (lo.lo, lo.hi), (hi.lo, hi.hi), (mid.lo, mid.hi), each
    a pair of places (`('s', off)` a frame slot, `('x', n)` a register)."""
    sp = cap.x[2]
    get = lambda pl: cap.peek(sp + pl[1]) if pl[0] == 's' else cap.x[pl[1]]
    for (p, q), v, nm in ((lo, clmul(a[0], b[0]), 'lo'), (hi, clmul(a[1], b[1]), 'hi'),
                          (mid, clmul(a[0] ^ a[1], b[0] ^ b[1]), 'mid')):
        need((get(p), get(q)) == lohi(v), '%s: %s product' % (what, nm))


def bc0(cap, st, what):
    """`BetaC0At`: the round's `beta * c0`, unreduced: 0x188/0x1b0, 0x1a0/0x1a8, 0x198/0x180."""
    kara_sl(cap, st['beta'], st['table'][2], (('s', 0x188), ('s', 0x1b0)), (('s', 0x1a0), ('s', 0x1a8)),
            (('s', 0x198), ('s', 0x180)), what + ': beta c0')


def cut_c3b(cap, f, d):
    st = round_in(cap, f, d)
    sp = cap.x[2]
    ereg(cap, 24, 27, st['alpha'], 'C3bAt: alpha')
    need(cap.peek(sp + 0x170) == st['alpha'][0] ^ st['alpha'][1], 'C3bAt: alpha.lo ^ alpha.hi at 0x170')
    need(cap.x[23] == st['beta'][1] and cap.peek(sp + 0x190) == st['beta'][0], 'C3bAt: beta')
    ereg(cap, 19, 20, inner_of(st), 'C3bAt: the inner sum')
    bc0(cap, st, 'C3bAt')
    l, lvd = level_of(cap, d)
    j, _ = round_of(cap, lvd)
    stop_budget(d, l, st['alphas'], 'C3b', j)


def cut_c3c(cap, f, d):
    st = round_in(cap, f, d, 1)
    sp = cap.x[2]
    ereg(cap, 24, 27, st['alpha'], 'C3cAt: alpha')
    need(cap.x[23] == st['beta'][1] and cap.peek(sp + 0x190) == st['beta'][0], 'C3cAt: beta')
    need(cap.x[8] == len(st['alphas']), 'C3cAt: x8 = |as|')
    kara_sl(cap, st['alpha'], inner_of(st), (('x', 9), ('x', 18)), (('x', 21), ('x', 26)), (('x', 20), ('x', 19)),
            'C3cAt: alpha inner')
    bc0(cap, st, 'C3cAt')


def cut_c4(cap, f, d):
    l, lvd = level_of(cap, d)
    sp = cap.x[2]
    alphas = lvd['alphas4'][:-1] if 'w2-c4-alphas' in MUT else lvd['alphas4']
    more = rd(cap, lvd['f'], lvd['rounds4'])
    lv(cap, f, d, l, alphas, lvd['glued'], lvd['root'], more, round_p(d, l, lvd['f']), lvd['t4'])
    rf(cap, d, l, lvd)
    kp(cap, f)
    ereg(cap, 22, 20, lvd['claim4'], 'C4At: claim')
    need(cap.peek(sp + 0x170) == len(alphas), 'C4At: |alphas| at 0x170')
    need(cap.peek(sp + 0x1d8) == lvd['f'], 'C4At: f at 0x1d8')
    need(cap.x[27] == 0, 'C4At: x27 = 0')
    al_eq(d, l, alphas, lvd['f'], 'C4At')
    gl_len(l, lvd['glued'], 'C4At')
    rp(cap)


def sub_common(cap, f, d):
    l, lvd = level_of(cap, d)
    need(lvd.get('sub') is not None, 'Sub: the Model has no subspace')
    sp = cap.x[2]
    more = rd(cap, lvd['f'], lvd['rounds4']) + sub_at(cap, lvd['sub'])
    lv(cap, f, d, l, lvd['alphas4'], lvd['glued'], lvd['root'], more, common(d, l), lvd['t4'])
    rf(cap, d, l, lvd)
    kp(cap, f)
    esl(cap, 0x1d0, 0x1c8, lvd['claim4'], 'Sub: claim')
    need(cap.x[22] == lvd['claim4'][0], 'Sub: x22')
    mu = lvd['mu']
    need(cap.x[9] == mu and cap.peek(sp + 0x160) == mu and cap.peek(sp + 0x40) == 8 * (mu + 1), 'Sub: mu, 8(mu+1)')
    need(cap.x[20] == lvd['bl'] and cap.x[18] == lvd['lw'], 'Sub: block_length, leaf_words')
    need(cap.x[21] == cap.peek(sp + 0x298), 'Sub: x21 the rounds pointer')
    al_eq(d, l, lvd['alphas4'], lvd['f'], 'Sub')
    gl_len(l, lvd['glued'], 'Sub')
    rp(cap)
    jcopy(cap)
    lvl(cap, lvd)
    return l, lvd


def cut_c5(cap, f, d):
    l, lvd = sub_common(cap, f, d)
    need(not lvd.get('final'), 'C5At: a final level')
    stop_budget(d, l, lvd['alphas4'], 'C5At')


def cut_c11(cap, f, d):
    l, lvd = sub_common(cap, f, d)
    need(lvd.get('final'), 'C11At: a non-final level')
    need(cap.x[12] == lvd['f'], 'C11At: x12 = f')
    stop_budget(d, l, lvd['alphas4'], 'C11At')


def root_words(nr):
    b = bytes(nr)
    return [int.from_bytes(b[8 * k:8 * k + 8], 'little') for k in range(4)]


def root_words_at(cap, nr, what):
    """Round 7's `RootWordsAt`: `|next_root| = 32` (a `DigestAt` of an 8-byte piece was false), then its four words."""
    need(len(nr) == 32 + (1 if 'w2-root-len-off' in MUT else 0), '%s: |next_root| = 32' % what)
    need([cap.peek(cap.x[2] + o) for o in (0x48, 0x50, 0x58, 0x30)] == root_words(nr), '%s: next_root words' % what)


def words_at(cap, cslot, pslot, rows, what, preg=None):
    sp = cap.x[2]
    ptr, capn = (cap.x[preg] if preg is not None else cap.peek(sp + pslot)), cap.peek(sp + cslot)
    need(len(rows) <= capn, '%s: words capacity' % what)
    bl = []
    if capn:
        need(cap.live.get(ptr, (None,))[0] == align_size(16 * capn), '%s: words buffer' % what)
        bl.append(ptr)
    for k, row in enumerate(rows):
        p, ln = cap.peek(ptr + 16 * k), cap.peek(ptr + 16 * k + 8)
        need(ln == len(row) and [cap.peek(p + 8 * i) for i in range(ln)] == list(row), '%s: word row %d' % (what, k))
        if row:
            q = p + (8 if 'w2-row-ptr-off' in MUT else 0)
            blk = cap.live.get(q)
            need(blk is not None and 8 * len(row) <= blk[0], '%s: word row %d not a block (KSliceAtH)' % (what, k))
    return bl


def reads_at(cap, lvd):
    sp = cap.x[2]
    bl = slots_vec(cap, sp, 0x128, 0x0, None, 16, list(lvd['halves']), eat(cap), 'ReadsAt: halves')
    root_words_at(cap, lvd['next_root'], 'ReadsAt')
    bl += slots_vec(cap, sp, 0xa8, 0x158, 0x150, 16, list(lvd['high']), eat(cap), 'ReadsAt: high')
    z, v = lvd['ood']
    bl += slots_vec(cap, sp, 0x70, 0xc8, 0x68, 16, list(z), eat(cap), 'ReadsAt: ood point')
    esl(cap, 0x8, 0x28, v, 'ReadsAt: ood value')
    esl(cap, 0x10, 0x18, lvd['lam'], 'ReadsAt: lambda')
    bl += slots_vec(cap, sp, 0x38, 0x148, 0x140, 8, list(lvd['qs']), cap.peek, 'ReadsAt: queries')
    bl += vec_at(cap, sp + 0x2e8, 16, list(lvd['qw']), eat(cap), 'ReadsAt: weights')
    bl += words_at(cap, 0x20, 0x118, lvd['words'], 'ReadsAt')
    return bl


def nf(cap, f, d, delta_of, extra=lambda l, lvd: []):
    l, lvd = level_of(cap, d)
    need(not lvd.get('final') and 'words' in lvd, 'NF: the Model leaves before the reads')
    sp = cap.x[2]
    more = rd(cap, lvd['f'], lvd['rounds4']) + sub_at(cap, lvd['sub']) + reads_at(cap, lvd)
    more += extra(l, lvd)
    lv(cap, f, d, l, lvd['alphas4'], lvd['glued'], lvd['root'], more, delta_of(l, lvd), lvd['t6'])
    esl(cap, 0x1d0, 0x1c8, lvd['claim4'], 'NF: claim')
    al_eq(d, l, lvd['alphas4'], lvd['f'], 'NF')
    reads_len(d, l, lvd, 'NF')
    gl_len(l, lvd['glued'], 'NF')
    cf1(cap, d, l + 1)
    rp(cap)
    jcopy(cap)
    lvl(cap, lvd)
    return l, lvd


def cut_c6(cap, f, d):
    l, lvd = nf(cap, f, d, lambda l, lvd: reads_p(d, l))
    need(cap.x[28] == ALLOC and cap.x[23] == ALLOC and cap.x[24] == M64, 'C6At: x28, x23, x24')
    need(cap.x[19] == len(lvd['qs']) and cap.x[25] == len(lvd['words']) and cap.x[9] == lvd['mu'],
         'C6At: x19, x25, x9')


def qnf(d, l):
    _, f_, mu, q, a, prev, fin = lp(d, l)
    return W().query_nf_p(f_, mu)


def curs(cap, k, places, what):
    """`CursAt`: the query loop's cursors at query `k`, into the queries, the opened rows, the weights."""
    sp = cap.x[2]
    get = lambda pl: cap.peek(sp + pl[1]) if pl[0] == 's' else cap.x[pl[1]]
    qp, wp, qwp = cap.peek(sp + 0x148), cap.peek(sp + 0x118), cap.peek(sp + 0x2f0)
    need(get(places[0]) == (qp + 8 * k) & M64, '%s: the queries cursor' % what)
    need(get(places[1]) == (wp + 16 * k) & M64, '%s: the rows cursor' % what)
    need(get(places[2]) == (qwp + 16 * k) & M64, '%s: the weights cursor' % what)


def cut_c7(cap, f, d):
    sp = cap.x[2]
    l0 = cap.peek(sp + 0xe8)
    nq = len(d['levels'][l0]['qs']) if l0 < len(d['levels']) and 'qs' in d['levels'][l0] else 0
    k = nq - cap.x[23] // 8
    need(0 <= k < nq and cap.x[23] % 8 == 0, 'C7At: k from x23')
    l, lvd = nf(cap, f, d, lambda l, lvd: reads_p(d, l) + k * qnf(d, l))
    need(k < len(lvd['bsteps']), 'C7At: the Model stops before query %d' % k)
    ereg(cap, 8, 27, lvd['bsteps'][k], 'C7At: b')
    need(cap.x[9] == lvd['mu'] and cap.x[24] == M64 and cap.x[28] == ALLOC, 'C7At: x9, x24, x28')
    need(cap.x[10] == cap.x[12] == 16 * (nq - k), 'C7At: x10, x12 = 16 (|qs| - k)')
    curs(cap, k, (('x', 30), ('x', 29), ('x', 7)), 'C7At')
    stop_budget(d, l, lvd['alphas4'], 'C7', k, lvd)


def cut_c7a(cap, f, d):
    sp = cap.x[2]
    l0 = cap.peek(sp + 0xe8)
    nq = len(d['levels'][l0]['qs']) if l0 < len(d['levels']) and 'qs' in d['levels'][l0] else 0
    k = nq - cap.peek(sp + 0x1b8) // 8
    need(0 <= k < nq and cap.peek(sp + 0x1b8) % 8 == 0, 'C7aAt: k from 0x1b8')

    def what(l, lvd):
        wv = subspace_at(lvd['sub'][0], lvd['sub'][1], lvd['qs'][k])
        cw = cap.peek(sp + 0x300) - (1 if 'w2-c7a-cap-below' in MUT else 0)
        return body(cap, cap.x[18], cw, 8, list(wv), cap.peek, 'C7aAt: what')
    l, lvd = nf(cap, f, d, lambda l, lvd: reads_p(d, l) + (k + 1) * qnf(d, l), what)
    ereg(cap, 20, 21, lvd['qw'][k], 'C7aAt: lambda^k')
    ereg(cap, 9, 24, lvd['fcs'][k], 'C7aAt: folded + correction')
    esl(cap, 0x1e0, 0x1e8, lvd['bsteps'][k], 'C7aAt: b')
    need(cap.peek(sp + 0x1a8) == cap.peek(sp + 0x1b0) == 16 * (nq - k), 'C7aAt: 0x1a8, 0x1b0 = 16 (|qs| - k)')
    curs(cap, k, (('s', 0x198), ('s', 0x1a0), ('s', 0x1c0)), 'C7aAt')


def cut_c8(cap, f, d):
    l, lvd = nf(cap, f, d, lambda l, lvd: prefix(d, l) + level_cost(d, l))
    need('batched' in lvd, 'C8At: the Model has no batched')
    ereg(cap, 8, 27, lvd['batched'], 'C8At: batched')
    need(cap.x[9] == lvd['mu'] and cap.x[24] == M64 and cap.x[28] == ALLOC, 'C8At: x9, x24, x28')
    stop_budget(d, l, lvd['alphas4'], 'C8')


def glued_after(lvd, n):
    a = len(lvd['alphas4'])
    pushes = [(lvd['lam'], a, ('ood', lvd['ood'][0])),
              (emul(lvd['lam'], lvd['lam']), a, ('queries', lvd['mu'], lvd['qs'], lvd['qw']))]
    return list(lvd['glued']) + pushes[:n]


def gl(cap, f, d, l, lvd, npush, keep_qw):
    sp = cap.x[2]
    more = rd(cap, lvd['f'], lvd['rounds4']) + sub_at(cap, lvd['sub'])
    more += slots_vec(cap, sp, 0x128, 0x0, None, 16, list(lvd['halves']), eat(cap), 'Gl: halves')
    more += slots_vec(cap, sp, 0xa8, 0x158, 0x150, 16, list(lvd['high']), eat(cap), 'Gl: high')
    if keep_qw:
        more += slots_vec(cap, sp, 0x38, 0x148, 0x140, 8, list(lvd['qs']), cap.peek, 'Gl: queries')
        more += vec_at(cap, sp + 0x2e8, 16, list(lvd['qw']), eat(cap), 'Gl: weights')
    lv(cap, f, d, l, lvd['alphas4'], glued_after(lvd, npush), lvd['root'], more, prefix(d, l) + level_cost(d, l),
       lvd['t6'])
    cf1(cap, d, l + 1)
    esl(cap, 0x1d0, 0x1c8, lvd['claim4'], 'Gl: claim')
    root_words_at(cap, lvd['next_root'], 'Gl')
    rp(cap)
    jcopy(cap)
    lvl(cap, lvd, False)
    need(cap.peek(sp + 0x1a0) == 80 * len(lvd['glued']), 'Gl: 0x1a0 = 80 |glued|')
    al_eq(d, l, lvd['alphas4'], lvd['f'], 'Gl')
    gl_len(l, lvd['glued'], 'Gl')
    q_off = 1 if 'w2-gl-q-off' in MUT else 0
    need(len(lvd['qs']) == d['cfg'][2][l] + q_off, 'Gl: |queries| = q (C10\'s GluedFits)')
    lam = lvd['lam'] if 'w2-gl-lam-off' not in MUT else (lvd['lam'][0] ^ 1, lvd['lam'][1])
    esl(cap, 0x8, 0x28, lvd['ood'][1], 'Gl: ood value (C10a reads it)')
    esl(cap, 0x10, 0x18, lam, 'Gl: lambda (C10a reads it)')


def lam_ood(cap, lvd, what):
    """`LamOodAt`: `lambda * ood_value`, unreduced: 0x1c0/0x1e8, x18/0x1e0, 0x1d8/0x1b8."""
    kara_sl(cap, lvd['lam'], lvd['ood'][1], (('s', 0x1c0), ('s', 0x1e8)), (('x', 18), ('s', 0x1e0)),
            (('s', 0x1d8), ('s', 0x1b8)), what + ': lambda ood')


def cut_c9(cap, f, d):
    l, lvd = level_of(cap, d)
    need('batched' in lvd, 'C9At: the Model has no batched')
    gl(cap, f, d, l, lvd, 1, True)
    ereg(cap, 19, 21, lvd['lam'], 'C9At: lambda')
    ereg(cap, 20, 22, lvd['ood'][1], 'C9At: ood value')
    ereg(cap, 8, 27, lvd['batched'], 'C9At: batched')
    need(cap.x[23] == len(lvd['glued']) and cap.x[25] == len(lvd['alphas4']) and cap.x[11] == lvd['mu'],
         'C9At: x23, x25, x11')
    need(cap.x[26] == len(lvd['glued']) + 1 and cap.x[9] == lvd['lam'][0] ^ lvd['lam'][1], 'C9At: x26, x9')
    lam_ood(cap, lvd, 'C9At')
    stop_budget(d, l, lvd['alphas4'], 'C9')


def kara(a, b):
    return clmul(a[0], b[0]), clmul(a[1], b[1]), clmul(a[0] ^ a[1], b[0] ^ b[1])


def lohi(x):
    return x & M64, x >> 64


def kara_ok(cap, lvd, what):
    sp = cap.x[2]
    p0, p1, p2 = kara(emul(lvd['lam'], lvd['lam']), lvd['batched'])
    need((cap.peek(sp + 0x1a8), cap.peek(sp + 0x1b0)) == lohi(p0), '%s: low product at 0x1a8, 0x1b0' % what)
    need((cap.x[20], cap.x[24]) == lohi(p1), '%s: high product in x20, x24' % what)
    need((cap.x[8], cap.x[27]) == lohi(p2), '%s: middle product in x8, x27' % what)


def cut_c10(cap, f, d):
    l, lvd = level_of(cap, d)
    need('batched' in lvd, 'C10At: the Model has no batched')
    gl(cap, f, d, l, lvd, 2, False)
    need(cap.x[13] == cap.x[14] == len(lvd['qs']) and cap.x[11] == lvd['mu'] and cap.x[25] == len(lvd['alphas4']),
         'C10At: x13, x14, x11, x25')
    ereg(cap, 22, 21, emul(lvd['lam'], lvd['lam']), 'C10At: lambda2')
    kara_ok(cap, lvd, 'C10At')
    lam_ood(cap, lvd, 'C10At')
    need(cap.x[9] == cap.peek(cap.x[2] + 0x280) and cap.x[19] == len(lvd['glued']) + 2, 'C10At: x9, x19')


def cut_c10a(cap, f, d):
    l, lvd = level_of(cap, d)
    need('batched' in lvd, 'C10aAt: the Model has no batched')
    lv(cap, f, d, l, lvd['alphas4'], glued_after(lvd, 2), lvd['next_root'], [], prefix(d, l) + level_cost(d, l),
       lvd['t6'])
    cf1(cap, d, l + 1)
    esl(cap, 0x1d0, 0x1c8, lvd['claim4'], 'C10aAt: claim')
    esl(cap, 0x8, 0x28, lvd['ood'][1], 'C10aAt: ood value')
    esl(cap, 0x10, 0x18, lvd['lam'], 'C10aAt: lambda')
    need(cap.x[11] == 32 * lvd['f'] and cap.x[21] == lvd['mu'] + 1 and cap.x[25] == len(lvd['alphas4']),
         'C10aAt: x11, x21, x25')
    kara_ok(cap, lvd, 'C10aAt')
    lam_ood(cap, lvd, 'C10aAt')
    need(cap.x[9] == cap.peek(cap.x[2] + 0x280) and cap.x[19] == len(lvd['glued']) + 2, 'C10aAt: x9, x19')
    need(cap.x[23] == ALLOC, 'C10aAt: x23')
    need(cap.peek(cap.x[2] + 0x1a0) == 80 * len(lvd['glued']), 'C10aAt: 0x1a0 = 80 |glued|')
    al_eq(d, l, lvd['alphas4'], lvd['f'], 'C10aAt')
    gl_len(l, lvd['glued'], 'C10aAt')


def fn(cap, f, d, words_owned, delta, t, wreg=None):
    l, lvd = level_of(cap, d)
    need(lvd.get('final') and 'words' in lvd, 'FN: the Model leaves before the final reads')
    sp = cap.x[2]
    more = rd(cap, lvd['f'], lvd['rounds4']) + sub_at(cap, lvd['sub'])
    more += body(cap, cap.x[24], cap.peek(sp + 0x128), 16, list(lvd['folded']), eat(cap), 'FN: folded')
    qc = cap.x[27] - (1 if 'w2-qc-below' in MUT else 0)
    more += body(cap, cap.x[26], qc, 8, list(lvd['qs']), cap.peek, 'FN: queries (capacity x27)')
    if words_owned:
        more += words_at(cap, 0x1e8, 0x1c0, lvd['words'], 'FN', wreg)
    lv(cap, f, d, l, lvd['alphas4'], lvd['glued'], lvd['root'], more, delta, t)
    rf(cap, d, l, lvd)
    esl(cap, 0x1d0, 0x1c8, lvd['claim4'], 'FN: claim')
    need(cap.peek(sp + 0x1e0) == 1 << (lvd['mu'] % 64), 'FN: 2^mu at 0x1e0')
    need(cap.x[8] == len(lvd['folded']), 'FN: x8 = |folded|')
    need(len(lvd['folded']) == (1 << (lvd['mu'] % 64)) + lvd['f'], 'FN: |folded| = 2^mu + f')
    al_eq(d, l, lvd['alphas4'], lvd['f'], 'FN')
    reads_len(d, l, lvd, 'FN')
    gl_len(l, lvd['glued'], 'FN')
    rp(cap)
    jcopy(cap)
    lvl(cap, lvd)
    return l, lvd


def qf(d, l):
    _, f_, mu, q, a, prev, fin = lp(d, l)
    return W().query_f_p(f_, mu)


def cut_c12(cap, f, d):
    l, lvd = level_of(cap, d)
    fn(cap, f, d, True, freads_p(d, l), lvd.get('t12'), 20)
    nq = len(lvd['qs'])
    need(cap.x[9] == nq and cap.x[22] == len(lvd['words']) and cap.x[10] == cap.peek(cap.x[2] + 0x1e8),
         'C12At: x9 = |qs|, x22 = |words|, x10 = 0x1e8')
    need(cap.x[21] == lvd['claim4'][0] and cap.x[23] == ALLOC and cap.x[25] == f.regs[10], 'C12At: x21, x23, x25')


def cut_c13(cap, f, d):
    l, lvd = level_of(cap, d)
    nq = len(lvd.get('qs', []))
    k = nq - cap.x[21] // 8
    fn(cap, f, d, True, freads_p(d, l) + k * qf(d, l), lvd.get('t12'))
    need(lvd['t12']['checked'] & 1 and 0 <= k < nq, 'C13At: checked, k < |qs|')
    need(cap.x[22] == 16 * (nq - k), 'C13At: x22')
    need(cap.x[9] == ALLOC + 8 and cap.peek(cap.x[2] + 0x1b8) == 1, 'C13At: x9, the checked flag at 0x1b8')
    stop_budget(d, l, lvd['alphas4'], 'C13', k, lvd)
    need(cap.x[23] == (cap.peek(cap.x[2] + 0x1c0) + 16 * k) & M64 and cap.x[25] == (cap.x[26] + 8 * k) & M64,
         'C13At: the rows and queries cursors')


def cut_c14(cap, f, d):
    l, lvd = level_of(cap, d)
    q = lp(d, l)[3]
    checked = lvd['t12']['checked'] & 1
    fn(cap, f, d, not checked, freads_p(d, l) + q * qf(d, l), lvd.get('t12'), 20)
    need(cap.x[19] == checked, 'C14At: x19 checked')
    need(cap.x[21] == lvd['claim4'][0] and cap.x[23] == ALLOC and cap.x[25] == f.regs[10], 'C14At: x21, x23, x25')
    if checked:
        need(cap.x[20] == cap.peek(cap.x[2] + 0x1c0), 'C14At: x20 the (freed) rows pointer, as at 0x1c0')


def term(cap, f, d, delta):
    l, lvd = level_of(cap, d)
    need('tail' in lvd and 'point' in lvd, 'Term: the Model leaves before the terminal check')
    need(lvd['t15']['checked'] & 1, 'Term: checked')
    sp = cap.x[2]
    more = rd(cap, lvd['f'], lvd['rounds4']) + sub_at(cap, lvd['sub'])
    more += body(cap, cap.x[24], cap.peek(sp + 0x128), 16, list(lvd['folded']), eat(cap), 'Term: folded')
    need(cap.x[8] == len(lvd['folded']), 'Term: x8 = |folded|')
    qc = cap.x[27] - (1 if 'w2-qc-below' in MUT else 0)
    more += body(cap, cap.peek(sp + 0x1d0), qc, 8, list(lvd['qs']), cap.peek, 'Term: queries (capacity x27)')
    point = list(lvd['point'])
    more += vec_at(cap, sp + 0x2a8, 16, point, eat(cap), 'Term: point')
    need(cap.x[9] == cap.peek(sp + 0x2b0), 'Term: x9 the point pointer')
    need(cap.peek(sp + 0x68) == len(lvd['tail']), 'Term: |tail| at 0x68')
    tc = cap.x[22] - (1 if 'w2-tc-below' in MUT else 0)
    more += body(cap, cap.peek(sp + 0xc8), tc, 16, list(lvd['tail']), eat(cap), 'Term: tail (capacity x22)')
    need(cap.peek(sp + 0x1b8) == 1 and cap.peek(sp + 0x1e0) == 1 << (lvd['mu'] % 64), 'Term: 0x1b8 checked, 0x1e0')
    need(cap.peek(sp + 0x40) == 8 * (lvd['mu'] + 1), 'Term: 0x40')
    rp(cap)
    jcopy(cap)
    lv(cap, f, d, l, lvd['alphas4'], lvd['glued'], lvd['root'], more, delta, lvd['t15'])
    esl(cap, 0x1c8, 0x1d8, lvd['claim15'], 'Term: claim')
    need(cap.x[18] == len(point), 'Term: x18 = |point|')
    need(len(lvd['folded']) == (1 << (lvd['mu'] % 64)) + lvd['f'], 'Term: |folded| = 2^mu + f')
    need(len(lvd['tail']) == lvd['mu'], 'Term: |tail| = mu')
    al_eq(d, l, lvd['alphas4'], lvd['f'], 'Term')
    gl_len(l, lvd['glued'], 'Term')
    return l, lvd


def cut_c15(cap, f, d):
    l, lvd = level_of(cap, d)
    _, lvd = term(cap, f, d, c15_p(d, l))
    ereg(cap, 19, 20, lvd['w0'], 'C15At: w0')
    stop_budget(d, l, lvd['alphas4'], 'C15At', glued=lvd['glued'])


def cut_c16(cap, f, d):
    l, lvd = level_of(cap, d)
    prev = lp(d, l)[5]
    term(cap, f, d, c15_p(d, l) + sum(W().subspace_p(m, qq) for m, qq in prev))
    ereg(cap, 19, 20, lvd['w'], 'C16At: w')


def cut_mle(cap, f, d):
    """`A19MleGoal`'s cut (label 1937): `multilinear_eval`'s arguments meet `MultilinearEvalEPre`."""
    l, lvd = level_of(cap, d)
    need('tail' in lvd, 'MleAt: the Model leaves before the terminal check')
    sp, X = cap.x[2], cap.x
    mle = list(lvd['folded'][:1 << (lvd['mu'] % 64)])
    tail = list(lvd['tail'])
    need(X[10] % 8 == 0 and sp <= X[10] and X[10] + 24 <= sp + FRAME, 'MleAt: the result slot in the frame')
    need(X[12] == len(mle) and [eat(cap)(X[11] + 16 * k) for k in range(len(mle))] == mle, 'MleAt: mle')
    need(X[14] == len(tail) and [eat(cap)(X[13] + 16 * k) for k in range(len(tail))] == tail, 'MleAt: point')
    for a, nb, what in ((X[11], 16 * len(mle), 'mle'), (X[13], 16 * len(tail), 'point')):
        need(nb == 0 or any(b <= a and a + nb <= b + z for b, (z, _q) in cap.live.items()),
             'MleAt: %s inside a block in use (KeptH)' % what)
        need(nb == 0 or X[10] + 24 <= a or a + nb <= X[10], 'MleAt: the slot apart from %s' % what)


# ---- the exits ----
def res(cap, f, d, w):
    if (d['outcome'] == 'ok') != ('w2-res-swap' in MUT):
        need(w == M64, 'Res: not Ok where the Model is some')
        tr(cap, f, d['tN'])
    else:
        need(w != M64, 'ResErr: Ok where the Model is none')
        need(d['outcome'] == 'err', 'ResNoFail: an Err where the run panics (vsoFail)')


def blk_s(cap, c, q, sh):
    sp = cap.x[2]
    capn = cap.peek(sp + c)
    return [(cap.peek(sp + q), align_size((capn << sh) & M64))] if capn else []


def blk_j(cap, v18):
    sp = cap.x[2]
    return [(cap.peek(sp + 0x130), align_size(v18))] if cap.peek(sp + 0x138) else []


def blk_g(cap):
    sp = cap.x[2]
    return [(cap.peek(sp + 0x108), align_size(cap.peek(sp + 0xf0)))] if cap.peek(sp + 0x110) else []


def elem_blocks(cap, c):
    if cap.peek(c) == M64:
        k = cap.peek(c + 8)
        return [(cap.peek(c + 16), align_size((k << 4) & M64))] if k else []
    out = []
    if cap.peek(c):
        out.append((cap.peek(c + 8), align_size((cap.peek(c) << 3) & M64)))
    if cap.peek(c + 24):
        out.append((cap.peek(c + 32), align_size((cap.peek(c + 24) << 4) & M64)))
    return out


def blocks(cap, vA, v9):
    """`Chain.blocks`: rounds, glued's elements and buffer, alphas, rates, folds, scales, values."""
    sp = cap.x[2]
    out = []
    c290 = cap.peek(sp + 0x290)
    if c290:
        out.append((vA, align_size((c290 << 5) & M64)))
    for k in range(min(cap.peek(sp + 0x288), 1 << 10)):
        out += elem_blocks(cap, v9 + 80 * k)
    c278 = cap.peek(sp + 0x278)
    if c278:
        out.append((v9, align_size(80 * c278)))
    out += blk_s(cap, 0x260, 0x268, 4) + blk_s(cap, 0xa0, 0xd8, 3) + blk_s(cap, 0xd0, 0xb8, 3)
    out += blk_s(cap, 0x1f0, 0x1f8, 4) + blk_g(cap)
    return out


def dr(cap, f, d, rem, w, x9=None, x22=None):
    fr(cap, f, d)
    need(cap.x[23] == ALLOC, 'Dr: x23 the allocator static (Mid)')
    for name, reg, v in (('x9', 9, x9), ('x22', 22, x22)):
        if v is not None:
            need(cap.x[reg] == v, 'Dr: %s' % name)
    need(len(rem) == len(set(rem)), 'Dr: rem not distinct')
    for b, z in rem:
        need(cap.live.get(b, (None,))[0] == z, 'Dr: a block to free not in use')
    left = set(cap.live) - set(b for b, _ in rem)
    need(left == set(d['live0']), 'Dr: the blocks in use less rem are not the entry\'s')
    res(cap, f, d, w)


def gl_ok(cap):
    sp = cap.x[2]
    need(cap.peek(sp + 0x288) <= cap.peek(sp + 0x278) and 80 * cap.peek(sp + 0x278) < 1 << 64, 'GlOk')


def gp(cap):
    return cap.peek(cap.x[2] + 0x280)


def cut_m(cap, f, d):
    dr(cap, f, d, blocks(cap, cap.x[21], gp(cap)), cap.x[22], x22=cap.x[22])
    gl_ok(cap)


def cut_d3(cap, f, d):
    rem = blk_s(cap, 0x220, 0x228, 3) + blk_j(cap, cap.x[18]) + blocks(cap, cap.x[21], gp(cap))
    dr(cap, f, d, rem, cap.x[22], x22=cap.x[22])
    gl_ok(cap)


def cut_d0(cap, f, d):
    rem = blk_s(cap, 0x128, 0x0, 4) + blk_s(cap, 0x220, 0x228, 3) + blk_j(cap, cap.x[18]) + \
        blocks(cap, cap.x[21], gp(cap))
    dr(cap, f, d, rem, cap.x[9], x9=cap.x[9])
    gl_ok(cap)


def cut_d1(cap, f, d):
    need(cap.x[13] != 0, 'D1At: x13 the capacity, nonzero')
    rem = [(cap.x[11], align_size((cap.x[13] << 4) & M64))] + blk_s(cap, 0x220, 0x228, 3) + \
        blk_j(cap, cap.x[18]) + blocks(cap, cap.x[21], gp(cap))
    dr(cap, f, d, rem, cap.x[9], x9=cap.x[9])
    gl_ok(cap)


def cut_d2(cap, f, d):
    rem = blk_s(cap, 0x220, 0x228, 3) + blk_j(cap, cap.x[18]) + blocks(cap, cap.x[21], gp(cap))
    dr(cap, f, d, rem, cap.x[9], x9=cap.x[9])
    gl_ok(cap)


def cut_xc(cap, f, d):
    # Label 1427 is also on the `M` path (1426 falls through to it), a run through A22 that `XCAt` does not claim:
    # `XCAt` is A22's entry from A1's jump on `derive_config`'s `Err`, taken exactly when the Model's config is `none`.
    cfg = derive_config_rust(f.regs[12], f.regs[13])
    if cfg is not None:
        return
    dr(cap, f, d, blk_s(cap, 0x1f0, 0x1f8, 4) + blk_g(cap), cap.x[9], x9=cap.x[9])
    need(cfg is None, 'XCAt: deriveConfigRust none')


def cut_xs(cap, f, d):
    # Label 1446 is also where the call at 1445 returns on every other exit path, a run through A22 that `XSAt` does
    # not claim: `XSAt` is A22's entry from A1's jump at labels 53 to 61, taken exactly when `512 < n`.
    n = f.regs[15]
    if n <= 512:
        return
    fr(cap, f, d)
    args_e(cap, f, d)
    need(cap.x[9] == (28 if 'w2-xs-tag' in MUT else 29), 'XSAt: x9 = 29')
    res(cap, f, d, cap.x[9])
    need(n > 512, 'XSAt: 512 < n')
    need(cap.x[11] == 16 * n and cap.x[23] == ALLOC, 'XSAt: x11 = 16 n, x23')
    need(set(cap.live) == set(d['live0']), 'XSAt: AllocPend: the entry blocks in use')
    need(cap.mem_holes() == cap.holes and cap.peek(cap.alloc) == cap.used + 16 * n,
         'XSAt: AllocPend: the free list, used above the shadow by 16 n')


def cut_x(cap, f, d):
    dr(cap, f, d, [], cap.x[9], x9=cap.x[9])


STATED = {}


class _Rec:
    """The capture state seen through a cut: records the registers and frame slots the cut reads (the words it
    states, for the liveness check `whir2_live.py`)."""

    class _X:
        def __init__(self, xs, regs):
            self.xs, self.regs = xs, regs

        def __getitem__(self, i):
            self.regs.add(i)
            return self.xs[i]

        def __iter__(self):
            self.regs.update(range(32))
            return iter(self.xs)

        def __len__(self):
            return len(self.xs)

    def __init__(self, cap, regs, slots):
        self._cap, self._slots, self._sp = cap, slots, cap.x[2]
        self.x = _Rec._X(cap.x, regs)

    def peek(self, a):
        if self._sp <= a < self._sp + FRAME:
            self._slots.add(a - self._sp)
        return self._cap.peek(a)

    def __getattr__(self, k):
        return getattr(self._cap, k)


def _dump_stated():
    import json, os
    path = os.environ.get('W2STATED')
    if path and STATED:
        with open('%s.%d' % (path, os.getpid()), 'w') as fh:
            json.dump({k: [sorted(r), sorted(s)] for k, (r, s) in STATED.items()}, fh)


_SIZE = [0]


def wrap(name, body_):
    def pred(cap0):
        regs, slots = STATED.setdefault(name, (set(), set()))
        cap = _Rec(cap0, regs, slots)
        f, d = _call(cap0)
        if d is None:
            return 'no VsoC snapshot'
        d.setdefault('log_n', f.regs[12])
        d.setdefault('rate', f.regs[13])
        try:
            body_(cap, f, d)
            n = sum(len(r) + len(s) for r, s in STATED.values())
            if n != _SIZE[0]:
                _SIZE[0] = n
                _dump_stated()
        except Fail as e:
            return '%s: %s' % (name, e)
        except (KeyError, IndexError, TypeError) as e:
            return '%s: the Model record lacks a field (%r)' % (name, e)
        return None
    return pred


TABLE = [('w2-c0', 0, cut_c0), ('w2-c2', 147, cut_c2), ('w2-c3', 304, cut_c3), ('w2-c3a', 368, cut_c3a),
         ('w2-c3b', 525, cut_c3b), ('w2-c3c', 546, cut_c3c), ('w2-c4', 181, cut_c4), ('w2-c5', 620, cut_c5),
         ('w2-c6', 734, cut_c6), ('w2-c7', 799, cut_c7), ('w2-c7a', 885, cut_c7a), ('w2-c8', 919, cut_c8),
         ('w2-c9', 976, cut_c9), ('w2-c10', 1072, cut_c10), ('w2-c10a', 1194, cut_c10a), ('w2-c11', 1466, cut_c11),
         ('w2-c12', 1719, cut_c12), ('w2-c13', 1736, cut_c13), ('w2-c14', 1804, cut_c14), ('w2-c15', 1899, cut_c15),
         ('w2-c16', 1929, cut_c16), ('w2-d0', 1556, cut_d0), ('w2-d1', 1561, cut_d1), ('w2-d2', 1569, cut_d2),
         ('w2-d3', 1571, cut_d3), ('w2-m', 1326, cut_m), ('w2-xc', 1427, cut_xc), ('w2-xs', 1446, cut_xs),
         ('w2-x', 1449, cut_x), ('w2-mle', 1937, cut_mle)]

CUTS = {name: (VSO, L(lab), wrap(name, fn_)) for name, lab, fn_ in TABLE}
ALL_CUTS = [name for name, _, _ in TABLE]
