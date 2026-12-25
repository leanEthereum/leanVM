"""The core route's functions with calls (`LeanVM/Guest/CoreMode/HeapC.lean`): bodies of atoms, calls and one return,
checked by `heapOkC` with each callee's heap signature its mode signature's (`sigc.py`) translated (`callee_sig`:
preconditions all of the mode signature's, guarantees some of them), the function's own heap signature its own mode
signature's translated. The certificate's witnesses come from `infer.py`'s pass (`heapOkC`'s format, no extra feature)
run once at those signatures, which must not grow.

`results()` returns `{name: dict(pass, sig, cs)}` for the functions whose certificate is complete, and the reasons of the
others (`heapall.py` takes them as its first round)."""
import os, re, sys, collections, contextlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
GUEST = os.path.normpath(os.path.join(HERE, '..', '..', 'LeanVM', 'Guest'))
import infer as I  # noqa: E402
sys.modules.setdefault('infer', I)
import route  # noqa: E402
import callcres  # noqa: E402,F401  (its core IR index built before the workers fork)
from pmap import pmap  # noqa: E402

CORE, STABLE = I.CORE, I.STABLE
# a callee's index (`FnId`) by its compiler name, as the generated data names it
from compiled import BD  # noqa: E402


def kinds(body, acc):
    """`acc` counting the kinds of the body's statements, nested ones included."""
    acc.update(s[0] for s in I.stmts(body))
    return acc


def top_ok(s):
    """A top-level statement `CoreMode.topOk` takes: a branch with no `ret` in it, or a `match` with no `ret` and no
    dispatch in it."""
    if s[0] not in ('ite', 'match'):
        return True
    acc = collections.Counter()
    for blk in (s[2], s[3]) if s[0] == 'ite' else s[2]:
        kinds(blk, acc)
    return not acc['ret'] and (s[0] == 'ite' or not acc['dispatch'])


def nest_sel(params, s):
    """Each dispatch nested in the branch `s` on a parameter."""
    return s[0] != 'ite' or all(x[1] in params for b in (s[2], s[3]) for x in I.stmts(b) if x[0] == 'dispatch')


def shape_ok(k):
    """Body of atoms, branches, `match`es, calls and conditional calls and one final `ret`, the branches with no `ret`
    in them, the dispatches nested in them on parameters, the `match`es with no `ret` or dispatch in them, not a loop
    helper."""
    params, body = CORE[k]
    acc = kinds(body, collections.Counter())
    return set(acc) <= {'a', 'ret', 'call', 'callIf', 'dispatch', 'ite', 'match'} and acc['ret'] == 1 and \
        body[-1][0] == 'ret' and all(top_ok(s) and nest_sel(params, s) for s in body) and k not in I.IS_LOOP


def candidates():
    """The bodies `shape_ok` takes with a call (a call, a conditional call or a dispatch), or with runs exempt at
    entry (`sem.xpre`): a heap signature's run may be one of `CFun.xpre` only in the check with calls (`CoreMode.sigOk`),
    so a body without a call that has such runs is checked as one with calls."""
    import sem
    out = []
    for k, (params, body) in sorted(CORE.items()):
        acc = kinds(body, collections.Counter())
        if shape_ok(k) and (acc['call'] or acc['callIf'] or acc['dispatch'] or sem.xpre(k)[1]):
            out.append(k)
    return out


class No(Exception):
    pass


def _em():
    """`emitc`, set for the core route's certificates."""
    import emitc
    emitc.WORD_RUN = True
    I.ARMRUN[0] = True
    I.DUPCALL[0] = True
    import fnrules
    I.FA_STORES.update(fnrules.table('FA_STORES') or ())
    return emitc


def cell(m, nslots, ent=None, G=None, ret_ok=None, gl=None, gp=None):
    """A mode product `(fp, k, bs)` as a heap cell over slots (frame cell `2 + b` is slot `b`; with `gl`, the caller's
    cell `d` linked to slot `b` with no power of `g`), or `No`."""
    fp, k, bs = m
    if fp != 0:
        raise No('frame address')
    out = []
    for b, e in bs:
        if gl and b[0] == 'hp' and b[1] == 1 and b[2] in gl and gl[b[2]][1] == 0:
            out.append((gslot(gl[b[2]][0], nslots), e))
            continue
        if gp and b[0] == 'hp' and b[1] != 1 and (b[1], b[2]) in gp:
            out.append((gslot(gp[(b[1], b[2])], nslots), e))
            continue
        if b[0] != 'fr':
            raise No('pointer base')
        o = b[1]
        if not (2 <= o and o - 2 < nslots and o < 2 ** 28):
            raise No('slot')
        if ent is not None and not ent(o):
            raise No('cell not written')
        out.append((o - 2, e))
    return I.mk(tuple(out), k)


def run(r, nslots, ent=None):
    q, lo, hi, S, d = r
    if lo[0] != 'num' or hi[0] != 'num':
        raise No('run bound')
    if not max(0, hi[1] - lo[1]) < 2 ** 62:
        raise No('run bound')
    c = cell(q, nslots, ent)
    return norm_run((I.shift(c, d), S, I.num(lo[1]), I.num(hi[1])), c[1] + d)


def norm_run(R, off):
    """A run's normal form: one of constant bounds `[a, b)` whose cell offset `off` is `2^62` or more
    (a negative one, modulo the order of `g`), or a bound `2^62` or more (past the order), starts at
    `(off + S·a) mod (2^64 - 1)` over `[0, b - a)`."""
    Q, S, lo, hi = R
    if lo[0] or hi[0] or (off < 2 ** 62 and lo[1] < 2 ** 62 and hi[1] < 2 ** 62):
        return R
    return ((Q[0], (off + S * lo[1]) % I.ORD), S, I.num(0), I.num(max(0, hi[1] - lo[1])))


def cov_runs(G, np):
    """Stride-one runs `Q·g^o·[0, S·n)` whose strands `Q·g^(o+i)·[0, n)` of stride `S`, `i < S`, are
    runs of constant bounds of the mode signature's `preR`."""
    strands = set()
    for r in G['preR']:
        try:
            strands.add(run(r, np))
        except No:
            pass
    out = []
    for (Q, S, lo, hi) in sorted(strands):
        if S < 2 or lo != I.num(0) or not 0 < S * hi[1] < 2 ** 62:
            continue
        q = (Q, 1, I.num(0), I.num(S * hi[1]))
        if q not in out and all(((Q[0], Q[1] + i), S, lo, hi) in strands for i in range(S)):
            out.append(q)
    return out


def bound(b, n, ent, gl=None):
    """A run bound as a heap index, a constant or an entry cell's exponent plus a constant below
    `2^28` (`.val`, or the monomial `[b]·g^c`); with `gl`, the exponent of the
    caller's cell `d` linked to slot `b` times `g^k`."""
    if gl and b[0] == 'ex' and b[1][0] == 'hp' and b[1][1] == 1 and b[2] == 0 and b[1][2] in gl:
        sl, k = gl[b[1][2]]
        return I.mk(((gslot(sl, n), 1),), k)
    if b[0] == 'num':
        if not b[1] < 2 ** 62:
            raise No('run bound')
        return I.num(b[1])
    if b[0] == 'ex' and b[1][0] == 'fr' and b[2] < 2 ** 28:
        o = b[1][1]
        if not (2 <= o and o - 2 < n and o < 2 ** 28) or (ent is not None and not ent(o)):
            raise No('run bound slot')
        return I.mk(((o - 2, 1),), b[2])
    raise No('run bound')


def runX(r, n, ent=None, gl=None, gp=None):
    """A run with exponent bounds (with the caller's cells `gl` linked, the argument
    words `gp` as ghost slots)."""
    q, lo, hi, S, d = r
    c = cell(q, n, ent, gl=gl, gp=gp)
    return norm_run((I.shift(c, d), S, bound(lo, n, ent, gl), bound(hi, n, ent, gl)), c[1] + d)


def gslot(b, n):
    """A linked slot as the inference's value: a parameter `b < n`, or ghost `b - n` (`GB + j`)."""
    return b if b < n else I.GB + (b - n)


_LINKS = {}


def gl_of(k):
    """The caller's cells linked to a callee's ghost slots: for a callee reading `child_claim_list_any`'s entries table (`anylink.fams`, its entries and
    bound parameters `pE`, `pL`), the caller's cell `2` linked to `pE` and cell `5` to `pL·g`; else none. As `{d: (b, k)}`."""
    if not _LINKS:
        import anylink
        for f, e, b in anylink.fams():
            _LINKS[f] = {2: (e, 0), 5: (b, 1)}
        _LINKS.setdefault(None, None)
    # a ghost family's or a frame loop's: its function's own (its rule file's `gl`)
    import fnrules
    g = fnrules.first('gl', k, len(CORE[k][0]))
    if g is not None:
        return g
    import callcres
    if k in callcres.ST_LOOPS:
        # a stream-cursor loop: the caller's cell `D` its ghost slot
        return {callcres.ST_LOOPS[k][0]: (len(CORE[k][0]), 0)}
    return dict(_LINKS.get(k) or {})


def prun(p, n, ent=None, const=False):
    """A pointer run, its offsets as they are."""
    return ((run if const else runX)(p[0], n, ent), tuple(p[1]))


def hp_of(m):
    """A pointer-based product `g^k · [[q] · g^d]` as `(q, d, k)`."""
    fp, k, bs = m
    if fp == 0 and len(bs) == 1 and bs[0][1] == 1 and bs[0][0][0] == 'hp':
        return bs[0][0][1], bs[0][0][2], k
    return None


def hp_facts(ms, n, ent=None):
    """Pointer-based products as pointer facts `(⟨[(q - 2, 1)], d⟩, offsets)`."""
    by = collections.defaultdict(set)
    for m in ms:
        q, d, k = hp_of(m)
        if not (2 <= q and q - 2 < n and q < 2 ** 28) or (ent is not None and not ent(q)):
            raise No('pointer base slot')
        by[(q, d)].add(k)
    return [(I.mk(((q - 2, 1),), d), tuple(sorted(ks))) for (q, d), ks in sorted(by.items())]


def hp_bs(G):
    """The pointer bases `(q, d)` (`.hp q d`) of the entry runs' products, then of the entry products
    but pointer facts (`hp_of`), once each, in order."""
    out = []
    for bs in [r[0][2] for r in G['preR']] + [m[2] for m in G['pre'] if not hp_of(m)]:
        for b, _ in bs:
            if b[0] == 'hp' and (b[1], b[2]) not in out:
                out.append((b[1], b[2]))
    # then the caller's cells bounding entry runs (`.ex (.hp 1 d) 0`)
    for r in G['preR']:
        for bd in (r[1], r[2]):
            if bd[0] == 'ex' and bd[1][0] == 'hp' and bd[1][1] == 1 and bd[2] == 0 and (1, bd[1][2]) not in out:
                out.append((1, bd[1][2]))
    return out


def base_c1(G, na, ps, b):
    """Whether a base is an argument's entry cell, or a pointer base of `ps` (past an argument's entry cell for
    `q ≠ 1`)."""
    if b[0] == 'fr':
        return 2 <= b[1] and b[1] - 2 < na and b[1] < 2 ** 28 and b[1] in G['entry']
    return (b[1], b[2]) in ps and (b[1] == 1 or (2 <= b[1] and b[1] - 2 < na and b[1] < 2 ** 28 and b[1] in G['entry']))


def callee_sig(G, na, nr, postq=False, ext=True):
    """The callee's heap signature at a call of `na` arguments and `nr` returned words; a loop's
    runs (`postL`, `postLP`) among its guarantees; `ext`: a run extended by its next point too (not at a loop helper's call)."""
    if G['self'] != ('id', 'none') and not (G['self'][0] == 'some' and G['self'][1] < 2 ** 28):
        raise No('callee self')
    if 0 not in G['entry'] or 1 not in G['entry']:
        raise No('callee header')
    h = I.Sig(na)
    ent = lambda o: o in G['entry']
    # the pointer bases its entry runs and products name, ghost slot `na + j` the `j`-th (`hp_bs`): the
    # caller's cell `d` for `q = 1` (`gl`), the word at cell `d` past argument `q - 2`'s word otherwise (`gp`)
    ps = hp_bs(G)
    gl = {d: (na + j, 0) for j, (q, d) in enumerate(ps) if q == 1}
    gp = {(q, d): na + j for j, (q, d) in enumerate(ps) if q != 1}
    gpre = []

    def pre_cell(m):
        try:
            return [cell(m, na, ent)]
        except No:
            # over pointer bases: a run of one point over the ghost slots
            if not ps or not all(base_c1(G, na, ps, b) for b, _ in m[2]):
                raise
            gpre.append((cell(m, na, ent, gl=gl, gp=gp), 1, I.num(0), I.num(1)))
            return []
    h.pre = [c for m in G['pre'] if not hp_of(m) for c in pre_cell(m)]
    h.preP = hp_facts([m for m in G['pre'] if hp_of(m)], na, ent)
    if any(c not in h.pre for c, _ in h.preP):
        raise No('callee pointer cell')
    # the word at an argument's cell, its cell a precondition
    if any(q != 1 and I.mk(((q - 2, 1),), d) not in h.pre for q, d in ps):
        raise No('callee pointer base cell')

    def pre_run(r):
        try:
            return runX(r, na, ent)
        except No:
            # a run over argument entry cells and pointer bases: of constant bounds, or of
            # bounds the arguments' exponents (their cells argument entry cells)
            def bx(b):
                return b[0] == 'num' and b[1] < 2 ** 62 or \
                    (b[0] == 'ex' and b[1][0] == 'fr' and 2 <= b[1][1] and b[2] < 2 ** 28 and base_c1(G, na, ps, b[1])) or \
                    (b[0] == 'ex' and b[1][0] == 'hp' and b[1][1] == 1 and b[2] == 0 and (1, b[1][2]) in ps)
            if not ps or not all(base_c1(G, na, ps, b) for b, _ in r[0][2]) or \
                    not ((r[1][0] == 'num' and r[2][0] == 'num') or (bx(r[1]) and bx(r[2]))):
                raise
            return runX(r, na, ent, gl=gl, gp=gp)
    h.preR = [pre_run(r) for r in G['preR']] + gpre
    h.ghosts = [('hp1', d) if q == 1 else ('hpw', q, d) for q, d in ps]
    h.prePR = [prun(p, na, ent) for p in G['preP']]
    if any(p[0] not in h.preR for p in h.prePR):
        raise No('callee preP cells')
    for m in G['post']:
        try:
            if not hp_of(m):
                h.post.append(cell(m, na + nr))
        except No:
            pass
    try:
        h.postP = hp_facts([m for m in G['post'] if hp_of(m)], na + nr)
    except No:
        h.postP = []
    for r in G['postR'] + G['postL']:
        try:
            h.postR.append(runX(r, na + nr))
        except No:
            pass
    for p in G['postP'] + G['postLP']:
        try:
            h.postPR.append(prun(p, na + nr))
        except No:
            pass
    # a run over one pointer base `.hp q d` past an argument's entry cell: a run at the word that cell holds
    # which a later load of the cell names (`postQ`, `promoteQ`)
    for r in (G['postR'] if postq else []):
        q0, lo, hi, S, d = r
        fp, k, bs = q0
        hb = [(b, e) for b, e in bs if b[0] == 'hp']
        if fp != 0 or len(hb) != 1 or hb[0][1] != 1:
            continue
        _, qq, dd = hb[0][0]
        if not (qq != 1 and 2 <= qq and qq - 2 < na and qq < 2 ** 28 and qq in G['entry']):
            continue
        try:
            rest = cell((0, k + d, tuple((b, e) for b, e in bs if b[0] != 'hp')), na + nr)
            p = (I.mk(((qq - 2, 1),), dd), (rest, S, bound(lo, na + nr, None), bound(hi, na + nr, None)))
        except No:
            continue
        if p not in h.postQ:
            h.postQ.append(p)
        # of constant bounds, stride and its own base: a pointer fact at the cell (`CoreMode.hpRun`)
        if len(bs) == 1 and lo[0] == 'num' and hi[0] == 'num' and hi[1] <= 64 and S > 0:
            offs = tuple(k + d + S * j for j in range(lo[1], hi[1]))
            c = I.mk(((qq - 2, 1),), dd)
            if offs and not any(pp[0] == c and set(offs) <= set(pp[1]) for pp in h.postP):
                h.postP.append((c, offs))
    # a run whose upper bound is a slot's exponent extended by its next point, a promised cell
    import heapc
    for r in (G['postR'] + G['postL'] if ext else []):
        try:
            q = runX(r, na + nr)
        except No:
            continue
        c, S, lo, hi = q
        if len(hi[0]) != 1 or hi[0][0][1] != 1 or hi[1] != 0:
            continue
        pt = heapc.cmul(c, ((((hi[0][0][0], S),)), 0))
        if any(hp_of(m) is None and _cell_or_none(m, na + nr) == pt for m in G['post']):
            e = (c, S, lo, I.shift(hi, 1))
            if e not in h.postR:
                h.postR.append(e)
    # returned words' monomials over the argument cells its `retV` promises
    for o, m in G['retV']:
        k = o - 2 - na
        if 0 <= k < nr and o < 2 ** 28:
            try:
                h.retM[k] = cell(m, na)
            except No:
                pass
    return h


def _cell_or_none(m, n):
    try:
        return cell(m, n)
    except No:
        return None


def const_pow(body, v, k=0):
    """`CoreMode.constPow`: a value a top-level `const` atom before any `ret` sets to a power of `g` below `2^62`; with
    `k`, the power times `g^k`."""
    for s in body:
        if s[0] == 'ret':
            return False
        if s[0] == 'a' and s[1][0] == 'const' and s[1][1] == v:
            c = s[1][2]
            e = I.POWS.get(c[0]) if c[1] == 0 else None
            return e is not None and e + k < 2 ** 62
    return False


def own_sig(G, np, nr, gl=None):
    """The function's heap signature, its mode signature's translated (its `preR` with the caller's cells
    `gl` linked)."""
    if G['self'] != ('id', 'none'):
        raise No('self')
    for f in ('term', 'postL', 'postLP', 'postT', 'postC'):
        if G[f]:
            raise No('own ' + f)
    h = I.Sig(np)
    # own parameter words (`HSig.gw`): ghost slot `j` the word at `[p]·g^d`, `p` a parameter (`CoreMode.baseOfG`)
    h.gw, gwk = [], {}

    def ghost_b(q, d):
        if (q - 2, d) not in gwk:
            gwk[(q - 2, d)] = len(gwk)
            h.gw.append(((((q - 2, 1),), d), gwk[(q - 2, d)]))
        return I.GB + gwk[(q - 2, d)]

    def own_pre(m):
        try:
            return [cell(m, np)]
        except No as e:
            if str(e) != 'pointer base' or gl:
                raise
        fp, k, bs = m
        out = []
        for b, e in bs:
            if b[0] == 'fr' and 2 <= b[1] and b[1] - 2 < np and b[1] in G['entry'] and b[1] < 2 ** 28:
                out.append((b[1] - 2, e))
            elif b[0] == 'hp' and 2 <= b[1] and b[1] - 2 < np and b[1] in G['entry'] and b[1] < 2 ** 28:
                out.append((ghost_b(b[1], b[2]), e))
            else:
                raise No('pointer base')
        # over ghost slots: a run of one point (`HSig.pre` is over the parameters, `preOver`)
        gpre.append((I.mk(tuple(out), k), 1, I.num(0), I.num(1)))
        return []
    gpre = []
    h.pre = [c for m in G['pre'] if not hp_of(m) for c in own_pre(m)]
    h.preP = hp_facts([m for m in G['pre'] if hp_of(m)], np)
    def own_pre_run(r):
        try:
            return runX(r, np)
        except No as e:
            if gl:
                return runX(r, np, gl=gl)
            if str(e) != 'pointer base':
                raise
        # over own parameter words: a base `.hp q d`'s word at its ghost slot
        fp, k, bs = r[0]
        if fp != 0 or not all(base_okg(b) for b, _ in bs):
            raise No('pointer base')
        out = [(b[1] - 2, e) if b[0] == 'fr' else (ghost_b(b[1], b[2]), e) for b, e in bs]
        c = I.mk(tuple(out), k)
        return norm_run((I.shift(c, r[4]), r[3], bound(r[1], np, None), bound(r[2], np, None)), c[1] + r[4])

    def base_okg(b):
        return 2 <= b[1] and b[1] - 2 < np and b[1] in G['entry'] and b[1] < 2 ** 28 and \
            (b[0] == 'fr' or (b[0] == 'hp' and b[1] != 1))
    h.preR = [own_pre_run(r) for r in G['preR']]
    h.preR += [q for q in cov_runs(G, np) if q not in h.preR]
    h.preR += [q for q in gpre if q not in h.preR]
    # the ghost slots the links name (`CFun.gl` past the parameters)
    h.ghosts = [('link', d) for d, (b, _) in sorted((gl or {}).items()) if b >= np] + \
        [('gw', key) for key, _ in sorted(gwk.items(), key=lambda p: p[1])]
    h.prePR = [prun(p, np) for p in G['preP']]
    # its semantic precondition's runs over its ghosts, the body values `vg` (`CFun.xpre`, `sem.py`), last
    if CORE_BODY.get('k') is not None:
        import sem
        vg, xs = sem.xpre(CORE_BODY['k'])
        if xs:
            if h.ghosts:
                raise No('exempt runs and links')
            h.ghosts = [('vg', v) for v in vg]
            h.preR += [x for x in xs if x not in h.preR]
        # its passed stream's ghost and run (`CoreMode.lkSlotsF`, `sem.py`'s `LK_LOOPS`), after its own parameter words'
        if (gl and sem.lk_len(CORE_BODY['k']) is not None) or not sem.lk_ghost(h, CORE_BODY['k']):
            raise No('passed stream and links')
    ret_ok = lambda o: (o - 2 < np and o in G['entry']) or (np <= o - 2 < np + nr and o in G['ret'])
    # guarantees over the body's values: products of parameters' words and of words a
    # top-level `load` reads past a parameter's, over the slots of `nv`
    body0 = CORE_BODY.get('body') or []
    h.nv, h.postN, h.postRN = [], [], []

    def nslot(v):
        if v not in h.nv:
            h.nv.append(v)
        return h.nv.index(v)

    rvals = next((s[1] for s in body0 if s[0] == 'ret'), [])

    def base_p(b, e):
        if b[0] == 'fr' and 2 <= b[1] and b[1] - 2 < np:
            return (b[1] - 2, e)
        if b[0] == 'fr':
            # a return cell's returned value: returned word `i` at the cell `2 + np + i` (`sigc.layout`)
            i = b[1] - 2 - np
            return (rvals[i], e) if 0 <= i < len(rvals) else None
        if b[0] == 'hp' and 2 <= b[1] and b[1] - 2 < np:
            n = hp_val(body0, b[1] - 2, b[2])
            return None if n is None else (n, e)
        return None

    def mono_okp(bs):
        return all(b[1] < 2 ** 28 and ((b[1] in G['entry'] and 2 <= b[1] and b[1] - 2 < np) or b[1] in G['ret'])
                   if b[0] == 'fr' else
                   (b[1] in G['entry'] and 2 <= b[1] and b[1] - 2 < np and b[1] < 2 ** 28) for b, _ in bs)

    def val_cell(m):
        fp, k, bs = m
        cb = [base_p(b, e) for b, e in bs]
        if fp != 0 or None in cb or not mono_okp(bs):
            raise No('post over values')
        return (tuple(cb), k)

    def post_n(m):
        c = val_cell(m)
        c = (tuple((nslot(v), e) for v, e in c[0]), c[1])
        if c not in h.postN:
            h.postN.append(c)

    def post(m):
        try:
            return [cell(m, np + nr, ret_ok)]
        except No:
            post_n(m)
            return []
    h.post = [c for m in G['post'] if not hp_of(m) for c in post(m)]
    h.postP = hp_facts([m for m in G['post'] if hp_of(m)], np, lambda q: q in G['entry'])
    # a pointer fact whose cell is not promised: its products over the word a top-level `load` reads there
    #
    pc = [c for c, _ in h.postP if c not in h.post]
    if pc:
        for m in G['post']:
            if hp_of(m) and I.mk(((hp_of(m)[0] - 2, 1),), hp_of(m)[1]) in pc:
                post_n(m)
        h.postP = [p for p in h.postP if p[0] not in pc]
    # bounds an entry run bounds too: their cells' words have exponents (`ExpW`)
    expc = exp_cells(G)

    import callcres
    body = CORE_BODY.get('body') or []
    sels = dict(top_sels(body))
    tops = callcres.top_atoms(body)
    for x in range(np):
        if x not in sels and callcres.rc_bound(tops, x) is not None:
            sels[x] = callcres.rc_bound(tops, x)
    # a parameter of an exponent fact (`CoreMode.resQ`'s `expQ`)
    for x in range(np):
        if x not in sels and CORE_BODY.get('k') is not None and callcres.expq_bound(CORE_BODY['k'], x) is not None:
            sels[x] = callcres.expq_bound(CORE_BODY['k'], x)
    # a parameter its function's family bounds (its rule file's `sel_bound`: `da_pad`'s gap, `CoreMode.daGap`)
    import fnrules
    for x in range(np):
        if x not in sels and CORE_BODY.get('k') is not None and fnrules.first('sel_bound', CORE_BODY['k'], x) is not None:
            sels[x] = fnrules.first('sel_bound', CORE_BODY['k'], x)
    h.expRes = set()

    def own_run(r):
        try:
            return run(r, np + nr, ret_ok)
        except No:
            for b in (r[1], r[2]):
                if b[0] == 'num' or (b[0] == 'ex' and b[1][0] == 'fr' and b[1][1] < 2 ** 28 and
                                     ((b[2] == 0 and b[1][1] in expc))):
                    continue
                # a parameter bounded by its selector's `sel` residual, or by its range check's `rc` residual, with room
                # for the offset
                if b[0] == 'ex' and b[1][0] == 'fr' and b[1][1] < 2 ** 28 and 2 <= b[1][1] and \
                        b[1][1] - 2 < np and sels.get(b[1][1] - 2) is not None and \
                        sels[b[1][1] - 2] + b[2] <= 2 ** 62:
                    h.expRes.add((b[1][1] - 2, sels[b[1][1] - 2]))
                    continue
                raise No('run bound')
            return runX(r, np + nr, ret_ok)
    def hp_cover(r):
        # a run up to the word at a parameter's `[p]·g^d` (`.hp q d`) plus `c`, inside a guaranteed run of the same
        # base and lower bound up to a constant `N`, the word loaded by a top-level `load` with an exponent fact
        # `e < m`, `m + c <= N + 1`
        q, lo, hi, S, d = r
        if hi[0] != 'ex' or hi[1][0] != 'hp' or not 2 <= hi[1][1] or hi[1][1] - 2 >= np or k_own is None:
            return False
        tops = callcres.top_atoms(body)
        vs = [a[1] for a in tops if a[0] == 'load' and a[2] == hi[1][1] - 2 and a[3] == hi[1][2]]
        if not vs:
            return False
        m = callcres.expq_bound(k_own, vs[0])
        if m is None:
            return False
        for r2 in G['postR']:
            if r2[0] == q and r2[1] == lo and r2[3] == S and r2[4] == d and r2[2][0] == 'num' and \
                    m + hi[2] <= r2[2][1] + 1 and r2[2][1] < 2 ** 62:
                h.expRes.add((vs[0], m))
                return True
        return False
    k_own = CORE_BODY.get('k')

    def idx_n(b):
        # a bound, its value's exponent bounded by a residual: an exponent fact, a range check, a
        # selector, a dereferenced address
        if b[0] == 'num' and b[1] < 2 ** 62:
            return ('num', b[1])
        if b[0] == 'ex' and b[2] == 0:
            p = base_p(b[1], 1)
            if p is not None and b[1][0] == 'fr' and b[1][1] in expc and p[0] < np:
                # a parameter an entry run bounds by its exponent
                return ('val', p[0])
            if p is not None:
                v = p[0]
                m = callcres.expq_bound(k_own, v) if k_own is not None else None
                if m is None:
                    m = callcres.rc_bound_top(body0, v)
                if m is None:
                    m = dict(top_sels(body0)).get(v)
                if m is None and k_own is not None:
                    # a dereferenced address's, a product of such (`addr`, `CoreMode.expM`)
                    m = callcres.addr_bound(k_own, v)
                if m is not None and m <= 2 ** 62:
                    h.expRes.add((v, m))
                    return ('val', v)
        raise No('run bound over values')

    def own_run_n(r):
        try:
            return [own_run(r)]
        except No:
            q, lo, hi, S, d = r
            if not mono_okp(list(q[2]) + [(b[1], 1) for b in (lo, hi) if b[0] == "ex"]):
                raise
            c = val_cell(q)
            lo2, hi2 = idx_n(lo), idx_n(hi)
            ix = lambda i: ('val', nslot(i[1])) if i[0] == 'val' else i
            run = (tuple((nslot(v), e) for v, e in c[0]), c[1] + d), S, ix(lo2), ix(hi2)
            if run not in h.postRN:
                h.postRN.append(run)
            return []
    # (but the runs its semantic contract gives, `CFun.xpost`)
    import sem
    xp = sem.xpost_mode(k_own) if k_own is not None else []
    h.postR = [x for r in G['postR'] if not hp_cover(r) and r not in xp for x in own_run_n(r)]
    h.postPR = [(own_run(p[0]), tuple(p[1])) for p in G['postP']]
    # a pointer run's cells among the runs guaranteed
    h.postR += [p[0] for p in h.postPR if p[0] not in h.postR]
    h.retM = {}
    for o, m in G['retV']:
        if not (o < 2 ** 28 and o in G['ret'] and 2 + np <= o):
            raise No('retV')
        h.retM[o - 2 - np] = cell(m, np, lambda o2: o2 in G['entry'])
    if CORE_BODY.get('k') == 'main':
        # `main`'s entry cells, its frame `0`: the constant cells `g^o`
        h.pre = list(h.pre) + [((), o) for o in G['entry'] if ((), o) not in h.pre]
    return h


CORE_BODY = {}


def hp_val(body, k, d):
    """The value a top-level `load` reads at parameter `k`'s `[p]·g^d`, before the first `ret`."""
    for s in body:
        if s[0] == 'ret':
            return None
        if s[0] == 'a' and s[1][0] == 'load' and s[1][2] == k and s[1][3] == d:
            return s[1][1]
    return None


BASE_FUEL = 16


def hp_val_s(body, a, d):
    """`hp_val` at `a`'s cell `d`, or, `a`'s word the monomial `[b]·g^k` (`word_nf`, `BASE_FUEL` deep), at `b`'s cell `d + k`."""
    n = hp_val(body, a, d)
    if n is not None:
        return n
    m = word_nf(body, BASE_FUEL, a)
    if len(m[0]) == 1 and m[0][0][1] == 1:
        return hp_val(body, m[0][0][0], d + m[1])
    return None


def def_of(body, n):
    """`CoreMode.defOf`: the first top-level `const`, `copy` or `mul` defining `n`, before any `ret`."""
    for s in body:
        if s[0] == 'ret':
            return None
        if s[0] == 'a' and s[1][0] in ('const', 'copy', 'mul') and s[1][1] == n:
            return s[1]
    return None


WORD_FUEL = 4


def word_nf(body, k, n):
    """A value's word as a monomial through the top-level atoms, `k` deep."""
    import heapc
    self_ = (((n, 1),), 0)
    if k == 0:
        return self_
    a = def_of(body, n)
    if a is None:
        return self_
    if a[0] == 'const':
        c = a[2]
        if c[1] != 0:
            return self_
        e = 0 if c[0] == 1 else I.POWS.get(c[0])
        return ((), e) if e is not None else self_
    if a[0] == 'copy':
        return word_nf(body, k - 1, a[2])
    return heapc.cmul(word_nf(body, k - 1, a[2]), word_nf(body, k - 1, a[3]))


def ghost_w(body, ks, p):
    """A callee's ghost word at a call on the argument values `ks`, of its pointer base `p`."""
    q, d = p
    if q == 1:
        return (((d - 2, 1),), 0)
    if q - 2 >= len(ks):
        return None
    n = hp_val_s(body, ks[q - 2], d)
    return word_nf(body, WORD_FUEL, n) if n is not None else None


def top_sels(body):
    """`Res.topSels`: the top-level selectors (a `match`'s or `dispatch`'s value and arm count) up to the first statement
    that may return; a core IR block's kept by its `id` (`callcres._kept`)."""
    import callcres
    hit = _SELS.get(id(body))
    if hit is not None:
        return list(hit)
    out = []
    for s in body:
        if s[0] in ('match', 'dispatch'):
            out.append((s[1], len(s[2])))
        if callcres.has_ret(s):
            break
    if id(body) in callcres._kept():
        _SELS[id(body)] = tuple(out)
    return out


_SELS = {}


def exp_cells(G):
    """The frame cells the entry runs (`preR`, `preP`) bound by exponent."""
    return {b[1][1] for r in G['preR'] + [p[0] for p in G['preP']] for b in (r[1], r[2])
            if b[0] == 'ex' and b[1][0] == 'fr'}


def exp_bounds(h, args, body, np, expc, k=None, acc=None, strict=True):
    """The exponents of the callees' run bounds: each bound `.val b` of the callee's runs an argument a top-level
    `const` sets to a power of `g`, a parameter `k` whose cell `2 + k` an entry run bounds, or an argument
    of an exponent fact or range checked, its residual `e(a) < m` added to `acc`. Not `strict` (a callee
    at its own heap signature, `heapall.py`): a bound none of these gives is left to `heapOkC`'s run check."""
    for r in h.preR + [p[0] for p in h.prePR]:
        for b in (r[2], r[3]):
            if b[0]:
                (sl, _), = b[0]
                if sl >= I.GB:
                    # a ghost slot: the caller's cell `d` an entry run bounds, its parameter's word
                    gh = h.ghosts[sl - I.GB] if sl - I.GB < len(h.ghosts) else None
                    if b[1] == 0 and gh and gh[0] in ('hp1', 'link') and 2 <= gh[1] and gh[1] - 2 < np and gh[1] in expc:
                        continue
                    if strict:
                        raise No('callee bound not a constant power')
                    continue
                a = args[sl]
                if const_pow(body, a, b[1]) or (b[1] == 0 and a < np and 2 + a in expc):
                    continue
                import callcres
                B = callcres.expq_bound(k, a) if k is not None and b[1] == 0 else None
                if B is None and b[1] == 0:
                    B = (callcres.addr_bound(k, a) if k is not None else None) or \
                        callcres.rc_bound_top(body, a)
                import fnrules
                if B is None and b[1] == 0 and k is not None:
                    B = fnrules.first('arg_bound', k, a)
                if B is None and b[1] > 0 and k is not None:
                    # an argument times `g^c`, its bound plus `c` an exponent
                    B = fnrules.first('arg_bound_mono', k, a)
                    if B is not None and not B + b[1] < 2 ** 62:
                        B = None
                if B is None or acc is None:
                    if strict:
                        raise No('callee bound not a constant power')
                    continue
                acc.add((a, B))


def add_guarantees(h, extra):
    """`h` with the guarantees `extra`, `(field, item)` (`retM`'s items `(j, m)`), those it lacks; a pointer run's run
    among its runs (`postR`)."""
    for fld, x in extra:
        if fld == 'retM':
            h.retM.setdefault(x[0], x[1])
            continue
        if x not in getattr(h, fld):
            getattr(h, fld).append(x)
        if fld == 'postPR' and x[0] not in h.postR:
            h.postR.append(x[0])


def infer_one(k, S, allow=None, hcsig=None, drop=(), extra=()):
    """`hcsig`: callees whose contract is their own heap signature (`callhc.py`), by stable name: their signature
    as is (`CFun.hcs`), no translation. `drop`: the own guarantees left out, `(field, item)` (`heapall.py`: guarantees
    of the contract no path writes). `extra`: guarantees `(field, item)` stated besides, before `drop` applies
    (`heapall.py`: its callers' views of it, runs narrowed to what the paths write)."""
    EM = _em()
    params, body = CORE[k]
    np = len(params)
    rets = [s[1] for s in body if s[0] == 'ret'][0]
    G = S.get(k)
    if G is None:
        raise No('no mode signature')
    CORE_BODY['body'] = body
    CORE_BODY['k'] = k
    own = own_sig(G, np, len(rets), gl_of(k))
    add_guarantees(own, extra)
    for fld in {f for f, _ in drop}:
        setattr(own, fld, [x for x in getattr(own, fld) if (fld, x) not in drop])
    if own.gw and gl_of(k):
        # own parameter words (`HSig.gw`) as the ghost slots only where no caller's cell is linked
        raise No('own parameter words and links')
    cs = {}
    hcs = set()
    arg_res = set()
    for s in I.stmts(body):
        if s[0] == 'call':
            calls = [(s[1], s[2], len(s[3]))]
        elif s[0] == 'callIf':
            calls = [(s[2], s[3], 0)]
        elif s[0] == 'dispatch':
            calls = [(f, s[3], len(s[4])) for f in s[2]]
        else:
            continue
        for f, args, nr in calls:
            Gf = S.get(STABLE.get(f, f)) or S.get(f)
            if Gf is None:
                raise No('callee without mode signature')
            if f == k:
                raise No('recursive')
            if hcsig and I.callee(f) in hcsig:
                h = hcsig[I.callee(f)].clone()
                hcs.add((f, len(args), nr))
            else:
                h = callee_sig(Gf, len(args), nr, postq=True)
            for a in h.ghosts:
                # the caller's cells (`hp1`, `link`), its own parameters' entry cells; the words at an argument's cells,
                # values a top-level `load` names
                if a[0] in ('hp1', 'link') and not (2 <= a[1] and a[1] - 2 < np and a[1] < 2 ** 28 and
                                                    a[1] in G['entry']):
                    raise No('callee caller cell')
                if a[0] == 'hpw' and hp_val_s(body, args[a[1] - 2], a[2]) is None:
                    raise No('callee argument word')
                if a[0] == 'gw' and hp_val_s(body, args[a[1][0]], a[1][1]) is None:
                    raise No('callee parameter word')
                if a[0] == 'lk':
                    # the callee's passed stream: the caller's own, or the value it owns (`sem.lk_arg`)
                    import sem
                    if sem.lk_len(k) is None and sem.lk_src(k) is None:
                        raise No('callee passed stream')
            exp_bounds(h, args, body, np, exp_cells(G), k, arg_res, strict=(f, len(args), nr) not in hcs)
            if f in cs and cs[f].key() != h.key():
                raise No('callee arity')
            cs[f] = h
    I.SIGS.clear()
    for f, h in cs.items():
        I.SIGS[I.callee(f)] = h
    # the witnesses: the emitter's solver, in `heapOkC`'s own pass, at these signatures
    sigs, hs = {}, {}
    for f, h in cs.items():
        dr = []
        hs[f] = sigs[I.callee(f)] = EM.sig_of(h, len(CORE[I.callee(f)][0]), dr)
        if dr:
            raise No('callee signature dropped')
    dr = []
    sigs[k] = EM.sig_of(own, np, dr)
    if dr:
        raise No('own signature dropped')
    sigOf = lambda g: sigs.get(I.callee(g), EM.C.EMPTY)
    sp = split_of(k)

    def arms(keep=None):
        certs, hit_c, hit_r = [], set(), set()
        for r in (range(sp[1]) if sp else [None]):
            with I.at_arm(k, (sp[0], r) if sp else None), \
                    (EM.C.at_root(sp[0], r, arm_root(k)) if sp else contextlib.nullcontext()):
                G0 = own.clone()
                I.SIGS[k] = G0
                P = I.Pass(k, G0).run()
                # (the inference may want more own preconditions than the signature states: the solver below, at
                # `own`, decides)
                H, Sv, pas = EM.solve(k, P, sigs, sigOf, keep=keep)
                if pas.fails or Sv.miss:
                    raise No('unwitnessed: ' + ('arm %d: ' % r if sp else '') +
                             str((list(pas.fails) + [('miss',) + m for m in Sv.miss])[0])[:60])
            certs.append(H)
            hit_c |= Sv.fac_hit
            hit_r |= Sv.far_hit
        return certs, hit_c, hit_r
    # a witness with a residual `allow` rejects tried last (`emitc.Solver.taken`)
    EM.RES_OK[0] = (lambda k_, r: allow(k_, [r])) if allow else None
    try:
        certs, hit_c, hit_r = arms()
        if sp:
            # the arms share `HCert.fac` and `far`, every candidate at first (`emitc.solve`): the pass again with
            # those some arm's witnesses cite (their serials move)
            H0 = certs[0]
            used = [q for q in H0.fac if (tuple(q[0]), q[1], q[2]) in hit_c]
            fused = [q for q in H0.far if tuple(q) in hit_r]
            if len(used) < len(H0.fac) or len(fused) < len(H0.far):
                certs = arms((used, fused))[0]
    finally:
        EM.RES_OK[0] = None
    H = split_merge(k, certs, sp[0]) if sp else certs[0]
    # the callees' ghost words
    for g, ks, ms in H.gargs:
        Gf = S.get(STABLE.get(g, g)) or S.get(g)
        if Gf is not None and not any(f == g for f, _, _ in hcs) and \
                [tuple(m) if m is not None else None for m in ms] != [ghost_w(body, ks, p) for p in hp_bs(Gf)]:
            raise No('callee ghost words')
    # the selectors' `sel` residuals giving the own guarantees' bounds exponents
    for x, m in sorted(own.expRes):
        r = ('lt', ('val', x), ('num', m))
        if r not in H.res:
            H.res.append(r)
    # the arguments' exponent facts giving the callees' run bounds exponents
    for x, m in sorted(arg_res):
        r = ('lt', ('val', x), ('num', m))
        if r not in H.res:
            H.res.append(r)
    _ck = split_check(k, H, sigOf)
    if _ck is not None:
        raise No('recheck ' + str(_ck)[:300])
    if H.res and not (allow and allow(k, H.res)):
        # (the first residual no family takes, for `--why`)
        raise No('residuals: ' + str(next((r for r in H.res if not (allow and allow(k, [r]))), H.res[0]))[:300])
    hk = sigs[k]
    if has_fa(body) and (hk.post or hk.postR or hk.postP or hk.postPR or hk.postQ or hk.postN or hk.postRN):
        # guarantees met without the frame run cells (`HCert.fas` empty) if they can; else the frame run cells
        # written at the returns (`CoreMode.faNeed`)
        fas = H.fas
        H.fas = []
        if split_check(k, H, sigOf) is not None:
            H.fas = fas
    return dict(cert=H, cs=hs, hcs=sorted(hcs), own=own)


def split_of(k):
    """A certificate split at a selector (`CoreMode.heapOkC`, `HCert.arms`): its rule file's `split` hook, `(x, n)`, the
    selector's value number and the arms; `None`, one certificate."""
    import fnrules
    return fnrules.first('split', k)


def arm_root(k):
    """Whether each arm of `k`'s split starts on the path holding the arm's condition (`HCert.rooted`,
    `heapc.at_root`; its rule file's `arm_root` hook): the path's facts on the selector are used and the residuals are
    stated under the arm. Else the arms start on the empty path and share the residuals, which hold in every arm."""
    import fnrules
    return fnrules.some('arm_root', k)


def arm_cert(H, r):
    """`HCert.arm`: arm `r`'s certificate of a split, its per-arm parts, its residuals (`HArm.resAt`), the shared parts
    `H`'s."""
    A = H.arms[r]
    out = _em().C.HCert(H.sig)
    out.reads, out.calls, out.rets, out.divs, out.hvs, out.eqs, out.dups = \
        A.reads, A.calls, A.rets, A.divs, A.hvs, A.eqs, A.dups
    o, n = A.res_at
    out.res, out.gargs, out.fas, out.ders, out.fac, out.far = H.res[o:o + n], H.gargs, H.fas, H.ders, H.fac, H.far
    return out


def split_merge(k, certs, x):
    """The arms' certificates as one split (`HCert.arms`): their residuals one list, each arm's a part of it
    (`HArm.resAt`), the reads of every arm (the first arm's witness), the ghost words, frame run cells and words at
    cells shared. Arms that start on their conditions (`arm_root`) hold their own residuals, one arm after another;
    the other arms share one pool, which is each arm's part."""
    EM = _em()
    H = EM.C.HCert(certs[0].sig)
    rooted = arm_root(k)
    pool = {}

    def idx(q):
        if q not in pool:
            pool[q] = len(H.res)
            H.res.append(q)
        return pool[q]
    arms = []
    for Hr in certs:
        if rooted:
            # the arm's residuals as it numbers them, from `o` in the certificate's
            o = len(H.res)
            H.res.extend(Hr.res)
            f = lambda i: i
        else:
            o = 0
            f = lambda i, Hr=Hr: idx(Hr.res[i])
        A = EM.C.HCert(Hr.sig)
        A.res_at = (o, len(Hr.res))
        A.reads = {key: EM.wit_res(w, f) for key, w in Hr.reads.items()}
        A.calls = [[EM.wit_res(w, f) for w in ws] for ws in Hr.calls]
        A.rets = [[EM.wit_res(w, f) for w in ws] for ws in Hr.rets]
        A.divs, A.hvs, A.eqs, A.dups = Hr.divs, Hr.hvs, Hr.eqs, Hr.dups
        arms.append(A)
        for key, w in A.reads.items():
            H.reads.setdefault(key, EM.wit_res(w, lambda i, o=o: o + i))
        for g in Hr.gargs:
            same = [g2 for g2 in H.gargs if g2[0] == g[0] and list(g2[1]) == list(g[1])]
            if not same:
                H.gargs.append(g)
            elif any(list(map(tuple, g2[2])) != list(map(tuple, g[2])) for g2 in same):
                raise No('split: ghost words differ')
        if Hr.fas != certs[0].fas or Hr.ders != certs[0].ders or Hr.fac != certs[0].fac or Hr.far != certs[0].far:
            raise No('split: frame run cells or words at cells differ')
    H.fas, H.ders, H.fac, H.far = certs[0].fas, certs[0].ders, certs[0].fac, certs[0].far
    if not rooted:
        for A in arms:
            A.res_at = (0, len(H.res))
    H.sel, H.arms, H.rooted = x, arms, rooted
    # `CoreMode.selRuns`: where each arm's check starts on the path holding its condition
    if H.rooted and not EM.C.selRuns(x, CORE[k][1]):
        raise No('split: the selector not read on every returning path')
    # `CoreMode.readsArms`: each arm's reads name every read of the certificate its body loads
    for r, A in enumerate(arms):
        for s in I.stmts(I.sel_body(CORE[k][1], x, r)):
            if s[0] == 'a' and s[1][0] == 'load':
                key = (s[1][1], s[1][2], s[1][3])
                if key in H.reads and key not in A.reads:
                    raise No('split: a read of one arm a store of arm %d' % r)
    return H


def split_check(k, H, sigOf):
    """`emitc.check`, of each arm of a split at its arm, from the path `CoreMode.armRoot` (`heapc.at_root`)."""
    EM = _em()
    if not getattr(H, 'arms', None):
        return EM.check(k, H, sigOf)
    for r in range(len(H.arms)):
        with I.at_arm(k, (H.sel, r)), EM.C.at_root(H.sel, r, H.rooted):
            e = EM.check(k, arm_cert(H, r), sigOf)
        if e is not None:
            return ('arm', r, e)
    return None


def has_fa(body):
    """Not `CoreMode.noFA`: a `frameAddr` atom anywhere in the body (then the
    frame run cells the guarantees take at the returns are checked, `CoreMode.faNeed`)."""
    for s in body:
        if s[0] == 'a' and s[1][0] == 'frameAddr':
            return True
        if s[0] == 'ite' and (has_fa(s[2]) or has_fa(s[3])):
            return True
        if s[0] == 'match' and any(has_fa(a) for a in s[2]):
            return True
    return False


def results(verbose=False):
    """`_results`, computed once while its inputs are unchanged (`memo.py`)."""
    import memo
    return memo.cached('callc.results', lambda: _results(verbose))


def _results(verbose=False):
    """Each candidate's result, or why not."""
    I.F.clear()
    I.F.update({'ptr', 'pfr'})
    S = route.sigs()
    out, why = {}, collections.Counter()

    def one(k):
        try:
            r = infer_one(k, S)
            return r, None
        except No as e:
            return None, e
    cs = candidates()
    # each candidate on its own, in worker processes (`pmap.py`)
    for k, (r, e) in zip(cs, pmap(one, cs)):
        if e is None:
            out[k] = r
        else:
            why[str(e).split(':')[0]] += 1
            if verbose == 'why':
                print(k, e)
    # bodies closed only with residuals of families (`callcres.py`, `CoreMode/CoreRes.lean`)
    import callcres
    callcres.extend(out, why, S, verbose)
    # leaves whose contract is their own heap signature, their callers re-inferred (`callhc.py`)
    import callhc
    callhc.extend(out, why, S, verbose)
    if verbose:
        print('calls: %d of %d candidates' % (len(out), len(candidates())), dict(why.most_common()))
    return out, why


# ---- a heap signature as Lean, its auxiliary declarations first (`heapemit.py`)

def lcsigK(h):
    """A callee's heap signature as Lean, its auxiliary declarations (`def sig_…`) before it: the key of its copy."""
    EM = _em()
    ax = EM.Aux(True, True)
    t = EM.lsig(h, ax)
    return '\x00'.join(list(ax.defs) + [t])


def self_sig(r):
    """A function's own heap signature as Lean, its auxiliary declarations before it (as a callee's copy's key)."""
    return lcsigK(r['cert'].sig)
