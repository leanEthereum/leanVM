"""Every function's heap certificate at its callees' own heap signatures: what `CoreMode/HeapModed.lean`'s
`moded_of_certs` composes over the guest's tree (`CertOk`: each caller's view of a callee is that callee's view,
`agreeL`: its own signature without the runs of its preconditions its semantic contract writes at its entry, `xpre`,
with the runs of its guarantees its contract writes at its return, `xpost`, `HeapModed.viewOf`, `sem.py`).

The certificates are first found as `callc.py` (bodies with calls, with residuals `callcres.py`, heap contracts
`callhc.py`), as `callcres.py`'s leaves for the bodies without calls the former leave (`leaves`), and as `loopcc.py`
(loop helpers), each at its contract (`sigc.py`) translated; each function's own heap signature (`own`) is then
fixed. Then every function with calls is inferred again with each callee's view (`view`) as the caller's
(`hcsig`), the same features tried. A leaf whose contract promises guarantees no path writes (a frame cell past a
frame run, which the core semantics does not write) keeps the others (`prune`).

`results()` returns `({key: dict(cert, cs, own, hcs, ...)}, {key: reason})` for every function of the guest; `--emit`
writes their Lean modules (`heapemit.py`), `--check` with it writes nothing and fails when a file differs.

Each round's work on one function is a job in a fork (`pool.Pool`), keyed by what it reads: the rounds' loops take
the results in their order, so the result is the loops', whatever the order the jobs ran in. A round's extensions
are started as soon as those of the functions they call are done (`Extends`), and within a job the inference's
feature sets, a loop's next tries and a bisection's next points run at once in forks while cores are spare
(`pool.first_ok`, `pool.ahead`, `longest`). The result, and each job's, are kept across runs in `memo_dir()`: a job
is reused while every input of its run but the core IR is unchanged and the core IR of its function and of those it
calls or that call it, transitively, is (`ir_keys`).

usage (from formal/Proofs/lean_vm): python3 -I scripts/core-mode/heapall.py --why | --emit [--check]"""
import os, sys, re, copy, collections, time, pickle, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import infer as I  # noqa: E402
sys.modules.setdefault('infer', I)
import callc  # noqa: E402
import pool  # noqa: E402

No = callc.No
GUARANTEES = ('post', 'postR', 'postP', 'postPR', 'postN', 'postRN')


def with_feats(feats, f):
    """`f()` with the inference's features `feats`."""
    saved = set(I.F)
    I.F.clear()
    I.F.update(feats)
    try:
        return f()
    finally:
        I.F.clear()
        I.F.update(saved)


def solver_res():
    """The solver's read witnesses, facts and runs from the residual families (`callcres.hooked`), set; their
    undoing."""
    import callcres
    cm = callcres.hooked()
    cm.__enter__()
    return lambda: cm.__exit__(None, None, None)


def feat_sets(k):
    """The feature sets `callcres.extend` tries, in its order (`callcres.feature_sets`)."""
    import callcres
    return callcres.feature_sets(k, {'ptr', 'pfr'})


# `infer_fn`'s last results in this process, pickled, by its arguments: `extend` infers again the certificate one of
# its tries found
_INFERRED = collections.OrderedDict()


def infer_fn(k, S, hcsig=None, drop=(), extra=()):
    """`k`'s certificate by `callc.infer_one` at the feature sets in turn, residuals of families allowed (a loop
    helper's by `infer_loop`); the first failure is the one reported. The sets past the first are tried at once in
    forks while tokens are spare (`pool.first_ok`). A result found before in this process is read again
    (`_INFERRED`)."""
    key = (k, pool.digest((hcsig or {}, sorted(drop, key=repr), list(extra))))
    if key not in _INFERRED:
        _INFERRED[key] = pickle.dumps(_infer_fn(k, S, hcsig, drop, extra), pickle.HIGHEST_PROTOCOL)
        if len(_INFERRED) > 8:
            _INFERRED.popitem(last=False)
    return pickle.loads(_INFERRED[key])


def _infer_fn(k, S, hcsig, drop, extra):
    import callcres
    if k in I.IS_LOOP:
        return infer_loop(k, S, hcsig, drop, extra)

    def at(feats):
        return lambda: with_feats(feats, lambda: callc.infer_one(
            k, S, allow=callcres.res_ok, hcsig=hcsig, drop=drop, extra=extra))
    return pool.first_ok([at(feats) for feats in feat_sets(k)], No)


def infer_loop(k, S, hcsig=None, drop=(), extra=()):
    """A loop helper's certificate by `loopcc.infer_one`, then with reads at any index of a run (`idx`, `rules`), then
    under the feature sets of a body with calls (`feat_sets`, the families' facts set by the caller's
    `solver_res`); the first failure is the one reported."""
    import loopcc

    def at(feats):
        return lambda: with_feats(feats, lambda: loopcc.infer_one(k, S, hcsig, drop, extra))
    return pool.first_ok([at(feats) for feats in ({'ptr', 'pfr'}, {'ptr', 'pfr', 'idx', 'rules'}) +
                          tuple(feat_sets(k))], No)


def own_of(k, S, extra=()):
    """`k`'s own heap signature before any guarantee is dropped, with the guarantees `extra`."""
    if k in I.IS_LOOP:
        import loopcc
        return loopcc.own_of(k, S, extra=extra)
    np, nr = len(I.CORE[k][0]), len(next(s[1] for s in I.CORE[k][1] if s[0] == 'ret'))
    callc.CORE_BODY['body'], callc.CORE_BODY['k'] = I.CORE[k][1], k
    own = callc.own_sig(S[k], np, nr, callc.gl_of(k))
    callc.add_guarantees(own, extra)
    return own


def xruns(c):
    """`c`'s runs exempt from its callers' view (`sem.py`, `HeapModed.SemD.xpre`, `xpost`), as the inference's runs:
    its preconditions' runs its semantic contract writes at its entry, its guarantees' runs it writes at its return."""
    import sem
    np, nr = len(I.CORE[c][0]), len(next((s[1] for s in I.CORE[c][1] if s[0] == 'ret'), []))
    return sem.xpre(c)[1], sem.xpost(c, np + nr)


def view(c, own):
    """**A caller's view of `c`** (`HeapModed.viewOf`): its own signature `own` without its exempt preconditions'
    runs, with its exempt guarantees' runs."""
    xs, xp = xruns(c)
    if not xs and not xp:
        return own
    v = own.clone()
    v.preR = [q for q in v.preR if q not in xs]
    v.postR = list(v.postR) + list(xp)
    return v


def views(owns):
    """The callers' views of the signatures `owns` (`view`)."""
    return {c: view(c, h) for c, h in owns.items()}


def view_sig(c, sig):
    """`view` on an emitted signature (`HeapModed.viewS`), the exempt runs as `HcSig.«c».xpre`, `xpost` state them."""
    xs, xp = xruns(c)
    if not xs and not xp:
        return sig
    EM = callc._em()
    np = len(I.CORE[c][0])
    xs = [EM.crun(x, np) for x in xs]
    v = copy.copy(sig)
    v.preR = [q for q in sig.preR if q not in xs]
    v.postR = list(sig.postR) + [EM.crun(x, np) for x in xp]
    return v


def view_key(c, R):
    """A caller's view of `c` in `R`, as its key (`callc.lcsigK`)."""
    return callc.lcsigK(view_sig(c, R[c]['cert'].sig))


def run_of(fld, x):
    """The run of a run guarantee (`postR`, `postRN`: the item; `postPR`: its run), else `None`."""
    return x if fld in ('postR', 'postRN') else x[0] if fld == 'postPR' else None


def with_hi(fld, x, h):
    """The run guarantee `x` up to the constant `h`."""
    r = run_of(fld, x)
    r2 = (r[0], r[1], r[2], I.num(h))
    return r2 if fld != 'postPR' else (r2, x[1])


def probes(a, b, d):
    """The points the bisection of `[a, b]` (`longest`) may try in its next `d` steps."""
    out, level = [], [(a, b)]
    for _ in range(d):
        nxt = []
        for lo, hi in level:
            if lo <= hi:
                m = (lo + hi) // 2
                out.append(m)
                nxt += [(lo, m - 1), (m + 1, hi)]
        level = nxt
    return out


def longest(ok, a, b):
    """The largest `m` in `[a, b]` with `ok(m)` (`ok` monotone, true below some point), or `None`, by bisection: the
    points its next steps may try are tried at once in forks while tokens are spare (`probes`), the bisection then
    taking the same steps."""
    best, slow = None, False
    while a <= b:
        # once a step took `pool.SLOW` seconds
        held = pool.spare(14) if slow else 0
        d = (held + 2).bit_length() - 1
        ms = probes(a, b, d)
        for _ in range(held - (len(ms) - 1)):
            pool.give()
        t = time.monotonic()
        got = dict(zip(ms, (v for _, v in pool.each([lambda m=m: ok(m) for m in ms], No,
                                                     held=min(held, len(ms) - 1)))))
        slow = time.monotonic() - t >= pool.SLOW
        for _ in range(d):
            if a > b:
                break
            m = (a + b) // 2
            if got[m]:
                best, a = m, m + 1
            else:
                b = m - 1
    return best


def narrow(k, S, hcsig, drop, extra, fld, x):
    """The run guarantee `x` narrowed to what the certificate witnesses with `drop` left out and `extra` stated, or
    `None`: a pointer run's pointers with a prefix of the cells past them (`postPR`), else the run's longest prefix (a
    constant upper bound). The cells left out are past what the paths write (a frame run's end)."""
    def passes(e):
        try:
            infer_fn(k, S, hcsig, drop=drop, extra=list(extra) + [(fld, e)])
            return True
        except No:
            return False
    if fld == 'postPR' and len(x[1]) > 1 and list(x[1]) == list(range(len(x[1]))):
        n = longest(lambda m: passes((x[0], tuple(range(m)))), 1, len(x[1]) - 1)
        if n is not None:
            return (fld, (x[0], tuple(range(n))))
    r = run_of(fld, x)
    if r is None or r[2][0] or r[3][0]:
        return None
    h = longest(lambda m: passes(with_hi(fld, x, m)), r[2][1] + 1, r[3][1] - 1)
    return None if h is None else (fld, with_hi(fld, x, h))


def prune(k, S, hcsig=None, extra=()):
    """`k` without the own guarantees no path writes: each guarantee alone kept if the certificate then passes; a
    run guarantee not kept stated up to what the paths write (`narrow`)."""
    own = own_of(k, S, extra)
    every = [(f, x) for f in GUARANTEES for x in getattr(own, f, ())]

    def alone(g):
        return lambda: infer_fn(k, S, hcsig, drop=frozenset(x for x in every if x != g), extra=extra)
    # each guarantee's try on its own, at once in forks while tokens are spare
    keep = [g for g, (ok, _) in zip(every, pool.each([alone(g) for g in every], No)) if ok]
    drop = frozenset(x for x in every if x not in keep)
    ex = list(extra)
    for g in sorted(drop, key=repr):
        n = narrow(k, S, hcsig, drop, ex, *g)
        if n is not None and n not in ex:
            ex.append(n)
    r = infer_fn(k, S, hcsig, drop=drop, extra=ex)
    r['dropped'], r['extra'] = sorted(drop, key=repr), ex
    return r


def leaf(k, S):
    try:
        return infer_fn(k, S), None
    except No as e:
        if not str(e).startswith('unwitnessed'):
            return None, e
    try:
        return prune(k, S), None
    except No as e:
        return None, e


def first(S, R):
    """The certificates at the contracts translated: `callc.results`' `R`, then `leaf`'s of the others but the loop
    helpers (`loopcc.results`', which `_results` adds)."""
    out, why = dict(R), {}
    rest = [k for k in sorted(I.CORE) if k not in R and k not in I.IS_LOOP]
    for k, (r, e) in zip(rest, JOBS.get([job_leaf(k, S) for k in rest], big)):
        if r is None:
            why[k] = str(e)
        else:
            out[k] = r
    return out, why


def second(S, R1):
    """Every function with calls again, its callees at their own signatures (`R1`'s)."""
    owns = {k: r['own'] for k, r in R1.items()}
    callers = [k for k in sorted(R1) if any(s[0] in ('call', 'callIf', 'dispatch') and
                                            not (s[0] == 'callIf' and I.callee(s[2]) == k)
                                            for s in I.stmts(I.CORE[k][1]))]
    out, why = dict(R1), {}
    items = [job_second(k, S, owns, R1[k]) for k in callers]
    JOBS.on_done = Ahead(S, R1, owns, dict(zip((key for key, _ in items), callers))).done
    for k, (r, e) in zip(callers, JOBS.get(items, big)):
        r, e = second_rec(k, r, e, R1, owns)
        if r is None:
            why[k] = str(e)
            del out[k]
        else:
            out[k] = r
    JOBS.on_done = None
    return out, why


def second_rec(k, r, e, R1, owns):
    """`second`'s record of `k` from its job's `(r, e)`: a failure if its own signature changed, else `R1`'s `hc` and
    `dropped` kept."""
    if r is not None and r['own'].key() != owns[k].key():
        r, e = None, No('own signature changed')
    if r is not None:
        for f in ('hc', 'dropped'):
            if f in R1[k]:
                r[f] = R1[k][f]
    return r, e


class Ahead:
    """`third`'s first extensions offered to `JOBS` while `second` runs (`pool.Pool.offer`), as `Extends` will want
    them if `second` leaves each out of `R2` that it does (most functions are below one it leaves out): a function's
    once its record (`second_rec`, `second`'s job's at `keys`) and the extensions of the functions it calls are done."""

    def __init__(self, S, R1, owns, keys):
        self.S, self.R1, self.owns, self.keys = S, R1, dict(owns), keys
        self.rec = {k: r for k, r in R1.items() if k not in set(keys.values())}
        self.left, self.sent, self.of, self.ext = set(), set(), {}, {}
        self.offer()

    def offer(self):
        for c in sorted(self.rec):
            ds = callees(c) & self.R1.keys()
            if c not in self.sent and not ds - self.left - self.rec.keys() and all(d in self.ext for d in ds
                                                                                   if d in self.rec):
                self.sent.add(c)
                key, fn = job_extend(c, self.S, self.owns, self.rec[c])
                self.of[key] = c
                if key in JOBS.done:
                    return self.done(key)
                JOBS.offer(key, fn)

    def done(self, key):
        if key in self.keys:
            k = self.keys.pop(key)
            r, _ = second_rec(k, *pool.result(JOBS.done[key]), self.R1, self.owns)
            if r is None:
                self.left.add(k)
            else:
                self.rec[k] = r
            self.offer()
        elif key in self.of:
            c = self.of.pop(key)
            r, _ = pool.result(JOBS.done[key])
            if r is not None:
                self.owns[c] = r['own']
            self.ext[c] = r
            self.offer()


VIEW = ('post', 'postR', 'postP', 'postPR', 'postQ', 'postV', 'retEq')


_CALLEES = {}


def callees(k):
    """The functions `k` calls, by stable name, but itself (a loop's tail)."""
    if k not in _CALLEES:
        out = set()
        for s in I.stmts(I.CORE[k][1]):
            if s[0] == 'call':
                out.add(I.callee(s[1]))
            elif s[0] == 'callIf':
                out.add(I.callee(s[2]))
            elif s[0] == 'dispatch':
                out.update(I.callee(f) for f in s[2])
        out.discard(k)
        _CALLEES[k] = frozenset(out)
    return set(_CALLEES[k])


PRE = ('pre', 'preR', 'preP', 'prePR')


def view_diff(c, S, own):
    """The guarantees a caller's view of `c` (its contract translated, `callc.callee_sig`) states and `own` lacks;
    the preconditions `own` states and the view does not."""
    np, nr = len(I.CORE[c][0]), len(next(s[1] for s in I.CORE[c][1] if s[0] == 'ret'))
    v = callc.callee_sig(S[c], np, nr, postq=True)
    ex = [(f, x) for f in VIEW for x in getattr(v, f, ()) if x not in getattr(own, f, ())]
    ex += [('retM', (j, m)) for j, m in sorted(v.retM.items()) if j not in own.retM]
    return ex, [(f, x) for f in PRE for x in getattr(own, f, ()) if x not in getattr(v, f, ())]


def extend(c, S, owns, rc):
    """`c` stating besides the guarantees of its callers' views it witnesses (`view_diff`, each alone kept if the
    certificate then passes, else a run narrowed to what the paths write), and without the preconditions the views
    do not state that it does not need; or `None` if nothing changes. What was tried and refused is kept in
    `rc['refused']`."""
    ex0, drop = list(rc.get('extra', ())), frozenset(rc.get('dropped', ()))
    refused = rc.setdefault('refused', set())
    gs, ps = view_diff(c, S, view(c, owns[c]))
    owns = views(owns)
    new = [e for e in gs if e not in ex0 and e not in refused]
    unpre = [p for p in ps if p not in drop and ('pre', p) not in refused]
    if not new and not unpre:
        return None
    if unpre:
        try:
            infer_fn(c, S, owns, drop=drop, extra=ex0)
        except No as e:
            # a read without a witness gets none from more guarantees or fewer preconditions, each tried below
            if str(e).startswith("unwitnessed: ('read'"):
                return None
    kept = []

    # each loop's next steps at once, each as if the ones before it left `kept` and `drop` as they are (as most do,
    # `pool.ahead`), taken in turn
    def try_new(e, kept):
        """Whether `e` is kept with `kept`, else its run narrowed (`narrow`) or `None`."""
        if e not in drop:
            try:
                infer_fn(c, S, owns, drop=drop, extra=ex0 + kept + [e])
                return True, None
            except No:
                pass
        return False, narrow(c, S, owns, drop | {e}, ex0 + kept, *e)
    i, pace = 0, [None]
    while i < len(new):
        base = list(kept)
        for e, (ok, n) in pool.ahead(new[i:], lambda e: try_new(e, base),
                                     lambda y: y[0] or (y[1] is not None and y[1] not in ex0 + base), No, pace):
            i += 1
            if ok:
                kept.append(e)
                continue
            refused.add(e)
            if n is not None and n not in ex0 + kept:
                kept.append(n)

    def try_pre(p, drop):
        try:
            infer_fn(c, S, owns, drop=drop | {p}, extra=ex0 + kept)
            return True
        except No:
            return False
    i, pace = 0, [None]
    while i < len(unpre):
        base = drop
        for p, ok in pool.ahead(unpre[i:], lambda p: try_pre(p, base), lambda y: y, No, pace):
            i += 1
            if ok:
                drop = drop | {p}
            else:
                refused.add(('pre', p))
    if not kept and drop == frozenset(rc.get('dropped', ())):
        return None
    r = infer_fn(c, S, owns, drop=drop, extra=ex0 + kept)
    r['extra'], r['dropped'], r['refused'] = ex0 + kept, sorted(drop, key=repr), refused
    return r


def below(ks):
    """The functions `ks` call, transitively, callees before their callers."""
    out, seen = [], set()

    def visit(k):
        stack = [(k, iter(sorted(callees(k))))]
        seen.add(k)
        while stack:
            f, it = stack[-1]
            c = next(it, None)
            if c is None:
                stack.pop()
                out.append(f)
            elif c not in seen:
                seen.add(c)
                stack.append((c, iter(sorted(callees(c)))))
    for k in sorted(ks):
        if k not in seen:
            visit(k)
    return [k for k in out if k not in ks]


def again(k, S, owns, rk):
    """`k` inferred again at the callees' signatures `owns`, its guarantees `rk`'s, pruned (`prune`) where its own
    guarantees are then unwitnessed: `(result, None)` or `(None, reason)`."""
    owns = views(owns)
    try:
        ex, drop = list(rk.get('extra', ())), frozenset(rk.get('dropped', ()))
        try:
            r = infer_fn(k, S, owns, drop=drop, extra=ex)
            r['extra'], r['dropped'] = ex, sorted(drop, key=repr)
        except No as e:
            if not str(e).startswith('unwitnessed'):
                raise
            r = prune(k, S, owns, extra=ex)
        r['refused'] = rk.get('refused', set())
        return r, None
    except No as e:
        return None, e


def reads(k, owns):
    """The signatures among `owns` that `k`'s inference reads (`hcsig` in `callc.infer_one`, `loopcc.infer_one`): its
    callees' and its own (a loop's tail)."""
    return {c: owns[c] for c in sorted(callees(k) | {k}) if c in owns}


# Each phase's work on one function as a job (`pool.Pool`): `(key, thunk)`, the key naming all the thunk reads but the
# state every job shares (the core IR, the contracts `S`, the solver's hooks); its result as the phase's loop takes it.

def big(key):
    """A job's order among those started at once: the longest bodies first (their core text's lines)."""
    return -I.D['core_text_lines'].get(key[1], 0)


def job_leaf(k, S):
    return ('leaf', k), lambda: leaf(k, S)


def job_second(k, S, owns, rk):
    """`second`'s inference of `k` at its callees' signatures `owns`, its guarantees dropped as `rk`'s."""
    ow, dropped = reads(k, owns), list(rk.get('dropped', ()))

    def run():
        vw = views(ow)
        try:
            if k in I.IS_LOOP:
                return infer_loop(k, S, vw), None
            return infer_fn(k, S, vw, drop=frozenset(dropped)), None
        except No as e:
            return None, e
    return ('second', k, pool.digest((ow, dropped))), run


def job_extend(c, S, owns, rc):
    """`extend(c, S, owns, rc)` and the guarantees it refused, `rc['refused']` after it."""
    ow = reads(c, owns)
    rx = {'extra': list(rc.get('extra', ())), 'dropped': list(rc.get('dropped', ())),
          'refused': set(rc.get('refused', ()))}

    def run():
        return extend(c, S, ow, rx), rx['refused']
    return ('extend', c, pool.digest((ow, rx))), run


def job_again(k, S, owns, rk):
    """`again(k, S, owns, rk)`, but its result's `refused`, which the caller sets (`rk`'s)."""
    ow = reads(k, owns)
    rx = {'extra': list(rk.get('extra', ())), 'dropped': list(rk.get('dropped', ()))}
    return ('again', k, pool.digest((ow, rx))), lambda: again(k, S, ow, rx)


def callers_of():
    """`{c: the functions calling c}`."""
    out = collections.defaultdict(set)
    for k in I.CORE:
        for c in callees(k):
            out[c].add(k)
    return out


class Extends:
    """`third`'s extensions of a round, `order`'s, each offered to `JOBS` once those of the functions it calls are
    done (`pool.Pool.offer`): at the signatures `owns` and records `recs` the round starts at, each callee's own
    signature its extension's if that changed it, as the round's loop will read them. The loop takes them in turn."""

    def __init__(self, order, S, owns, recs):
        self.S, self.recs, self.owns = S, recs, dict(owns)
        at = set(order)
        self.wait = {c: {d for d in callees(c) if d in at} for c in order}
        self.order, self.of, self.out = order, {}, {}
        self.offer()

    def offer(self):
        for c in self.order:
            if c in self.wait and not self.wait[c] - self.out.keys():
                del self.wait[c]
                key, fn = job_extend(c, self.S, self.owns, self.recs[c])
                self.of[key] = c
                if key in JOBS.done:
                    # done in an earlier round
                    return self.done(key)
                JOBS.offer(key, fn)

    def done(self, key):
        c = self.of.pop(key, None)
        if c is not None:
            r, _ = pool.result(JOBS.done[key])
            if r is not None:
                self.owns[c] = r['own']
            self.out[c] = r
            self.offer()


def third(S, R1, R2, why, rounds=8):
    """The functions round 2 left out again: the functions they call, callees first, stating the guarantees their
    callers' views had and they witness (`extend`); every caller of a changed signature inferred again, pruned
    (`prune`) where its own guarantees are then unwitnessed, until nothing changes."""
    R, fails = dict(R2), dict(why)
    recs = {k: dict(r) for k, r in R1.items()}
    recs.update(R2)
    owns = {k: r['own'] for k, r in R1.items()}
    callers = callers_of()
    for _ in range(rounds):
        changed = set()
        order = [c for c in below(set(fails)) if c in R]
        JOBS.on_done = Extends(order, S, owns, recs).done
        for c in order:
            [(r, refused)] = JOBS.get([job_extend(c, S, owns, recs[c])])
            recs[c]['refused'] = refused
            if r is not None:
                R[c] = recs[c] = r
                owns[c] = r['own']
                changed.add(c)
        JOBS.on_done = None
        todo = set(fails) | {k for c in changed for k in callers[c] if k not in changed}
        while todo:
            ks = sorted(todo)
            todo = set()
            for k, (r, e) in zip(ks, JOBS.get([job_again(k, S, owns, recs.get(k, {})) for k in ks], big)):
                if r is None:
                    fails[k] = str(e)
                    R.pop(k, None)
                    continue
                r['refused'] = recs.get(k, {}).get('refused', set())
                fails.pop(k, None)
                if 'hc' in recs.get(k, {}):
                    r['hc'] = recs[k]['hc']
                R[k] = recs[k] = r
                if k not in owns or r['own'].key() != owns[k].key():
                    owns[k] = r['own']
                    todo |= callers[k]
        if not changed or not fails:
            break
    return R, fails


def stale(k, R):
    """`k`'s view of some callee is not that callee's view (`view_key`)."""
    return any(I.callee(f) in R and callc.lcsigK(h) != view_key(I.callee(f), R) for f, h in R[k]['cs'].items())


def close(S, R, why, rounds=8):
    """Every caller whose view of a callee is not that callee's view (the callee changed after the caller's last
    inference) inferred again at the callees' views, their callers in turn where its own signature changes, until
    every view is its callee's (`CertOk`'s `agreeL`)."""
    R, fails = dict(R), dict(why)
    owns = {k: r['own'] for k, r in R.items()}
    callers = callers_of()
    todo = {k for k in R if stale(k, R)}
    for _ in range(rounds):
        if not todo:
            break
        ks = sorted(todo)
        todo = set()
        for k, (r, e) in zip(ks, JOBS.get([job_again(k, S, owns, R[k]) for k in ks], big)):
            if r is None:
                fails[k] = str(e)
                R.pop(k)
                continue
            r['refused'] = R[k].get('refused', set())
            if 'hc' in R[k]:
                r['hc'] = R[k]['hc']
            if callc.self_sig(r) != callc.self_sig(R[k]):
                todo |= callers[k] & R.keys()
            R[k] = r
            owns[k] = r['own']
        todo = {k for k in R if stale(k, R)}
    for k in sorted(todo):
        fails[k] = 'view: a callee\'s signature is not its view'
        R.pop(k)
    return R, fails


def results():
    """`_results`, computed once while its inputs are unchanged (`memo.py`): kept across runs in `memo_dir()`, and
    with it each job's result (`saved_jobs`, `save_jobs`)."""
    import memo
    d = memo_dir()
    out = memo.cached('heapall.results', _results, d)
    if d and JOBS is not None:
        save_jobs(d, memo.DEPS['heapall.results'])
    return out


def emitted():
    """`results()`' modules (`heapemit.files_of`), how many functions, how many windowed and how many by lean
    items: computed once while their inputs are unchanged, kept with `results`' (`memo.py`)."""
    import memo

    def files():
        import heapemit
        R, why = results()
        if why:
            raise SystemExit('heapall: no certificate for %s' % ', '.join(sorted(why)))
        fs, nwin, nitems = heapemit.files_of(R)
        return {memo.rel(p): t for p, t in fs.items()}, len(R), nwin, nitems
    fs, *counts = memo.cached('heapall.files', files, memo_dir())
    return ({memo.path(p): t for p, t in fs.items()}, *counts)


def memo_dir():
    """Where `results` and `emitted` keep their results, and the jobs theirs, across runs: `CORE_HEAP_MEMO`, by
    default this tree's `.lake/heapall-memo`; `None` if it is set empty (`CORE_MEMO` then keeps the results, as for
    the other generators)."""
    d = os.environ.get('CORE_HEAP_MEMO')
    if d is None:
        d = os.path.join(HERE, '..', '..', '.lake', 'heapall-memo')
    return os.path.abspath(d) if d else None


def core_file(rec):
    """Whether the input `rec` (`memo.py`'s) is the core IR, which the jobs' keys hold function by function
    (`ir_keys`): a pack's `Core*.lean` or the core IR's parse (`coreir.CACHE`)."""
    import coreir
    return rec[0] == 'f' and (re.search(r'/Pack/[^/]+/Core[^/]*\.lean$', rec[1]) is not None or
                              rec[1] == os.path.abspath(coreir.CACHE))


def saved_jobs(d):
    """The jobs' results `save_jobs` kept in `d`, if every input of their run but the core IR is as it was then."""
    import memo
    try:
        with open(os.path.join(d, 'jobs.pkl'), 'rb') as fh:
            kept = pickle.load(fh)
    except (OSError, EOFError, pickle.UnpicklingError):
        return {}
    return kept['jobs'] if kept['env'] == memo._env() and memo.unchanged(memo.live(kept['deps'])) else {}


def save_jobs(d, deps):
    """This run's jobs' results into `d`, with its inputs `deps` but the core IR (`core_file`)."""
    import memo
    tmp = os.path.join(d, 'jobs.%d.tmp' % os.getpid())
    with open(tmp, 'wb') as fh:
        kept = memo.kept([(r, h) for r, h in deps if not core_file(r)])
        pickle.dump({'env': memo._env(), 'deps': kept, 'jobs': JOBS.kept}, fh, pickle.HIGHEST_PROTOCOL)
    os.replace(tmp, os.path.join(d, 'jobs.pkl'))


def ir_keys():
    """Each function's key of the core IR its jobs may read: its body's, and those of the functions it calls and
    that call it, transitively (the families' facts carried down the calls, the callees' signatures up), with the
    stable names and the powers of `g`."""
    own = {k: hashlib.sha256(repr(I.CORE[k]).encode()).digest() for k in I.CORE}
    common = hashlib.sha256(repr((sorted(I.D['stable'].items()), sorted(I.D['pows'].items()))).encode()).digest()
    up = callers_of()

    def reach(k, nxt):
        seen, todo = set(), [k]
        while todo:
            for c in nxt(todo.pop()):
                if c not in seen and c in own:
                    seen.add(c)
                    todo.append(c)
        return seen
    out = {}
    for k in I.CORE:
        h = hashlib.sha256(common)
        for c in sorted(reach(k, callees) | reach(k, lambda f: up.get(f, ())) | {k}):
            h.update(c.encode() + b'\0' + own[c])
        out[k] = h.hexdigest()
    return out


# the jobs of `_results`, by what they read (`pool.Pool`)
JOBS = None


def _results():
    import route
    import loopcc
    global JOBS
    S = route.sigs()
    I.F.clear()
    I.F.update({'ptr', 'pfr'})
    R0, _ = callc.results()
    d = memo_dir()
    if d:
        irk = ir_keys()
        JOBS = pool.Pool(saved_jobs(d), lambda key: hashlib.sha256(repr((key, irk[key[1]])).encode()).hexdigest())
    else:
        JOBS = pool.Pool()
    undo = solver_res()
    try:
        R1, why1 = first(S, R0)
    finally:
        undo()
    L, _ = loopcc.results()
    R1.update(L)
    for k in I.IS_LOOP:
        if k not in L:
            why1[k] = 'loop: not taken'
    undo = solver_res()
    try:
        R2, why2 = second(S, R1)
        R3, why3 = third(S, R1, R2, why2)
        R4, why4 = close(S, R3, why3)
    finally:
        undo()
    why1.update(why4)
    return R4, why1


if __name__ == '__main__' and '--why' in sys.argv:
    R, why = results()
    print('heapall: %d of %d functions' % (len(R), len(I.CORE)))
    for k, e in sorted(why.items()):
        print(' ', k, e[:200])
    print(collections.Counter(e.split(':')[0] for e in why.values()))
elif __name__ == '__main__' and '--emit' in sys.argv:
    import heapemit
    heapemit.write(*emitted(), '--check' in sys.argv)
