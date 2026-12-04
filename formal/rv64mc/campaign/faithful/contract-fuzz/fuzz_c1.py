# The random-state fuzzer of `Closure1C` and its cuts (`contracts/whir2.py`, `contracts/closure1_cuts.py`; WFcommon
# 5): `verify_stacked_opening`'s closure 1 (`evaluate_basis`) called directly at its entry on a random machine state
# meeting its `Pre`, under `fuzz_whir.FCap` (capture's contract checks: Pre, post, frame, scoped heap, peak, exact stop;
# every access inside a window) with every `c1-*` cut registered, checked at each visit to the call's return or stop.
# Standard library only.
#
#   python3 -I fuzz_c1.py N SEED [--kinds k1,k2] [--mutate NAME] [--bound]
#   python3 -I fuzz_c1.py --capture [capture.py's options] WORDS...
#
# `--capture` instead runs `capture.py`'s contract mode on whole guest inputs with `Closure1C` (key `closure1`) and
# the `c1-*` cuts registered (its own options follow: `--contracts closure1 --cut c1-c0 ...`, `--flips`, `--jobs`).
#
# A case lays out `n` claims (`Eq`, `Ring` or `PlacedRing`, each weight's vectors in blocks in use of the heap, empty
# ones dangling), `scales`, the point `x` (in a block in use, on the caller's stack or in the input) and the closure's
# environment (on the caller's stack). Kinds: `ok` (every weight evaluates at `x`, `|scales| = n`), `n0` (no claim;
# `scales` empty, or not: `dot`'s assertion), `dotbad` (`|scales| != n`), `eqbad` (an `Eq` point of another length
# than `x`: `eq_eval`'s assertion), `ringbad` (a `Ring` point of another length), `placedbad` (a `PlacedRing`'s point
# of another length than `variables`), `big` (longer points and more claims: `eq_above`'s buffers). Every kind's heap
# is `fuzz_whir.Gen.heap`'s (a random history, a quarter of the cases without `Room`): the weights' buffer's or a
# callee's allocation fails there. Each halt is attributed to the closure's call in flight (`stops per site`); a run
# over every kind fails unless each site of `REQUIRED_STOPS` is reached.
import sys, os, random, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, capture, fuzz_whir
from fuzz_whir import Gen, put_vec, fill, SP, RET, M64
from contracts.common import MUT, INPUT
from contracts import whir2, closure1_cuts as c1

KINDS = ['ok', 'n0', 'dotbad', 'eqbad', 'ringbad', 'placedbad', 'big']
EQ_TAG, RING_TAG = 1 << 63, (1 << 63) + 1


class C1Cap(fuzz_whir.FCap):
    def __init__(self, elf, con):
        capture.Cap.__init__(self, elf, capture.funcs(), [con], False, c1.ALL_CUTS)
        self.con, self.cres, self.badwin = con, {}, []


def other(rng, m, hi=8):
    return rng.choice([t for t in range(hi) if t != m])


def plan(rng, kind):
    """The claims' shapes: per claim `(type, point length, coefficients, variables)`, the point's length `m` and
    `|scales|`."""
    m = rng.choice([0, 1, 2, 3, 4, 5] if kind != 'big' else [6, 7, 8, 9, 10, 12])
    n = 0 if kind == 'n0' else rng.randrange(1, 5 if kind != 'big' else 9)
    cl = []
    for _ in range(n):
        t = rng.choice(['eq', 'ring', 'placed'])
        v = rng.randrange(0, m + 1)
        cl.append([t, m if t != 'placed' else v, rng.randrange(0, 4), v])
    bad = {'eqbad': 'eq', 'ringbad': 'ring', 'placedbad': 'placed'}.get(kind)
    if bad:
        k = rng.randrange(n)
        cl[k][0] = bad
        cl[k][1] = other(rng, m if bad != 'placed' else cl[k][3])
    ns = n
    if kind == 'dotbad' or (kind == 'n0' and rng.random() < 0.3):
        ns = other(rng, n, 10)
    return m, cl, ns


def case(g, cap, kind):
    rng = g.rng
    m, cl, ns = plan(rng, kind)
    n = len(cl)
    # the vectors' capacities, then the heap: one block per nonempty capacity, the claims' slice, scales and the point
    vecs = []
    for t, pl, nc, v in cl:
        if t == 'eq':
            vecs.append([pl])
        else:
            vecs.append([pl, nc])
    caps = [[ln + rng.choice([0, 0, 1, 3]) if ln or rng.random() < 0.3 else 0 for ln in vs] for vs in vecs]
    named = [16 * c for cs in caps for c in cs if c]
    slice_heap, sc_heap, x_where = rng.random() < 0.6, rng.random() < 0.6, rng.choice(['heap', 'stack', 'input'])
    extra = []
    if slice_heap and n:
        extra.append(80 * n)
    if sc_heap and ns:
        extra.append(16 * ns)
    if x_where == 'heap' and m:
        extra.append(16 * m)
    holes, live, addrs, tau = g.heap(named + extra)
    cap.setup(holes, live)
    blocks = addrs[:len(named)]
    rest = addrs[len(named):]
    cp = rest.pop(0) if slice_heap and n else SP + 0x100
    sp_ = rest.pop(0) if sc_heap and ns else SP + 0x600
    xa = (rest.pop(0) if x_where == 'heap' and m else SP + 0x700 if x_where == 'stack' else
          INPUT + 8 * rng.randrange(0, 256))

    def vec(a, c, ln):
        if c:
            ptr = blocks.pop(0)
            fill(cap, ptr, [g.word() for _ in range(2 * ln)])
        else:
            ptr = 8
        put_vec(cap, a, c, ptr, ln)

    for k, ((t, pl, nc, v), cs) in enumerate(zip(cl, caps)):
        a = cp + 80 * k
        if t == 'eq':
            cap.poke(a, EQ_TAG)
            vec(a + 8, cs[0], pl)
        elif t == 'ring':
            cap.poke(a, RING_TAG)
            vec(a + 8, cs[0], pl)
            vec(a + 32, cs[1], nc)
        else:
            vec(a, cs[0], pl)
            vec(a + 24, cs[1], nc)
            cap.poke(a + 48, v)
            cap.poke(a + 56, rng.choice([rng.getrandbits(64), rng.getrandbits(6), 0]))
        cap.poke(a + 64, g.word())
        cap.poke(a + 72, g.word())
    fill(cap, sp_, [g.word() for _ in range(2 * ns)])
    fill(cap, xa, [g.word() for _ in range(2 * m)])
    env, sh = SP + 0x10, SP + 0x40
    put_vec(cap, sh, ns + rng.choice([0, 0, 2]), sp_ if ns else 8, ns)
    cap.poke(env, cp if n else 8)
    cap.poke(env + 8, n)
    cap.poke(env + 16, sh)
    return [env, xa if m else 8, m], tau


# M-1: every stop site, and both disjuncts of `RingWeight::evaluate`'s stop, must be reached in a full-kind run
REQUIRED_STOPS = ['195 alloc', '52 model', '72 room', '72 model', '78 room', '86 room', '86 model', '155 model']
STOP_NAME = {195: 'alloc', 52: 'model', 78: 'room', 155: 'model'}


def stop_site(cap, args, last):
    """The closure's call in flight at a halt, by its label (195 the allocation's `halt`), with the disjunct of
    `RingWeight::evaluate`'s stop (72, 86): `model` where claim `k`'s weight is `none` at `x`, else `room`."""
    st = cap.stack
    idx = [j for j, f in enumerate(st) if cap.mods[f.fi] == c1.C1]
    if not idx:
        return 'outside'
    j = idx[-1]
    if j + 1 >= len(st):
        return 'in-closure'
    lab = (st[j + 1].ra - 4 - c1.C1_BASE) // 4
    if lab in (72, 86):
        d = next((cc.data for cc in st[j].cons or [] if cc.con.name == 'Closure1C' and cc.data is not None), None)
        if d is None or 'k' not in last:
            return '%d unknown' % lab
        v = whir2.stack_weight_eval_r(d[0][last['k']][0], d[1])
        return '%d %s' % (lab, 'model' if v is None else 'room')
    return '%d %s' % (lab, STOP_NAME.get(lab, 'other'))


def main():
    a = sys.argv[1:]
    if a and a[0] == '--capture':
        capture.CONTRACTS['closure1'] = [c for c in whir2.CONTRACTS['whir2'] if c.name == 'Closure1C']
        capture.CUTS.update(c1.CUTS)
        sys.argv = [sys.argv[0]] + a[1:]
        return capture.main()
    N, seed = int(a[0]), int(a[1])
    kinds, bound = KINDS, False
    elf = os.path.join(capture.ROOT, 'out/genF.elf')
    i = 2
    while i < len(a):
        if a[i] == '--mutate': MUT.add(a[i + 1]); i += 2
        elif a[i] == '--kinds': kinds = a[i + 1].split(','); i += 2
        elif a[i] == '--bound': bound = True; i += 1
        else: raise SystemExit('unknown option ' + a[i])
    capture.CUTS.update(c1.CUTS)
    # the claim in hand, for the stop's attribution: `k = n - x18` at the last `c1-cl` visit
    cl_mod, cl_addr, cl_pred = capture.CUTS['c1-cl']
    last = {}

    def cl_seen(cap_):
        _f, d = c1._call(cap_)
        if d is not None:
            last['k'] = len(d[0]) - cap_.x[18]
        return cl_pred(cap_)
    capture.CUTS['c1-cl'] = (cl_mod, cl_addr, cl_seen)
    con = next(c for c in whir2.CONTRACTS['whir2'] if c.name == 'Closure1C')
    cap = C1Cap(elf, con)
    if bound:
        # the callees' contract twins, so that the bound-carrying mode charges each its `D` (every one is scoped)
        from contracts import field_f1, field_f3, ringweight
        for reg in (field_f1.ALL, field_f3.ALL, ringweight.CONTRACTS):
            for key, cl in reg.items():
                capture.CONTRACTS[key] = list(cl)
        cap.bound_on()
        cap.bound_n = collections.Counter()
    entry = next(addr for mod, addr, _ in capture.funcs() if mod == con.modules[0])
    rng = random.Random(seed)
    g = Gen(rng)
    stats, fails, visits, sites = collections.Counter(), [], collections.Counter(), collections.Counter()
    out = lambda s: print(s, flush=True)
    out('fuzz_c1.py %s' % ' '.join(sys.argv[1:]))
    out('%s at %x, %d cases, seed %d, kinds %s, mutations %s, bound %s' % (
        con.name, entry, N, seed, ','.join(kinds), ','.join(sorted(MUT)) or '-', 'on' if bound else 'off'))

    def fail(kind, msg, args):
        stats['FAIL ' + kind] += 1
        if len(fails) < 12:
            fails.append('%s: %s; args %s' % (kind, msg, ' '.join('%x' % v for v in args)))

    for _ in range(N):
        kind = rng.choice(kinds)
        args, tau = case(g, cap, kind)
        x = [rng.getrandbits(64) for _ in range(32)]
        x[0], x[2] = 0, SP
        for k, v in enumerate(args):
            x[10 + k] = v
        cap.x = x
        if bound:
            cap.bound = {}          # per case: a frame's id may recur in the next case
        c1.ENTRY.clear()
        last.clear()
        before = dict((k, dict(v)) for k, v in cap.cres.items())
        cut0, nfail0 = collections.Counter(cap.cutres), len(cap.cutfail)
        try:
            cap.run(entry, RET, 400_000_000)
            outcome = 'ret'
        except emu.Halt:
            outcome = 'halt'
            sites[stop_site(cap, args, last)] += 1
            cap.stop_inflight('halt')
        except emu.Fault as e:
            fail('fault', str(e), args)
            continue
        r = cap.cres.get(con.name, {})
        b = before.get(con.name, {})
        if cap.badwin:
            fail('window', ', '.join(cap.badwin), args)
        if cap.errs:
            fail('shadow/abi', cap.errs[0], args)
            cap.errs = []
        if outcome == 'ret':
            cap.ret(RET)
            r = cap.cres.get(con.name, {})
        d = {k: r.get(k, 0) - b.get(k, 0) for k in ('calls', 'pre_fail', 'fail', 'inflight')}
        if d['pre_fail']:
            fail('pre', r['first'][-1] if r.get('first') else '?', args)
        elif d['fail']:
            fail('contract', r['first'][-1] if r.get('first') else '?', args)
        elif outcome == 'halt' and d['inflight'] != 1:
            fail('stop', 'halted outside the call', args)
        else:
            stats['%s %s' % (kind, outcome)] += 1
        for (name, ok), k in cap.cutres.items():
            dk = k - cut0.get((name, ok), 0)
            if dk:
                visits[(name, ok)] += dk
        for name, msg in cap.cutfail[nfail0:]:
            fail('cut ' + name, msg, args)
        if len(cap.cutfail) > 50:
            cap.cutfail = []
        cap.stack, cap.cframes = [], []
        if len(cap.cres.get(con.name, {}).get('first', [])) > 10:
            cap.cres[con.name]['first'] = cap.cres[con.name]['first'][-2:]
    for f in fails:
        out('  ' + f)
    out('cut visits: ' + ', '.join('%s %s %d' % (n, 'held' if ok else 'FAILED', k) for (n, ok), k in
                                   sorted(visits.items(), key=lambda kv: c1.LABELS[kv[0][0]])))
    missing = [n for n in c1.ALL_CUTS if not visits.get((n, True)) and not visits.get((n, False))]
    if missing:
        out('cuts never visited: %s' % ', '.join(missing))
    if bound:
        out('bound: %d cut-to-cut segments checked' % sum(cap.bound_n.values()))
        out('bound charges (callee: how charged, count): ' + ', '.join(
            '%s: %s %d' % (m, k, v) for (m, k), v in sorted(cap.bound_kinds.items())))
    out('stops per site (label of the call in flight, the disjunct): ' + ', '.join(
        '%s %d' % kv for kv in sorted(sites.items(), key=lambda kv: (int(kv[0].split()[0]) if
                                                                      kv[0].split()[0].isdigit() else 999, kv[0]))))
    unseen = [s_ for s_ in REQUIRED_STOPS if not sites.get(s_)]
    if unseen and kinds == KINDS:
        out('stop sites never reached: %s' % ', '.join(unseen))
        stats['FAIL stop site unreached'] += len(unseen)
    nf = sum(v for k, v in stats.items() if k.startswith('FAIL'))
    out('summary: %s %d cases, %d failures; %s' % (con.name, N, nf, ', '.join(
        '%s %d' % kv for kv in sorted(stats.items()))))
    return 1 if nf else 0


if __name__ == '__main__':
    sys.exit(main())
