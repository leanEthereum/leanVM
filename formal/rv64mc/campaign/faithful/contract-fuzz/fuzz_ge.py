# The random-state fuzzer of `GluedEvalC` and its cuts (`contracts/whir2.py`, `contracts/gluedeval_cuts.py`; WFcommon
# 5): `GluedWeight::evaluate` called directly at its entry on a random machine state meeting its `Pre`, under
# `fuzz_whir.FCap` (capture's contract checks: Pre, post, frame, scoped heap, peak, exact stop; every access inside a
# window) with every `ge-*` cut registered, checked at each visit to the call's return or stop.
# Standard library only.
#
#   python3 -I fuzz_ge.py N SEED [--kinds k1,k2] [--mutate NAME] [--bound] [--stated PATH]
#
# Kinds: `ood` (an `Ood` weight, point and `x` of one length), `oodbad` (lengths differ: `eq_eval`'s assertion, the
# stop `gluedFail`), `q` (a `Queries` weight, `ml = |x|`, `|qs|` and `|qw|` independent), `qmis` (`ml != |x|`: the
# `Err` path), `q0` (`qs` or `qw` empty: the query loop never runs), `ml0` (`ml = |x| = 0`: one root, no
# coordinate). Every kind's heap is `fuzz_whir.Gen.heap`'s (a random history, a quarter of the cases without `Room`).
# `--stated PATH` writes the registers and slots each cut read (the liveness check's input).
import sys, os, random, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, capture, fuzz_whir
from fuzz_whir import Gen, put_vec, fill, SP, RET, M64
from contracts.common import MUT
from contracts import whir2, gluedeval_cuts as gc

KINDS = ['ood', 'oodbad', 'q', 'qmis', 'q0', 'ml0']


class GCap(fuzz_whir.FCap):
    def __init__(self, elf, con):
        capture.Cap.__init__(self, elf, capture.funcs(), [con], False, gc.ALL_CUTS)
        self.con, self.cres, self.badwin = con, {}, []


def case(g, cap, kind):
    rng = g.rng
    sret = SP + 8 * rng.randrange(0, 4)
    w = SP + 64
    if kind in ('ood', 'oodbad'):
        m = rng.choice([0, 1, 2, 3, 5, 8, rng.randrange(0, 12)])
        p = m if kind == 'ood' else rng.choice([t for t in range(12) if t != m])
        holes, live, addrs, tau = g.heap([max(16 * p, 16), max(16 * m, 16)])
        cap.setup(holes, live)
        cap.poke(w, M64)
        put_vec(cap, w + 8, p, addrs[0], p)
        fill(cap, addrs[0], [g.word() for _ in range(2 * p)])
        fill(cap, addrs[1], [g.word() for _ in range(2 * m)])
        return [sret, w, addrs[1], m], tau
    ml = 0 if kind == 'ml0' else rng.choice([1, 2, 3, 4, 5, 7, rng.randrange(1, 11)])
    m = ml if kind != 'qmis' else rng.choice([t for t in range(10) if t != ml])
    nq, nw = rng.randrange(0, 5), rng.randrange(0, 5)
    if kind == 'q0':
        nq, nw = rng.choice([(0, nw), (nq, 0), (0, 0)])
    cq, cw = nq + rng.choice([0, 0, 1, 3]), nw + rng.choice([0, 0, 2])
    named = ([8 * cq] if cq else []) + ([16 * cw] if cw else []) + [max(16 * m, 16)]
    holes, live, addrs, tau = g.heap(named)
    cap.setup(holes, live)
    pq = addrs.pop(0) if cq else 8
    pw = addrs.pop(0) if cw else 16
    addrs = [pq, pw, addrs[0]]
    put_vec(cap, w, cq, addrs[0], nq)
    put_vec(cap, w + 24, cw, addrs[1], nw)
    cap.poke(w + 48, ml)
    if cq:
        fill(cap, addrs[0], [rng.choice([rng.getrandbits(64), rng.getrandbits(8), 0, 1]) for _ in range(nq)])
    if cw:
        fill(cap, addrs[1], [g.word() for _ in range(2 * nw)])
    fill(cap, addrs[2], [g.word() for _ in range(2 * m)])
    return [sret, w, addrs[2], m], tau


def main():
    a = sys.argv[1:]
    N, seed = int(a[0]), int(a[1])
    kinds, bound, stated = KINDS, False, None
    elf = os.path.join(capture.ROOT, 'out/genF.elf')
    i = 2
    while i < len(a):
        if a[i] == '--mutate': MUT.add(a[i + 1]); i += 2
        elif a[i] == '--kinds': kinds = a[i + 1].split(','); i += 2
        elif a[i] == '--bound': bound = True; i += 1
        elif a[i] == '--stated': stated = a[i + 1]; i += 2
        else: raise SystemExit('unknown option ' + a[i])
    capture.CUTS.update(gc.CUTS)
    con = next(c for c in whir2.CONTRACTS['whir2'] if c.name == 'GluedEvalC')
    cap = GCap(elf, con)
    if bound:
        cap.bound_on()
        cap.bound_n = collections.Counter()
    entry = next(addr for mod, addr, _ in capture.funcs() if mod == con.modules[0])
    rng = random.Random(seed)
    g = Gen(rng)
    stats, fails, visits = collections.Counter(), [], collections.Counter()
    out = lambda s: print(s, flush=True)
    out('fuzz_ge.py %s' % ' '.join(sys.argv[1:]))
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
        before = dict((k, dict(v)) for k, v in cap.cres.items())
        cut0, nfail0 = collections.Counter(cap.cutres), len(cap.cutfail)
        try:
            cap.run(entry, RET, 400_000_000)
            outcome = 'ret'
        except emu.Halt:
            outcome = 'halt'
            cap.stop_inflight('halt')
        except emu.Fault as e:
            fail('fault', str(e), args)
            continue
        r = cap.cres.get(con.name, {})
        b = before.get(con.name, {})
        d = {k: r.get(k, 0) - b.get(k, 0) for k in ('calls', 'pre_fail', 'fail', 'inflight')}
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
            res = outcome
            if outcome == 'ret':
                res += ' Ok' if cap.peek(args[0]) == 0 else ' Err'
            stats['%s %s' % (kind, res)] += 1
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
                                   sorted(visits.items(), key=lambda kv: gc.LABELS[kv[0][0]])))
    missing = [n for n in gc.ALL_CUTS if not visits.get((n, True)) and not visits.get((n, False))]
    if missing:
        out('cuts never visited: %s' % ', '.join(missing))
    if bound:
        out('bound: %d cut-to-cut segments checked' % sum(cap.bound_n.values()))
    if stated:
        gc.dump_stated(stated)
    nf = sum(v for k, v in stats.items() if k.startswith('FAIL'))
    out('summary: %s %d cases, %d failures; %s' % (con.name, N, nf, ', '.join(
        '%s %d' % kv for kv in sorted(stats.items()))))
    return 1 if nf else 0


if __name__ == '__main__':
    sys.exit(main())
