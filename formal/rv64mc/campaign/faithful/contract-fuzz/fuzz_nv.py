# The random-state fuzzer of `NovelEvalC` and its cuts (`contracts/whir2.py`, `contracts/novel_eval_cuts.py`;
# WFcommon 5): `novel_eval` called directly at its entry on a random machine state meeting its `Pre`, under
# `fuzz_whir.FCap` (capture's contract checks: Pre, post, frame, scoped heap, peak, exact stop; every access inside a
# window) with every `nv-*` cut registered, checked at each visit to the call's return or stop.
# Standard library only.
#
#   python3 -I fuzz_nv.py N SEED [--kinds k1,k2] [--mutate NAME] [--bound] [--stated PATH]
#
# Kinds: `ok` (`count <= 2^|what|`: the Model's `some`), `short` (`count > 2^|what|`: the `assert!`, the stop where
# the Model is `none`), `w0` (`what` empty, `count` 0 to 3), `c0` (`count = 0`), `pow` (`count = 2^j`, `what` longer
# than `j`: the loop left at its test), `frag` (`ok` on a heap of small holes, so the basis moves at each reserve),
# `place` (`ok` with the slices in the caller's stack or the input region). Every kind's heap but `frag`'s is
# `fuzz_whir.Gen.heap`'s (a random history, a quarter of the cases without `Room`).
# `--stated PATH` writes the registers and slots each cut read (the liveness check's input).
import sys, os, random, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, capture, fuzz_whir, llff, bcmodel
from fuzz_whir import Gen, fill, SP, RET, M64, INPUT
from contracts.common import MUT, BOT, TOP
from contracts import whir2, novel_eval_cuts as nc
import capture_nv

KINDS = ['ok', 'short', 'w0', 'c0', 'pow', 'frag', 'place']


class NCap(fuzz_whir.FCap):
    def __init__(self, elf, con):
        capture.Cap.__init__(self, elf, capture.funcs(), [con], False, nc.ALL_CUTS)
        self.con, self.cres, self.badwin = con, {}, []


def lens(rng, kind):
    if kind == 'w0':
        return rng.randrange(0, 4), 0
    if kind == 'c0':
        return 0, rng.randrange(0, 8)
    if kind == 'pow':
        j = rng.randrange(0, 7)
        return 1 << j, j + rng.randrange(1, 4)
    if kind == 'short':
        nw = rng.randrange(0, 6)
        return rng.randrange((1 << nw) + 1, (1 << nw) + 20), nw
    nw = rng.choice([1, 2, 3, 4, 5, 6, 7, rng.randrange(1, 12)])
    return rng.randrange(1, min(1 << nw, 70) + 1), nw


def case(g, cap, kind):
    rng = g.rng
    ncs, nw = lens(rng, kind)
    if kind == 'frag':
        holes, live, addrs, tau = g.heap([max(16 * ncs, 16), max(8 * nw, 16)])
        for _ in range(rng.randrange(0, 12)):
            r = llff.allocate(holes, rng.choice([16, 24, 32, 48]), 8)
            if r is None:
                break
            holes = r[2]
            live.append((r[0], r[1]))
            if rng.random() < 0.6:
                r2 = llff.allocate(holes, 16, 8)
                if r2 is None:
                    break
                holes = r2[2]
                live.append((r2[0], r2[1]))
                holes = llff.deallocate(holes, BOT, TOP, r[0], r[1])
                live.remove((r[0], r[1]))
        tau = bcmodel.hi(holes, TOP)
    else:
        holes, live, addrs, tau = g.heap([max(16 * ncs, 16), max(8 * nw, 16)])
    cap.setup(holes, live)
    pc, pw = addrs[0], addrs[1]
    if kind == 'place':
        pc = rng.choice([pc, SP + 64, INPUT + 8 * rng.randrange(0, 64)])
        pw = rng.choice([pw, SP + 64 + 16 * ncs + 8 * rng.randrange(0, 4), INPUT + 4096 + 8 * rng.randrange(0, 64)])
    if ncs == 0 and rng.random() < 0.5:
        pc = 8
    if nw == 0 and rng.random() < 0.5:
        pw = 8
    fill(cap, pc, [g.word() for _ in range(2 * ncs)])
    fill(cap, pw, [rng.choice([rng.getrandbits(64), rng.getrandbits(64), 0, 1, 2]) for _ in range(nw)])
    return [pc, ncs, pw, nw], tau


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
    capture.CUTS.update(nc.CUTS)
    con = next(c for c in whir2.CONTRACTS['whir2'] if c.name == 'NovelEvalC')
    cap = NCap(elf, con)
    if bound:
        capture_nv.nv_charges()
        cap.bound_on()
        cap.bound_n = collections.Counter()
    entry = next(addr for mod, addr, _ in capture.funcs() if mod == con.modules[0])
    rng = random.Random(seed)
    g = Gen(rng)
    stats, fails, visits = collections.Counter(), [], collections.Counter()
    out = lambda s: print(s, flush=True)
    out('fuzz_nv.py %s' % ' '.join(sys.argv[1:]))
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
                pass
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
                                   sorted(visits.items(), key=lambda kv: nc.LABELS[kv[0][0]])))
    missing = [n for n in nc.ALL_CUTS if not visits.get((n, True)) and not visits.get((n, False))]
    if missing:
        out('cuts never visited: %s' % ', '.join(missing))
    if bound:
        out('bound: %d cut-to-cut segments checked' % sum(cap.bound_n.values()))
    if stated:
        nc.dump_stated(stated)
    nf = sum(v for k, v in stats.items() if k.startswith('FAIL'))
    out('summary: %s %d cases, %d failures; %s' % (con.name, N, nf, ', '.join(
        '%s %d' % kv for kv in sorted(stats.items()))))
    return 1 if nf else 0


if __name__ == '__main__':
    sys.exit(main())
