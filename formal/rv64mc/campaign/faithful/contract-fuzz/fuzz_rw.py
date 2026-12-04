# The random-state fuzzer of `RingEvalC` and its cuts (`contracts/ringweight.py`, `ringweight_cuts.py`; WFcommon 5).
# Each case runs an honest fixture to `RingWeight::evaluate`'s entry (closure 1's call at the final point) under
# `capture.Cap`, perturbs the entry state, keeping or deliberately breaking `RingEvalPre`, and runs the call under the
# contract's checks (Pre, post, frame, scoped heap, peak, exact stop) and every `rw-*` cut to its return or stop.
# Standard library only.
#
#   python3 -I fuzz_rw.py N SEED [--kinds k1,k2] [--mutate NAME] [--jobs J] [--bound] [--capture] WORDS...
#
# `--capture` instead runs `capture.py`'s contract mode with `RingEvalC` and the cuts registered (its own options
# follow: `--flips`, `--seed`, `--jobs`, `--cut`, `--mutate`).
#
# The kinds (`KINDS`): `vals` (the point, the coefficients and `x` random words: the arithmetic off the fixtures'
# values), `short` (the point and `x` cut to one shorter length `k`, `0` included: the empty point's path at 1018),
# `coef` (the coefficients cut to `k`, `0` included: the path to 1007), `len` (the point's length or `a2` changed, so
# the lengths differ: the `assert_eq!` stop with room), `noroom` (every free hole taken but a top gap
# below the copy's size, the allocation-failure halt at 1055, or at `Room`'s boundary, `s`, `s + 8`, `s + 16`),
# `stack` (`x` copied into the caller's stack, above `sp`), `heap` (`x`
# copied into a fresh block in use), `hole` (`x` copied to the start of the first free hole that fits the copy, where
# the allocation lands: `KeptH` fails and `RingEvalPre` must refuse it; with `rw-pre-kept` the copy overwrites `x`),
# `frag` (the free heap fragmented, so the copy lands elsewhere).
import sys, os, random, collections, struct, multiprocessing, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, llff, capture
from contracts.common import BOT, TOP, MUT
from contracts import ringweight
from fuzz_vso import add_block, fill_holes, rewrite_free

try:
    from contracts import ringweight_cuts
    CUTS = list(ringweight_cuts.ALL_CUTS)
    capture.CUTS.update(ringweight_cuts.CUTS)
except ImportError:
    ringweight_cuts, CUTS = None, []

RW = ringweight.RW_MOD
KINDS = ['vals', 'short', 'coef', 'len', 'noroom', 'stack', 'heap', 'hole', 'frag']
M64 = (1 << 64) - 1


class Done(Exception):
    pass


class AllDone(Exception):
    pass


class RCap(capture.Cap):
    """Runs the fixture once to the first entry of `RingWeight::evaluate`, then forks one child per case there: each
    child perturbs its copy of the entry state and runs the call to its return or stop."""

    def __init__(self, elf, start_case):
        super().__init__(elf, capture.funcs(), list(ringweight.CONTRACTS['ringweight']), False, CUTS)
        self.fi_rw = self.mods.index(RW)
        self.start_case, self.done, self.child = start_case, False, None

    def enter(self, fi):
        if fi == self.fi_rw and not self.done:
            st = self.stack
            if not (st and st[-1].fi == fi and st[-1].ra == self.x[1] and st[-1].sp == self.x[2]):
                self.done = True
                self.fork_cases()
        super().enter(fi)

    def fork_cases(self):
        res = []
        for case in self.cases:
            rd, wr = os.pipe()
            pid = os.fork()
            if pid == 0:
                os.close(rd)
                self.child = (wr, case)
                try:
                    self.note = self.start_case(self, case)
                except Exception as e:
                    try:
                        with os.fdopen(wr, 'wb') as fh:
                            fh.write(pickle.dumps(dict(
                                label='?', seed=case[0], kinds=getattr(self, 'ks', []), note='perturbation error',
                                end='fault: perturbation %r' % e, stops={}, calls=1, pre_fail=0, fail=0, first=[],
                                cutres={}, cutfail=[], errs=[], bound_n={})))
                    finally:
                        os._exit(0)
                return
            os.close(wr)
            with os.fdopen(rd, 'rb') as fh:
                data = fh.read()
            os.waitpid(pid, 0)
            res.append(pickle.loads(data) if data else dict(
                label='?', seed=case[0], kinds=[], note='child lost', end='fault: child lost', stops={}, calls=1,
                pre_fail=0, fail=0, first=[], cutres={}, cutfail=[], errs=[], bound_n={}))
        raise AllDone(res)

    def ret(self, pc):
        super().ret(pc)
        if self.done and not any(f.fi == self.fi_rw for f in self.stack):
            raise Done()


def hdr(cap):
    a = cap.x[10]
    return a, cap.peek(a + 8), cap.peek(a + 16), cap.peek(a + 32), cap.peek(a + 40)


def rnd(rng):
    return rng.getrandbits(64)


def p_vals(cap, rng):
    a, pp, pn, cp, cn = hdr(cap)
    for k in range(2 * pn):
        cap.poke(pp + 8 * k, rnd(rng))
    for k in range(2 * cn):
        cap.poke(cp + 8 * k, rnd(rng))
    for k in range(2 * cap.x[12]):
        cap.poke(cap.x[11] + 8 * k, rnd(rng))
    return 'vals'


def p_short(cap, rng):
    a, pp, pn, cp, cn = hdr(cap)
    k = rng.choice([0, 0, 1, 2, rng.randrange(max(1, pn))])
    k = min(k, pn, cap.x[12])
    cap.poke(a + 16, k)
    cap.x[12] = k
    return 'short %d' % k


def p_coef(cap, rng):
    a, pp, pn, cp, cn = hdr(cap)
    k = min(cn, rng.choice([0, 0, 1, 2, rng.randrange(max(1, cn))]))
    cap.poke(a + 40, k)
    return 'coef %d' % k


def p_len(cap, rng):
    a, pp, pn, cp, cn = hdr(cap)
    if rng.random() < 0.5 and pn:
        cap.x[12] = rng.randrange(pn)
        return 'x length %d of %d' % (cap.x[12], pn)
    k = rng.randrange(pn) if pn else 0
    if k == cap.x[12]:
        k = max(0, k - 1) if k else 0
    cap.poke(a + 16, k)
    return 'point length %d, x %d' % (k, cap.x[12])


def p_noroom(cap, rng):
    """Every free hole taken but a gap at the top: below the copy's size `s = 16 n` (the allocation fails), or `s`,
    `s + 8`, `s + 16` at `Room`'s boundary (an exact fit at the top, so capture's peak check binds; a remainder of 8,
    under `minSize`: the allocation fails inside `Room`'s margin; a split at the top)."""
    a, pp, pn, cp, cn = hdr(cap)
    s = 16 * pn
    if pn and rng.random() < 0.5:
        gap = rng.choice([s, s + 8, s + 16])
    else:
        gap = rng.choice([0, 0, 16, max(0, s - 16), 8 * rng.randrange(2, max(3, 2 * pn))])
        gap = min(gap, max(0, s - 16))
    return 'noroom, gap %d' % fill_holes(cap, gap)


def copy_x(cap, dst):
    n = cap.x[12]
    ws = [cap.peek(cap.x[11] + 8 * k) for k in range(2 * n)]
    for k, w in enumerate(ws):
        cap.poke(dst + 8 * k, w)
    cap.x[11] = dst


def p_stack(cap, rng):
    # the caller's frame above closure 1's: 16 n bytes from the entry `sp` plus a 16-aligned offset in `[0, 0x200)`
    dst = cap.x[2] + 16 * rng.randrange(0x20) + 0x400
    copy_x(cap, dst)
    return 'x on the stack at sp + %#x' % (dst - cap.x[2])


def p_heap(cap, rng):
    n = cap.x[12]
    b = add_block(cap, max(16, 16 * n))
    if b is None:
        return 'heap skipped'
    rewrite_free(cap)
    copy_x(cap, b)
    return 'x in a block at %#x' % b


def p_hole(cap, rng):
    a, pp, pn, cp, cn = hdr(cap)
    need = llff.align_size(16 * pn) if pn else 0
    for h, hs in cap.holes:
        if hs >= need + 64:
            copy_x(cap, h)
            return 'x in a free hole at %#x' % h
    return 'hole skipped'


def p_frag(cap, rng):
    made = 0
    for _ in range(rng.randrange(4, 40)):
        b = add_block(cap, 16 * rng.randrange(1, 8))
        if b is None:
            break
        made += 1
    rewrite_free(cap)
    return 'frag %d' % made


PERTURB = dict(vals=p_vals, short=p_short, coef=p_coef, len=p_len, noroom=p_noroom, stack=p_stack, heap=p_heap,
               hole=p_hole, frag=p_frag)


def kinds_of(kinds, seed):
    rng = random.Random(seed)
    ks = [rng.choice(kinds)] + ([rng.choice(kinds)] if rng.random() < 0.4 else [])
    if 'vals' not in ks and rng.random() < 0.5:
        ks.append('vals')
    # `hole` writes `x` over a free hole's words: a later kind moving `x` away would leave the free list corrupted
    ks.sort(key=lambda k: k == 'hole')
    return ks, rng


def start_case(cap, case):
    seed, kinds, muts = case
    MUT.clear()
    MUT.update(muts)
    ks, rng = kinds_of(kinds, seed)
    cap.ks = ks
    return '; '.join(PERTURB[k](cap, rng) for k in ks)


def result(cap, label, end):
    seed = cap.child[1][0]
    r = cap.cres.get('RingEvalC', {})
    stops = dict(ringweight_cuts.STOPS) if ringweight_cuts else {}
    return dict(label=label, seed=seed, kinds=cap.ks, note=getattr(cap, 'note', None), end=end, stops=stops,
                calls=r.get('calls', 0), pre_fail=r.get('pre_fail', 0), fail=r.get('fail', 0),
                first=r.get('first', [])[-1:], cutres=dict(cap.cutres), cutfail=cap.cutfail[:3], errs=cap.errs[:2],
                bound_n=dict(getattr(cap, 'bound_n', {})))


def batch(args):
    """One fixture's prefix, then one forked child per seed (`RCap.fork_cases`)."""
    label, words, kinds, seeds, muts, elf, bound = args
    cap = RCap(elf, start_case)
    cap.cases = [(sd, kinds, muts) for sd in seeds]
    if bound:
        cap.bound_on()
        cap.bound_n = collections.Counter()
    cap.load_input(words)
    try:
        try:
            cap.run(cap.start, 0x7ffffff0, 3_000_000_000)
            end = 'ran past'
        except Done:
            end = 'ret'
        except emu.Halt:
            end = 'halt %d' % cap.x[10]
            cap.stop_inflight('halt')
        except emu.Fault as e:
            end = 'fault: %s' % e
            cap.stop_inflight('fault')
    except AllDone as e:
        return e.args[0]
    if cap.child is None:
        return [dict(label=label, seed=sd, kinds=[], note='no call', end=end, stops={}, calls=0, pre_fail=0,
                     fail=0, first=[], cutres={}, cutfail=[], errs=[], bound_n={}) for sd in seeds]
    wr = cap.child[0]
    try:
        data = pickle.dumps(result(cap, label, end))
        with os.fdopen(wr, 'wb') as fh:
            fh.write(data)
    finally:
        os._exit(0)


def main():
    a = sys.argv[1:]
    if a and a[0] == '--capture':
        capture.CONTRACTS.update(ringweight.CONTRACTS)
        if ringweight_cuts:
            capture.CUTS.update(ringweight_cuts.CUTS)
        sys.argv = [sys.argv[0]] + a[1:]
        return capture.main()
    N, seed = int(a[0]), int(a[1])
    kinds, muts, jobs, files, bound = KINDS, [], 8, [], False
    elf = os.path.join(capture.ROOT, 'out/genF.elf')
    i = 2
    while i < len(a):
        if a[i] == '--kinds': kinds = a[i + 1].split(','); i += 2
        elif a[i] == '--mutate': muts.append(a[i + 1]); i += 2
        elif a[i] == '--jobs': jobs = int(a[i + 1]); i += 2
        elif a[i] == '--bound': bound = True; i += 1
        else: files.append(a[i]); i += 1
    out = lambda s: print(s, flush=True)
    out('fuzz_rw.py %s' % ' '.join(sys.argv[1:]))

    def rd(f):
        d = open(f, 'rb').read()
        return list(struct.unpack('<%dQ' % (len(d) // 8), d))
    fx = [(os.path.basename(f).rsplit('.', 1)[0], rd(f)) for f in files]
    per = max(1, -(-N // (len(fx) * jobs)))
    seeds = [seed * 100003 + k for k in range(N)]
    groups = collections.defaultdict(list)
    for k, sd in enumerate(seeds):
        groups[k % len(fx)].append(sd)
    cases = []
    for g, sds in groups.items():
        for j in range(0, len(sds), per):
            cases.append((fx[g][0], fx[g][1], kinds, sds[j:j + per], muts, elf, bound))
    stats, visits, refused, stops, fails, bnd = (collections.Counter(), collections.Counter(), collections.Counter(),
                                                 collections.Counter(), [], collections.Counter())
    with multiprocessing.Pool(jobs) as pool:
        for rs in pool.imap_unordered(batch, cases):
            for r in rs:
                pre_bad = r['pre_fail'] > 0
                bad = []
                if r['calls'] == 0:
                    bad.append('no RingEvalC call')
                if r['fail']:
                    bad.append('RingEvalC: %s' % r['first'])
                for (name, ok), k in r['cutres'].items():
                    if not ok:
                        bad.append('cut %s: %s' % (name, [m for n, m in r['cutfail'] if n == name][:1]))
                if r['errs']:
                    bad.append('shadow/abi: %s' % r['errs'])
                if r['end'].startswith('fault') or r['end'] == 'ran past':
                    bad.append(r['end'])
                stats['%s | %s | %s' % ('+'.join(r['kinds']), r['end'].split(':')[0],
                                        'Pre refused' if pre_bad else 'Pre held')] += 1
                if pre_bad:
                    refused[(r['note'] or '').split(';')[0]] += 1
                    bad = [b for b in bad if b == 'no RingEvalC call']
                else:
                    for (name, ok), k in r['cutres'].items():
                        visits[name] += k
                    stops.update(r['stops'])
                    bnd.update(r['bound_n'])
                if bad:
                    fails.append('%s seed %d [%s] %s: %s' % (r['label'], r['seed'], r['note'], r['end'],
                                                            '; '.join(bad)))
    for f in fails[:40]:
        out('  FAIL ' + f)
    out('cases by kind, end, Pre:')
    for k, v in sorted(stats.items()):
        out('  %5d  %s' % (v, k))
    out('Pre refused (binds nothing), by first perturbation: ' +
        ', '.join('%s %d' % kv for kv in sorted(refused.items())))
    out('cut visits (Pre held): ' + ', '.join('%s %d' % kv for kv in sorted(visits.items())))
    if stops:
        out('stops by site: ' + ', '.join('%s %d' % kv for kv in sorted(stops.items())))
    if bound:
        out('bound checks passed, by (from, to): ' + ', '.join('%s>%s %d' % (k[0], k[1], v)
                                                              for k, v in sorted(bnd.items())))
    out('summary: %d cases, %d failures, mutations %s' % (N, len(fails), ','.join(muts) or '-'))
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
