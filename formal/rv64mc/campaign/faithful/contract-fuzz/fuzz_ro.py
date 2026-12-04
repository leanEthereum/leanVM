# The random-state fuzzer of `ReadOodC` and its cuts (`contracts/whir2.py`'s `ReadOodC`, `contracts/readood_cuts.py`;
# WFcommon 5 and the F3 rule on written slots). Each case runs an honest fixture to `read_ood`'s first entry (walk's
# first call) under `capture.Cap`, perturbs the entry state, keeping or deliberately breaking
# `ReadOodC`'s `Pre`, and runs the call under the contract's checks (Pre, post, frame, heap post, peak, exact stop) and
# every `ro-*` cut to its return or stop. Standard library only.
#
#   python3 -I fuzz_ro.py N SEED [--kinds k1,k2] [--mutate NAME] [--jobs J] [--bound] [--seeds S1,S2] WORDS...
#
# `--seeds` runs only the cases of those seeds (a lost case's, rerun alone).
#
# `--bound` switches on the bound-carrying twin (`contracts.common.bound_cut`): each `Hp` check also holds the
# previous cut's stated bound plus the calls charged since within its own.
#
# The kinds (`KINDS`): `vars` (`a2` another count: 0 to 3, or up to 40: the `vars = 0` path to R2, longer loops),
# `big` (`a2` at least 2^59: `capacity_overflow`'s stop), `trunc` (the stream's length cut to the offset, the grind's
# `Err`, or to one past it, `next_scalar`'s `Err` after the samples, the buffer freed), `ground` (a ground challenge
# set: the grind's panic at `absorb`), `npend` (the sponge's queue count and slots random), `unchecked` (the checked
# flag cleared), `flip` (a bit of the nonce flipped: the grind's `Err` where checked), `noroom` (every free hole taken
# but a gap below the buffer's size: the allocation failure's `halt`), `frag` (the free heap fragmented), `slot` (the
# result slot moved: into the caller's stack, a fresh block in use, or a free hole where the buffer lands, which
# `Pre`'s `OffFree` must refuse).
import sys, os, random, collections, struct, multiprocessing
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, capture
from contracts.common import BOT, TOP, MUT
from contracts import whir2, readood_cuts
from contracts.t2 import TR_PROOF, TR_STREAM, TR_CHECKED, SP_GROUND, SP_NPENDING, SP_PENDING
from llff import align_size
from contracts.t2 import read_transcript, grind_ref, Panic
from fuzz_vso import add_block, fill_holes, rewrite_free

RO = readood_cuts.RO
CUTS = list(readood_cuts.ALL_CUTS)
capture.CUTS.update(readood_cuts.CUTS)
KINDS = ['vars', 'big', 'trunc', 'ground', 'npend', 'unchecked', 'flip', 'noroom', 'frag', 'slot']
EXTRA = [20, 41, 59, 103, 123, 127, 135, 140, 148, 149]  # labels with no cut whose visits are counted
M64 = (1 << 64) - 1
CASE_TIMEOUT = 600


class Done(Exception):
    pass


class ROC(whir2.ReadOodC):
    """`ReadOodC`'s twin, its reference not drawn for a count whose capacity check fails (`vars >= 2^59`, so
    `16 vars > 0x7ffffffffffffff8`; the `big` kind): `whir2.ReadOodC.snap` would draw `vars` samples first. Such a call
    stops at `capacity_overflow` once the grind succeeds, so only the stop is checked, against `Room` at
    `readOodP vars`; the grind's outcome is still the reference's."""

    def snap(self, c):
        if c.regs[12] >= 1 << 59:
            t = read_transcript(c.emu, c.regs[11])
            try:
                return ('err' if grind_ref(c.emu, t, 15) == 'err' else 'big', None, t)
            except Panic:
                return ('panic', None, t)
        return whir2.ReadOodC.snap(self, c)


class OCap(capture.Cap):
    def __init__(self, elf, perturb):
        cons = [ROC()]
        super().__init__(elf, capture.funcs(), cons, False, CUTS)
        self.fi_ro = self.mods.index(RO)
        self.perturb, self.done = perturb, False
        self.extra = collections.Counter()
        base = readood_cuts.RO_BASE
        for lab in EXTRA:
            pc = base + 4 * lab
            if pc not in self.hooks:
                self.hooks[pc] = self._mk_extra(lab, self.hooks.get(pc))

    def _mk_extra(self, lab, inner):
        def h(e):
            self.extra[lab] += 1
            if inner is not None:
                inner(e)
        return h

    def enter(self, fi):
        if fi == self.fi_ro and not self.done:
            st = self.stack
            if not (st and st[-1].fi == fi and st[-1].ra == self.x[1] and st[-1].sp == self.x[2]):
                self.done = True
                self.note = self.perturb(self)
        super().enter(fi)

    def ret(self, pc):
        super().ret(pc)
        if self.done and not any(f.fi == self.fi_ro for f in self.stack):
            raise Done()


def tr(cap):
    a = cap.x[11]
    q = cap.peek(a + TR_PROOF)
    return a, q


def p_vars(cap, rng):
    v = rng.choice([0, 0, 1, 2, 3, rng.randrange(1, 41)])
    cap.x[12] = v
    return 'vars %d' % v


def p_big(cap, rng):
    v = rng.choice([1 << 59, (1 << 59) + rng.randrange(1 << 20), 1 << 60, M64, rng.randrange(1 << 59, 1 << 64)])
    cap.x[12] = v
    return 'vars %#x' % v


def p_trunc(cap, rng):
    a, q = tr(cap)
    off = cap.peek(a + TR_STREAM)
    d = rng.choice([0, 1, 1])
    ln = cap.peek(q + 16)
    if off + d > ln:
        return 'trunc skipped'
    cap.poke(q + 16, off + d)
    return 'trunc to offset + %d' % d


def p_ground(cap, rng):
    a, _ = tr(cap)
    cap.poke(a + SP_GROUND, 1)
    cap.poke(a + SP_GROUND + 8, rng.getrandbits(64))
    cap.poke(a + SP_GROUND + 16, rng.getrandbits(64))
    return 'ground'


def p_npend(cap, rng):
    a, _ = tr(cap)
    n = rng.randrange(5)
    cap.poke(a + SP_NPENDING, n)
    for k in range(4):
        for w in range(3):
            cap.poke(a + SP_PENDING + 24 * k + 8 * w, rng.getrandbits(64))
    return 'npend %d' % n


def p_unchecked(cap, rng):
    a, _ = tr(cap)
    cap.poke(a + TR_CHECKED, cap.peek(a + TR_CHECKED) & ~0xff)
    return 'unchecked'


def p_flip(cap, rng):
    a, q = tr(cap)
    off, ln, ptr = cap.peek(a + TR_STREAM), cap.peek(q + 16), cap.peek(q + 8)
    if off >= ln:
        return 'flip skipped'
    w = ptr + 16 * off + 8 * rng.randrange(2)
    cap.poke(w, cap.peek(w) ^ (1 << rng.randrange(64)))
    return 'flip nonce'


def p_noroom(cap, rng):
    v = cap.x[12]
    need = align_size(16 * v) if v else 0
    # a gap below `minSize` (16) would leave a hole the allocator cannot hold: 0, or a multiple of 16 below `need`
    top = min((need + 15) // 16, (TOP - BOT) // 16)   # a count past the heap (with `big`): the gaps' range bounded
    gap = rng.choice([0] + [16 * j for j in range(max(1, top - 2), top)]) if need else 0
    return 'noroom, gap %d of %d' % (fill_holes(cap, gap), need)


def p_frag(cap, rng):
    made = 0
    for _ in range(rng.randrange(4, 40)):
        if add_block(cap, 16 * rng.randrange(1, 8)) is None:
            break
        made += 1
    rewrite_free(cap)
    return 'frag %d' % made


def p_slot(cap, rng):
    k = rng.choice(['stack', 'heap', 'hole'])
    if k == 'stack':
        dst = cap.x[2] + 16 * rng.randrange(0x20) + 0x400
    elif k == 'heap':
        dst = add_block(cap, 40)
        if dst is None:
            return 'slot skipped'
        rewrite_free(cap)
    else:
        v = cap.x[12]
        need = align_size(16 * v) if v else 16
        cand = [h for h, hs in cap.holes if hs >= need + 64]
        if not cand:
            return 'slot skipped'
        dst = cand[0]
    cap.x[10] = dst
    return 'slot %s at %#x' % (k, dst)


PERTURB = dict(vars=p_vars, big=p_big, trunc=p_trunc, ground=p_ground, npend=p_npend, unchecked=p_unchecked,
               flip=p_flip, noroom=p_noroom, frag=p_frag, slot=p_slot)


def one(args):
    """One case; an exception that escapes the run (a worker that died would hang the pool) is a failure."""
    try:
        return one_(args)
    except BaseException as e:  # noqa: B902
        import traceback
        return dict(label=args[0], seed=args[3], kinds=[], note=None, end='crash: %r %s' % (
            e, traceback.format_exc().splitlines()[-3:]), calls=1, pre_fail=0, fail=0, first=[], cutres={},
            cutfail=[], errs=[], extra={}, bound_n={})


def one_(args):
    label, words, kinds, seed, muts, elf, bound = args
    MUT.clear()
    MUT.update(muts)
    rng = random.Random(seed)
    ks = [rng.choice(kinds)] + ([rng.choice(kinds)] if rng.random() < 0.4 else [])
    if 'vars' not in ks and rng.random() < 0.3:
        ks.insert(0, 'vars')
    ks = sorted(set(ks), key=lambda k: KINDS.index(k))   # `vars` and `big` first: `noroom` and `slot` read `a2`

    def perturb(cap):
        return '; '.join(PERTURB[k](cap, rng) for k in ks)
    cap = OCap(elf, perturb)
    if bound:
        cap.bound_on()
        cap.bound_n = collections.Counter()
    cap.load_input(words)
    readood_cuts.ST.clear()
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
    r = cap.cres.get('ReadOodC', {})
    return dict(label=label, seed=seed, kinds=ks, note=getattr(cap, 'note', None), end=end,
                calls=r.get('calls', 0), pre_fail=r.get('pre_fail', 0), fail=r.get('fail', 0),
                first=r.get('first', [])[-1:], cutres=dict(cap.cutres), cutfail=cap.cutfail[:3], errs=cap.errs[:2],
                extra=dict(cap.extra), bound_n=dict(getattr(cap, 'bound_n', {})))


def main():
    a = sys.argv[1:]
    N, seed = int(a[0]), int(a[1])
    kinds, muts, jobs, files, bound, seeds = KINDS, [], 8, [], False, None
    elf = os.path.join(capture.ROOT, 'out/genF.elf')
    i = 2
    while i < len(a):
        if a[i] == '--kinds': kinds = a[i + 1].split(','); i += 2
        elif a[i] == '--mutate': muts.append(a[i + 1]); i += 2
        elif a[i] == '--jobs': jobs = int(a[i + 1]); i += 2
        elif a[i] == '--bound': bound = True; i += 1
        elif a[i] == '--seeds': seeds = [int(x) for x in a[i + 1].split(',')]; i += 2
        else: files.append(a[i]); i += 1
    out = lambda s: print(s, flush=True)
    out('fuzz_ro.py %s' % ' '.join(sys.argv[1:]))

    def rd(f):
        d = open(f, 'rb').read()
        return list(struct.unpack('<%dQ' % (len(d) // 8), d))
    fx = [(os.path.basename(f).rsplit('.', 1)[0], rd(f)) for f in files]
    cases = [(fx[k % len(fx)][0], fx[k % len(fx)][1], kinds, seed * 100003 + k, muts, elf, bound) for k in range(N)]
    if seeds is not None:
        cases = [c for c in cases if c[3] in seeds]
    stats, visits, refused, extra, fails, bnd = (collections.Counter(), collections.Counter(), collections.Counter(),
                                                 collections.Counter(), [], collections.Counter())
    lost = []

    def results(pool):
        # a worker that dies (no exception reaches `one`) loses its case: once no case has finished for `CASE_TIMEOUT`
        # seconds, the unfinished ones are reported by their seeds, to be rerun alone (`--seeds`), not counted as a
        # statement's failure
        import time
        pend = [(cs, pool.apply_async(one, (cs,))) for cs in cases]
        last = time.time()
        while pend:
            done = [(cs, h) for cs, h in pend if h.ready()]
            for cs, h in done:
                yield h.get()
            if done:
                last = time.time()
                pend = [(cs, h) for cs, h in pend if not h.ready()]
            elif time.time() - last > CASE_TIMEOUT:
                lost.extend(cs[3] for cs, _ in pend)
                break
            else:
                time.sleep(1)
    with multiprocessing.Pool(jobs, maxtasksperchild=8) as pool:
        for r in results(pool):
            pre_bad = r['pre_fail'] > 0
            bad = []
            if r['calls'] == 0:
                bad.append('no ReadOodC call')
            if r['fail']:
                bad.append('ReadOodC: %s' % r['first'])
            for (name, ok), k in r['cutres'].items():
                if not ok:
                    bad.append('cut %s: %s' % (name, [m for n, m in r['cutfail'] if n == name][:1]))
            if r['errs']:
                bad.append('shadow/abi: %s' % r['errs'])
            if r['end'].startswith(('fault', 'crash')) or r['end'] == 'ran past':
                bad.append(r['end'])
            stats['%s | %s | %s' % ('+'.join(r['kinds']), r['end'].split(':')[0],
                                    'Pre refused' if pre_bad else 'Pre held')] += 1
            if pre_bad:
                refused[(r['note'] or '').split(';')[-1].strip().split(' at ')[0]] += 1
                bad = [b for b in bad if b == 'no ReadOodC call']
            else:
                for (name, ok), k in r['cutres'].items():
                    visits[name] += k
                extra.update(r['extra'])
                bnd.update(r['bound_n'])
            if bad:
                fails.append('%s seed %d [%s] %s: %s' % (r['label'], r['seed'], r['note'], r['end'], '; '.join(bad)))
    for f in fails[:40]:
        out('  FAIL ' + f)
    out('cases by kind, end, Pre:')
    for k, v in sorted(stats.items()):
        out('  %5d  %s' % (v, k))
    out('Pre refused (binds nothing), by last perturbation: ' +
        ', '.join('%s %d' % kv for kv in sorted(refused.items())))
    out('cut visits (Pre held): ' + ', '.join('%s %d' % kv for kv in sorted(visits.items())))
    out('labels without a cut, visits (Pre held): ' + ', '.join('%d %d' % (l, extra.get(l, 0)) for l in EXTRA))
    if bound:
        out('bound checks passed, by (from, to): ' + ', '.join('%s>%s %d' % (k[0], k[1], v)
                                                              for k, v in sorted(bnd.items())))
    if lost:
        out('lost (worker died or over %ds), seeds: %s' % (CASE_TIMEOUT, ' '.join(map(str, lost))))
    out('summary: %d cases, %d failures, %d lost, mutations %s' % (N, len(fails), len(lost), ','.join(muts) or '-'))
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
