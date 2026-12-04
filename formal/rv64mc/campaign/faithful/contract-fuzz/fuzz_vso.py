# The random-state fuzzer of `VsoC` and its cuts (`contracts/whir2.py`, `whir2_cuts.py`; WFcommon 5 and the F3 rule
# on written slots). Each case runs an honest fixture to `verify_stacked_opening`'s entry under `capture.Cap`, then
# perturbs the entry state, keeping or deliberately breaking `VsoPre`, and runs the call under every whir2 check
# (`VsoC`'s Pre, post, frame, heap, peak and stop, the callees' contracts, every `w2-*` cut) to its return or stop.
# Standard library only.
#
#   python3 -I fuzz_vso.py N SEED [--kinds k1,k2] [--mutate NAME] [--jobs J] [--bound] WORDS...
#
# `--bound` switches on the bound-carrying twin (`contracts.common.bound_cut`): each `Hp` cut also checks that the
# previous cut's stated bound plus the calls charged since is within its own.
#
# The kinds (`KINDS`): `claimlen` (a claim's point one shorter or longer: a failure with room), `full` (every free hole taken but a small gap: the stop at 2078), `trunc` (the stream cut short), `flip` (a bit of a proof block flipped), `unchecked` (the
# transcript's checked flag cleared), `noroom` (a filler block leaving a small gap above the top), `xs` (more than
# 512 claims, copies of the fixture's), `xc` (`derive_config`'s `Err`: another rate or `stack_log`), `root` (the
# caller's 32-byte root placed adversarially: touching the transcript, the stream or the claims on either side, in a
# fresh heap block, or over the transcript, which `VsoPre` must refuse), `frag` (the free heap fragmented into small
# holes, so growing vectors move), `ground` (the sponge's cached squeeze set), `stopsite` (round 4's budget mode, `p_stopsite`: a probe run, then a top gap that stops without room after a
# C5, C11 or C15 visit), `badrow` (a final-level row that passes
# the Merkle check but fails its fold check, as a cheating prover's tree over a wrong row would: the Model's port
# sees the row with one bit flipped in place of the opened leaf, and the emulator's memory gets the same flip right
# after the code's `merkle` returns at label 1714, so the code and the port agree from there; this reaches label
# 1964, which no edit of the entry state can, since the final level's root is absorbed in the transcript).
import sys, os, random, collections, bisect, multiprocessing, struct
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, llff, capture, bcmodel
from contracts.common import BOT, TOP, MUT
from contracts import whir2, whir2_cuts
from contracts.t2 import TR_PROOF, TR_STREAM, TR_CHECKED, SP_GROUND, TRANSCRIPT, PROOF
from contracts.whir2 import read_claims

VSO = 'Verifier.VerifyStackedOpening'
KINDS = ['claimlen', 'full', 'trunc', 'flip', 'unchecked', 'noroom', 'xs', 'xc', 'root', 'frag', 'ground', 'badrow']
# labels with no cut whose visits are counted: A20's entries and the joins into A19, the allocation-failure halt
EXTRA = [1311, 1313, 1488, 1490, 1494, 1498, 1503, 1508, 1485, 1944, 1961, 1964, 1996, 2039, 2049, 2050, 2078]
M64 = (1 << 64) - 1


class Done(Exception):
    pass


LAST = {}
_snap = whir2.VsoC.snap


def snap(self, c):
    rec = _snap(self, c)
    LAST['rec'] = rec
    return rec


whir2.VsoC.snap = snap

# `badrow`: the final level's `merkle_ref` call in the port (the `k`-th, `k` the config's level count less one) returns
# its first row with a bit flipped; `BAD['poke']` is the leaf word to flip in memory when the code's `merkle` returns.
BAD = {}
_merkle_ref = whir2.merkle_ref


def merkle_ref(e, t, a, root, bl, qs, lw):
    k, words = _merkle_ref(e, t, a, root, bl, qs, lw)
    if 'final' in BAD:
        BAD['calls'] += 1
        if BAD['calls'] == BAD['final'] + 1 and k == 'ok' and words and words[0][1]:
            lptr, ws = words[0]
            ws = [ws[0] ^ BAD['bit']] + ws[1:]
            words = [(lptr, ws)] + words[1:]
            BAD['poke'] = (lptr, ws[0])
    return k, words


whir2.merkle_ref = merkle_ref


class VCap(capture.Cap):
    def __init__(self, elf, perturb):
        cons = list(whir2.CONTRACTS['whir2'])
        super().__init__(elf, capture.funcs(), cons, False, list(whir2_cuts.ALL_CUTS))
        self.fi_vso = self.mods.index(VSO)
        self.perturb, self.done, self.vret = perturb, False, False
        self.extra = collections.Counter()
        pc = whir2.L(1714)  # `merkle`'s return address at the final level: its return is processed first
        base14 = self.hooks.get(pc) or self.make_hook(pc)

        def h14(e, base=base14):
            base(e)
            if self.done and BAD.get('poke') and self.stack and self.stack[-1].fi == self.fi_vso:
                a, v = BAD.pop('poke')
                self.poke(a, v)
                self.extra[1714] += 1  # counted as label 1714: a badrow poke
        self.hooks[pc] = h14
        for lab in EXTRA:
            pc = whir2.L(lab)
            old = self.hooks.get(pc)

            def h(e, lab=lab, old=old):
                if self.done and any(f.fi == self.fi_vso for f in self.stack):
                    self.extra[lab] += 1
                if old:
                    old(e)
            self.hooks[pc] = h

    def enter(self, fi):
        if fi == self.fi_vso and not self.done:
            st = self.stack
            if not (st and st[-1].fi == fi and st[-1].ra == self.x[1] and st[-1].sp == self.x[2]):
                self.done = True
                self.note = self.perturb(self)
        super().enter(fi)

    def ret(self, pc):
        super().ret(pc)
        if self.done and not any(f.fi == self.fi_vso for f in self.stack):
            self.vret = True
            raise Done()


# ---- the heap, image and shadow together ----
def rewrite_free(cap):
    nxt = cap.selfp + 8
    for a, s in cap.holes:
        cap.poke(nxt, a)
        cap.poke(a, s)
        nxt = a + 8
    cap.poke(nxt, 0)
    cap.poke(cap.alloc, cap.used)
    cap.hi = bcmodel.hi(cap.holes, TOP)
    assert cap.mem_holes() == cap.holes


def add_block(cap, size):
    r = llff.allocate(cap.holes, size, 8)
    if r is None:
        return None
    ptr, sz, cap.holes = r
    q = cap.seq
    cap.seq += 1
    cap.live[ptr] = (sz, q)
    cap.order[q] = ptr
    bisect.insort(cap.starts, ptr)
    cap.used += sz
    rewrite_free(cap)
    return ptr


def free_block(cap, a):
    s, q = cap.live.pop(a)
    del cap.order[q]
    cap.starts.remove(a)
    cap.holes = llff.deallocate(cap.holes, BOT, TOP, a, s)
    cap.used -= s
    rewrite_free(cap)


# ---- the perturbations ----
def proof_of(cap):
    q = cap.peek(cap.x[10] + TR_PROOF)
    return q, cap.peek(q + 8), cap.peek(q + 16), cap.peek(cap.x[10] + TR_STREAM)


def p_trunc(cap, rng):
    q, ptr, ln, off = proof_of(cap)
    k = off + rng.randrange(0, max(1, ln - off))
    if rng.random() < 0.5:
        k = max(off, ln - 1 - rng.randrange(0, 96))  # the final level's reads, near the stream's end
    cap.poke(q + 16, k)
    return 'stream %d of %d (off %d)' % (k, ln, off)


def p_flip(cap, rng):
    q, ptr, ln, off = proof_of(cap)
    bs = whir2.proof_blocks(cap, q)
    if rng.random() < 0.5 and ln > off:
        k = rng.randrange(off, ln)
        a = ptr + 16 * k + 8 * rng.randrange(2)
        where = 'stream word %d' % k
    else:
        b, s = rng.choice(bs)
        a = b + 8 * rng.randrange(s // 8)
        where = 'block %x+%d' % (b, a - b)
    cap.poke(a, cap.peek(a) ^ (1 << rng.randrange(64)))
    return 'flip ' + where


def p_unchecked(cap, rng):
    a = cap.x[10] + TR_CHECKED
    cap.poke(a & ~7, cap.peek(a & ~7) & ~(0xff << (8 * (a & 7))))
    return 'unchecked'


def p_noroom(cap, rng):
    gap = rng.choice([0, 16, 64, 256, 1024, 4096, 1 << 14, 1 << 16, 1 << 18])
    size = TOP - cap.hi - gap
    if size < 16 or add_block(cap, size) is None:
        return 'noroom skipped'
    return 'gap %d' % gap


def p_full(cap, rng):
    """Every free hole taken but a gap below `16 n` bytes at the top, so the first allocation (`values`) fails: the
    stop through the allocation-failure halt at 2078."""
    gap = rng.choice([0, 0, 16, 8 * rng.randrange(2, max(3, 2 * cap.x[15]))])
    gap = min(gap, max(0, 16 * cap.x[15] - 16))
    return 'full, gap %d' % fill_holes(cap, gap)


STOPGAP = {}  # the gap `one` chose for a `stopsite` case after its probe run


def p_stopsite(cap, rng):
    """Round 4's budget mode: every free hole taken but a gap at the top. `one` first runs the case with a large gap
    (`STOPGAP['probe']`) and records the heap's top at every cut visit and its peak since the entry; it then picks a
    target visit (C5, C11 or C15) and a gap between the peak at that visit and the peak at the next visit, so the
    second run stops without room in the part after the target: a level's reads after C5 or C11, or `GluedEvalC`'s
    `Subspace::new` after C15 on a `Queries` claim. `VsoC`'s stop allows the halt only where `Room` fails for `vsoP`.
    A C15 target has a window only where the heap's top passes its earlier peak after C15; first fit reuses the
    blocks the sumcheck freed, so no fixture has one, and that site's arithmetic is the twins' `stop_budget`, checked
    at every C15 visit with a `Queries` claim."""
    gap = STOPGAP.get('gap', STOPGAP.get('probe', 0))
    got = fill_holes(cap, gap)
    STOPGAP['base'] = TOP - got
    return 'stopsite, gap %d%s' % (got, STOPGAP.get('why', ''))


def fill_holes(cap, gap):
    """Take every free hole but `gap` bytes at the top; the gap left (0 where the top hole is too small)."""
    holes = list(cap.holes)
    for h, hs in holes:
        size = hs - gap if h + hs == TOP and hs - gap >= 16 else hs
        q = cap.seq
        cap.seq += 1
        cap.live[h] = (size, q)
        cap.order[q] = h
        bisect.insort(cap.starts, h)
        cap.used += size
    cap.holes = [(TOP - gap, gap)] if gap and any(h + hs == TOP and hs - gap >= 16 for h, hs in holes) else []
    rewrite_free(cap)
    return cap.holes[0][1] if cap.holes else 0


def p_claimlen(cap, rng):
    """One claim's point (an `Eq` weight's, a ring weight's, a placed weight's ring point) one shorter or longer
    (within its capacity): the claims' evaluation at the final point fails (`eq_eval`'s assertion, or the Model's
    `none`) with room to spare, the stop with a Model failure."""
    n = cap.x[15]
    if n == 0:
        return 'claimlen skipped'
    k = rng.randrange(n)
    a = cap.x[14] + 80 * k
    w0 = cap.peek(a)
    v = a + 8 if w0 in (whir2.EQ_TAG, whir2.RING_TAG) else a
    c, ln = cap.peek(v), cap.peek(v + 16)
    new = ln - 1 if ln and (ln == c or rng.random() < 0.5) else ln + 1
    if new > c:
        return 'claimlen skipped'
    cap.poke(v + 16, new)
    return 'claim %d point %d to %d' % (k, ln, new)


def p_xs(cap, rng):
    n = cap.x[15]
    if n == 0:
        return 'xs skipped'
    N = rng.randrange(513, 700)
    a = add_block(cap, 80 * N)
    if a is None:
        return 'xs skipped'
    for k in range(N):
        src = cap.x[14] + 80 * (k % n)
        for w in range(10):
            cap.poke(a + 80 * k + 8 * w, cap.peek(src + 8 * w))
    cap.x[14], cap.x[15] = a, N
    return 'n %d' % N


def p_xc(cap, rng):
    if rng.random() < 0.6:
        cap.x[13] = rng.choice([0, 7, 8, 9, 12, 20, 40, 63, 64, 1000, M64])
    else:
        cap.x[12] = cap.x[12] + rng.choice([20, 40, 44, 60, 1000])
    return 'log_n %d, rate %d' % (cap.x[12], cap.x[13])


def carve(cap, a, size):
    """A block in use at exactly `a` (`size` bytes), cut from the start or the end of a free hole, or `None`."""
    for k, (h, hs) in enumerate(cap.holes):
        rest = hs - size
        if rest != 0 and rest < 16:
            continue
        if h == a:
            new = [] if rest == 0 else [(a + size, rest)]
        elif h + hs == a + size:
            new = [] if rest == 0 else [(h, rest)]
        else:
            continue
        cap.holes = cap.holes[:k] + new + cap.holes[k + 1:]
        q = cap.seq
        cap.seq += 1
        cap.live[a] = (size, q)
        cap.order[q] = a
        bisect.insort(cap.starts, a)
        cap.used += size
        rewrite_free(cap)
        return a
    return None


def p_root(cap, rng):
    """The caller's root moved next to a region `VsoPre` keeps it apart from: on the stack beside the transcript, in a
    block in use carved from a hole touching a proof block or the claims (either side), in a fresh block; or over the
    transcript, the `Proof`, the claims' slice, a claim's block or a proof block, which `VsoPre` must refuse. `over late
    stream` is the targeted proof-block case: unchecked (so level 0's `merkle` does not compare the root it covers), the
    root over the stream's last two scalars, read in the final level after level 0's C10a writes `a1`."""
    tr = cap.x[10]
    q, ptr, ln, off = proof_of(cap)
    root = [cap.peek(cap.x[11] + 8 * k) for k in range(4)]
    n = cap.x[15]
    bs = whir2.proof_blocks(cap, q)
    cl = (cap.x[14], cap.live.get(cap.x[14], (80 * n,))[0])
    names = ['after transcript', 'before transcript', 'heap block', 'touching a proof block', 'touching the claims',
             'over transcript', 'over proof', 'over claims slice', 'over claim block', 'over proof block',
             'over late stream']
    if os.environ.get('VSO_ROOT'):  # one placement only, e.g. `over transcript` for `w2-pre-root-apart`
        names = [os.environ['VSO_ROOT']]
    name = rng.choice(names)
    a = None
    if name == 'after transcript':
        a = tr + TRANSCRIPT
    elif name == 'before transcript':
        a = tr - 32
    elif name == 'over transcript':
        a = tr + 8 * rng.randrange(-3, TRANSCRIPT // 8)
    elif name == 'over proof':
        a = q + 8 * rng.randrange(-3, PROOF // 8)
    elif name == 'heap block':
        a = add_block(cap, 32)
    elif name == 'over late stream':
        a = ptr + 16 * (ln - 2) if ln >= off + 2 else None
        if a is not None:
            p_unchecked(cap, rng)
    elif name == 'over claims slice':
        a = cap.x[14] + 8 * rng.randrange(0, (80 * n - 32) // 8 + 1) if n else None
    elif name in ('over claim block', 'over proof block'):
        blks = (read_claims(cap, cap.x[14], n)[1] or []) if name == 'over claim block' else list(bs)
        big = [b for b, sz in blks if sz >= 48]
        a = rng.choice(big) if big else None
    else:
        regions = list(bs) if name == 'touching a proof block' else [cl]
        rng.shuffle(regions)
        for b, sz in regions:
            for at in rng.sample([b + sz, b - 32], 2):
                a = carve(cap, at, 32)
                if a is not None:
                    name += ' at %s' % ('end' if at == b + sz else 'start')
                    break
            if a is not None:
                break
    if a is None:
        return 'root skipped (%s)' % name
    for k in range(4):
        cap.poke(a + 8 * k, root[k])
    cap.x[11] = a
    return 'root %s (%x)' % (name, a)


def p_frag(cap, rng):
    bs = []
    for _ in range(rng.randrange(4, 40)):
        b = add_block(cap, rng.choice([16, 24, 32, 48, 64, 96]))
        if b is not None:
            bs.append(b)
    for b in bs[::2]:
        free_block(cap, b)
    return 'frag %d holes' % len(bs[::2])


def p_ground(cap, rng):
    a = cap.x[10] + SP_GROUND
    cap.poke(a, 1)
    cap.poke(a + 8, rng.getrandbits(64))
    cap.poke(a + 16, rng.getrandbits(64))
    return 'ground set'


def p_badrow(cap, rng):
    cfg = whir2.derive_config_rust(cap.x[12], cap.x[13])
    if cfg is None:
        return 'badrow skipped'
    BAD.update(final=len(cfg[1]) - 1, calls=0, bit=1 << rng.randrange(64))
    return 'badrow at level %d' % (len(cfg[1]) - 1)


PERTURB = {'claimlen': p_claimlen, 'full': p_full, 'trunc': p_trunc, 'flip': p_flip, 'unchecked': p_unchecked, 'noroom': p_noroom, 'xs': p_xs,
           'xc': p_xc, 'root': p_root, 'frag': p_frag, 'ground': p_ground, 'badrow': p_badrow, 'stopsite': p_stopsite}


def one(args):
    label, words, kinds, seed, muts, elf, bound = args
    MUT.clear()
    MUT.update(muts)
    rng = random.Random(seed)
    ks = [rng.choice(kinds)] + ([rng.choice(kinds)] if rng.random() < 0.3 else [])

    if 'stopsite' in ks:
        ks = ['stopsite']
        STOPGAP.clear()
        STOPGAP['probe'] = 1 << 24
        probe = VCap(elf, lambda c: p_stopsite(c, rng))
        probe.cuttrace = []
        probe.load_input(words)
        try:
            probe.run(probe.start, 0x7ffffff0, 3_000_000_000)
        except (Done, emu.Halt, emu.Fault):
            pass
        base = STOPGAP.get('base', TOP)
        tr = [(n, mx - base) for n, _, mx in probe.cuttrace]
        tr.append(('end', getattr(probe, 'maxhi', base) - base))
        cands = [(i, n) for i, (n, _) in enumerate(tr[:-1]) if n in ('w2-c5', 'w2-c11', 'w2-c15')]
        rng.shuffle(cands)
        STOPGAP.clear()
        for i, n in cands:
            lo, hi = tr[i][1], next((u for _, u in tr[i + 1:] if u > tr[i][1]), None)
            if hi is not None and hi - lo >= 16:
                STOPGAP['gap'] = 16 * rng.randrange((lo + 15) // 16, hi // 16)
                STOPGAP['why'] = ' (target %s: peak %d there, %d next)' % (n, lo, hi)
                break
        else:
            STOPGAP['gap'], STOPGAP['why'] = 1 << 24, ' (no target)'

    def perturb(cap):
        return '; '.join(PERTURB[k](cap, rng) for k in ks)
    cap = VCap(elf, perturb)
    if bound:
        cap.bound_on()
        cap.bound_n = collections.Counter()
    cap.load_input(words)
    LAST.clear()
    BAD.clear()
    whir2_cuts.STOPS.clear()
    site = None
    try:
        cap.run(cap.start, 0x7ffffff0, 3_000_000_000)
        end = 'ran past'
    except Done:
        end = 'ret %s' % ('Ok' if cap.x[10] == M64 else 'Err %d' % cap.x[10])
    except emu.Halt:
        end = 'halt %d' % cap.x[10]
        site = '%s, in %s' % (getattr(cap, 'lastcut', None), cap.mods[cap.stack[-1].fi] if cap.stack else None)
        cap.stop_inflight('halt')
    except emu.Fault as e:
        end = 'fault: %s' % e
        cap.stop_inflight('fault')
    r = cap.cres.get('VsoC', {})
    rec = LAST.get('rec') or {}
    return dict(label=label, seed=seed, kinds=ks, note=getattr(cap, 'note', None), end=end, site=site,
                stops=dict(whir2_cuts.STOPS), bound_n=dict(getattr(cap, 'bound_n', {})),
                bound_kinds=dict(getattr(cap, 'bound_kinds', {})),
                calls=r.get('calls', 0), pre_fail=r.get('pre_fail', 0), fail=r.get('fail', 0),
                first=r.get('first', [])[-1:], outcome=rec.get('outcome'), cutres=dict(cap.cutres),
                xs=bool(rec) and 'ch' not in rec, xc=bool(rec) and 'target' in rec and 'cfg' not in rec,
                cutfail=cap.cutfail[:3], extra=dict(cap.extra), errs=cap.errs[:2],
                others={k: (v.get('calls', 0), v.get('fail', 0), v.get('pre_fail', 0), v.get('first', [])[-1:])
                        for k, v in cap.cres.items() if k != 'VsoC'})


def main():
    a = sys.argv[1:]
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
    out('fuzz_vso.py %s' % ' '.join(sys.argv[1:]))
    def rd(f):
        d = open(f, 'rb').read()
        return list(struct.unpack('<%dQ' % (len(d) // 8), d))
    fx = [(os.path.basename(f).rsplit('.', 1)[0], rd(f)) for f in files]
    cases = [(fx[k % len(fx)][0], fx[k % len(fx)][1], kinds, seed * 100003 + k, muts, elf, bound) for k in range(N)]
    stats, visits, extra, fails = collections.Counter(), collections.Counter(), collections.Counter(), []
    refused, stops, bnd = collections.Counter(), collections.Counter(), collections.Counter()
    bkind = collections.Counter()
    with multiprocessing.Pool(jobs) as pool:
        for r in pool.imap_unordered(one, cases):
            pre_bad = r['pre_fail'] > 0
            intended = True  # a refused Pre binds nothing; refusals are tallied by kind below
            bad = []
            if r['calls'] == 0:
                bad.append('no VsoC call')
            if pre_bad and not intended:
                bad.append('Pre: %s' % r['first'])
            if r['fail']:
                bad.append('VsoC: %s' % r['first'])
            for name, ok in r['cutres']:
                if not ok:
                    bad.append('cut %s: %s' % (name, [m for n, m in r['cutfail'] if n == name][:1]))
            for k, (c, f, p, first) in r['others'].items():
                if f:
                    bad.append('%s: %s' % (k, first))
            if r['errs']:
                bad.append('shadow/abi: %s' % r['errs'])
            if r['end'].startswith('fault') or r['end'] == 'ran past':
                bad.append(r['end'])
            key = '%s | %s | Model %s | %s' % ('+'.join(r['kinds']), r['end'].split(':')[0], r['outcome'],
                                              'Pre refused' if pre_bad else 'Pre held')
            stats[key] += 1
            if not pre_bad:
                for (name, ok), k in r['cutres'].items():
                    visits[name] += k
                for lab, k in r['extra'].items():
                    extra[lab] += k
                stops.update(r['stops'])
                bnd.update(r['bound_n'])
                bkind.update(r['bound_kinds'])
            if not pre_bad and r['xs']:
                visits['XS entry (n > 512)'] += 1
            if not pre_bad and r['xc']:
                visits['XC entry (derive_config Err)'] += 1
            if not pre_bad and 'unchecked' in r['kinds'] and r['cutres'].get(('w2-c14', True)):
                visits['C14 unchecked'] += 1
            if not pre_bad and r['end'].startswith('halt'):
                visits['stop (%s, %s)' % (r['end'], 'at 2078' if r['extra'].get(2078) else 'in a callee')] += 1
                visits['stop after %s' % r['site']] += 1
            if pre_bad:
                refused[(r['note'] or '').split(' (')[0]] += 1
                bad = [b for b in bad if b == 'no VsoC call']
            if bad:
                fails.append('%s seed %d [%s] %s: %s' % (r['label'], r['seed'], r['note'], r['end'], '; '.join(bad)))
    for f in fails[:40]:
        out('  FAIL ' + f)
    out('cases by kind, end, Model outcome, Pre:')
    for k, v in sorted(stats.items()):
        out('  %5d  %s' % (v, k))
    out('Pre refused (binds nothing), by perturbation: ' + ', '.join('%s %d' % kv for kv in sorted(refused.items())))
    out('visits (Pre held): ' + ', '.join('%s %d' % kv for kv in sorted(visits.items())))
    out('stop-site arithmetic checked (Pre held): ' + ', '.join('%s %d' % kv for kv in sorted(stops.items())))
    if bound:
        out('bound-carrying checks passed (Pre held, cut pair: count): ' +
            ', '.join('%s>%s %d' % (a_, b_, n) for (a_, b_), n in sorted(bnd.items())))
        out('bound-carrying charges (Pre held, callee: how charged, count): ' +
            ', '.join('%s: %s %d' % (m, k, n) for (m, k), n in sorted(bkind.items())))
    out('labels without a cut (visits): ' + ', '.join('%d %d' % kv for kv in sorted(extra.items())))
    out('summary: %d cases, %d failures, mutations %s' % (N, len(fails), ','.join(muts) or '-'))


if __name__ == '__main__':
    main()
