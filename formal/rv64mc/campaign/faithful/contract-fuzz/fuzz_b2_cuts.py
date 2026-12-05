# Constructed states for wave B2's `verify_bus_balance` (`contracts/bus_b2_cuts.py`): each run patches a fixture's
# state at the call's entry (`PATCHES`, before the contract's `Pre` and snapshot), runs the call to its return (or to
# the stop inside it) with the contract and every cut, and stops at the caller's return address. It reaches the
# exact stop's `Fail` side (the Model's panics and the Rust-only index panics of the map's finding 3) and the `Err`
# exits no fixture reaches, and reports per patch the Model's outcome, the exits and panic sites reached, and every
# contract and cut failure. Usage: `fuzz_b2_cuts.py [--mutate M] [--jobs N] [--only P,..] WORDS`. Besides the
# twins' mutations, `--mutate skip-sw` makes the code skip a check: at label 2996 (`side_weights[slot]`'s bound,
# `x19` the weights left) it sets `x19 = 1` where it is `0`, so the `count-coords` patch runs past the panic at 3556
# into `AsForm`, whose twin must flag `blk_coords` (the no-fail mutation of the `OkOut` amendment).
import os, sys, struct, collections, multiprocessing
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture, emu
from contracts import bus_b2, bus_b2_cuts as BC, vbb_read as RD, vbb_model as VM
from contracts.common import MUT

capture.CONTRACTS.update(bus_b2.ALL)
capture.CONTRACTS.update(BC.ALL)
capture.CUTS.update(BC.CUTS)
BC.install(capture)

# Every distinct failure reason per cut (`capture.py` keeps only the first 20 failures of a run).
REASONS = collections.defaultdict(set)


def _keep_reasons(n, fn):
    def cut(cap):
        try:
            r = fn(cap)
        except Exception as ex:     # a twin that cannot evaluate past a Rust-only panic (`skip-sw`): a failure
            r = '%s: twin raised %s: %s' % (n, type(ex).__name__, ex)
        if r is not None:
            REASONS[n].add(str(r)[:200])
        return r
    return cut


for _n, (_mod, _lab, _fn) in list(BC.CUTS.items()):
    capture.CUTS[_n] = (_mod, _lab, _keep_reasons(_n, _fn))

WALK_RET = ('Verifier.Walk', 0x80007c3c)
# The exits and panic sites probed: label -> what it is (`vbb.ann`).
PROBES = {186: 'Err exit (layouts left)', 2078: 'GKR Err exit', 2083: 'GKR Err, weights left', 2115: 'BusCountZero',
          2355: 'layer Err (sumcheck)', 2461: 'layer Err (GkrLayer)', 2482: 'layer Err (children)',
          2540: 'layer Err (multilinear_eval)', 2551: 'layer Err (y)', 2603: 'layer Err (first child)',
          2362: 'Err, claims left', 2366: 'Err, memory left', 2379: 'Err, values left',
          3511: 'Err, bytecode_point left',
          3523: 'Err, sumcheck point left', 3504: 'BytecodeValue', 3506: 'evaluate Err', 2516: 'BytecodeShare',
          3538: 'panic point[..log_memory]', 3544: 'panic point[..log_bytecode]', 3556: 'panic side_weights[slot]',
          3569: 'panic forms[owner][side]', 3574: 'panic forms[owner]', 3579: 'panic tables[owner]',
          3492: 'panic point[..log_rows]', 3595: 'panic tree_values[side]', 3153: 'Pw skip (log_rows = 0)'}


def model_at(cap):
    """The Model's run on the state at the call's entry (registers `cap.x`)."""
    x = cap.x
    lo, _ = RD.layout(cap, x[11])
    bc, _ = RD.bytecode(cap, lo['bytecode'])
    t, q, _ = RD.transcript(cap, x[12])
    return lo, bc, t, q, VM.run(lo, bc, t)


def put(cap, a, v):
    cap.store(a, 8, v, track=False)


def p_ground(cap, empty=False):
    ta = cap.x[12]
    put(cap, ta, 1)
    put(cap, ta + 8, 0x1234)
    put(cap, ta + 16, 0x5678)
    if empty:
        lo, bc, t, q, R = model_at(cap)
        put(cap, q + 16, t.off)


def p_small(cap, ground=True):
    """Depth 2: no push, pull or count block, both logs 1; `ground = Some` (else none: the weights' first sample
    duplexes, label 269)."""
    la = cap.x[11]
    for off in (0x28, 0x40, 0x58):
        put(cap, la + off, 0)
    put(cap, la + 0x98, 1)
    put(cap, la + 0xa0, 1)
    if ground:
        p_ground(cap)


def p_owner(side):
    def f(cap):
        la = cap.x[11]
        lo, _ = RD.layout(cap, la)
        ptr = cap.peek(la + (24, 48, 72)[side] + 8)
        put(cap, ptr + 40, len(lo['tables']))
    return f


def p_count_coords(cap):
    """The first count block and a push block of two or more coordinates swap their coordinates' headers:
    `side_weights[slot]` on side 2."""
    la = cap.x[11]
    lo, _ = RD.layout(cap, la)
    pp, cp = cap.peek(la + 0x20), cap.peek(la + 0x50)
    k = next(i for i, b in enumerate(lo['push']) if len(b['coords']) >= 2)
    for w in range(3):
        a, b = cap.peek(cp + 8 * w), cap.peek(pp + 48 * k + 8 * w)
        put(cap, cp + 8 * w, b)
        put(cap, pp + 48 * k + 8 * w, a)


def p_monomial(cap):
    """A push block's coordinate monomial index at its table's padding length: `Form::evaluate`'s `column[index]`."""
    la = cap.x[11]
    lo, _ = RD.layout(cap, la)
    pp = cap.peek(la + 0x20)
    for k, b in enumerate(lo['push']):
        for j, co in enumerate(b['coords']):
            for i, (mono, _) in enumerate(co):
                if mono:
                    fp = cap.peek(pp + 48 * k + 8)
                    tp = cap.peek(fp + 24 * j + 8)
                    mp = cap.peek(tp + 40 * i + 8)
                    put(cap, mp, len(lo['tables'][b['owner']]))
                    return
    raise ValueError('no monomial')


def p_one_row(cap):
    """A push block of the smallest `log_rows > 0` made one row (`log_rows = 0`, `rows = 1`), the push depth
    unchanged: `padding_weight`'s loop is skipped (3153)."""
    la = cap.x[11]
    lo, _ = RD.layout(cap, la)
    fl = [0, lo['log_memory'], lo['log_bytecode']]
    d = VM.bus_layout(fl, lo['push'])['depth']
    pp = cap.peek(la + 0x20)
    for k in sorted(range(len(lo['push'])), key=lambda k: lo['push'][k]['log_rows']):
        if lo['push'][k]['log_rows'] == 0:
            continue
        nb = [dict(bb) for bb in lo['push']]
        nb[k]['log_rows'], nb[k]['rows'] = 0, 1
        if VM.bus_layout(fl, nb)['depth'] == d:
            put(cap, pp + 48 * k + 24, 0)
            put(cap, pp + 48 * k + 32, 1)
            return
    raise ValueError('no block')


def p_unchecked(cap):
    ta = cap.x[12]
    cap.store(ta + 352, 1, 0, track=False)


def p_trunc(which):
    def f(cap):
        lo, bc, t, q, R = model_at(cap)
        lay = R.layers[0] if R.layers else {}
        lay1 = R.layers[1] if len(R.layers) > 1 else {}
        offs = {'shared': R.t_beta, 'count': R.t_shared, 'gkr-sumcheck': lay1.get('t_comb'),
                'gkr-children': lay.get('t_sc'), 'gkr-children-2': lay.get('t_child1'),
                'gkr-children-l1': lay1.get('t_sc'), 'gkr-children-2-l1': lay1.get('t_child1'),
                'memory': R.t_gkr, 'memory_final': R.t_memory, 'bytecode_final': R.t_mf, 'share': R.t_bf,
                'bytecode-sumcheck': R.t_share, 'bytecode_value': R.t_bsc}
        put(cap, q + 16, offs[which][4])
    return f


def p_flip_bv(cap):
    lo, bc, t, q, R = model_at(cap)
    sp = cap.peek(q + 8)
    off = R.t_bsc[4]
    put(cap, sp + 16 * off, cap.peek(sp + 16 * off) ^ 1)


def p_bytecode_word(cap):
    """A bytecode member's word changed: `evaluate` disagrees with `bytecode_value` (`BytecodeValue`)."""
    lo, bc, t, q, R = model_at(cap)
    a = lo['bytecode']
    bp = cap.peek(a + 8)
    mp = cap.peek(bp + 8)
    put(cap, mp, cap.peek(mp) ^ 1)


def p_bytecode_len(cap):
    """The bytecode's `len` not `2^n`: `evaluate`'s size `Err`."""
    lo, bc, t, q, R = model_at(cap)
    a = lo['bytecode']
    put(cap, a + 24, cap.peek(a + 24) + 1)



def p_no_blocks(k):
    def f(cap):
        """Side `k`'s blocks made none (its `Vec`'s length `0`), the transcript unchecked so that the changed bus
        layout's checks pass: `n = 0`, B32's skip edge from 2869 to 3320 (no selectors' `LoopAt`)."""
        la = cap.x[11]
        put(cap, la + (24, 48, 72)[k] + 16, 0)
        p_unchecked(cap)
    return f


PATCHES = {'none': lambda cap: None, 'ground': p_ground, 'ground-empty': lambda c: p_ground(c, True),
           'ground-small': p_small, 'small': lambda c: p_small(c, False), 'owner-push': p_owner(0),
           'owner-pull': p_owner(1), 'owner-count': p_owner(2),
           'count-coords': p_count_coords, 'monomial': p_monomial, 'unchecked': p_unchecked,
           'one-row': p_one_row, 'flip-bv': p_flip_bv, 'bytecode-word': p_bytecode_word, 'bytecode-len': p_bytecode_len,
           'no-blocks-push': p_no_blocks(0), 'no-blocks-pull': p_no_blocks(1), 'no-blocks-count': p_no_blocks(2)}
# `-l1`: the same truncations in the second layer, where the point, `x` and the equalities are nonempty
for _w in ('shared', 'count', 'gkr-sumcheck', 'gkr-children', 'gkr-children-2', 'gkr-children-l1',
           'gkr-children-2-l1', 'memory', 'memory_final',
           'bytecode_final', 'share', 'bytecode-sumcheck', 'bytecode_value'):
    PATCHES['trunc-' + _w] = p_trunc(_w)

PROBE_HITS = collections.Counter()
PATCH = [None]
DONE = [False]


def install_patch():
    orig = capture.Cap.enter

    def enter(self, fi):
        if not DONE[0] and self.mods[fi] == BC.MOD:
            DONE[0] = True
            PATCHES[PATCH[0]](self)
        orig(self, fi)
    capture.Cap.enter = enter


def halt(cap):
    raise emu.Halt()


def probe(L):
    def f(cap):
        PROBE_HITS[L] += 1
        return None
    return f


def skip_sw(cap):
    """`skip-sw`: the bound check at 2996 not taken where it would be."""
    if 'skip-sw' in MUT and cap.x[19] == 0:
        cap.x[19] = 1
    return None


install_patch()
capture.CUTS['walk-ret'] = (WALK_RET[0], WALK_RET[1], halt)
capture.CUTS['skip-sw'] = (BC.MOD, BC.lab(2996), skip_sw)
for _L in PROBES:
    capture.CUTS['p%d' % _L] = (BC.MOD, BC.lab(_L), probe(_L))


def run(args):
    name, words, mut = args
    PATCH[0], DONE[0] = name, False
    PROBE_HITS.clear()
    REASONS.clear()
    BC.SKIP_HITS[0] = 0
    opts = dict(mode='contracts', contracts=['vbb'], mutate=mut, limit=3_000_000_000,
                cuts=sorted(BC.CUTS) + ['walk-ret', 'skip-sw'] + ['p%d' % L for L in PROBES],
                elf=os.path.join(capture.ROOT, 'out/genF.elf'), windows=True)
    r = capture.run_one((name, words, opts))
    calls = [s for s in BC.CALLS.values()]
    fail = [s.R.fail for s in calls if s.ok_read]
    return dict(name=name, outcome=r['outcome'], steps=r['steps'], wall=r['wall'], fail=fail,
                probes=dict(PROBE_HITS), skip=BC.SKIP_HITS[0], cres=r['cres'], cutres=r['cutres'], cutfail=r['cutfail'], errs=r['errs'][:5],
                reasons={n: sorted(v) for n, v in REASONS.items()})


def main():
    a = sys.argv[1:]
    mut, jobs, only = [], 1, None
    while a and a[0].startswith('--'):
        o, v = a[0], a[1]
        a = a[2:]
        if o == '--mutate':
            mut.append(v)
        elif o == '--jobs':
            jobs = int(v)
        elif o == '--only':
            only = v.split(',')
    d = open(a[0], 'rb').read()
    words = list(struct.unpack('<%dQ' % (len(d) // 8), d))
    names = [n for n in PATCHES if only is None or n in only]
    print('fuzz_b2_cuts.py %s: %d patches, mutations %s' % (os.path.basename(a[0]), len(names), ','.join(mut) or '-'))
    with multiprocessing.Pool(jobs) as pool:
        res = pool.map(run, [(n, words, mut) for n in names])
    bad = 0
    reach = collections.Counter()
    for r in res:
        cf = {k: v for k, v in r['cres'].items()}
        # the Model's failure per call: `None` printed as `Ok (no fail)`
        mf = [f if f is not None else 'Ok (no fail)' for f in r['fail']]
        print('patch %s: %s, %d steps, %.0fs; Model %s' % (r['name'], r['outcome'], r['steps'], r['wall'], mf or '-'))
        if r['skip']:
            print('  skip edge 2869 to 3320 checked (vbb-skip): %d' % r['skip'])
        print('  exits and panics reached: %s' % (', '.join('%d %s x%d' % (L, PROBES[L], k)
                                                             for L, k in sorted(r['probes'].items())) or '-'))
        for name, t in sorted(cf.items()):
            print('  contract %s: %s' % (name, ', '.join('%s %s' % (k, v) for k, v in sorted(t.items())
                                                       if not isinstance(v, (list, dict)))))
            bad += t.get('fail', 0) + t.get('pre_fail', 0)
            for m in t.get('first', []):
                print('    %s' % m[:400])
        for (n, ok), k in sorted(r['cutres'].items()):
            reach[n] += k if ok else 0
            if not ok:
                print('  cut %s: FAILED %d' % (n, k))
                bad += k
        for n, ms in sorted(r['reasons'].items()):
            for m in ms:
                print('  cut %s FAILED: %s' % (n, m))
        for e in r['errs']:
            print('  ERR %s' % str(e)[:300])
            bad += 1
    print('cuts held: %s' % ', '.join('%s %d' % kv for kv in sorted(reach.items())))
    print('summary: %d patches, %d failures' % (len(res), bad))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
