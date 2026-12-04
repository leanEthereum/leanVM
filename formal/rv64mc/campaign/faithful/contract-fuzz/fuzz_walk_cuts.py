# The capture fuzz of `verifier::walk`'s cut predicates (`contracts/walk_cuts.py`, `Walk/Cut.lean`), wave E1, and of
# `main`'s (`contracts/main_cuts.py`, `Main/Cut.lean`), wave E2. Each input runs twice under `capture.Cap`: the first
# run, with `WalkC`, computes `walk`'s twin (`contracts/walk.py`); the second, with `WalkC` and `MainC`, checks every
# cut at every visit of its label (`main`'s loop cuts at a sample of visits, `main_cuts.EVERY`) against the run and
# that twin. Besides the given inputs and
# capture's `--flips`, `--err` adds constructed inputs from each honest one, to drive every `Err` exit of `walk`
# (`VARIANTS`): the stream cut short at the announced scalars, the root, the OOD sample; an announced high limb; the
# rate 0 or 5; `log_memory` or a table row too large for `build_layout`; an extra stream entry (`finish`); an opening
# phase dropped or added; and a bit flipped at evenly spaced stream positions.
#
#   python3 -I fuzz_walk_cuts.py [--flips N --seed S] [--err] [--spread K] [--mutate NAME] [--bound] [--jobs J] \
#       [--stages] WORDS...
#
# `--stages` adds, after the first round, each honest input with its stream's scalar flipped at the offsets where
# the twin's stages end (`stage_variants`), for the late `Err` exits.
#
# `--bound` switches on the bound-carrying twin (`contracts.common.bound_cut`): each budget check also holds the
# cut's stated top against the previous cut's in the same frame plus the charges of the calls between (`heap.bound`).
#
# Prints, per cut, its visits and, per field, the visits it held and failed with a sample; the `Err` joins never
# reached; the budget's ratios; a summary line. Exit 1 on any failure. Standard library only.
import sys, os, struct, random, collections, multiprocessing, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import capture
from contracts import walk, walk_cuts as WC, main_cuts as MC
from contracts.common import MUT

capture.CUTS.update(WC.CUTS)
capture.CUTS.update(MC.CUTS)
capture.MUTATIONS.update(WC.MUTATIONS)
capture.MUTATIONS.update(MC.MUTATIONS)


def encode(dec):
    bc, pi, stream, phases = dec
    out = [len(bc)] + list(bc) + list(pi) + [len(stream)]
    for lo, hi in stream:
        out += [lo, hi]
    out.append(len(phases))
    for ph in phases:
        out.append(len(ph))
        for idx, leaf, sib in ph:
            out += [idx, len(leaf)] + list(leaf) + [len(sib) // 4] + list(sib)
    return out


def variants(label, words, spread):
    """The constructed inputs of `--err`, each `(label, words)`."""
    dec = walk.decode(words)
    if dec is None:
        return []
    bc, pi, st, ph = dec
    out = []

    def add(name, st2=None, ph2=None):
        out.append(('%s+%s' % (label, name), encode((bc, pi, st if st2 is None else st2, ph if ph2 is None else ph2))))
    for n in (0, 4, 8, 9, 10):
        add('trunc%d' % n, st[:n])
    for k in (0, 3, 7):
        s2 = list(st)
        s2[k] = (s2[k][0], 1)
        add('hi%d' % k, s2)
    for r in (0, 5):
        s2 = list(st)
        s2[7] = (r, 0)
        add('rate%d' % r, s2)
    s2 = list(st)
    s2[0] = (63, 0)
    add('lm63', s2)
    s2 = list(st)
    s2[1] = (1 << 40, 0)
    add('rowhuge', s2)
    add('extra', list(st) + [(0, 0)])
    if ph:
        add('phdrop', None, ph[:-1])
        add('phdup', None, ph + ph[-1:])
    for k in range(spread):
        pos = 10 + (len(st) - 11) * k // max(spread - 1, 1)
        s2 = list(st)
        s2[pos] = (s2[pos][0] ^ 1, s2[pos][1])
        add('spread%d@%d' % (k, pos), s2)
    return out


def stage_variants(label, words, offs):
    """`--stages`: from an honest run's stream offsets after each stage of the twin (`t4` the bus to `t9` the
    opening), the stream's scalar at each offset and the next flipped, to drive the late `Err` exits."""
    dec = walk.decode(words)
    if dec is None:
        return []
    bc, pi, st, ph = dec
    out, seen = [], set()
    for k, o in sorted(offs.items()):
        for pos in (o, o + 1, o + 2):
            if pos in seen or not pos < len(st):
                continue
            seen.add(pos)
            s2 = list(st)
            s2[pos] = (s2[pos][0] ^ 1, s2[pos][1])
            out.append(('%s+%s@%d' % (label, k, pos), encode((bc, pi, s2, ph))))
    return out


class BoundCap(capture.Cap):
    """`--bound`: the bound-carrying twin (`contracts.common.bound_cut`) on from the start."""

    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.bound_on()
        self.bound_n = collections.Counter()
        # a recording probe (`WalkProbe`) states no `D`: the callee is charged its contract's or its observed drift
        self.charge_cons = {fi: [c for c in cl if getattr(c, 'shape', None) != 'probe']
                            for fi, cl in self.charge_cons.items()}


def run_case(args):
    label, words, opts = args
    walk.LAST.clear()
    WC.RCACHE.clear()
    o1 = dict(opts, contracts=['walk'], cuts=[], mutate=[])
    r1 = capture.run_one((label, words, o1))
    key = hashlib.sha1(b''.join(w.to_bytes(8, 'little') for w in words)).hexdigest()
    if walk.LAST:
        WC.RCACHE[key] = walk.LAST[-1]
    WC.STATS.clear(), WC.SAMPLES.clear(), WC.VISITS.clear(), WC.RATIOS.clear(), WC.SKIPS.clear()
    WC.LABEL[0] = label
    o2 = dict(opts, contracts=['walk', 'mainc'], cuts=list(WC.ALL_CUTS) + list(MC.ALL_CUTS))
    plain = capture.Cap
    if opts.get('bound'):
        capture.Cap = BoundCap
    try:
        r2 = capture.run_one((label, words, o2))
    finally:
        capture.Cap = plain
    R = walk.LAST[-1][1] if walk.LAST else None
    side = None if R is None else R['outcome'] + ('' if R['outcome'] == 'ok' else ' at ' + R['err'].split(':')[0])
    mv = R['stages'].get('V', {}) if R is not None else {}
    offs = {k: mv[k]['off'] for k in ('t4', 't5', 't6', 't7', 't8', 't9') if k in mv}
    res = dict(label=label, outcome=r2['outcome'], side=side, stats=dict(WC.STATS), samples=dict(WC.SAMPLES),
               visits=dict(WC.VISITS), ratios=dict(WC.RATIOS), skips=dict(WC.SKIPS),
               errs=r2['errs'][:3] + r1['errs'][:3], offs=offs,
               cres=r2['cres'].get('WalkC', {}).get('fail', 0) + r2['cres'].get('MainC', {}).get('fail', 0))
    return res


def main():
    a = sys.argv[1:]
    flips, seed, jobs, err, spread, muts, inputs, bound, stages = 0, 0, 4, False, 24, [], [], False, False
    i = 0
    while i < len(a):
        o, v = a[i], a[i + 1] if i + 1 < len(a) else None
        if o == '--flips': flips = int(v); i += 1
        elif o == '--seed': seed = int(v); i += 1
        elif o == '--jobs': jobs = min(int(v), 8); i += 1
        elif o == '--spread': spread = int(v); i += 1
        elif o == '--mutate': muts.append(v); i += 1
        elif o == '--err': err = True
        elif o == '--stages': stages = True
        elif o == '--bound': bound = True
        else: inputs.append(o)
        i += 1
    opts = dict(mode='contracts', contracts=['walk'], mutate=muts, cuts=[], limit=3_000_000_000,
                elf=os.path.join(capture.ROOT, 'out/genF.elf'), windows=True, bound=bound)
    rng = random.Random(seed)
    work = []
    for p in inputs:
        d = open(p, 'rb').read()
        words = list(struct.unpack('<%dQ' % (len(d) // 8), d))
        label = os.path.basename(p).replace('.words', '')
        work.append((label, words, opts))
        if flips:
            work += [(lab, w, opts) for lab, w in capture.flip_variants(words, flips, rng, label)]
        if err and walk.decode(words) is not None and not label.endswith(('-flip', '-trunc')):
            work += [(lab, w, opts) for lab, w in variants(label, words, spread)]
    print('fuzz_walk_cuts.py %s' % ' '.join(sys.argv[1:]), flush=True)
    print('%d runs, mutations %s' % (len(work), ','.join(muts) or '-'), flush=True)
    with multiprocessing.Pool(jobs) as pool:
        res = []
        for r in pool.imap_unordered(run_case, work, chunksize=1):
            res.append(r)
            print('done %s: %s; cuts %s' % (r['label'], r['side'], ' '.join(sorted(r['visits']))), flush=True)
        if stages:
            honest = {lab: w for lab, w, _ in work if '+' not in lab and not lab.endswith(('-flip', '-trunc'))}
            more = [(lab, w, opts) for r in res if r['label'] in honest
                    for lab, w in stage_variants(r['label'], honest[r['label']], r['offs'])]
            print('stages: %d more runs' % len(more), flush=True)
            for r in pool.imap_unordered(run_case, more, chunksize=1):
                res.append(r)
                print('done %s: %s; cuts %s' % (r['label'], r['side'], ' '.join(sorted(r['visits']))), flush=True)
    stats, samples, visits, ratios, sides = collections.Counter(), {}, collections.Counter(), {}, collections.Counter()
    skips = collections.Counter()
    reach = collections.defaultdict(set)
    errs = 0
    for r in res:
        stats.update(r['stats'])
        for k, s in r['samples'].items():
            samples.setdefault(k, s)
        visits.update(r['visits'])
        skips.update(r['skips'])
        for c in r['visits']:
            reach[c].add(r['label'])
        for k, v in r['ratios'].items():
            ratios[k] = max(ratios.get(k, 0.0), v)
        sides[r['side']] += 1
        errs += len(r['errs']) + r['cres']
        print('run %s: %s; twin %s; cuts %s%s' % (r['label'], r['outcome'], r['side'], ' '.join(
            '%s:%d' % kv for kv in sorted(r['visits'].items())) or '-', '; capture errors %s' % r['errs']
            if r['errs'] else ''), flush=True)
    print('')
    print('twin sides: %s' % ', '.join('%s: %d' % kv for kv in sorted(sides.items(), key=str)))
    fails = 0
    table = MC.TABLE + WC.TABLE
    for name, _, _ in table:
        fs = sorted({f for (c, f, ok) in stats if c == name})
        print('cut %s: %d visits on %d runs%s' % (name, visits[name], len(reach[name]), (
            '; %d visits on Ok runs skipped' % skips[name]) if skips[name] else ''))
        for f in fs:
            ok, bad = stats[(name, f, True)], stats[(name, f, False)]
            fails += bad
            print('  %-24s held %d, failed %d%s' % (f, ok, bad, ('; e.g. ' + samples[(name, f)]) if bad else ''))
    never = [n for n, _, _ in table if not visits[n]]
    print('cuts never reached: %s' % (', '.join(never) or '-'))
    print('budget ratios ((tau - tau0) / the budget\'s room above tau0, max over visits):')
    for k in sorted(ratios):
        print('  %s: %.4f' % (k, ratios[k]))
    print('summary: %d runs, %d cut visits, %d field failures, %d capture or WalkC failures' % (
        len(res), sum(visits.values()), fails, errs))
    return 1 if fails or errs else 0


if __name__ == '__main__':
    sys.exit(main())
