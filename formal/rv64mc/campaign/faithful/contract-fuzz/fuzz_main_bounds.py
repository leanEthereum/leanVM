# The capture fuzz of `main`'s internal boundaries (`contracts/main_bounds.py`: `X72`, `X136`, `X384`, `X400`), wave
# E2. Each input runs once under `capture.Cap` with `MainC` and the four boundaries, each checked at every visit of its
# label. Besides the given inputs and capture's `--flips`, `--err` adds constructed inputs from each decodable one, for
# the paths a corpus misses (`VARIANTS`): no phases (`ph0`: 136 to 146, 163 to 166, then 400 with `nph = 0`), an empty
# stream (`st0`: 115 to 119, then 136), both together (`st0ph0`), a word left over (`extra`: 400, then the leftover
# `halt`), a bytecode `Bytecode::new` rejects (`bcerr`, one word short: its `Err` arm at 38, never 72), the public
# input cut short (`pub3`: the `halt` at 59, never 72), the stream cut short (`sthalf`: never 136), the phases cut
# short (`phcut`: never 400), the first or the last phase emptied (`phe0`, `phelast`: 376 to 383, then 384 with
# no path). For each constructed input the boundaries it must and must not reach are checked (`EXPECT`); `ph0` also
# reaches 506 from 448 with `s1` never set (`X506` states `Fy`). The bytecode has a block per 2^14 words and at least
# 16 words, so 518 never jumps to 563. P5's boundaries need `walk`'s twin for the verdict: each input runs once first
# with `WalkC` alone, as `fuzz_walk_cuts.py` does.
#
#   python3 -I fuzz_main_bounds.py [--flips N --seed S] [--err] [--mutate NAME] [--jobs J] WORDS...
#
# Prints, per boundary, its visits and, per field, the visits it held and failed with a sample; the reach checks; a
# summary line. Exit 1 on any failure. Standard library only.
import sys, os, struct, random, collections, multiprocessing, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import capture
from contracts import walk, walk_cuts as WC, main_cuts as MC, main_bounds as MB

capture.CUTS.update(MC.CUTS)
capture.CUTS.update(MB.CUTS)
capture.MUTATIONS.update(MB.MUTATIONS)

# per constructed variant: the boundaries it must reach, those it must not
EXPECT = {'ph0': ({'X72', 'X136', 'X400'}, {'X384'}), 'st0': ({'X72', 'X136', 'X384', 'X400'}, set()),
          'st0ph0': ({'X72', 'X136', 'X400'}, {'X384'}), 'extra': ({'X72', 'X136', 'X384', 'X400'}, set()),
          'bcerr': (set(), {'X72', 'X136', 'X384', 'X400'}), 'pub3': (set(), {'X72', 'X136', 'X384', 'X400'}),
          'sthalf': ({'X72'}, {'X136', 'X384', 'X400'}), 'phcut': ({'X72', 'X136'}, {'X400'}),
          'phe0': ({'X72', 'X136', 'X384', 'X400'}, set()), 'phelast': ({'X72', 'X136', 'X384', 'X400'}, set())}
EXPECT['ph0'] = (EXPECT['ph0'][0] | {'Y448', 'X506'}, EXPECT['ph0'][1] | {'X454', 'X452', 'Q467', 'X469'})


def encode(bc, pi, stream, phases):
    out = [len(bc)] + list(bc) + list(pi) + [len(stream)]
    for lo, hi in stream:
        out += [lo, hi]
    out.append(len(phases))
    for ph in phases:
        out.append(len(ph))
        for idx, leaf, sib in ph:
            out += [idx, len(leaf)] + list(leaf) + [len(sib) // 4] + list(sib)
    return out


def variants(label, words):
    """The constructed inputs of `--err`, each `(label, words)`."""
    dec = walk.decode(words)
    if dec is None:
        return []
    bc, pi, st, ph = dec
    full = encode(bc, pi, st, ph)
    v = {'ph0': encode(bc, pi, st, []), 'st0': encode(bc, pi, [], ph), 'st0ph0': encode(bc, pi, [], []),
         'extra': full + [0], 'bcerr': [len(bc) - 1] + list(bc[:-1]) + list(pi) + full[1 + len(bc) + 4:],
         'pub3': [len(bc)] + list(bc) + list(pi[:3]), 'sthalf': full[:1 + len(bc) + 4 + 1 + len(st)]}
    if ph:
        v['phcut'] = full[:-1]
        v['phe0'] = encode(bc, pi, st, [[]] + list(ph[1:]))
        v['phelast'] = encode(bc, pi, st, list(ph[:-1]) + [[]])
    return [('%s+%s' % (label, k), w) for k, w in v.items()]


def run_case(args):
    label, words, opts = args
    WC.STATS.clear(), WC.SAMPLES.clear(), WC.VISITS.clear()
    WC.LABEL[0] = label
    walk.LAST.clear()
    WC.RCACHE.clear()
    o1 = dict(opts, contracts=['walk'], cuts=[], mutate=[])
    capture.run_one((label, words, o1))
    key = hashlib.sha1(b''.join(w.to_bytes(8, 'little') for w in words)).hexdigest()
    if walk.LAST:
        WC.RCACHE[key] = walk.LAST[-1]
    WC.STATS.clear(), WC.SAMPLES.clear(), WC.VISITS.clear()
    r = capture.run_one((label, words, opts))
    return dict(label=label, outcome=r['outcome'], stats=dict(WC.STATS), samples=dict(WC.SAMPLES),
                visits=dict(WC.VISITS), errs=r['errs'][:3], cres=r['cres'].get('MainC', {}).get('fail', 0),
                wall=r['wall'])


def main():
    a = sys.argv[1:]
    flips, seed, jobs, err, muts, inputs = 0, 0, 4, False, [], []
    i = 0
    while i < len(a):
        o, v = a[i], a[i + 1] if i + 1 < len(a) else None
        if o == '--flips': flips = int(v); i += 1
        elif o == '--seed': seed = int(v); i += 1
        elif o == '--jobs': jobs = min(int(v), 8); i += 1
        elif o == '--mutate': muts.append(v); i += 1
        elif o == '--err': err = True
        else: inputs.append(o)
        i += 1
    opts = dict(mode='contracts', contracts=['walk', 'mainc'], mutate=muts, cuts=list(MB.ALL_CUTS), limit=3_000_000_000,
                elf=os.path.join(capture.ROOT, 'out/genF.elf'), windows=True)
    rng = random.Random(seed)
    work = []
    for p in inputs:
        d = open(p, 'rb').read()
        words = list(struct.unpack('<%dQ' % (len(d) // 8), d))
        label = os.path.basename(p).replace('.words', '')
        work.append((label, words, opts))
        if flips:
            work += [(lab, w, opts) for lab, w in capture.flip_variants(words, flips, rng, label)]
        if err and not label.endswith(('-flip', '-trunc')):
            work += [(lab, w, opts) for lab, w in variants(label, words)]
    print('fuzz_main_bounds.py %s' % ' '.join(os.path.basename(x) for x in sys.argv[1:]), flush=True)
    print('%d runs, mutations %s' % (len(work), ','.join(muts) or '-'), flush=True)
    with multiprocessing.Pool(jobs) as pool:
        res = []
        for r in pool.imap_unordered(run_case, work, chunksize=1):
            res.append(r)
            print('done %s: %s; boundaries %s; %.0fs' % (r['label'], r['outcome'], ' '.join(
                '%s:%d' % kv for kv in sorted(r['visits'].items())) or '-', r['wall']), flush=True)
    stats, samples, visits, reach = collections.Counter(), {}, collections.Counter(), collections.defaultdict(set)
    errs, reach_bad = 0, []
    for r in sorted(res, key=lambda r: r['label']):
        stats.update(r['stats'])
        for k, s in r['samples'].items():
            samples.setdefault(k, s)
        visits.update(r['visits'])
        for c in r['visits']:
            reach[c].add(r['label'])
        errs += len(r['errs']) + r['cres']
        if r['errs'] or r['cres']:
            print('run %s: capture errors %s, MainC failures %d' % (r['label'], r['errs'], r['cres']))
        kind = r['label'].rsplit('+', 1)[-1]
        if '+' in r['label'] and kind in EXPECT:
            must, mustnot = EXPECT[kind]
            got = {c for c in r['visits'] if r['visits'][c]}
            ok = must <= got and not (mustnot & got)
            if not ok:
                reach_bad.append(r['label'])
            print('reach %s %s: reached %s, must %s, must not %s' % (
                'ok  ' if ok else 'FAIL', r['label'], ','.join(sorted(got)) or '-', ','.join(sorted(must)) or '-',
                ','.join(sorted(mustnot)) or '-'))
    print('')
    fails = 0
    for name, _, _ in MB.TABLE:
        fs = sorted({f for (c, f, ok) in stats if c == name})
        print('boundary %s: %d visits on %d runs' % (name, visits[name], len(reach[name])))
        for f in fs:
            ok, bad = stats[(name, f, True)], stats[(name, f, False)]
            fails += bad
            print('  %-28s held %d, failed %d%s' % (f, ok, bad, ('; e.g. ' + samples[(name, f)]) if bad else ''))
    never = [n for n, _, _ in MB.TABLE if not visits[n]]
    print('boundaries never reached: %s' % (', '.join(never) or '-'))
    print('summary: %d runs, %d boundary visits, %d field failures, %d reach failures, %d capture or MainC failures'
          % (len(res), sum(visits.values()), fails, len(reach_bad), errs))
    return 1 if fails or errs or reach_bad else 0


if __name__ == '__main__':
    sys.exit(main())
