# The Lean Model's verdict on the capture's inputs (track E, wave E0): for every input and every `--flips` variant
# `capture.py` would run (the same seed, the same order), `lake exe rv64mc-model` (`RunModel.lean`, built from
# `formal/rv64mc`) prints `decodeInput`'s result and `mainVerdictRust`; this writes `{sha1 of the input's bytes:
# verdict}` (inputs that do not decode are left out) for `contracts/main.py`'s `WALK_ORACLE`, and, given a capture
# log, compares each run's halt code with the Model's verdict (`0` exactly where `mainVerdictRust` is `true`).
#
#   python3 -I walk_oracle.py --out ORACLE.json [--log CAPTURE.log] [--flips N --seed S] [--jobs J] WORDS...
#
# Standard library only.
import sys, os, struct, random, hashlib, json, subprocess, tempfile, re
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from capture import flip_variants, ROOT

EXE = os.path.join(ROOT, '.lake/build/bin/rv64mc-model')


def verdict(words, tmp):
    p = os.path.join(tmp, hashlib.sha1(struct.pack('<%dQ' % len(words), *words)).hexdigest() + '.words')
    with open(p, 'wb') as fh:
        fh.write(struct.pack('<%dQ' % len(words), *words))
    r = subprocess.run(['timeout', '600', EXE, p], capture_output=True, text=True)
    os.remove(p)
    m = re.search(r'mainVerdictRust: (true|false)', r.stdout)
    if 'decodeInput: none' in r.stdout:
        return 'nodecode'
    return None if m is None else m.group(1) == 'true'


def main():
    a = sys.argv[1:]
    flips, seed, jobs, out, log, inputs = 0, 0, 4, None, None, []
    i = 0
    while i < len(a):
        o, v = a[i], a[i + 1] if i + 1 < len(a) else None
        if o == '--flips': flips = int(v); i += 1
        elif o == '--seed': seed = int(v); i += 1
        elif o == '--jobs': jobs = int(v); i += 1
        elif o == '--out': out = v; i += 1
        elif o == '--log': log = v; i += 1
        else: inputs.append(o)
        i += 1
    rng = random.Random(seed)
    work = []
    for p in inputs:
        d = open(p, 'rb').read()
        words = list(struct.unpack('<%dQ' % (len(d) // 8), d))
        label = os.path.basename(p).replace('.words', '')
        work.append((label, words))
        if flips:
            work += flip_variants(words, flips, rng, label)
    tmp = tempfile.mkdtemp(prefix='walk-oracle-')
    import multiprocessing
    with multiprocessing.Pool(jobs) as pool:
        vs = pool.starmap(verdict, [(w, tmp) for _, w in work])
    os.rmdir(tmp)
    orc, by_label = {}, {}
    for (label, words), v in zip(work, vs):
        by_label[label] = v
        if isinstance(v, bool):
            orc[hashlib.sha1(struct.pack('<%dQ' % len(words), *words)).hexdigest()] = v
    if out:
        json.dump(orc, open(out, 'w'))
    print('oracle: %d inputs, %d decode (%d accepted, %d rejected), %d do not decode, %d without a verdict' % (
        len(work), len(orc), sum(orc.values()), len(orc) - sum(orc.values()),
        sum(1 for v in vs if v == 'nodecode'), sum(1 for v in vs if v is None)))
    if log:
        agree = differ = 0
        for line in open(log):
            m = re.match(r'run (\S+): .*, (halt (\d+)|fault.*|returned)(;|$)', line)
            if not m or m.group(1) not in by_label:
                continue
            v, h = by_label[m.group(1)], m.group(3)
            want = '2' if v == 'nodecode' else '0' if v is True else '1' if v is False else None
            if want == h:
                agree += 1
            else:
                differ += 1
                print('differs: %s halt %s, Model %s' % (m.group(1), h, v))
        print('log %s: %d runs agree with the Model (halt 0 accept, 1 reject, 2 no decode), %d differ' % (
            log, agree, differ))
        return 1 if differ else 0
    return 0


if __name__ == '__main__':
    sys.exit(main())
