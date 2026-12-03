# Unit-constructed states for `keccak::open` (`OpenC` and its cuts, `contracts/k2_open.py`), wave K2: the paths the
# fixtures never reach. A fixture runs under `capture.py`'s `Cap` up to `open`'s first call; there, before the
# contract's `Pre` and snapshot are taken, the state is changed as the scenario says, and the call runs on under the
# contract and every `open-` cut. Each change keeps `OpenPre` (checked at the call).
#
#   python3 -I wk2_open.py WORDS SCENARIO... [--mutate NAME] [--jobs J]
#
# Scenarios:
#   short:N    the proof's stream ends `N` scalars after the transcript's offset: `sumcheck` returns `Err` (the `Err`
#              exit, label 1851)
#   ground     the sponge holds a ground challenge with a scalar left: `sumcheck` panics at `absorb` (`openFail`, the
#              exact stop)
#   fc:F:C     `first = F`, `count = C` (edge values within `Pre`: `C = 0` leaves the row zero; `25 (F + C)` up to
#              `2^slotBits`, `C` up to the segment kernel's length)
# Prints, per scenario, capture's summary: the contract's and every cut's checks, failures and visits.
import sys, os, struct, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import capture, emu
from contracts.common import MUT

OPEN = 'Verifier.Keccak.Open'


class ScenarioCap(capture.Cap):
    def __init__(self, *a, scenario='', **k):
        super().__init__(*a, **k)
        self.scenario, self.done = scenario, False
        self.op = self.mods.index(OPEN)

    def enter(self, fi):
        if fi == self.op and not self.done:
            self.done = True
            self.apply()
        super().enter(fi)

    def apply(self):
        x = self.x
        tr = x[11]
        q = self.peek(tr + 328)
        for part in self.scenario.split('+'):
            if part.startswith('short:'):
                off = self.peek(tr + 336)
                self.store(q + 16, 8, off + int(part[6:]), track=False)
            elif part == 'ground':
                self.store(tr + 0, 8, 1, track=False)
                self.store(tr + 8, 8, 0x1234, track=False)
                self.store(tr + 16, 8, 0x5678, track=False)
            elif part.startswith('fc:'):
                _, fst, cnt = part.split(':')
                x[15], x[16] = int(fst), int(cnt)
            else:
                raise SystemExit('scenario? ' + part)


def run(args):
    words, scenario, mutate = args
    MUT.clear()
    MUT.update(mutate)
    cons = list(capture.CONTRACTS['k2open'])
    cuts = [k for k in capture.CUTS if k.startswith('open-')]
    cap = ScenarioCap(os.path.join(capture.ROOT, 'out/genF.elf'), capture.funcs(), cons, False, cuts, True,
                      scenario=scenario)
    cap.load_input(words)
    t0 = time.time()
    try:
        cap.run(cap.start, 0x7ffffff0, 3_000_000_000)
        outcome = 'returned'
    except emu.Halt:
        outcome = 'halt %d' % cap.x[10]
        cap.stop_inflight('halt')
    except emu.Fault as e:
        outcome = 'fault: %s' % e
        cap.stop_inflight('fault: %s' % e)
    cutf = sum(k for (name, ok), k in cap.cutres.items() if not ok)
    visits = sorted('%s %d' % (name, k) for (name, ok), k in cap.cutres.items() if ok)
    return scenario, outcome, cap.cres, cutf, cap.cutfail, visits, cap.errs, time.time() - t0


def main():
    a = sys.argv[1:]
    words_p, scen, mutate, jobs = a[0], [], [], 1
    i = 1
    while i < len(a):
        if a[i] == '--mutate':
            mutate.append(a[i + 1]); i += 2
        elif a[i] == '--jobs':
            jobs = int(a[i + 1]); i += 2
        else:
            scen.append(a[i]); i += 1
    d = open(words_p, 'rb').read()
    words = list(struct.unpack('<%dQ' % (len(d) // 8), d))
    print('wk2_open.py %s' % ' '.join(sys.argv[1:]), flush=True)
    work = [(words, s, mutate) for s in scen]
    if jobs > 1:
        import multiprocessing
        with multiprocessing.Pool(jobs) as pool:
            res = pool.map(run, work, chunksize=1)
    else:
        res = [run(w) for w in work]
    bad = 0
    for scenario, outcome, cres, cutf, cutfail, visits, errs, wall in res:
        r = cres.get('OpenC', {})
        print('scenario %s: %s, %.0fs; OpenC %s; cut failures %d' % (scenario, outcome, wall,
              {k: r.get(k) for k in ('calls', 'pre_fail', 'fail', 'inflight', 'conv')}, cutf), flush=True)
        for m in r.get('first', [])[:5]:
            print('  ' + str(m))
        for name, msg in cutfail[:10]:
            print('  cut %s FAILED: %s' % (name, msg))
        for e in errs[:5]:
            print('  ERROR ' + e)
        print('  visits: ' + ', '.join(visits))
        bad += cutf + r.get('fail', 0) + r.get('pre_fail', 0) + len(errs)
        if not r.get('calls') and not r.get('inflight'):
            print('  no OpenC call checked')
            bad += 1
    print('summary: %d scenarios, %d failures' % (len(res), bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
