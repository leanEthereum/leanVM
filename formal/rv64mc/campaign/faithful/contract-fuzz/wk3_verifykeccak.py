# Unit-constructed states for `verify_keccak` (`VerifyKeccakC`, `contracts/k3.py`), wave K3: the paths the fixtures
# never reach, and adversarial slot placement. A fixture runs under `capture.py`'s `Cap` up to `verify_keccak`'s
# call; there, before the contract's `Pre` and snapshot are taken, the state is changed as the scenario says, and
# the call runs on under the contract. Each change keeps `VkPre` (checked at the call) unless it says otherwise.
#
#   python3 -I wk3_verifykeccak.py WORDS SCENARIO... [--mutate NAME] [--jobs J]
#
# Scenarios (joined with `+`):
#   short:N    the proof's stream ends `N` scalars after the transcript's offset: an `Err` at the callee or inlined
#              read that runs out (`grind_check`, the committed value, a layer, an `open`, the word, `sumcheck`,
#              `next_scalars`)
#   ground     the sponge holds a ground challenge with a scalar left: `grind_check` panics (`vkFail`, the stop)
#   unchecked  the transcript's `checked` flag cleared: every check skipped (`whenChecked`)
#   ls:K       `log_steps = K` (`require`'s `Err` where `K` is not the instance's length or below 4)
#   slot:K     the result slot moved to the `K`-th 8-aligned place of the caller's stack above the entry `sp` that is
#              apart from the transcript, the proof, `instance` and `output` (random-state placement)
#   slotnext   the result slot moved to just after the transcript's 360 bytes (adjacent, apart)
#   full:S     the heap's top hole cut to `S` bytes, a block in use (a filler) from there to the heap's top: `τ` is
#              the top, so no `Room` for `vkP`, and an allocation fails (the stop's `¬ Room`)
#
# `absorb`'s panic (`vkFail`) is not reachable from `VkPre`: `grind_check`'s bits are `grinding_bits(1 + 5) = 0`, so
# it neither absorbs nor sets the ground, and the segment's `sample` consumes any ground the entry state holds; after
# it the transcript calls follow the Rust's fixed order, which never absorbs on a ground sponge. A `ground` entry is
# run as such a state (`Err`, the ground taken as the segment's challenge).
import sys, os, struct, time, bisect
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import capture, emu
from contracts.common import MUT, TOP

VK = 'Verifier.Keccak.VerifyKeccak'
STOP = 0xc0000000


class ScenarioCap(capture.Cap):
    def __init__(self, *a, scenario='', **k):
        super().__init__(*a, **k)
        self.scenario, self.done = scenario, False
        self.op = self.mods.index(VK)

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
            elif part == 'unchecked':
                b = self.rb(tr + 352)
                self.store(tr + 352, 1, b & ~1, track=False)
            elif part.startswith('ls:'):
                x[12] = int(part[3:])
            elif part.startswith('slot:') or part == 'slotnext':
                sp = x[2]
                bad = [(tr, 360), (q, 48), (x[14], 16 * x[15]), (x[16], 400)]
                ok = lambda a: all(a + 88 <= b or b + n <= a for b, n in bad if n)
                if part == 'slotnext':
                    a = tr + 360
                else:
                    cands = [a for a in range((sp + 7) // 8 * 8, STOP - 88, 8) if ok(a)]
                    a = cands[int(part[5:]) % len(cands)]
                if not ok(a):
                    raise SystemExit('slotnext overlaps')
                x[10] = a
            elif part.startswith('full:'):
                S = int(part[5:])
                a, n = self.holes[-1]
                if a + n != TOP or n < S + 16:
                    raise SystemExit('full: no top hole')
                self.store(a, 8, S, track=False)
                fb, q = a + S, self.seq
                self.seq += 1
                self.live[fb] = (TOP - fb, q)
                self.order[q] = fb
                bisect.insort(self.starts, fb)
                self.used += TOP - fb
                self.store(self.alloc, 8, self.used, track=False)
                self.holes[-1] = (a, S)
                self.hi = TOP
            else:
                raise SystemExit('scenario? ' + part)


def run(args):
    words, scenario, mutate = args
    MUT.clear()
    MUT.update(mutate)
    cons = list(capture.CONTRACTS['k3'])
    cuts = [k for k in capture.CUTS if k.startswith('vk-')]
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
    from contracts import k3
    outcome = '%s; reference %s' % (outcome, k3.SEEN[-1] if k3.SEEN else '-')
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
    print('wk3_verifykeccak.py %s' % ' '.join(sys.argv[1:]), flush=True)
    work = [(words, s, mutate) for s in scen]
    if jobs > 1:
        import multiprocessing
        with multiprocessing.Pool(jobs) as pool:
            res = pool.map(run, work, chunksize=1)
    else:
        res = [run(w) for w in work]
    bad = 0
    for scenario, outcome, cres, cutf, cutfail, visits, errs, wall in res:
        r = cres.get('VerifyKeccakC', {})
        print('scenario %s: %s, %.0fs; VerifyKeccakC %s; cut failures %d' % (scenario, outcome, wall,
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
            print('  no VerifyKeccakC call checked')
            bad += 1
    print('summary: %d scenarios, %d failures' % (len(res), bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
