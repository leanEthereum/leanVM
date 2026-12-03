# Unit-constructed states for `verify_keccak` (`VerifyKeccakC`, `contracts/k3.py`), wave K3: the paths the fixtures
# never reach, and adversarial slot placement. A fixture runs under `capture.py`'s `Cap` up to `verify_keccak`'s
# call; there, before the contract's `Pre` and snapshot are taken, the state is changed as the scenario says, and
# the call runs on under the contract. Each change keeps `VkPre` (checked at the call) unless it says otherwise.
#
#   python3 -I wk3_verifykeccak.py WORDS SCENARIO... [--mutate NAME] [--jobs J]
#
# Scenarios (joined with `+`):
#   short:N    the proof's stream ends `N` scalars after the transcript's offset: an `Err` at the callee or inlined
#              read that runs out (the committed value, a layer, an `open`, the word, `sumcheck`, `next_scalars`;
#              `grind_check` reads nothing at `grinding_bits(6) = 0` bits)
#   flip:N     the low limb of the stream's scalar `N` after the offset flipped in its lowest bit (on a checked
#              transcript: the word's check at 793 fails at the word's offset, the inputs' check at 1189 at a slice's)
#   ground     the sponge holds a ground challenge with a scalar left: it is taken as the segment's challenge, and the
#              run ends in an `Err` (`grind_check` does not panic at 0 bits)
#   unchecked  the transcript's `checked` flag cleared: every check skipped (`whenChecked`)
#   ls:K       `log_steps = K` alone (`require`'s `Err` where `K` is not the instance's length or below 4)
#   trunc:K    `log_steps = instance.len() = K` (at most the fixture's), the instance truncated in place
#   inst:K     `log_steps = instance.len() = K`, the instance rebuilt (its words repeated) at the first place on the
#              caller's stack apart from the transcript, the proof, the slot and `output`
#   stackio    `instance` and `output` copied to the caller's stack just after the slot (or just before it)
#              (for `inst:`, `stackio` and the moved slots, the caller's words overwritten are restored when
#              `verify_keccak` returns; a moved slot's result is first copied to the caller's)
#   slot:K     the result slot moved to the `K`-th 8-aligned place of the caller's stack above the entry `sp` that is
#              apart from the transcript, the proof, `instance` and `output` (random-state placement)
#   slotnext   the result slot moved to just after the transcript's 360 bytes (adjacent, apart)
#   full:S     the heap's top hole cut to `S` bytes, a block in use (a filler) from there to the heap's top: `τ` is
#              the top, so no `Room` for `vkP`, and an allocation fails (the stop's `¬ Room`)
#
# The cut predicates (`contracts/k3_cuts.py`, `vk-*`) are checked at every visit; each scenario prints the visits
# and the reference's stream offset at each stage of the run. `absorb`'s panic (`vkFail`) is not reachable from
# `VkPre` (`Fail.lean`'s `not_vkFail` at `depth = 12`): no scenario stops at it.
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
        self.saved = []  # the caller's words a scenario overwrote, restored when `verify_keccak` returns
        self.moved = None  # a moved slot `(caller's, moved)`: the result copied back on return, so the caller goes on

    def ret(self, pc):
        super().ret(pc)
        if (self.saved or self.moved) and not any(f.fi == self.op for f in self.stack):
            if self.moved:
                o, a = self.moved
                for i in range(11):
                    self.store(o + 8 * i, 8, self.peek(a + 8 * i), track=False)
                self.moved = None
            for a, w in self.saved:
                self.store(a, 8, w, track=False)
            self.saved = []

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
                self.moved = (x[10], a)
                self.saved += [(a + 8 * i, self.peek(a + 8 * i)) for i in range(11)]
                x[10] = a
            elif part.startswith('flip:'):
                n = self.peek(tr + 336) + int(part[5:])
                sptr = self.peek(q + 8)
                self.store(sptr + 16 * n, 8, self.peek(sptr + 16 * n) ^ 1, track=False)
            elif part.startswith('trunc:'):
                k = int(part[6:])
                if k > x[15]:
                    raise SystemExit('trunc: longer than the instance')
                x[12] = x[15] = k
            elif part.startswith('inst:') or part == 'stackio':
                k = int(part[5:]) if part != 'stackio' else x[15]
                old = [self.peek(x[14] + 8 * i) for i in range(2 * x[15])]
                vals = [old[i % len(old)] for i in range(2 * k)]
                outv = [self.peek(x[16] + 8 * i) for i in range(50)]
                sp, slot = x[2], x[10]
                need = 16 * k + (400 if part == 'stackio' else 0)
                bad = [(tr, 360), (q, 48), (slot, 88)] + ([] if part == 'stackio' else [(x[16], 400)])
                ok = lambda a: sp <= a and a + need <= STOP and all(a + need <= b or b + n <= a for b, n in bad)
                cands = [slot + 88, slot - need] if part == 'stackio' else \
                    [a for a in range((sp + 7) // 8 * 8, STOP - need, 8) if ok(a)][:1]
                cands = [a for a in cands if ok(a)]
                if not cands:
                    raise SystemExit('%s: no room on the caller\'s stack' % part)
                a = cands[0]
                self.saved += [(a + 8 * i, self.peek(a + 8 * i)) for i in range(need // 8)]
                for i, w in enumerate(vals):
                    self.store(a + 8 * i, 8, w, track=False)
                x[14], x[15], x[12] = a, k, k
                if part == 'stackio':
                    for i, w in enumerate(outv):
                        self.store(a + 16 * k + 8 * i, 8, w, track=False)
                    x[16] = a + 16 * k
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
    from contracts import k3_cuts
    outcome = '%s; reference %s; stage offsets %s' % (outcome, k3.SEEN[-1] if k3.SEEN else '-',
                                                       k3_cuts.OFFS[-1] if k3_cuts.OFFS else '-')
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
