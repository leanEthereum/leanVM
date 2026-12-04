# Constructed states for track E's `MainC` and `WalkC` twins (wave E0), where the capture's real runs cannot go: a
# halt in `walk` (no input of the corpus makes `walk` panic or run out of heap), a wrong verdict. Each case is a state
# the statement must accept or must refuse; a mutation (`--mutate NAME`, `contracts/main.py`'s and
# `contracts/walk.py`'s `MUT`) that weakens or breaks the statement makes some case fail.
#
#   python3 -I fuzz_walk.py [--mutate NAME ...] [--random N --seed S]
#
# `--random N`: N random states of `MainStopC` and `MainPostC` against a direct reading of the Lean definitions.
# Standard library only.
import sys, os, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from contracts.common import MUT
from contracts import main as cm, walk as cw

VB = cm.VERIFY_BOUND


def main_cases():
    """`(name, check, must)`: `check()` is the twin's verdict (None: accepted), `must` 'accept' or 'refuse'."""
    pc = cm.post_c

    def sc(*a):
        return None if cm.stop_c(*a) else 'no disjunct of MainStopC holds'
    return [
        ('MainPostC: accept, MainAcc', lambda: pc(0, True), 'accept'),
        ('MainPostC: reject, not MainAcc', lambda: pc(1, False), 'accept'),
        ('MainPostC: reject although MainAcc (the iff\'s second direction)', lambda: pc(1, True), 'refuse'),
        ('MainPostC: accept without MainAcc', lambda: pc(0, False), 'refuse'),
        ('MainPostC: a0 = 3', lambda: pc(3, True), 'refuse'),
        ('MainStopC: InputStop', lambda: sc(2, False, True, False, None, None), 'accept'),
        ('MainStopC: HeapStop at decodeP', lambda: sc(2, True, False, True, None, None), 'accept'),
        ('MainStopC: WalkStopAt by walkFail', lambda: sc(2, True, True, True, True, 10), 'accept'),
        ('MainStopC: WalkStopAt by verifyBound < walkP', lambda: sc(2, True, True, True, False, VB + 1), 'accept'),
        ('MainStopC: walkP = verifyBound is not a stop', lambda: sc(2, True, True, True, False, VB), 'refuse'),
        ('MainStopC: Bytecode::new refuses, no walk', lambda: sc(2, True, True, False, None, None), 'refuse'),
        ('MainStopC: a0 = 1 is not a stop', lambda: sc(1, False, True, False, None, None), 'refuse'),
    ]


def walk_cases():
    """The pure parts of the walk twin: `seqP`, the stop's `Room` arithmetic, `walkFail`'s disjunction."""
    sp = cw.seq_p
    return [
        ('seqP [] = 0', lambda: None if sp([]) == 0 else 'seqP [] %d' % sp([]), 'accept'),
        ('seqP drift under a later peak', lambda: None if sp([(5, 3), (4, 4)]) == 7 else 'seqP %d' %
         sp([(5, 3), (4, 4)]), 'accept'),
        ('seqP <= sum of peaks', lambda: None if sp([(5, 3), (4, 0), (9, 1)]) <= 18 else 'over', 'accept'),
        ('Room at the top', lambda: None if cw.room(cw.TOP - 16 - 100, 100) else 'no room', 'accept'),
        ('no Room one byte over', lambda: None if not cw.room(cw.TOP - 16 - 99, 100) else 'room', 'accept'),
    ]


def run(cases):
    bad = 0
    for name, f, must in cases:
        r = f()
        ok = (r is None) == (must == 'accept')
        bad += not ok
        print('%s %s: must %s, twin %s' % ('ok  ' if ok else 'FAIL', name, must, 'accepts' if r is None else
                                           'refuses (%s)' % r))
    return bad


def random_states(n, rng):
    """Random halts and returns against the Lean definitions read directly: `MainPostC` is `a0 ∈ {0, 1} ∧
    (a0 = 0 ↔ MainAcc)`; `MainStopC` is `a0 = 2 ∧ (¬ decodes ∨ ¬ Room ∨ (decodes ∧ new ∧ (walkFail ∨ VB < walkP)))`
    with `Room` and `decodes` as given."""
    bad = 0
    for _ in range(n):
        a0, acc = rng.choice([0, 1, 2]), rng.random() < 0.5
        want = a0 in (0, 1) and (a0 == 0) == acc
        if (cm.post_c(a0, acc) is None) != want:
            bad += 1
        dec, rm, new = rng.random() < 0.7, rng.random() < 0.9, rng.random() < 0.7
        fail, wp = (rng.random() < 0.3, rng.choice([1, VB - 1, VB, VB + 1, 2 * VB])) if new else (None, None)
        want = a0 == 2 and (not dec or not rm or (new and (fail or VB < wp)))
        if (cm.stop_c(a0, dec, rm, new, fail, wp) is not None) != want:
            bad += 1
    print('random: %d states, %d disagree with the Lean definitions' % (2 * n, bad))
    return bad


def main():
    a = sys.argv[1:]
    n, seed = 0, 0
    i = 0
    while i < len(a):
        if a[i] == '--mutate':
            MUT.add(a[i + 1]); i += 1
        elif a[i] == '--random':
            n = int(a[i + 1]); i += 1
        elif a[i] == '--seed':
            seed = int(a[i + 1]); i += 1
        i += 1
    print('fuzz_walk.py %s' % ' '.join(sys.argv[1:]))
    bad = run(main_cases()) + run(walk_cases())
    if n:
        bad += random_states(n, random.Random(seed))
    print('summary: %d failures' % bad)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
