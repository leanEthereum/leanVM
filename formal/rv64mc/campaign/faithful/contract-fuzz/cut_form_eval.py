# The cut predicates of `Form::evaluate` (`Rv64mcFaithful/ProofF/Layout/FormEval/Cut.lean`) checked at their
# program counters (`WFcommon.md` 5): runs the faithful image's `Form::evaluate` alone under `emu_fast.FastEmu` from
# random forms and columns, and at each label checks the Python transcription of its cut:
#
#   HT (label 69), HM (82), H61 (61), HX (812), and `MulBlock` (85 to 810): at 85 its hypotheses (the value in
#   (x15, x16), the column element at `colptr + 16 x14`, both its words `Rd`: in a window, 8-aligned, outside the
#   stack below `top`), at 810 its conclusion (`Model.eMul`'s limbs, `x12 - 1`, `x11 + 8`, `sp` kept, every frame
#   slot but `0x48..0xa0` and `0xd8` kept, no write outside the stack below `top`).
#
# `adversarial`: a column placed in the frame (the review's R1-1 state), which `MulBlock`'s `Rd` must now exclude:
# such a call is counted as "excluded" when the hypotheses fail at 85, and as a failure if they hold and the
# conclusion fails. Standard library only.
#
#   python3 -I cut_form_eval.py ELF N SEED [mulblock-no-rd]
import sys, os, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, emu_fast
from contracts.field import e_mul

ELF, N, SEED = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
MUT = sys.argv[4] if len(sys.argv) > 4 else ''   # `mulblock-no-rd`: `MulBlock` as first stated (review R1-1)
BASE = 0x8000bd28
SP, STACKLIM, RET = 0xbfff0000, 0xb0000000, 0x80000000
M64 = (1 << 64) - 1
rng = random.Random(SEED)
E = emu_fast.FastEmu(ELF)
stats = {}


def bump(k):
    stats[k] = stats.get(k, 0) + 1


ADV = [False]


def fail(*a):
    if ADV[0]:
        bump('adversarial: cut not met')     # the column in the frame: `ColAt`'s `Rd` excludes the call
        return
    print('FAIL', *a)
    bump('FAIL')


def lab(n):
    return BASE + 4 * n


def in_window(a, w):
    return (0x10000000 <= a and a + w <= 0x78000000) or (0xa0000000 <= a and a + w <= 0xc0000000)


def rd(a):
    """`Rd env top a`: in a window, 8-aligned, outside the stack below `top`."""
    return in_window(a, 8) and a % 8 == 0 and not (STACKLIM <= a < SP)


def e_add(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1])


SAVE = [1, 8, 9] + list(range(18, 28))


def case(adversarial):
    ADV[0] = adversarial
    E.reset()
    top = SP
    sp = top - 0x150
    n = rng.choice([0, 1, 3, 8])
    if adversarial and n:
        cp = sp + rng.choice([0x88, 0x90, 0x98])          # a column in the product's spill slots
    else:
        cp = rng.choice([0x30000000, top + 0x800])
    cols = [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(n)]
    for k, c in enumerate(cols):
        E.poke(cp + 16 * k, c[0]); E.poke(cp + 16 * k + 8, c[1])
    nt = rng.choice([0, 1, 2, 4])
    tb = 0x20100000
    terms, a = [], tb + 40 * nt
    for k in range(nt):
        mono = [rng.randrange(0, n + (1 if rng.random() < 0.15 else 0) or 1) for _ in range(rng.choice([0, 1, 2, 3]))]
        coef = (rng.getrandbits(64), rng.getrandbits(64))
        t = tb + 40 * k
        E.poke(t, len(mono)); E.poke(t + 8, a if mono else 8); E.poke(t + 16, len(mono))
        E.poke(t + 24, coef[0]); E.poke(t + 32, coef[1])
        for j, i in enumerate(mono):
            E.poke(a + 8 * j, i)
        a += 8 * max(len(mono), 2)
        terms.append((mono, coef))
    hdr = top + 64
    E.poke(hdr, nt); E.poke(hdr + 8, tb if nt else 8); E.poke(hdr + 16, nt)
    fail_m = any(i >= n for mono, _ in terms for i in mono)
    col = lambda i: cols[i] if i < n else (0, 0)

    def tval(mono, coef, j):
        v = coef
        for i in mono[:j]:
            v = e_mul(*v, *col(i))
        return v

    def acc(k):
        s = (0, 0)
        for mono, coef in terms[:k]:
            s = e_add(s, tval(mono, coef, len(mono)))
        return s

    regs = [rng.getrandbits(64) for _ in range(32)]
    regs[0], regs[1], regs[2] = 0, RET, top
    regs[10], regs[11], regs[12] = hdr, cp, n
    entry = list(regs)
    st = {'k': None, 'j': 0, 'mb': None}
    x = E.x

    def saves_ok():
        return all(E.peek(top - 8 * (q + 1)) == entry[r] for q, r in enumerate(SAVE))

    def h69(e):
        k = x[14]
        st['k'], st['j'] = k, 0
        a_ = acc(k)
        if not (x[2] == sp and k < nt and (x[13], x[11]) == a_ and saves_ok()):
            fail('HT', k)
        bump('HT')

    def h82(e):
        k, j = st['k'], st['j']
        mono, coef = terms[k]
        if not (x[2] == sp and x[12] == len(mono) - j and (x[15], x[16]) == tval(mono, coef, j)
                and x[11] == (E.peek(tb + 40 * k + 8) + 8 * j) & M64 and E.peek(sp + 0x10) == k
                and (E.peek(sp + 0x18), E.peek(sp + 0x20)) == acc(k) and saves_ok()):
            fail('HM', k, j)
        bump('HM')

    def h85(e):
        addr = (E.peek(sp + 0x38) + (x[14] << 4)) & M64
        hyp = (MUT == 'mulblock-no-rd' or (rd(addr) and rd(addr + 8))) and in_window(addr, 16) and x[2] == sp
        st['mb'] = (hyp, (x[15], x[16]), (E.peek(addr), E.peek(addr + 8)), x[12], x[11], list(x),
                    {o: E.peek(sp + o) for o in range(0, 0x150, 8)}, set(E.written))
        if not hyp:
            bump('MulBlock excluded (Rd fails)')

    def h810(e):
        hyp, v, el, x12, x11, _, slots, w0 = st['mb']
        st['j'] += 1
        if not hyp:
            return
        ok = (x[15], x[16]) == e_mul(*v, *el) and x[12] == (x12 - 1) & M64 and x[11] == (x11 + 8) & M64 \
            and x[2] == sp
        ok = ok and all(E.peek(sp + o) == slots[o] for o in slots if (o < 0x48 or o >= 0xa8) and o != 0xd8)
        ok = ok and all(STACKLIM <= w < top for w in E.written - w0)
        if not ok:
            ADV[0] = False
            fail('MulBlock conclusion with its hypotheses met')
        bump('MulBlock')

    def h61(e):
        k = st['k']
        mono, coef = terms[k]
        if not (x[2] == sp and (x[15], x[16]) == tval(mono, coef, len(mono)) and E.peek(sp + 0x10) == k
                and (E.peek(sp + 0x18), E.peek(sp + 0x20)) == acc(k) and saves_ok()):
            fail('H61', k)
        bump('H61')

    def h812(e):
        if not (x[2] == sp and (x[13], x[11]) == acc(nt) and not fail_m and saves_ok()):
            fail('HX', nt, fail_m)
        bump('HX' + (' (empty form)' if nt == 0 else ''))

    E.hooks = {lab(69): h69, lab(82): h82, lab(85): h85, lab(810): h810, lab(61): h61, lab(812): h812}
    E.x[:] = regs
    E.written = set()
    try:
        E.run(BASE, RET)
        r = 'ret'
    except emu.Halt:
        r = 'halt%d' % E.x[10]
    except emu.Fault as ex:
        r = 'fault'
    if r == 'halt2':
        if not fail_m and not adversarial:
            fail('stop without FormFail')
        bump('stop')
    elif r != 'ret':
        bump('other ' + r)
    else:
        bump('ret')


for c in range(N):
    case(c % 4 == 3)
print('cut_form_eval n=%d seed=%d: %s' % (N, SEED, ' '.join('%s=%d' % kv for kv in sorted(stats.items()))))
