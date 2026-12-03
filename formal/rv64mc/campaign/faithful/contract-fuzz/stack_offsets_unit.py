# Unit states for `StackOffsetsC` (`Shared/Contracts/Multilinear.lean`, `contracts/field_f3.py`): the negative control
# of the slot/slice apartness conjunct added to `StackOffsetsPre` after the F3 proof worker's counterexample. On a
# fresh image heap, the 32-byte result slot and the sizes slice in the caller's stack: overlapping (same address,
# `ns = [5]`; the slice starting at the slot's `log2` word, `ns = [5, 0]`, whose `log2` is 6, not 5), then apart. For
# each state it prints the contract's own `pre` (the fixed one) and `pre` without the new conjunct (the frozen one),
# runs the image's `stack_offsets`, and checks the contract's `post`. The overlapping states meet the frozen `Pre`,
# fail the post (the header stores overwrite the sizes) and are rejected by the fixed `Pre`; the apart state meets
# both and keeps its post.
#
#   python3 -I stack_offsets_unit.py HERE ELF
import sys
HERE = sys.argv[1]; ELF = sys.argv[2]
sys.path.insert(0, HERE)
import emu_fast
from contracts import field_f3
from contracts.common import BOT, TOP, ALLOC

SELF = ALLOC + 8
SP = 0xbffff000; RET = 0x80000000
F = 0x800133bc
E = emu_fast.FastEmu(ELF)
C = field_f3.StackOffsetsC()


class NoBlocks:
    def block_at(self, a):
        return None


class Unit:
    """What `StackOffsetsC.pre`/`post` read of a call: registers, `sp`, memory, the blocks in use (none)."""

    def __init__(self, regs):
        self.regs, self.sp, self.emu, self.cap, self.data = regs, regs[2], E, NoBlocks(), None

    def region(self, p, n):
        return 'caller stack' if self.sp <= p else 'other'


def frozen_pre(c):
    a, p, n = c.regs[10], c.regs[11], c.regs[12]
    return field_f3.first(field_f3.slot_h(c, a, 32), field_f3.usize_slice(c, p, n), field_f3.kept_h(c, p, 8 * n))


def case(label, slot, sl, ns):
    E.reset()
    E.poke(ALLOC, 0); E.poke(SELF, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
    E.poke(SELF + 8, BOT); E.poke(BOT, TOP - BOT); E.poke(BOT + 8, 0)
    for k, v in enumerate(ns):
        E.poke(sl + 8 * k, v)
    E.x = [0] * 32; E.x[2] = SP; E.x[10] = slot; E.x[11] = sl; E.x[12] = len(ns)
    c = Unit(list(E.x))
    old, new = frozen_pre(c), C.pre(c)
    c.data = C.snap(c)
    r = E.run(F, RET)
    post = C.post(c, r)
    print('%s: frozen Pre %s; fixed Pre %s; run %s; post %s' % (
        label, old or 'holds', new or 'holds', r, post or 'holds'))
    return old is None, new is None, post is None


slot = SP + 64
ok = case('overlap (same address)', slot, slot, [5]) == (True, False, False)
ok &= case('overlap (slice inside the slot)', slot, slot + 24, [5, 0]) == (True, False, False)
ok &= case('apart', slot, slot + 64, [5]) == (True, True, True)
print('summary: %s' % ('as expected' if ok else 'UNEXPECTED'))
sys.exit(0 if ok else 1)
