# Wave F2's frozen contracts (`Shared/Contracts/Field.lean`: `KInvC`, `ESumChainC`) for the capture fuzzer, with
# `f1model.py` as the reference. `ESumChainC`'s `Chain` at `a0`: two `Option<IntoIter<E>>` of 32 bytes (`buf`, `ptr`,
# `cap`, `end`), `None` where `buf = 0`; each `Some` owns its buffer's block `(buf, alignSize(16 cap))` where
# `cap != 0`, its `ptr` 8-aligned only where elements are left (the F2 review's R1-1). Mutations: `f2-kinv` squares the reference's `kinv` once more; `f2-esum-own` owns only the first
# buffer.
from contracts.common import Contract, MUT, STACKTOP
from llff import align_size
import f1model as fm


class KInvC(Contract):
    name = 'KInvC'
    modules = ('Verifier.Field.K.Inv',)

    def post(self, c, r):
        a = c.regs[10]
        want = fm.kinv(a)
        if 'f2-kinv' in MUT:
            want = fm.ksquare(want)
        return None if r[10] == want else 'inverse differs'


class ESumChainC(Contract):
    name = 'ESumChainC'
    modules = ('Verifier.Field.E.SumChainIntoIterEIntoIterE',)
    shape = 'consume'

    def halves(self, c):
        a = c.regs[10]
        out = []
        for h in (a, a + 32):
            buf, ptr, cap, end = (c.emu.peek(h + 8 * k) for k in range(4))
            out.append((buf, ptr, cap, end))
        return out

    def pre(self, c):
        a = c.regs[10]
        if a % 8:
            return 'chain not 8-aligned'
        blocks = self.own(c)
        on_stack = c.sp <= a and a + 64 <= STACKTOP
        in_block = any(p <= a and a + 64 <= p + s and (p, s) not in blocks for p, (s, _) in c.cap.live.items())
        if not (on_stack or in_block):
            return 'chain neither on the caller stack nor in a block in use it does not own'
        for buf, ptr, cap, end in self.halves(c):
            if buf == 0:
                continue
            if end < ptr or (end - ptr) % 16 or not (buf <= ptr and end <= buf + 16 * cap):
                return 'IntoIter shape'
            if end > ptr and ptr % 8:
                return 'IntoIter with elements left not 8-aligned'
            if cap and c.cap.live.get(buf, (None,))[0] != align_size(16 * cap):
                return 'buffer not a block in use of its size'
        if len(set(blocks)) != len(blocks):
            return 'buffers not distinct'
        return None

    def own(self, c):
        bs = [(buf, align_size(16 * cap)) for buf, _, cap, _ in self.halves(c) if buf and cap]
        return bs[:1] if 'f2-esum-own' in MUT else bs

    def snap(self, c):
        es = []
        for buf, ptr, cap, end in self.halves(c):
            if buf:
                es += [(c.emu.peek(q), c.emu.peek(q + 8)) for q in range(ptr, end, 16)]
        return es

    def post(self, c, r):
        return None if (r[10], r[11]) == fm.esum(c.data) else 'sum differs'


ALL = {'kinv': [KInvC()], 'esum_chain': [ESumChainC()]}
