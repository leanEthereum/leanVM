# Wave K1's drops (`ProofF/Drop/DropGlueClaimDefs.lean`, `ProofF/Drop/DropGlueVecPairsDefs.lean`):
# `drop<keccak::Claim>` and `drop<Vec<(Vec<E>, Vec<E>)>>`, shape `consume`, `D = 0`, no stop. `Pre` reads the
# representation from memory (`Shared/Repr/Keccak.lean`: `KeccakClaimAtH`, `EVecPairsAtH`): each `Vec` header's
# `len <= cap`, `ptr + sz * cap < 2^64`, its buffer the block `(ptr, alignSize(sz * cap))` when `cap != 0`; the blocks
# distinct, each in use at entry with that size (`own`, a subset of the live set by `HeapPre`); the header 8-aligned,
# on the caller's stack or inside a block in use that is not one of them (`HdrAtN`). The post: exactly those blocks
# freed (capture's `consume` check), nothing allocated, the header's words kept. `MUT`: `drops-own-short` drops the
# last block from `own` (must fail `consume`).
from contracts.common import Contract, STACKLIM, STACKTOP, MUT
from llff import align_size

M64 = (1 << 64) - 1


def vec_blocks(e, a, sz):
    """A `Vec`'s header at `a`: (cap, ptr, len, blocks) or a failure string."""
    cap, ptr, ln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
    if ln > cap:
        return 'len > cap at %x' % a
    if ptr + sz * cap >= 1 << 64:
        return 'ptr + sz cap overflows at %x' % a
    return cap, ptr, ln, ([] if cap == 0 else [(ptr, align_size(sz * cap))])


def hdr_ok(c, a, n, bs):
    if a % 8:
        return False
    if c.sp <= a and a + n <= STACKTOP:
        return True
    for b, (s, q) in c.cap.live.items():
        if (b, s) not in bs and b <= a and a + n <= b + s:
            return True
    return False


def blocks_ok(c, bs):
    if len(set(bs)) != len(bs):
        return 'blocks not distinct'
    for b, s in bs:
        lv = c.cap.live.get(b)
        if lv is None or lv[0] != s:
            return 'block %x+%d not in use' % (b, s)
    return None


class DropBase(Contract):
    shape = 'consume'
    N = 0

    def blocks(self, c):
        raise NotImplementedError

    def pre(self, c):
        bs = self.blocks(c)
        if isinstance(bs, str):
            return bs
        e = blocks_ok(c, bs)
        if e:
            return e
        if not hdr_ok(c, c.regs[10], self.N, bs):
            return 'HdrAtN'
        return None

    def snap(self, c):
        bs = self.blocks(c)
        return bs, [c.emu.peek(c.regs[10] + o) for o in range(0, self.N, 8)]

    def own(self, c):
        bs = list(c.data[0]) if c.data else self.blocks(c)
        if 'drops-own-short' in MUT and bs:
            bs = bs[:-1]
        return bs

    def post(self, c, r):
        if [c.emu.peek(c.regs[10] + o) for o in range(0, self.N, 8)] != c.data[1]:
            return 'the header changed'
        return None


class ClaimDropC(DropBase):
    """`drop<keccak::Claim>`: the three `Vec<E>`s' buffers (`mu` at 0, `point` at 24, `weights` at 48)."""
    name = 'ClaimDropC'
    modules = ('Core.Ptr.DropGlueClaim',)
    N = 88

    def blocks(self, c):
        a, bs = c.regs[10], []
        for o in (0, 24, 48):
            v = vec_blocks(c.emu, a + o, 16)
            if isinstance(v, str):
                return v
            bs += v[3]
        return bs


class VecPairsDropC(DropBase):
    """`drop<Vec<(Vec<E>, Vec<E>)>>`: each pair's `f0` then `f1` buffer, then the outer buffer (48-byte elements)."""
    name = 'VecPairsDropC'
    modules = ('Core.Ptr.DropGlueVecTVecEVecEE',)
    N = 24

    def blocks(self, c):
        v = vec_blocks(c.emu, c.regs[10], 48)
        if isinstance(v, str):
            return v
        cap, ptr, ln, buf = v
        bs = []
        for k in range(ln):
            for o in (0, 24):
                w = vec_blocks(c.emu, ptr + 48 * k + o, 16)
                if isinstance(w, str):
                    return w
                bs += w[3]
        return bs + buf


CONTRACTS = {'k1drops': [ClaimDropC(), VecPairsDropC()]}
