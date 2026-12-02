# `E::mul` (`EMulC`, planned): a leaf with a Python reference (Karatsuba over `clmul`, as `Model.eMul`) and the
# Model route (`Rv64mc.Model.eMul` evaluated by Lean on the captured arguments).
from contracts.common import Contract, MUT

M64 = (1 << 64) - 1


def clmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def reduce(v):
    """A 128-bit carry-less value modulo `x^64 + x^4 + x^3 + x + 1`."""
    for i in range(127, 63, -1):
        if v >> i & 1:
            v ^= (1 << i) ^ (0b11011 << (i - 64))
    return v


def e_mul(a0, a1, b0, b1):
    p0, p1 = clmul(a0, b0), clmul(a1, b1)
    mid = clmul(a0 ^ a1, b0 ^ b1) ^ p0 ^ p1
    return reduce(p0 ^ p1), reduce(mid ^ ((p1 << 1) & ((1 << 128) - 1)))


class EMulC(Contract):
    """`<E as Mul>::mul(a, b)`: `a = (a0, a1)`, `b = (a2, a3)`, the product's limbs in `(a0, a1)`; writes its stack
    only; no stop. Mutation `emul-swap` swaps the Python reference's limbs, `model-perturb` adds one to the Lean
    side's first limb."""
    name = 'EMulC'
    modules = ('Verifier.Field.E.AsMul.Mul',)

    def post(self, c, r):
        want = e_mul(*c.regs[10:14])
        if 'emul-swap' in MUT:
            want = want[::-1]
        return None if (r[10], r[11]) == want else 'product differs'

    model_imports = ('Rv64mc.Model.Field',)
    MODEL_SRC = '''open Rv64mc.Model in
def f : List Nat → String
  | [a0, a1, b0, b1] =>
    let r := eMul (BitVec.ofNat 64 a0, BitVec.ofNat 64 a1) (BitVec.ofNat 64 b0, BitVec.ofNat 64 b1)
    s!"{r.1.toNat} {r.2.toNat}"
  | _ => "bad"'''

    @property
    def model_src(self):
        src = self.MODEL_SRC
        return src.replace('r.1.toNat}', 'r.1.toNat + 1}') if 'model-perturb' in MUT else src

    def model_args(self, c, r):
        return tuple(c.regs[10:14])

    def model_want(self, c, r):
        return '%d %d' % (r[10], r[11])
