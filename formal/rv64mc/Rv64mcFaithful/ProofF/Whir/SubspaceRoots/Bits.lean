/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Bits

  **`subspace_roots`' inlined product in the words the code computes**: `clmul(root, value)` inlined, its high word
  from the reversed operands' low product reversed (`Model.clmul`'s definition), shifted right by one and fused into
  the reduction's spill (`baseMul_rev`).

  ## Main definitions

  * `redH`: the reduction of a product from its low word and its reversed-high word

  ## Main results

  * `baseMul_rev`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Bits
import Rv64mc.Proof.Field.Reverse
import Rv64mc.Proof.Field.ClmulLow

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Rv64mc.Spec.Field LeanVM.Parameters Lprog Lprog.RiscV

/-- **A product's reduction, as `subspace_roots` computes it**, from the low word `l` and the reversed-operand
product `H` (the high word is `H >>> 1`). -/
def redH (l H : Word) : Word :=
  let w := (H >>> 62 ^^^ H >>> 61) ^^^ H >>> 1
  l ^^^ w ^^^ w <<< 1 ^^^ w <<< 3 ^^^ w <<< 4

/-- **`Model.baseMul` through `redH`.** -/
theorem baseMul_rev (a b : Word) :
    Model.baseMul a b = redH (Model.clmulLow a b) (Model.clmulLow a.reverse b.reverse).reverse := by
  rw [Rv64mc.ProofF.Whir.SubspaceAt.baseMul_redW]
  simp only [Model.clmul, lo128_join, hi128_join, Rv64mc.ProofF.Whir.SubspaceAt.redW, redH,
    ← BitVec.shiftRight_add]

/-- **The byte swap of the root's reversal**, as `subspace_roots` computes it: the third byte from the top by a
zero-extension, a right shift and a sign-extension. -/
def bswapR (x : BitVec 64) : BitVec 64 :=
  x <<< 56 ||| (x &&& 0xff00#64) <<< 40 ||| ((x &&& 0xff0000#64) <<< 24 |||
    (UnOp.sext .b4).eval ((UnOp.zext .b4).eval x >>> 24) <<< 32) |||
    ((UnOp.sext .b4).eval ((UnOp.zext .b4).eval (x >>> 8) >>> 24) <<< 24 ||| x >>> 24 &&& 0xff0000#64 |||
      (x >>> 40 &&& 0xff00#64 ||| x >>> 56))

/-- A byte extracted by `zext`, `>>> 24` has its sign bit clear. -/
theorem msb_byte (y : BitVec 64) : (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 y) >>> 24)).msb
    = false := by
  rw [BitVec.msb_eq_getLsbD_last]
  simp

set_option maxHeartbeats 1000000 in
-- 64 bits, each through four stages
/-- **The root's reversal network reverses the bits.** -/
theorem reverse_netR (x : BitVec 64) :
    swapBits 1 0x5555555555555555#64 (swapBits 2 0x3333333333333333#64
      (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswapR x))) = x.reverse := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  interval_cases i <;> simp [swapBits, bswapR, UnOp.eval, Width.bits,
    BitVec.getElem_signExtend, BitVec.getElem_setWidth, msb_byte]

end Rv64mc.ProofF.Whir.SubspaceRoots
