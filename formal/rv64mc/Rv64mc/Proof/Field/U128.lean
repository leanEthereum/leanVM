/-
  Rv64mc.Proof.Field.U128

  A `u128` and its two words (`Spec.Field.lo128`, `hi128`): the words of a concatenation, of a XOR and of a shift by
  one, as the code computes them a word at a time.
-/

import Rv64mc.Spec.Field.Basic

namespace Rv64mc.Spec.Field

/-- The low word of `(h as u128) << 64 | l as u128`, as `Model.clmul` builds it. -/
theorem lo128_join (h l : BitVec 64) : lo128 (h.setWidth 128 <<< 64 ||| l.setWidth 128) = l := by
  unfold lo128; ext i hi; simp

/-- The high word of `(h as u128) << 64 | l as u128`. -/
theorem hi128_join (h l : BitVec 64) : hi128 (h.setWidth 128 <<< 64 ||| l.setWidth 128) = h := by
  unfold hi128; ext i hi
  simp [show 64 + i < 128 by omega, show i < 128 by omega, BitVec.getLsbD_eq_getElem hi]

end Rv64mc.Spec.Field
