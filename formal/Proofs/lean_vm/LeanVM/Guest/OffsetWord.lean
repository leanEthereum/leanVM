module

public import LeanVM.Core.Offset
public import LeanVM.Parameters.Field

/-!
# The words of `SET` immediates

`OffsetInstruction.immediateWord` at the immediates the guest's code sets: a 64-bit word in the
first limb, `0` and `1`.
-/

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Parameters

@[expose] public section

/-- An immediate whose first limb is the word of `a` and whose other limbs are zero is `a`. -/
theorem imm_of_ofBits {k : ℕ} {a : K} (h : K.ofBits k = a) :
    OffsetInstruction.immediateWord k 0 0 = ofK a := by
  rw [OffsetInstruction.immediateWord, h, ofK_eq_ofLimbs]
  rfl

/-- The immediate `0` is `0`. -/
theorem imm_zero : OffsetInstruction.immediateWord 0 0 0 = 0 := by
  rw [OffsetInstruction.immediateWord]
  exact (ofLimbs_eq_zero_iff _).mpr rfl

/-- The immediate `1` is `1`. -/
theorem imm_one : OffsetInstruction.immediateWord 1 0 0 = 1 :=
  (imm_of_ofBits K.ofBits_one).trans ofK_one

end

end LeanVM.Guest
