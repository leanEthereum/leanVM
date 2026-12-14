/-
  LeanVM.Guest.B1.KeccakGkr.RecIn

  A word in a region, and the offsets of a round record the pack rounds' loops read and write.
-/

module

public import Statement.Field
import Mathlib.Data.Nat.Notation

/-!
# Words in a region

`InR R p k`: the word at `p·g^k` lies in the region `R`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The word at `p·g^k` lies in the region `R`. -/
def InR (R : ℕ → Prop) (p : E) (k : ℕ) : Prop :=
  ∃ i, p.limb 0 * Parameters.addressOfIndex k = Parameters.addressOfIndex i ∧ R i

end
end LeanVM.Guest.B1.VerifySub
