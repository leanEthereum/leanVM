/-
  LeanVM.Guest.B1.Bits.Templates

  The expansions of the guest's inline field-packing helpers as statement templates.
-/

module

public import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Tower

/-!
# The inline field-packing helpers

* `splitLimbsT w b` (`split_limbs(w)`): the hinted low limb `b`, the derived high limb `b + 3`;
  `holds_splitLimbsT`: it holds exactly when `w`'s top limb is zero and the limbs are its limbs
  (`split_iff`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- `split_limbs(w)`'s atoms from the value `b`: the hinted low limb `b`, `w + lo` at `b + 1`,
`Y_INV` at `b + 2`, the derived high limb `b + 3`, both asserted in `K`. -/
def splitLimbsT (w : V) (b : ℕ) : List Stmt :=
  [.atom (.hint (.limbs w [.n b])), .atom (.add (.n (b + 1)) w (.n b)),
    .atom (.const (.n (b + 2)) (word 1 0 1)), .atom (.mul (.n (b + 3)) (.n (b + 1)) (.n (b + 2))),
    .atom (.assertInK (.n b) (.n (b + 3)))]

/-- **`split_limbs`**: the block holds exactly when `w`'s top limb is zero and the hinted limb is
its low limb; the derived `.n (b + 3)` is then its `y` limb. -/
theorem holds_splitLimbsT (w : V) (b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (splitLimbsT w b) next kret ↔
      ((σ w).limb 2 = 0 ∧ σ (.n b) = ofK ((σ w).limb 0) ∧ σ (.n (b + 1)) = σ w + σ (.n b) ∧
        σ (.n (b + 2)) = word 1 0 1 ∧ σ (.n (b + 3)) = ofK ((σ w).limb 1)) ∧ next := by
  simp only [splitLimbsT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, true_and]
  constructor
  · rintro ⟨h1, h2, h3, ⟨hlo, hhi⟩, hn⟩
    rw [h3, h2, h1, word_y_inv] at hhi
    obtain ⟨hw, hl⟩ := (split_iff _ _).mp ⟨hlo, hhi⟩
    refine ⟨⟨hw, hl, h1, h2, ?_⟩, hn⟩
    rw [h3, h2, h1, hl, word_y_inv, split_hi hw]
  · rintro ⟨⟨hw, hl, h1, h2, h3⟩, hn⟩
    refine ⟨h1, h2, ?_, ⟨?_, ?_⟩, hn⟩
    · rw [h3, h2, h1, hl, word_y_inv, split_hi hw]
    · rw [hl]; exact ofK_isInK _
    · rw [h3]; exact ofK_isInK _

end
end LeanVM.Guest.B1
