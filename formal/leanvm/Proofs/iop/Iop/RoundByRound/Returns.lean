/-
  Iop.RoundByRound.Returns

  The values a verifier program may return, along some run.
-/

module

public import Spec.Iop.Sumcheck

/-!
# The values a program may return

`VerifierProgram.Returns p a`: `p` returns `a` along some run. A bound program returns only through a value of its first part (`returns_bind`), and a lifted option only its value (`returns_liftOption`).
-/

namespace Iop

open Common.Parameters

@[expose] public section

namespace VerifierProgram

variable {α β : Type}

/-- **`p` may return `a`**, along some run. -/
inductive Returns : VerifierProgram α → α → Prop where
  /-- A return. -/
  | ret (a : α) : Returns (ret a) a
  /-- After reading a scalar. -/
  | read {k : E → VerifierProgram α} {a : α} (x : E) : Returns (k x) a → Returns (read k) a
  /-- After sampling a challenge. -/
  | sample {k : E → VerifierProgram α} {a : α} (x : E) : Returns (k x) a → Returns (sample k) a
  /-- After a proof of work. -/
  | grind (bits : Nat) {k : VerifierProgram α} {a : α} : Returns k a → Returns (grind bits k) a
  /-- After a commitment. -/
  | commit (height width row : Nat) {k : VerifierProgram α} {a : α} : Returns k a →
      Returns (commit height width row k) a
  /-- After an opening. -/
  | query (i : Nat) (positions : List Nat) {k : List (List K) → VerifierProgram α} {a : α} (rows : List
      (List K)) :
      Returns (k rows) a → Returns (query i positions k) a

theorem returns_bind {p : VerifierProgram α} {f : α → VerifierProgram β} {b : β} (h : Returns (p >>=
    f) b) :
    ∃ a, Returns p a ∧ Returns (f a) b := by
  induction p with
  | ret a => exact ⟨a, .ret a, h⟩
  | fail => cases h
  | read k ih =>
    cases h with
    | read x h => obtain ⟨a, ha, hb⟩ := ih x h; exact ⟨a, .read x ha, hb⟩
  | sample k ih =>
    cases h with
    | sample x h => obtain ⟨a, ha, hb⟩ := ih x h; exact ⟨a, .sample x ha, hb⟩
  | grind b k ih =>
    cases h with
    | grind _ h => obtain ⟨a, ha, hb⟩ := ih h; exact ⟨a, .grind _ ha, hb⟩
  | commit hh w r k ih =>
    cases h with
    | commit _ _ _ h => obtain ⟨a, ha, hb⟩ := ih h; exact ⟨a, .commit _ _ _ ha, hb⟩
  | query i ps k ih =>
    cases h with
    | query _ _ r h => obtain ⟨a, ha, hb⟩ := ih r h; exact ⟨a, .query _ _ r ha, hb⟩

theorem returns_ret {a b : α} (h : Returns (ret a : VerifierProgram α) b) : b = a := by
  cases h; rfl

end VerifierProgram

end
end Iop

namespace Iop

open Common.Parameters

@[expose] public section

/-- A lifted option that may return `a` is `some a`. -/
theorem returns_liftOption {α : Type} {o : Option α} {a : α} (h : VerifierProgram.Returns
    (liftOption o) a) :
    o = some a := by
  unfold liftOption at h
  split at h
  · cases h
  · rw [VerifierProgram.returns_ret h]

end
end Iop
