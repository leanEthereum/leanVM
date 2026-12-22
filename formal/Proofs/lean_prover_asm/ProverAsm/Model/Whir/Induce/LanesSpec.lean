module

public import ProverAsm.Model.Whir.Induce.LanesEquiv
public import ProverAsm.Model.Whir.Recursive.Equiv

/-!
# The lane rounds as the recursive prover's level 0

`lanesSpec`: the lane rounds, with the specification's tables they stand for carried beside them,
meet the recursive prover's obligation `LanesSpec` on the states the invariant `Rel` holds for,
`n = lv` (the lane block's variables). `finish` returns the Rust's order, the folded lane first.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover

/-- The lane rounds as `Recursive.LaneRounds`, the state paired with its tables. -/
def lanesOf (lift : Array E → Array E) : Recursive.LaneRounds (LaneRounds × (Array E × Array E)) where
  message st := ⟨st.1.message.1, st.1.message.2⟩
  fold st r := (st.1.fold r, prodFold st.2 r)
  finish st := ((st.1.finish lift).2, (st.1.finish lift).1)

/-- The states the rounds reach. -/
def lanesInv (k0 lv nT : Nat) (kern : Nat → Nat → E) (stack : Array K) (p0 : Array E)
    (st : LaneRounds × (Array E × Array E)) : Prop :=
  ∃ j nP, j ≤ k0 ∧ Rel k0 lv nT kern stack p0 j nP st.2 st.1

/-- **The lane rounds meet `LanesSpec`.** -/
theorem lanesSpec (k0 lv nT : Nat) (kern : Nat → Nat → E) (stack : Array K) (nL : Nat) (p0 : Array E)
    (lift : Array E → Array E) (c : LaneCtx k0 lv nT kern stack nL p0 lift) :
    Recursive.LanesSpec (lanesOf lift) (fun st ↦ st.2) (lanesInv k0 lv nT kern stack p0) lv := by
  have hj : ∀ j nP (st : LaneRounds × (Array E × Array E)), j ≤ k0 → Rel k0 lv nT kern stack p0 j nP st.2 st.1 →
      2 ^ lv < st.2.1.size → j < k0 := fun j nP st hj h hlt ↦ by
    rw [h.wSize] at hlt
    by_contra hk
    rw [show k0 - j = 0 by omega, pow_zero, Nat.one_mul] at hlt
    exact lt_irrefl _ hlt
  refine ⟨fun st ⟨j, nP, hjk, h⟩ hlt ↦ ?_, fun st r ⟨j, nP, hjk, h⟩ hlt ↦ ?_, fun st ⟨j, nP, hjk, h⟩ hs ↦ ?_⟩
  · have hjl := hj j nP st hjk h hlt
    simp only [lanesOf]
    rw [message_eq k0 lv nT c.hT kern stack p0 j nP hjl st.2 st.1 h, prodRound_eq]
    rfl
  · have hjl := hj j nP st hjk h hlt
    exact ⟨⟨j + 1, (nP + 1) / 2, hjl, rel_fold k0 lv nT c.hT kern stack p0 j nP hjl st.2 st.1 h r⟩, rfl⟩
  · have hjk' : j = k0 := by
      rw [h.wSize] at hs
      have : 2 ^ (k0 - j) = 1 := by
        have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos lv) (hs.trans (Nat.one_mul _).symm)
        exact this
      have := Nat.pow_right_injective (le_refl 2) (this.trans (pow_zero 2).symm)
      omega
    subst hjk'
    simp only [lanesOf]
    rw [← finish_rel _ lv nT kern stack nL p0 lift c nP st.2 st.1 h]

end ProverAsm.Model.Whir.Induce

end
