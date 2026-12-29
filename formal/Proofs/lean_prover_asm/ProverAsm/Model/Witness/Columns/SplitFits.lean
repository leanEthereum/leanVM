module

public import ProverAsm.Model.Witness.Columns.SplitApart
import ProverAsm.Heavy

/-!
# `build`'s windows lie in their buffers

`fits_windows`: when each window of `split_stack`'s and `q_keccak`'s window lie in their buffers, so does each window
of
`build`'s after the `KECCAK`
words' buffers and `q_keccak`'s spare slots. `virtual_low`: a window below the `KECCAK` output words' is
`split_stack`'s.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- **The window `w` lies in its buffer**: the stack has `n` slots, each `KECCAK` output or input word's buffer
`steps`.
-/
def Win.Fits (n steps : Nat) (w : Win) : Prop :=
  match w.buf with
  | .stack => w.off + w.len ≤ n
  | .word k => k < keccakOutputWords ∧ w.off + w.len ≤ steps
  | .input k => k < keccakInputWords ∧ w.off + w.len ≤ steps

theorem fits_empty (n steps : Nat) : Win.empty.Fits n steps := Nat.zero_le n

/-- `set!` of a window that lies in its buffer. -/
theorem fits_set {n steps : Nat} {W : Array Win} (h : ∀ c, (W.getD c Win.empty).Fits n steps) (x : Nat) {w : Win}
    (hw : w.Fits n steps) :
    ∀ c, ((W.set! x w).getD c Win.empty).Fits n steps := fun c ↦ by
  by_cases hc : c = x
  · subst hc
    rcases getD_set_self W c w with e | e <;> rw [e]
    · exact hw
    · exact fits_empty n steps
  · rw [getD_set_ne w hc]
    exact h c

/-- **Each window of `build`'s lies in its buffer.** -/
theorem fits_windows {n steps : Nat} {wins : Array Win} {qk : Win} (h : ∀ c, (wins.getD c Win.empty).Fits n steps)
    (hb : qk.buf = .stack)
    (hq : qk.off + qk.len ≤ n) :
    ∀ c, ((spareWindows ((virtualWindows wins steps).set! qkeccak Win.empty) qk steps).getD c Win.empty).Fits n steps :=
        by
  have hv : ∀ c, ((virtualWindows wins steps).getD c Win.empty).Fits n steps := by
    unfold virtualWindows
    exact fold_inv (fun _ (W : Array Win) ↦ ∀ c, (W.getD c Win.empty).Fits n steps) _ _ _
      (fold_inv (fun _ (W : Array Win) ↦ ∀ c, (W.getD c Win.empty).Fits n steps) _ _ _ h
        fun w hw W hW ↦ fits_set hW _ ⟨hw, Nat.le_of_eq (Nat.zero_add _)⟩)
      fun v hv W hW ↦ fits_set hW _ ⟨hv, Nat.le_of_eq (Nat.zero_add _)⟩
  unfold spareWindows
  refine fold_inv (fun _ (W : Array Win) ↦ ∀ c, (W.getD c Win.empty).Fits n steps) _ _ _
      (fits_set hv _ (fits_empty n steps)) fun k hk W hW ↦
    fits_set hW _ ?_
  have h1 : (k + 1) * steps ≤ qk.len - qkeccakSlots * steps := Nat.le_trans (Nat.mul_le_mul_right steps hk)
      (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul] at h1
  unfold Win.Fits
  rw [show (⟨qk.buf, qk.off + qkeccakSlots * steps + k * steps, steps⟩ : Win).buf = .stack from hb]
  show qk.off + qkeccakSlots * steps + k * steps + steps ≤ n
  rcases Nat.eq_zero_or_pos steps with h0 | h0
  · subst h0
    simp only [Nat.mul_zero]
    omega
  · omega

/-- A window below the `KECCAK` output words' is `split_stack`'s. -/
theorem virtual_low (wins : Array Win) (steps : Nat) {c : Nat} (hc : c < keccakBase + keccakOut) :
    (virtualWindows wins steps).getD c Win.empty = wins.getD c Win.empty := by
  have hI : keccakInw = keccakOut + keccakOutputWords := rfl
  unfold virtualWindows
  exact fold_inv (fun _ (W : Array Win) ↦ W.getD c Win.empty = wins.getD c Win.empty) _ _ _
    (fold_inv (fun _ (W : Array Win) ↦ W.getD c Win.empty = wins.getD c Win.empty) _ _ _ rfl
      fun w _ W hW ↦ (getD_set_ne _ (by omega)).trans hW)
    fun v _ W hW ↦ (getD_set_ne _ (by omega)).trans hW

end ProverAsm.Model.Witness.Columns

end

#guard_axioms ProverAsm.Model.Witness.Columns.fits_windows
#guard_axioms ProverAsm.Model.Witness.Columns.virtual_low
