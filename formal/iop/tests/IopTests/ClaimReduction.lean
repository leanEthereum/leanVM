/-
  IopTests.ClaimReduction

  Controls for the continuation error of round-by-round soundness of a reduction and of claim
  reductions.
-/

module

public import Iop.Interface.ClaimReduction.Refuting

/-!
# The continuation error

A program that returns at once, out of its language and with a false output, flips with probability `min 1 T` (`flipProbCont`): it is round-by-round sound with error `1` and not with error `0` at continuation error `1`. The same reduction as a claim reduction (`ClaimReduction.pure`) is sound with the start error equal to its continuation error (`sound_pure`), here on a concrete relation, and its rounds do not cover a larger continuation error (`ContinuationCovers`).
-/

namespace IopTests

open Common.Parameters Iop

@[expose] public section

/-! ## `RbrSoundRel` charges the continuation error at a return -/

/-- At continuation error `1`, the immediate return flips with probability `1`. -/
example :
    ¬ RbrSoundRel (.ret () : VerifierProgram Unit) [] False (fun _ ↦ False) (fun _ ↦ 0) 1 := by
  rintro ⟨S, hS⟩
  have hn : ¬ S.St [] := fun h ↦ S.empty.1 h
  exact hS .nil (.inl rfl) rfl hn (by simp [VerifierProgram.flipProbCont, hn, grindDiscount_nil])

/-- At continuation error `1`, error `1` covers it. -/
example : RbrSoundRel (.ret () : VerifierProgram Unit) [] False (fun _ ↦ False) (fun _ ↦ 1) 1 :=
  rbrSoundRel_false fun l _ _ ↦ mul_le_one' (grindDiscount_le_one l) (min_le_left _ _)

/-! ## Claim reductions -/

/-- A reduction by `n ↦ n + 1` on the oracle `o : ℕ`: from `n + 1 = o` to `m = o`, start error the
continuation error. -/
example (τ : ENNReal) :
    (ClaimReduction.pure fun n : ℕ ↦ n + 1).Sound (fun _ ↦ True)
      (fun n o ↦ n + 1 = o) (fun m o ↦ m = o) τ 0 τ :=
  ClaimReduction.sound_pure _ _ (fun m o ↦ m = o) τ

/-- Its one round does not cover a continuation error above its start error. -/
example : ¬ (ClaimReduction.pure fun n : ℕ ↦ n + 1).ContinuationCovers 0 0 1 := fun h ↦ by
  have := h 0 [] (.inl rfl) ⟨[], 1, by simp, by simp [ClaimReduction.pure, VerifierProgram.after]⟩
  simp [grindDiscount_nil] at this

end

end IopTests
