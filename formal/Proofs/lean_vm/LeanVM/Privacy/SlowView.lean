module

public import LeanVM.Privacy.Experiment
public import LeanVM.Privacy.LowQueries
import Mathlib.Tactic.NormNum

/-!
# Applying the slow selection bound to the executable prover

The retained seed is private. Its absence is exactly the public exhaustion event.
A stricter check on one attempt may be used for the two moment estimates, charging
only extra passes of the implemented rule. A final comparison changes the view of
the accepted attempt to that of the simulator. The conditions concern a single
attempt or a pair of attempts and a single retained view, irrespective of the cap.
-/

@[expose] public section

namespace LeanVM.Privacy

open LeanVM.Protocol.Compile

noncomputable section

variable {s : ChildStatement} {R : Type} {n : ℕ}

/-- Remembering only the first successful seed preserves the exhaustion event. -/
theorem no_seed_iff (run : R → Option Proof) (draws : List R) :
    draws.findSome? (kept run) = none ↔ draws.findSome? run = none := by
  simp [List.findSome?_eq_none_iff, kept]

variable [Fintype R] [Nonempty R] [DecidableEq R]

/-- The probability that the proof experiment reports failure is exactly the
probability that the finite sampler has no successful seed. -/
theorem Wrapper.failure_mass (g : Wrapper s R) (w : Child s) (fast : Bool) (n : ℕ) :
    (g.real w fast (exhausted n)).mass true =
      reject (step permutationLaw fun π ↦
        retry (trial (uniform R) (kept (g.attempt w fast π))) (cap fast)) := by
  simp only [retry_trial]
  simp only [real, step, reject, trial]
  refine Finset.sum_congr rfl fun π _ ↦ congrArg (permutationLaw.mass π * ·) ?_
  refine Finset.sum_congr rfl fun draws _ ↦ ?_
  refine congrArg ((iid (uniform R) (cap fast)).mass draws * ·) ?_
  simp only [fixed, observe, exhausted, Decision.run, publish, no_seed_iff,
    Option.isNone_iff_eq_none]

/-- The intermediate comparison replaces the retained view in three steps.
The two sides share a tape and a kernel completing the public messages. -/
def LowCompletion (p : ℝ) (intermediate simulation : Law Bool) : Prop :=
  ∃ (C X : Type) (_ : Fintype C) (_ : Fintype X)
    (tape : Law C) (K L : C → Law X) (complete : C × X → Law Bool),
    tv intermediate (step (joint tape K) complete) ≤ (1 / 2 : ℝ) ^ 170 ∧
    LowQueries.Retention p tape K L ∧
    tv (step (joint tape L) complete) simulation ≤ (1 / 2 : ℝ) ^ 134

/-- A slow comparison requires the two estimates at one native permutation,
a bound on the extra passes, and a simulation of the intermediate retained view.
The auxiliary strict check may look at private data. It can only discard attempts. -/
def LowComparison (g : Wrapper s R) (w : Child s) (a : Observer n) (simulation : Law Bool) :
    Prop :=
  let run := fun π ↦ kept (g.attempt w false π)
  ∃ (strict : Native → R → Option R) (p : ℝ) (intermediate : Law Bool),
    AttemptMoments permutationLaw (fun π ↦ trial (uniform R) (strict π))
      (g.readout w false a) intermediate p LowSelection.delta ∧
    (∀ π r x, strict π r = some x → run π r = some x) ∧
    extraPass permutationLaw (uniform R) strict run ≤ LowSelection.extra ∧
    LowCompletion p intermediate simulation

/-- The common completion preserves the conditional distance averaged over tapes. -/
theorem LowCompletion.bound {p : ℝ} {intermediate simulation : Law Bool}
    (h : LowCompletion p intermediate simulation) :
    (7 / 2048 : ℝ) ^ 57 / 4 ≤ p ∧ p ≤ 1 ∧
    tv intermediate simulation ≤ (1 / 2 : ℝ) ^ 133 := by
  obtain ⟨_, _, _, _, tape, K, L, complete, h₁, h₂, h₃⟩ := h
  obtain ⟨hl, hu, algebra⟩ := h₂.bound
  refine ⟨hl, hu, ?_⟩
  apply (tv_completion tape K L complete _ _ h₁ h₃ algebra).trans
  norm_num

/-- Under the single-attempt, paired-attempt and retained-view estimates, the
bounded slow route has statistical error below `2⁻¹³¹` and failure below `2⁻¹³⁵`. -/
theorem LowComparison.bound {g : Wrapper s R} {w : Child s} {a : Observer n}
    {simulation : Law Bool} (h : LowComparison g w a simulation) :
    tv (g.real w false a) simulation < (1 / 2 : ℝ) ^ 131 ∧
      (g.real w false (exhausted 0)).mass true < (1 / 2 : ℝ) ^ 135 := by
  obtain ⟨strict, p, intermediate, hm, keep, extra, complete⟩ := h
  obtain ⟨hl, hu, view⟩ := complete.bound
  have hf := low_selection permutationLaw (uniform R) strict
    (fun π ↦ kept (g.attempt w false π)) (g.readout w false a) intermediate
    (low_pass hl) hu LowSelection.delta_le hm keep (extra.trans LowSelection.extra_le)
  rw [Wrapper.failure_mass]
  refine ⟨?_, hf.2⟩
  rw [Wrapper.real_eq_attempts]
  exact (tv_triangle _ intermediate _).trans_lt
    ((add_lt_add_of_lt_of_le hf.1 view).trans (by norm_num))

end

end LeanVM.Privacy
