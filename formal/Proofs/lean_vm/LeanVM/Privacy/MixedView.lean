module

public import LeanVM.Privacy.Comparison
public import LeanVM.Privacy.Mixed
import Mathlib.Tactic.NormNum

/-!
# The selector in the one-wrapper privacy statement

The selector uses the actual cutoff, quotient, list length, draw limit and stopping
rule. The rank predicate is a parameter. The same predicate occurs in the estimate
for the independent raw positions. No assumption on its probability is needed.

The argument requires a fixed simulator and the two transcript comparisons. It
also bounds distinguishability of two accepted children via that common simulator.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {s : ChildStatement} {R S : Type} [Fintype R] [Nonempty R] [DecidableEq R]
  [Fintype S] [Nonempty S]

/-- The relation on rank, simulation and one or two proof attempts still required
for the fixed guest. The observer index counts the combined two-direction budget. -/
def TranscriptComparisons (g : Wrapper s R) (rank : List Mixed.Position → Bool)
    (sim : Simulator S) : Prop :=
  ∀ (w : Child s) (a : Observer (2 ^ 32)),
    LowComparison g w a (simulated sim false a) ∧
    Mixed.Comparison (Mixed.criteria rank) permutationLaw
      (fun π ↦ trial (uniform R) (kept (g.attempt w true π)))
      (g.readout w true a) (simulated sim true a)

/-- The bounded selector is safe for any rank predicate meeting the two transcript
comparisons. In particular, the theorem has no lower bound on its pass frequency. -/
theorem mixed_reduction (g : Wrapper s R) (rank : List Mixed.Position → Bool)
    (sim : Simulator S) (h : TranscriptComparisons g rank sim) :
    StatisticalPrivacy g (Mixed.choice (Mixed.criteria rank)) sim ∧
      RareFailure g (Mixed.choice (Mixed.criteria rank)) :=
  wrapper_comparison g _ _ sim (Mixed.choice_le (Mixed.criteria rank))
    (fun w a ↦ (h w a).1) (fun w a ↦ (h w a).2.core)

omit [DecidableEq R] in
/-- A common simulator bounds distinguishability between any two accepted children.
Both experiments use the same public law of the private route. -/
theorem StatisticalPrivacy.two_children {g : Wrapper s R} {choice : Law Bool}
    {sim : Simulator S} (h : StatisticalPrivacy g choice sim)
    (w u : Child s) (a : Observer (2 ^ 32)) :
    tv (step choice fun b ↦ g.real w b a) (step choice fun b ↦ g.real u b a) <
      (1 / 2 : ℝ) ^ 129 := by
  have swap (p q : Law Bool) : tv p q = tv q p := by
    unfold tv
    exact congrArg (· / (2 : ℝ)) (Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _)
  refine (tv_triangle _ (step choice fun b ↦ simulated sim b a) _).trans_lt ?_
  rw [swap (step choice fun b ↦ simulated sim b a)]
  exact (add_lt_add (h w a) (h u a)).trans_le (by norm_num)

end

end LeanVM.Privacy
