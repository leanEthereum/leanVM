module

public import LeanVM.Privacy.SlowView
public import LeanVM.Privacy.FastSelection
public import LeanVM.Privacy.Routes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# From the two sampling comparisons to a statistical privacy bound

The same executable outer proof is used on both routes. A public simulator must
work for all the accepted children. We account for both the observer's advantage
and failure, even when the fast test has arbitrarily small success probability.

The two comparison hypotheses in `wrapper_comparison` include the native oracle
couplings and algebraic mask estimates. This is a reduction. It does not certify
these hypotheses for a particular guest or construct its simulator.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {s : ChildStatement} {R S : Type} [Fintype R] [Nonempty R] [DecidableEq R]
  [Fintype S] [Nonempty S] {n : ℕ}

/-- The fast comparison on the actual retained-proof observer, at test frequency `h`. -/
def FastComparison (g : Wrapper s R) (w : Child s) (a : Observer n)
    (simulation : Law Bool) (h : ℝ) : Prop :=
  fastCore permutationLaw
    (fun π ↦ trial (uniform R) (kept (g.attempt w true π)))
    (g.readout w true a) simulation h

/-- The independent fast comparison gives the view and failure estimates at the
threshold, using the same native permutation for the prover and observer. -/
theorem FastComparison.bound {g : Wrapper s R} {w : Child s} {a : Observer n}
    {simulation : Law Bool} {h : ℝ} (hf : FastComparison g w a simulation h)
    (hh : 1 / 400000 ≤ h) :
    tv (g.real w true a) simulation < (1 / 2 : ℝ) ^ 133 ∧
      (g.real w true (exhausted 0)).mass true < (1 / 2 : ℝ) ^ 134 := by
  rw [Wrapper.real_eq_attempts, Wrapper.failure_mass]
  exact fastCore.bound hf hh

/-- Distance to a constant false bit is precisely the probability of true. -/
theorem tv_false (p : Law Bool) : tv p (fixed false) = p.mass true := by
  have h := p.total
  rw [Fintype.sum_bool] at h
  rw [tv, Fintype.sum_bool]
  simp only [fixed, Bool.false_eq_true, ↓reduceIte, sub_zero, abs_of_nonneg (p.nonneg true)]
  rw [show p.mass false - 1 = - p.mass true by linarith, abs_neg,
    abs_of_nonneg (p.nonneg true), add_self_div_two]

/-- Private choice bounds the probability of failure, using the public abort
observer and comparing to a sampler that never aborts. -/
theorem failure_choice (test choice : Law Bool) (P : Bool → Law Bool) {e : ℝ}
    (hc : choice.mass true ≤
      mean (outcomes 1024 test) (fun x ↦ if 64 ≤ passes x then 1 else 0))
    (hs : (P false).mass true ≤ e)
    (hf : 1 / 400000 ≤ test.mass true → (P true).mass true ≤ e) :
    (step choice P).mass true ≤ e + (1 / 2 : ℝ) ^ 512 := by
  have constant : step choice (fun _ ↦ fixed false) = fixed false := by
    apply Law.ext_mass
    intro b
    simp only [step, ← Finset.sum_mul, choice.total, one_mul]
  rw [← tv_false, ← constant]
  exact private_choice test choice P (fun _ ↦ fixed false) hc
    (by rw [tv_false]; exact hs) (fun h ↦ by rw [tv_false]; exact hf h)

/-- For an accepted child and a bounded adaptive observer, the two comparison
premises bound the sum of statistical distance and failure. The selector needs
only the one-sided comparison with independent tests, even at zero pass rate. -/
theorem wrapper_budget (g : Wrapper s R) (w : Child s) (a : Observer n)
    (test choice : Law Bool) (sim : Simulator S)
    (hc : choice.mass true ≤
      mean (outcomes 1024 test) (fun x ↦ if 64 ≤ passes x then 1 else 0))
    (hs : LowComparison g w a (simulated sim false a))
    (hf : FastComparison g w a (simulated sim true a) (test.mass true)) :
    tv (step choice fun b ↦ g.real w b a) (step choice fun b ↦ simulated sim b a) +
      (step choice fun b ↦ g.real w b (exhausted 0)).mass true < (1 / 2 : ℝ) ^ 130 := by
  obtain ⟨lowView, lowFail⟩ := hs.bound
  have view := private_choice test choice (fun b ↦ g.real w b a)
    (fun b ↦ simulated sim b a) hc lowView.le
    (fun h ↦ (hf.bound h).1.le.trans (by norm_num))
  have failure := failure_choice test choice (fun b ↦ g.real w b (exhausted 0))
    (e := (1 / 2 : ℝ) ^ 134) hc (lowFail.le.trans (by norm_num))
    (fun h ↦ (hf.bound h).2.le)
  have small : (1 / 2 : ℝ) ^ 512 ≤ (1 / 2 : ℝ) ^ 134 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
  exact (add_le_add (view.trans (add_le_add_right small _))
    (failure.trans (add_le_add_right small _))).trans_lt (by norm_num)

/-- If the independent tape and native comparisons hold for both private routes,
the real wrapper has statistical privacy and rare failure at the stated query budget.
The simulator and the selector are fixed before quantifying over the witness. -/
theorem wrapper_comparison (g : Wrapper s R) (test choice : Law Bool) (sim : Simulator S)
    (hc : choice.mass true ≤
      mean (outcomes 1024 test) (fun x ↦ if 64 ≤ passes x then 1 else 0))
    (hs : ∀ (w : Child s) (a : Observer (2 ^ 32)), LowComparison g w a (simulated sim false a))
    (hf : ∀ (w : Child s) (a : Observer (2 ^ 32)),
      FastComparison g w a (simulated sim true a) (test.mass true)) :
    StatisticalPrivacy g choice sim ∧ RareFailure g choice := by
  have budget (w : Child s) (a : Observer (2 ^ 32)) :=
    wrapper_budget g w a test choice sim hc (hs w a) (hf w a)
  constructor
  · exact fun w a ↦ lt_of_le_of_lt (le_add_of_nonneg_right (Law.nonneg _ _)) (budget w a)
  · exact fun w ↦ lt_of_le_of_lt (le_add_of_nonneg_left (tv_nonneg _ _))
      (budget w (exhausted (2 ^ 32)))

end

end LeanVM.Privacy
