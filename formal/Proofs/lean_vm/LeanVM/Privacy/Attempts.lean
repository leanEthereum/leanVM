module

public import LeanVM.Privacy.Twice

/-!
# Observing the first successful attempt at one oracle

The experiment of `doc/zk/recursion/twice.md` samples the oracle once. Conditional on
that oracle, each attempted proof has the same law on `Option X`. The observer can use
the oracle on either success or exhaustion. `tv_attempts` and `reject_attempts` reduce
the capped experiment to estimates on one attempt and on two independent attempts at
the same oracle. In the second experiment only the first proof reaches the observer.
The estimates themselves depend on the protocol and the observer.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {C R X Y : Type*} [Fintype C] [Fintype R] [Fintype X] [Fintype Y]

/-- Equality of all outcome probabilities determines a law. -/
theorem Law.ext_mass {p q : Law X} (h : ∀ x, p.mass x = q.mass x) : p = q := by
  cases p
  cases q
  rw [Law.mk.injEq]
  exact funext h

/-- Run one attempt with the given coin distribution, returning `none` on failure. -/
def trial [DecidableEq X] (coins : Law R) (run : R → Option X) : Law (Option X) :=
  step coins fun r ↦ fixed (run r)

/-- Test the result of an attempt by averaging over its coins. -/
theorem mean_trial [DecidableEq X] (coins : Law R) (run : R → Option X)
    (f : Option X → ℝ) :
    mean (trial coins run) f = mean coins (fun r ↦ f (run r)) := by
  rw [trial, mean_step]
  simp [mean, fixed]

/-- The failure probability is the mass of the coins returning no proof. -/
theorem reject_trial [DecidableEq X] (coins : Law R) (run : R → Option X) :
    reject (trial coins run) = mean coins (fun r ↦ if run r = none then 1 else 0) := rfl

/-- Draw the oracle once. Give it and the first proof, or exhaustion, to the observer. -/
def attempts [DecidableEq X] (oracle : Law C) (attempt : C → Law (Option X))
    (observe : C → Option X → Law Y) (n : ℕ) : Law Y :=
  step oracle fun q ↦ step (retry (attempt q) n) (observe q)

/-- The unnormalized test mass on success in one attempt. -/
def oneView (oracle : Law C) (attempt : C → Law (Option X))
    (observe : C → Option X → Law Y) (f : Y → ℝ) : ℝ :=
  mean oracle fun q ↦ ∑ x, (attempt q).mass (some x) * mean (observe q (some x)) f

/-- Test the first proof when both independent attempts succeed at a fixed oracle. -/
def pairView (t : Law (Option X)) (obs : Option X → Law Y) (f : Y → ℝ) : ℝ :=
  mean (joint t (fun _ ↦ t)) fun
    | (some x, some _) => mean (obs (some x)) f
    | _ => 0

/-- Draw one oracle for both attempts and the observer of the first proof. -/
def twoView (oracle : Law C) (attempt : C → Law (Option X))
    (observe : C → Option X → Law Y) (f : Y → ℝ) : ℝ :=
  mean oracle fun q ↦ pairView (attempt q) (observe q) f

/-- Average the one-attempt experiment directly over the oracle and private coins. -/
theorem oneView_trial [DecidableEq X] (oracle : Law C) (coins : Law R)
    (run : C → R → Option X) (observe : C → Option X → Law Y) (f : Y → ℝ) :
    oneView oracle (fun q ↦ trial coins (run q)) observe f =
      mean oracle fun q ↦ mean coins fun r ↦
        match run q r with
        | some x => mean (observe q (some x)) f
        | none => 0 := by
  unfold oneView
  refine congrArg (mean oracle) (funext fun q ↦ ?_)
  have h := mean_trial coins (run q) (fun
    | some x => mean (observe q (some x)) f
    | none => 0)
  rw [mean, Fintype.sum_option, mul_zero, zero_add] at h
  exact h

/-- Test a pair by first drawing its first component, then the second given the first. -/
private theorem mean_pair (p : Law X) (K : X → Law Y) (f : X × Y → ℝ) :
    mean (joint p K) f = mean p fun x ↦ mean (K x) fun y ↦ f (x, y) := by
  simp only [mean, joint, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Both attempts use the same oracle and independent coins. The second proof
contributes only its success indicator. -/
theorem twoView_trial [DecidableEq X] (oracle : Law C) (coins : Law R)
    (run : C → R → Option X) (observe : C → Option X → Law Y) (f : Y → ℝ) :
    twoView oracle (fun q ↦ trial coins (run q)) observe f =
      mean oracle fun q ↦ mean coins fun r ↦ mean coins fun s ↦
        match (run q r, run q s) with
        | (some x, some _) => mean (observe q (some x)) f
        | _ => 0 := by
  simp only [twoView, pairView, mean_pair, mean_trial]

/-- For every bounded test, both success experiments, scaled by the comparison
pass probability `p` and its square, are within `δ` of the same comparison law. -/
def AttemptMoments (oracle : Law C) (attempt : C → Law (Option X))
    (observe : C → Option X → Law Y) (sim : Law Y) (p δ : ℝ) : Prop :=
  ∀ f : Y → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
    |oneView oracle attempt observe f / p - mean sim f| ≤ δ ∧
    |twoView oracle attempt observe f / p ^ 2 - mean sim f| ≤ δ

/-- The masses of successful attempts sum to one minus the failure probability. -/
theorem sum_success (t : Law (Option X)) : ∑ x, t.mass (some x) = 1 - reject t := by
  have h := t.total
  rw [Fintype.sum_option] at h
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)

/-- The chance of success lies in the unit interval. -/
theorem pass_bounds (t : Law (Option X)) : 0 ≤ 1 - reject t ∧ 1 - reject t ≤ 1 :=
  ⟨sub_nonneg.mpr (reject_bounds t).2, sub_le_self _ (reject_bounds t).1⟩

/-- The mass of a successful attempt followed by the observer reporting `y`. -/
def successMass (t : Law (Option X)) (obs : Option X → Law Y) (y : Y) : ℝ :=
  ∑ x, t.mass (some x) * (obs (some x)).mass y

/-- Each successful view has nonnegative mass. -/
theorem successMass_nonneg (t : Law (Option X)) (obs : Option X → Law Y) (y : Y) :
    0 ≤ successMass t obs y :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (t.nonneg (some x)) ((obs (some x)).nonneg y)

/-- The observer accounts for the entire success probability. -/
theorem sum_successMass (t : Law (Option X)) (obs : Option X → Law Y) :
    ∑ y, successMass t obs y = 1 - reject t := by
  unfold successMass
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Law.total, mul_one, sum_success]

/-- The conditional view on success. If success is impossible its weight is zero,
so use the failure view to avoid assuming the proof space is inhabited. -/
def retained (t : Law (Option X)) (obs : Option X → Law Y) : Law Y :=
  if h : 0 < 1 - reject t then
    { mass := fun y ↦ successMass t obs y / (1 - reject t)
      nonneg := fun y ↦ div_nonneg (successMass_nonneg t obs y) h.le
      total := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_successMass, mul_inv_cancel₀ h.ne'] }
  else obs none

/-- The success subdistribution factors even at an oracle where every attempt fails. -/
theorem successMass_eq (t : Law (Option X)) (obs : Option X → Law Y) (y : Y) :
    successMass t obs y = (1 - reject t) * (retained t obs).mass y := by
  rcases (pass_bounds t).1.eq_or_lt with h | h
  · have hy : successMass t obs y ≤ ∑ z, successMass t obs z :=
      Finset.single_le_sum (fun z _ ↦ successMass_nonneg t obs z) (Finset.mem_univ y)
    rw [sum_successMass, ← h] at hy
    rw [← h, zero_mul]
    exact le_antisymm hy (successMass_nonneg t obs y)
  rw [retained, dite_eq_left h]
  exact (mul_div_cancel₀ _ h.ne').symm

/-- Observing the first success in the retry recurrence gives the geometric mixture
of the conditional success view and the exhaustion view. -/
theorem step_retry_eq_capped [DecidableEq X] (t : Law (Option X)) (obs : Option X → Law Y)
    (n : ℕ) :
    step (retry t n) obs =
      capped (1 - reject t) (pass_bounds t) (retained t obs) (obs none) n := by
  apply Law.ext_mass
  intro y
  have h : (retry t n).mass none = reject t ^ n := reject_retry t n
  simp only [step, Fintype.sum_option, retry_some, h, mul_assoc, ← Finset.mul_sum,
    capped, sub_sub_cancel]
  change _ + trials (reject t) n * successMass t obs y = _
  rw [successMass_eq, ← mul_assoc, trials_mul, add_comm]

/-- Testing a success without conditioning costs one factor of the pass probability. -/
private theorem test_success (t : Law (Option X)) (obs : Option X → Law Y) (f : Y → ℝ) :
    ∑ x, t.mass (some x) * mean (obs (some x)) f =
      (1 - reject t) * mean (retained t obs) f := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc, ← successMass_eq]
  simp only [successMass, Finset.sum_mul, mul_assoc]

/-- Requiring success of another independent attempt at the same oracle costs
another factor of that oracle's pass probability. -/
theorem pairView_eq (t : Law (Option X)) (obs : Option X → Law Y) (f : Y → ℝ) :
    pairView t obs f = (1 - reject t) ^ 2 * mean (retained t obs) f := by
  rw [pairView, mean, Fintype.sum_prod_type]
  simp only [joint, Fintype.sum_option, mul_zero, Finset.sum_const_zero, zero_add,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_success]
  rw [sq, mul_assoc, ← test_success, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm (t.mass _), mul_assoc]

/-- After scaling the one-attempt experiment, the conditional view is weighted by
the relative pass probability. -/
theorem oneView_div (oracle : Law C) (attempt : C → Law (Option X))
    (observe : C → Option X → Law Y) (f : Y → ℝ) (p : ℝ) :
    oneView oracle attempt observe f / p = mean oracle fun q ↦
      (1 - reject (attempt q)) / p * mean (retained (attempt q) (observe q)) f := by
  simp only [oneView, test_success]
  rw [mean, mean, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_assoc, mul_right_comm _ _ p⁻¹, div_eq_mul_inv]

/-- After scaling the pair experiment, the conditional view is weighted by the
square of the relative pass probability. -/
theorem twoView_div (oracle : Law C) (attempt : C → Law (Option X))
    (observe : C → Option X → Law Y) (f : Y → ℝ) (p : ℝ) :
    twoView oracle attempt observe f / p ^ 2 = mean oracle fun q ↦
      ((1 - reject (attempt q)) / p) ^ 2 * mean (retained (attempt q) (observe q)) f := by
  simp only [twoView, pairView_eq]
  rw [mean, mean, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_assoc, mul_right_comm _ _ (p ^ 2)⁻¹, div_pow, div_eq_mul_inv]

/-- For a weighted mixture, event bounds extend to all tests in the unit interval. -/
private theorem weighted_event_bound (oracle : Law C) (w : C → ℝ) (view : C → Law Y)
    (sim : Law Y) {δ : ℝ}
    (h : ∀ e : Y → ℝ, (∀ y, e y = 0 ∨ e y = 1) →
      |mean oracle (fun q ↦ w q * mean (view q) e) - mean sim e| ≤ δ)
    (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    |mean oracle (fun q ↦ w q * mean (view q) f) - mean sim f| ≤ δ := by
  let d (y : Y) := mean oracle (fun q ↦ w q * (view q).mass y) - sim.mass y
  have diff (g : Y → ℝ) :
      mean oracle (fun q ↦ w q * mean (view q) g) - mean sim g = ∑ y, d y * g y := by
    simp only [d, mean, Finset.mul_sum, sub_mul, Finset.sum_mul, mul_assoc,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  have event (e : Y → ℝ) (he : ∀ y, e y = 0 ∨ e y = 1) :
      -δ ≤ ∑ y, d y * e y ∧ ∑ y, d y * e y ≤ δ := by
    rw [← diff]
    exact abs_le.mp (h e he)
  rw [diff, abs_le]
  constructor
  · refine (event (fun y ↦ if d y < 0 then 1 else 0) (by intro y; split <;> simp)).1.trans ?_
    refine Finset.sum_le_sum fun y _ ↦ ?_
    split
    · next hy => exact mul_le_mul_of_nonpos_left (hf y).2 hy.le
    · next hy => exact mul_le_mul_of_nonneg_left (hf y).1 (le_of_not_gt hy)
  refine le_trans ?_ (event (fun y ↦ if d y < 0 then 0 else 1) (by intro y; split <;> simp)).2
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split
  · next hy => exact mul_le_mul_of_nonpos_left (hf y).1 hy.le
  · next hy => exact mul_le_mul_of_nonneg_left (hf y).2 (le_of_not_gt hy)

/-- The estimates on events in `doc/zk/recursion/twice.md` suffice. No estimates
on additional real-valued observer tests are needed. -/
theorem AttemptMoments.of_events {oracle : Law C} {attempt : C → Law (Option X)}
    {observe : C → Option X → Law Y} {sim : Law Y} {p δ : ℝ}
    (h : ∀ e : Y → ℝ, (∀ y, e y = 0 ∨ e y = 1) →
      |oneView oracle attempt observe e / p - mean sim e| ≤ δ ∧
      |twoView oracle attempt observe e / p ^ 2 - mean sim e| ≤ δ) :
    AttemptMoments oracle attempt observe sim p δ := by
  intro f hf
  simp only [oneView_div, twoView_div] at h ⊢
  exact ⟨weighted_event_bound oracle _ _ sim (fun e he ↦ (h e he).1) f hf,
    weighted_event_bound oracle _ _ sim (fun e he ↦ (h e he).2) f hf⟩

/-- Testing the sure event gives both moments needed to bound exhaustion. -/
theorem AttemptMoments.pass {oracle : Law C} {attempt : C → Law (Option X)}
    {observe : C → Option X → Law Y} {sim : Law Y} {p δ : ℝ}
    (hm : AttemptMoments oracle attempt observe sim p δ) :
    1 - δ ≤ mean oracle (fun q ↦ (1 - reject (attempt q)) / p) ∧
    mean oracle (fun q ↦ ((1 - reject (attempt q)) / p) ^ 2) ≤ 1 + δ := by
  have total (r : Law Y) : mean r (fun _ ↦ 1) = 1 := by simp only [mean, mul_one, r.total]
  obtain ⟨h₁, h₂⟩ := hm (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  simp only [oneView_div, twoView_div, total, mul_one] at h₁ h₂
  exact ⟨sub_le_comm.mp (abs_sub_le_iff.mp h₁).2,
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp h₂).1⟩

/-- For a positive comparison pass probability, the two success estimates bound
the probability of publishing no proof by the cap. -/
theorem reject_attempts [DecidableEq X] (oracle : Law C) (attempt : C → Law (Option X))
    (observe : C → Option X → Law Y) (sim : Law Y) {p δ : ℝ} (hp : 0 < p ∧ p ≤ 1)
    (hm : AttemptMoments oracle attempt observe sim p δ) (n : ℕ) :
    reject (step oracle fun q ↦ retry (attempt q) n) ≤ 12 * δ + (1 - p / 2) ^ n := by
  have h := mean_exhaust oracle (fun q ↦ pass_bounds (attempt q)) hp n hm.pass.1 hm.pass.2
  change mean oracle (fun q ↦ reject (retry (attempt q) n)) ≤ _
  simpa only [reject_retry, sub_sub_cancel] using h

/-- For a positive comparison pass probability, the two success estimates bound
the distance of the first-success experiment, including observations on exhaustion. -/
theorem tv_attempts [DecidableEq X] (oracle : Law C) (attempt : C → Law (Option X))
    (observe : C → Option X → Law Y) (sim : Law Y) {p δ : ℝ} (hp : 0 < p ∧ p ≤ 1)
    (hm : AttemptMoments oracle attempt observe sim p δ) (n : ℕ) :
    tv (attempts oracle attempt observe n) sim ≤ 18 * δ + (1 - p / 2) ^ n := by
  simp only [attempts, step_retry_eq_capped]
  refine tv_capped oracle (fun q ↦ pass_bounds (attempt q)) hp n _ _ sim hm.pass.1 hm.pass.2
    (fun f hf ↦ ?_) (fun f hf ↦ ?_)
  · rw [← oneView_div]
    exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hm f hf).1).1
  rw [← twoView_div]
  exact sub_le_comm.mp (abs_sub_le_iff.mp (hm f hf).2).2

end

end LeanVM.Privacy
