module

public import LeanVM.Privacy.Attempts
public import LeanVM.Privacy.Eligibility
import Mathlib.Algebra.BigOperators.Fin

/-!
# Relaxing a rejection rule at a shared oracle

In `doc/zk/recursion/light.md`, both samplers use the same private coins at each
attempt. `attempts_eq_first` identifies the retry experiment with drawing all the
coins in advance and taking the first successful result. `tv_attempts_relax` charges
at most the cap times the probability that one attempt differs. If a strict success
is preserved byte for byte, only extra successes need to be charged. The observer
still has the original oracle, including on failure.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {C R X Y : Type*} [Fintype C] [Fintype R] [Fintype X] [Fintype Y]

/-- The product law of `n` independent draws of the private coins. -/
def iid (coins : Law R) (n : ℕ) : Law (Fin n → R) where
  mass draws := ∏ i, coins.mass (draws i)
  nonneg draws := Finset.prod_nonneg fun i _ ↦ coins.nonneg (draws i)
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (r : R) ↦ coins.mass r)]
    simp only [coins.total, Finset.prod_const_one]

/-- All strings of independent uniform draws have equal mass. -/
theorem iid_uniform (R : Type*) [Fintype R] [Nonempty R] (n : ℕ) :
    iid (uniform R) n = uniform (Fin n → R) := by
  refine Law.ext_mass fun xs ↦ ?_
  simp only [iid, uniform, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow, inv_pow]

/-- Draw the first coins separately from the remaining independent draws. -/
theorem mean_iid_succ (coins : Law R) (n : ℕ) (f : (Fin (n + 1) → R) → ℝ) :
    mean (iid coins (n + 1)) f = mean coins fun r ↦
      mean (iid coins n) fun tail ↦ f (Fin.cons r tail) := by
  unfold mean
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ R)), Fintype.sum_prod_type]
  simp only [iid, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.mul_sum, mul_assoc]

/-- Equality of all test averages determines a finite law. -/
private theorem law_eq_of_mean {p q : Law X} (h : ∀ f, mean p f = mean q f) : p = q := by
  classical
  exact Law.ext_mass fun x ↦ by
    simpa [mean, mul_ite] using h (fun y ↦ if y = x then 1 else 0)

/-- A constant test ignores the draw. -/
theorem mean_const (p : Law X) (a : ℝ) : mean p (fun _ ↦ a) = a := by
  rw [mean, ← Finset.sum_mul, p.total, one_mul]

/-- The first success from a list of independent draws has the retry law. -/
theorem retry_trial [DecidableEq X] (coins : Law R) (run : R → Option X) (n : ℕ) :
    retry (trial coins run) n =
      trial (iid coins n) (fun draws ↦ (List.ofFn draws).findSome? run) := by
  have point (x : Option X) (f : Option X → ℝ) : mean (fixed x) f = f x := by
    simp [mean, fixed]
  induction n with
  | zero =>
    apply law_eq_of_mean
    intro f
    simp only [retry, point, mean_trial, List.ofFn_zero, List.findSome?_nil, mean_const]
  | succ n ih =>
    rw [retry, ih]
    apply law_eq_of_mean
    intro f
    rw [mean_step, mean_trial, mean_trial, mean_iid_succ]
    refine congrArg (mean coins) (funext fun r ↦ ?_)
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.findSome?_cons]
    cases run r with
    | none => exact mean_trial _ _ _
    | some x => simp only [point, mean_const]

/-- One oracle serves the full list of attempts and the observer. Drawing even
the unused coins does not change the published view. -/
theorem attempts_eq_first [DecidableEq X] (oracle : Law C) (coins : Law R)
    (run : C → R → Option X) (observe : C → Option X → Law Y) (n : ℕ) :
    attempts oracle (fun q ↦ trial coins (run q)) observe n =
      step oracle fun q ↦ step (iid coins n) fun draws ↦
        observe q ((List.ofFn draws).findSome? (run q)) := by
  apply law_eq_of_mean
  intro f
  simp only [attempts, retry_trial, mean_step, mean_trial]

/-- With possibly different failure rates, retry distance is bounded by the
one-attempt distance times the mean number of attempts of the first sampler. -/
theorem tv_retry_le [DecidableEq X] (p q : Law (Option X)) (n : ℕ) :
    tv (retry p n) (retry q n) ≤ trials (reject p) n * tv p q := by
  induction n with
  | zero => simp [retry, tv, trials]
  | succ n ih =>
    let next (s : Law (Option X)) : Option X → Law (Option X)
      | none => retry s n
      | some x => fixed (some x)
    have tail : tv (step p (next p)) (step p (next q)) ≤
        reject p * (trials (reject p) n * tv p q) := by
      refine (tv_mixture p (next p) (next q)).trans ?_
      have same (x : X) : tv (fixed (some x)) (fixed (some x)) = 0 := by simp [tv]
      rw [mean, Fintype.sum_option]
      simp only [next, same, mul_zero, Finset.sum_const_zero, add_zero]
      exact mul_le_mul_of_nonneg_left ih (reject_bounds p).1
    rw [retry, retry, trials, add_mul, one_mul, add_comm, mul_assoc]
    exact (tv_triangle _ (step p (next q)) _).trans
      (add_le_add tail (tv_postprocess p q (next q)))

/-- One shared draw bounds the distance of two trial laws by their disagreement
probability, including disagreement about whether to publish. -/
theorem tv_trial_le [DecidableEq X] (coins : Law R) (strict relaxed : R → Option X) :
    tv (trial coins relaxed) (trial coins strict) ≤
      mean coins (fun r ↦ if strict r = relaxed r then 0 else 1) := by
  unfold trial
  refine (tv_mixture coins _ _).trans ?_
  refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (coins.nonneg r)
  by_cases h : strict r = relaxed r
  · simp [h, tv]
  simpa only [h, ↓reduceIte] using tv_le_one (fixed (relaxed r)) (fixed (strict r))

/-- Probability that the two rules give different results on the same oracle and coins. -/
def mismatch [DecidableEq X] (oracle : Law C) (coins : Law R)
    (strict relaxed : C → R → Option X) : ℝ :=
  mean oracle fun q ↦ mean coins fun r ↦ if strict q r = relaxed q r then 0 else 1

/-- The observer's distance is at most the cap times the single-attempt disagreement
probability. The oracle can correlate the disagreements across attempts. -/
theorem tv_attempts_relax [DecidableEq X] (oracle : Law C) (coins : Law R)
    (strict relaxed : C → R → Option X) (observe : C → Option X → Law Y) (n : ℕ) :
    tv (attempts oracle (fun q ↦ trial coins (relaxed q)) observe n)
        (attempts oracle (fun q ↦ trial coins (strict q)) observe n) ≤
      n * mismatch oracle coins strict relaxed := by
  unfold attempts
  refine (tv_mixture oracle _ _).trans ?_
  rw [mismatch, mean, mean, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [mul_left_comm (n : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (oracle.nonneg q)
  refine (tv_postprocess _ _ _).trans ((tv_retry_le _ _ n).trans ?_)
  exact mul_le_mul (trials_bounds (reject_bounds _) n).2 (tv_trial_le _ _ _)
    (tv_nonneg _ _) (Nat.cast_nonneg _)

/-- The relaxed rule accepts an attempt rejected by the strict rule. -/
def extraPass (oracle : Law C) (coins : Law R) (strict relaxed : C → R → Option X) : ℝ :=
  mean oracle fun q ↦ mean coins fun r ↦
    if (strict q r).isNone && (relaxed q r).isSome then 1 else 0

omit [Fintype X] in
/-- If every strict success keeps the same proof, a disagreement is an extra success. -/
theorem mismatch_eq_extraPass [DecidableEq X] (oracle : Law C) (coins : Law R)
    (strict relaxed : C → R → Option X)
    (keep : ∀ q r x, strict q r = some x → relaxed q r = some x) :
    mismatch oracle coins strict relaxed = extraPass oracle coins strict relaxed := by
  unfold mismatch extraPass
  refine congrArg (mean oracle) (funext fun q ↦ congrArg (mean coins) (funext fun r ↦ ?_))
  cases h : strict q r with
  | none => cases relaxed q r <;> simp
  | some x => simp [keep q r x h]

/-- A relaxation preserving strict successes can only lower the probability of exhaustion. -/
theorem reject_attempts_relax [DecidableEq X] (oracle : Law C) (coins : Law R)
    (strict relaxed : C → R → Option X)
    (keep : ∀ q r x, strict q r = some x → relaxed q r = some x) (n : ℕ) :
    reject (step oracle fun q ↦ retry (trial coins (relaxed q)) n) ≤
      reject (step oracle fun q ↦ retry (trial coins (strict q)) n) := by
  refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (oracle.nonneg q)
  change reject (retry _ _) ≤ reject (retry _ _)
  rw [reject_retry, reject_retry]
  refine pow_le_pow_left₀ (reject_bounds _).1 ?_ n
  rw [reject_trial, reject_trial]
  refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (coins.nonneg r)
  change (if relaxed q r = none then (1 : ℝ) else 0) ≤ if strict q r = none then 1 else 0
  cases h : strict q r with
  | none => cases relaxed q r <;> simp
  | some x => simp [keep q r x h]

/-- With positive comparison pass probability and the strict moment estimates, a
relaxation preserving each strict proof adds at most the cap times its extra pass bound. -/
theorem tv_relaxed [DecidableEq X] (oracle : Law C) (coins : Law R)
    (strict relaxed : C → R → Option X) (observe : C → Option X → Law Y)
    (sim : Law Y) {p δ b : ℝ} (hp : 0 < p ∧ p ≤ 1)
    (hm : AttemptMoments oracle (fun q ↦ trial coins (strict q)) observe sim p δ)
    (keep : ∀ q r x, strict q r = some x → relaxed q r = some x)
    (hb : extraPass oracle coins strict relaxed ≤ b) (n : ℕ) :
    tv (attempts oracle (fun q ↦ trial coins (relaxed q)) observe n) sim ≤
      n * b + (18 * δ + (1 - p / 2) ^ n) := by
  have h := tv_attempts_relax oracle coins strict relaxed observe n
  rw [mismatch_eq_extraPass oracle coins strict relaxed keep] at h
  exact (tv_triangle _ _ _).trans (add_le_add
    (h.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)))
    (tv_attempts oracle _ observe sim hp hm n))

end

end LeanVM.Privacy
