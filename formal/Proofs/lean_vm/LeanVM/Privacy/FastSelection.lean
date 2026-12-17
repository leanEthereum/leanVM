module

public import LeanVM.Privacy.Relax
import LeanVM.Privacy.LowSelection
import Mathlib.Tactic.NormNum

/-!
# Fast selection at the public rank threshold

The fast path of `doc/zk/recursion/mixed.md` compares independent trials at fixed
lists of query positions. The native comparison of `doc/zk/recursion/early.md`
applies to the entire capped experiment. Keeping the failure bit in this comparison
also transfers the exhaustion bound. The rank frequency, algebraic estimates,
native coupling and simulation of the resulting view are separate obligations.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {C I X Y Z : Type*} [Fintype C] [Fintype I] [Fintype X] [Fintype Y] [Fintype Z]

/-- Include the exhaustion bit alongside the observer's response. -/
def tagView (obs : Option X → Law Y) (x : Option X) : Law (Bool × Y) :=
  joint (fixed x.isNone) fun _ ↦ obs x

omit [Fintype X] in
/-- A test of this pair sees the actual failure bit and a random response. -/
theorem mean_tagView (obs : Option X → Law Y) (x : Option X) (f : Bool × Y → ℝ) :
    mean (tagView obs x) f = mean (obs x) (fun y ↦ f (x.isNone, y)) := by
  rw [tagView, mean_joint]
  simp [mean, fixed]

/-- Reading just the first coordinate gives the probability of exhaustion. -/
private theorem mean_failure (p : Law (Option X)) (obs : Option X → Law Y) :
    mean (step p (tagView obs)) (fun z ↦ if z.1 then 1 else 0) = reject p := by
  simp only [mean_step, mean_tagView]
  simp [mean, Fintype.sum_option, reject, Law.total]

/-- A comparison that includes the failure bit bounds both view distance and the
possible increase in failure probability, with the same error. -/
theorem tagView_bound [DecidableEq X] (oracle : Law C) (attempt : C → Law (Option X))
    (observe : C → Option X → Law Y) (n : ℕ) (ideal : Law (Option Z))
    (complete : Option Z → Law Y) {d : ℝ}
    (hn : tv (attempts oracle attempt (fun q ↦ tagView (observe q)) n)
      (step ideal (tagView complete)) ≤ d) :
    tv (attempts oracle attempt observe n) (step ideal complete) ≤ d ∧
      reject (step oracle fun q ↦ retry (attempt q) n) ≤ d + reject ideal := by
  constructor
  · let view := attempts oracle attempt observe n
    let sim := step ideal complete
    have ht := (mean_sub_le_tv _ _ (f := fun z : Bool × Y ↦ best view sim z.2)
      (fun z ↦ best_bounds view sim z.2)).trans hn
    rw [tv_eq_best]
    simpa only [view, sim, attempts, mean_step, mean_tagView] using ht
  have ht := (mean_sub_le_tv _ _ (f := fun z : Bool × Y ↦ if z.1 then 1 else 0)
    (by intro z; split <;> simp)).trans hn
  rw [attempts, mean_step, mean_failure] at ht
  simp only [mean_failure] at ht
  exact sub_le_iff_le_add.mp ht

/-- The per-attempt transition allowance from `doc/zk/recursion/budget.py`, over
the full fast cap and with the observer's direct queries, fits in `2 ^ 58`. -/
theorem fast_transitions :
    (2 : ℕ) ^ 26 * (5 * 2 ^ 28 + 4 * (2 ^ 23 + 2 ^ 24 + 2 ^ 25 + 2 ^ 26 + 2 ^ 27) +
      6 * 2 ^ 25 + 2 ^ 26) + 2 ^ 32 ≤ 2 ^ 58 := by decide

/-- A grind with 17 independent work bits per draw meets the fast tail allowance. -/
theorem fast_grind :
    (1 - (1 / 2 : ℝ) ^ 17) ^ (2 ^ 25 : ℕ) ≤ (1 / 2 : ℝ) ^ 360 := by
  have first : (1 / (129 / 128 : ℝ)) ^ 128 ≤ 3 / 8 := by norm_num
  have second : (3 / 8 : ℝ) ^ 32 ≤ (1 / 2 : ℝ) ^ 45 := by norm_num
  rw [show (2 ^ 25 : ℕ) = 2 ^ 10 * (128 * 32 * 8) by decide]
  refine (block_bound (b := 129 / 128) (by norm_num) (2 ^ 10) (128 * 32 * 8)
    (by norm_num) (by norm_num)).trans ?_
  rw [pow_mul, pow_mul, show 360 = 45 * 8 from rfl, pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ (by positivity) first 32).trans second) 8

/-- Native interaction allowance for `m` transitions and six grinds per fast attempt,
from the comparison in `doc/zk/recursion/early.md`. -/
def fastCharge (m : ℕ) : ℝ :=
  32 * (m : ℝ) ^ 2 * (1 / 2) ^ 256 + m * 2 ^ 28 * (1 / 2 : ℝ) ^ 240 +
    2 ^ 26 * 6 * (1 / 2 : ℝ) ^ 360

/-- The full allowance for the fast native coupling at the transition limit. -/
def fastNative : ℝ := fastCharge (2 ^ 58)

/-- Any smaller transition count satisfies the same native budget. -/
theorem fastCharge_le {m : ℕ} (hm : m ≤ 2 ^ 58) : fastCharge m ≤ fastNative := by
  have h : (m : ℝ) ≤ ((2 ^ 58 : ℕ) : ℝ) := Nat.cast_le.mpr hm
  unfold fastNative fastCharge
  exact add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2) (by norm_num)) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (by positivity))) _

/-- The native, algebraic and exhaustion allowances fit the fast comparison budget. -/
theorem fast_budget :
    fastNative + (1 / 2 : ℝ) ^ 137 + (1 / 2 : ℝ) ^ 136 < (1 / 2 : ℝ) ^ 134 := by
  rw [fastNative, fastCharge, show 360 = 180 + 180 from rfl, pow_add]
  norm_num

/-- The mixed cutoff, conditional rank threshold and remaining public tests give
a small exhaustion probability at the cap of `2 ^ 26` independent attempts. -/
theorem fast_tail {p : ℝ} (hl : 972 / 1000 * (1 / 400000) * (124 / 125) ≤ p)
    (hu : p ≤ 1) : (1 - p) ^ (2 ^ 26 : ℕ) ≤ (1 / 2 : ℝ) ^ 136 := by
  have h₀ : 0 ≤ p := le_trans (by norm_num) hl
  have h₁ : 8 / 5 ≤ 1 + ((2 ^ 18 : ℕ) : ℝ) * p :=
    le_trans (by norm_num) (add_le_add_right
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (2 ^ 18))) 1)
  rw [show (2 ^ 26 : ℕ) = 2 ^ 18 * 256 by decide]
  exact (block_bound ⟨h₀, hu⟩ (2 ^ 18) 256 (by norm_num) h₁).trans (by norm_num)

/-- At the threshold, the independent samplers have close first-success laws and
small exhaustion. They must agree on rejection at each list. The algebraic bound
includes the pass indicator and vanishes off eligible lists. -/
theorem fast_independent [DecidableEq Z] (positions : Law I)
    (K L : I → Law (Option Z)) (eligible : I → Bool) {h : ℝ}
    (hh : 1 / 400000 ≤ h)
    (he : 972 / 1000 * h ≤ mean positions (fun i ↦ if eligible i then 1 else 0))
    (heq : ∀ i, reject (K i) = reject (L i))
    (herr : ∀ i, tv (K i) (L i) ≤ if eligible i then 124 / 125 * (1 / 2 : ℝ) ^ 137 else 0)
    (hpass : ∀ i, eligible i → 124 / 125 ≤ 1 - reject (K i)) :
    tv (retry (step positions K) (2 ^ 26)) (retry (step positions L) (2 ^ 26)) ≤
        (1 / 2 : ℝ) ^ 137 ∧
      reject (retry (step positions K) (2 ^ 26)) ≤ (1 / 2 : ℝ) ^ 136 := by
  let w (i : I) : ℝ := if eligible i then 1 else 0
  have hb (i : I) : w i * (124 / 125) ≤ 1 - reject (K i) := by
    by_cases hi : eligible i
    · simpa [w, hi] using hpass i hi
    simpa [w, hi] using (pass_bounds (K i)).1
  constructor
  · have ha (i : I) : tv (K i) (L i) ≤ w i * (124 / 125 * (1 / 2 : ℝ) ^ 137) := by
      simpa [w, ite_mul] using herr i
    exact (tv_retry_eligible positions K L (by positivity) (by norm_num) heq ha hb _).trans_eq
      (mul_div_cancel_left₀ _ (by norm_num))
  refine (reject_retry_eligible positions K hb _).trans (fast_tail ?_ ?_)
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans he) (by norm_num)
  exact (pass_lower positions K hb).trans (pass_bounds _).2

/-- Compare the fast sampler to a common completion of the simulated independent
trials. The list frequency and conditional pass rate control exhaustion, and the
native coupling includes failure and the observer's full view. -/
theorem fast_selection [DecidableEq X] [DecidableEq Z] (oracle : Law C)
    (attempt : C → Law (Option X)) (observe : C → Option X → Law Y)
    (positions : Law I) (K L : I → Law (Option Z)) (eligible : I → Bool)
    (complete : Option Z → Law Y) {h : ℝ} (hh : 1 / 400000 ≤ h)
    (he : 972 / 1000 * h ≤ mean positions (fun i ↦ if eligible i then 1 else 0))
    (heq : ∀ i, reject (K i) = reject (L i))
    (herr : ∀ i, tv (K i) (L i) ≤ if eligible i then 124 / 125 * (1 / 2 : ℝ) ^ 137 else 0)
    (hpass : ∀ i, eligible i → 124 / 125 ≤ 1 - reject (K i))
    (hn : tv (attempts oracle attempt (fun q ↦ tagView (observe q)) (2 ^ 26))
      (step (retry (step positions K) (2 ^ 26)) (tagView complete)) ≤ fastNative) :
    tv (attempts oracle attempt observe (2 ^ 26))
        (step (retry (step positions L) (2 ^ 26)) complete) < (1 / 2 : ℝ) ^ 134 ∧
      reject (step oracle fun q ↦ retry (attempt q) (2 ^ 26)) < (1 / 2 : ℝ) ^ 134 := by
  obtain ⟨hd, hf⟩ := fast_independent positions K L eligible hh he heq herr hpass
  obtain ⟨view, fail⟩ := tagView_bound oracle attempt observe _ _ complete hn
  constructor
  · have hc := (tv_postprocess _ _ complete).trans hd
    exact (tv_triangle _ _ _).trans_lt ((add_le_add view hc).trans_lt
      ((le_add_of_nonneg_right (by positivity)).trans_lt fast_budget))
  exact fail.trans_lt ((add_le_add (le_add_of_nonneg_right (by positivity)) hf).trans_lt
    fast_budget)

/-- Independent experiments witnessing the fast comparison at frequency `h`.
The last bound allows further processing in the public simulator. -/
def fastCore [DecidableEq X] (oracle : Law C) (attempt : C → Law (Option X))
    (observe : C → Option X → Law Y) (sim : Law Y) (h : ℝ) : Prop :=
  ∃ (I Z : Type) (_ : Fintype I) (_ : Fintype Z) (_ : DecidableEq Z)
      (positions : Law I) (K L : I → Law (Option Z)) (eligible : I → Bool)
      (complete : Option Z → Law Y),
    972 / 1000 * h ≤ mean positions (fun i ↦ if eligible i then 1 else 0) ∧
    (∀ i, reject (K i) = reject (L i)) ∧
    (∀ i, tv (K i) (L i) ≤ if eligible i then 124 / 125 * (1 / 2 : ℝ) ^ 137 else 0) ∧
    (∀ i, eligible i → 124 / 125 ≤ 1 - reject (K i)) ∧
    tv (attempts oracle attempt (fun q ↦ tagView (observe q)) (2 ^ 26))
      (step (retry (step positions K) (2 ^ 26)) (tagView complete)) ≤ fastNative ∧
    tv (step (retry (step positions L) (2 ^ 26)) complete) sim ≤ (1 / 2 : ℝ) ^ 134

/-- At or above the rank threshold the fast comparison, including final simulation,
costs less than `(1 / 2) ^ 133`. Exhaustion costs less than `(1 / 2) ^ 134`. -/
theorem fastCore.bound [DecidableEq X] {oracle : Law C} {attempt : C → Law (Option X)}
    {observe : C → Option X → Law Y} {sim : Law Y} {h : ℝ}
    (hf : fastCore oracle attempt observe sim h) (hh : 1 / 400000 ≤ h) :
    tv (attempts oracle attempt observe (2 ^ 26)) sim < (1 / 2 : ℝ) ^ 133 ∧
      reject (step oracle fun q ↦ retry (attempt q) (2 ^ 26)) < (1 / 2 : ℝ) ^ 134 := by
  obtain ⟨I, Z, _, _, _, positions, K, L, eligible, complete,
    he, heq, herr, hpass, hn, hs⟩ := hf
  obtain ⟨view, fail⟩ := fast_selection oracle attempt observe positions K L eligible complete
    hh he heq herr hpass hn
  exact ⟨(tv_triangle _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le view hs).trans_le (by norm_num)), fail⟩

end

end LeanVM.Privacy
