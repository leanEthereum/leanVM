module

public import LeanVM.Privacy.Mixed
public import LeanVM.Privacy.LowSelection
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The low query test and its conditional comparison

The predicate follows `eligible_low` in `doc/zk/recursion/prototype/src/profiles/joint.rs`.
On the restricted interval, two binomial counts and a collision bound leave at
least 44 percent of lists. Transferring this to unrestricted uniform draws gives
the pass estimate of `doc/zk/recursion/low.md` after the remaining tests. The
charges for these tests and for the comparison of messages are from
`doc/zk/recursion/single.py`. Their per-list validity is a hypothesis.
-/

@[expose] public section

namespace LeanVM.Privacy.LowQueries

open Mixed (Position Positions quotient positions)

noncomputable section

/-- A cutoff used to count positions on a list. -/
def below (k : ℕ) (x : Position) : Bool := decide (x.val < 2 ^ k)

/-- The 57 positions lie in the low interval, have distinct quotients by 16,
at most 14 are below `2 ^ 18` and 25 through 40 are below `2 ^ 19`. -/
def eligible (xs : Positions) : Bool :=
  let ys := List.ofFn xs
  decide ((∀ i, 2 ^ 17 ≤ (xs i).val ∧ (xs i).val < 2 ^ 20) ∧
    (ys.map quotient).Nodup ∧ ys.countP (below 18) ≤ 14 ∧
    25 ≤ ys.countP (below 19) ∧ ys.countP (below 19) ≤ 40)

/-- The low list criterion as a conjunction of the range, quotient and count checks. -/
theorem eligible_iff (xs : Positions) :
    eligible xs = true ↔ (∀ i, 2 ^ 17 ≤ (xs i).val ∧ (xs i).val < 2 ^ 20) ∧
      ((List.ofFn xs).map quotient).Nodup ∧
      (List.ofFn xs).countP (below 18) ≤ 14 ∧
      25 ≤ (List.ofFn xs).countP (below 19) ∧ (List.ofFn xs).countP (below 19) ≤ 40 :=
  decide_eq_true_iff

variable {R S : Type*} [Fintype R] [Fintype S]

/-- Integrating a Boolean choice uses only its success probability. -/
private theorem mean_if (p : Law R) (test : R → Bool) (u v : ℝ) :
    mean p (fun x ↦ if test x then u else v) =
      (1 - mean p (fun x ↦ if test x then 1 else 0)) * v +
        mean p (fun x ↦ if test x then 1 else 0) * u := by
  have h : mean p (fun x ↦ if test x then u else v) =
      mean p (fun _ ↦ v) + mean p (fun x ↦ if test x then 1 else 0) * (u - v) := by
    unfold mean
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases hx : test x <;> simp [hx]
    ring
  rw [h, mean_const]
  ring

/-- The number of successes in the product law has the binomial distribution. -/
private theorem count_mean (coins : Law R) (test : R → Bool) {p : ℝ}
    (hp : mean coins (fun x ↦ if test x then 1 else 0) = p)
    (n : ℕ) (f : ℕ → ℝ) :
    mean (iid coins n) (fun xs ↦ f ((List.ofFn xs).countP test)) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i) * f i) := by
  induction n generalizing f with
  | zero =>
    simp [mean_const]
  | succ n ih =>
    have h : mean (iid coins (n + 1)) (fun xs ↦ f ((List.ofFn xs).countP test)) =
        mean coins fun r ↦ if test r then
          mean (iid coins n) (fun xs ↦ f (((List.ofFn xs).countP test) + 1))
        else mean (iid coins n) (fun xs ↦ f ((List.ofFn xs).countP test)) := by
      rw [mean_iid_succ]
      refine congrArg (mean coins) (funext fun r ↦ ?_)
      cases hr : test r <;> simp [List.ofFn_succ, hr]
    rw [h, mean_if, hp, ih f, ih (fun i ↦ f (i + 1)),
      Finset.sum_choose_succ_mul (fun i j ↦ p ^ i * (1 - p) ^ j * f i) n,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show n + 1 - i = n - i + 1 by omega, pow_succ]
      ring
    · intro i _
      rw [pow_succ]
      ring

/-- Exact rational probability of an excluded count among 57 positions. -/
private def charge (p : ℚ) (bad : ℕ → Bool) : ℚ :=
  ∑ i ∈ Finset.range 58, (Nat.fast_choose 57 i : ℚ) *
    (p ^ i * (1 - p) ^ (57 - i) * if bad i then 1 else 0)

/-- Compute the probability of a tail event using exact binomial coefficients. -/
private theorem count_eq (coins : Law R) (test : R → Bool) (p : ℚ)
    (hp : mean coins (fun x ↦ if test x then 1 else 0) = (p : ℝ)) (bad : ℕ → Bool) :
    mean (iid coins 57) (fun xs ↦ if bad ((List.ofFn xs).countP test) then 1 else 0) =
      (charge p bad : ℝ) := by
  rw [count_mean coins test hp 57 (fun i ↦ if bad i then 1 else 0), charge, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.choose_eq_fast_choose]
  cases bad i <;> simp

/-- The two tails and all possible quotient collisions cost at most 56 percent. -/
private theorem charge_le :
    charge (1 / 7) (fun n ↦ decide (14 < n)) +
      charge (3 / 7) (fun n ↦ decide (n < 25 ∨ 40 < n)) +
      Nat.fast_choose 57 2 * (16 / (7 * 2 ^ 17) : ℚ) ≤ 56 / 100 := by
  decide +kernel

/-- Average a pointwise inequality. -/
private theorem mean_mono (p : Law R) {f g : R → ℝ} (h : ∀ x, f x ≤ g x) :
    mean p f ≤ mean p g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

/-- Split an average of a sum. -/
private theorem mean_add (p : Law R) (f g : R → ℝ) :
    mean p (fun x ↦ f x + g x) = mean p f + mean p g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

/-- Reverse the order of two independent draws. -/
private theorem mean_swap (p : Law R) (q : Law S) (f : R → S → ℝ) :
    mean p (fun x ↦ mean q (f x)) = mean q (fun y ↦ mean p (fun x ↦ f x y)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Bound the probability of hitting any of a list of quotients by its length
times a uniform upper bound on the mass of one quotient. -/
private theorem hit_bound (p : Law R) (q : R → ℕ) {d : ℝ}
    (h : ∀ j, mean p (fun x ↦ if q x = j then 1 else 0) ≤ d) (l : List ℕ) :
    mean p (fun x ↦ if q x ∈ l then 1 else 0) ≤ l.length * d := by
  induction l with
  | nil => simp [mean_const]
  | cons a l ih =>
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    refine le_trans ?_ (add_le_add (h a) ih)
    rw [← mean_add]
    refine mean_mono _ fun x ↦ ?_
    by_cases ha : q x = a
    · rw [ite_eq_left (List.mem_cons.mpr (Or.inl ha)), ite_eq_left ha]
      split <;> simp
    simp [ha]

/-- Sum over unordered pairs to bound the chance of a repeated quotient. -/
private theorem collision_bound (p : Law R) (q : R → ℕ) {d : ℝ}
    (h : ∀ j, mean p (fun x ↦ if q x = j then 1 else 0) ≤ d) (n : ℕ) :
    mean (iid p n) (fun xs ↦ if ((List.ofFn xs).map q).Nodup then 0 else 1) ≤
      (n.choose 2 : ℝ) * d := by
  induction n with
  | zero => simp [mean_const]
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_mul,
      mean_iid_succ, mean_swap]
    refine le_trans ?_ (add_le_add (le_refl ((n : ℝ) * d)) ih)
    rw [← mean_const (iid p n) (n * d), ← mean_add]
    refine mean_mono _ fun xs ↦ ?_
    let l := (List.ofFn xs).map q
    have hi := hit_bound p q h l
    have len : l.length = n := by simp [l]
    rw [len] at hi
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.map_cons, List.nodup_cons]
    refine le_trans ?_ (add_le_add_left hi _)
    rw [← mean_const p (if l.Nodup then 0 else 1), ← mean_add]
    refine mean_mono _ fun x ↦ ?_
    change (if q x ∉ l ∧ l.Nodup then (0 : ℝ) else 1) ≤
      (if q x ∈ l then 1 else 0) + if l.Nodup then 0 else 1
    by_cases ha : q x ∈ l <;> by_cases hd : l.Nodup <;> simp [ha, hd]

/-- Uniform coordinates for the restricted interval of size `7 * 2 ^ 17`. -/
private abbrev Band := Fin (7 * 2 ^ 17)

/-- Translate a coordinate into the low interval. -/
private def embed (x : Band) : Position :=
  ⟨x.val + 2 ^ 17, by have h := x.isLt; omega⟩

/-- Translation preserves distinct positions. -/
private theorem injective : Function.Injective embed := by
  intro x y h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

/-- One seventh of the restricted positions are below the first cutoff. -/
private theorem first :
    mean (uniform Band) (fun x ↦ if (below 18 ∘ embed) x then 1 else 0) =
      ((1 / 7 : ℚ) : ℝ) := by
  have h (x : Band) : (below 18 ∘ embed) x = true ↔ x.val < 2 ^ 17 := by
    rw [Function.comp_apply, below, decide_eq_true_eq]
    change x.val + 2 ^ 17 < 2 ^ 18 ↔ _
    omega
  simp only [mean, uniform, h, ← Finset.mul_sum, Finset.sum_boole, Fin.card_filter_val_lt]
  norm_num [Band]

/-- Three sevenths of the restricted positions are below the second cutoff. -/
private theorem second :
    mean (uniform Band) (fun x ↦ if (below 19 ∘ embed) x then 1 else 0) =
      ((3 / 7 : ℚ) : ℝ) := by
  have h (x : Band) : (below 19 ∘ embed) x = true ↔ x.val < 3 * 2 ^ 17 := by
    rw [Function.comp_apply, below, decide_eq_true_eq]
    change x.val + 2 ^ 17 < 2 ^ 19 ↔ _
    omega
  simp only [mean, uniform, h, ← Finset.mul_sum, Finset.sum_boole, Fin.card_filter_val_lt]
  norm_num [Band]

/-- At most sixteen restricted positions have any specified quotient. -/
private theorem one_block (j : ℕ) :
    mean (uniform Band) (fun x ↦ if (quotient ∘ embed) x = j then 1 else 0) ≤
      16 / (7 * 2 ^ 17) := by
  have h : (Finset.univ.filter fun x ↦ (quotient ∘ embed) x = j).card ≤ 16 := by
    let block := Finset.Ico (j * 16) (j * 16 + 16)
    have size : block.card = 16 := by simp [block, Nat.card_Ico]
    refine le_trans (Finset.card_le_card_of_injOn (Fin.val ∘ embed) ?_
      (Fin.val_injective.comp injective).injOn) size.le
    intro x hx
    have hj := (Finset.mem_filter.mp hx).2
    change (embed x).val / 16 = j at hj
    exact Finset.mem_Ico.mpr (by change _ ≤ (embed x).val ∧ (embed x).val < _; omega)
  simp only [mean, uniform, ← Finset.mul_sum, Finset.sum_boole]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  norm_num [Band]

/-- Every restricted list passes or incurs at least one of the three charges. -/
private theorem accounted (xs : Fin 57 → Band) :
    1 ≤ (if eligible (embed ∘ xs) then (1 : ℝ) else 0) +
      ((if 14 < (List.ofFn xs).countP (below 18 ∘ embed) then 1 else 0) +
        (if (List.ofFn xs).countP (below 19 ∘ embed) < 25 ∨
            40 < (List.ofFn xs).countP (below 19 ∘ embed) then 1 else 0) +
        if ((List.ofFn xs).map (quotient ∘ embed)).Nodup then 0 else 1) := by
  have hr : ∀ i, 2 ^ 17 ≤ ((embed ∘ xs) i).val ∧ ((embed ∘ xs) i).val < 2 ^ 20 := by
    intro i
    have h := (xs i).isLt
    simp only [Function.comp_apply, embed]
    omega
  have hall (a b : ℕ) (l : List ℕ) :
      1 ≤ (if l.Nodup ∧ a ≤ 14 ∧ 25 ≤ b ∧ b ≤ 40 then (1 : ℝ) else 0) +
        ((if 14 < a then 1 else 0) + (if b < 25 ∨ 40 < b then 1 else 0) +
          if l.Nodup then 0 else 1) := by
    split_ifs <;> norm_num
    grind
  have he := eligible_iff (embed ∘ xs)
  rw [and_iff_right hr, ← List.map_ofFn, List.map_map, List.countP_map,
    List.countP_map] at he
  rw [if_congr he rfl rfl]
  exact hall _ _ _

/-- The low test retains at least 44 percent of lists drawn in the restricted interval. -/
private theorem restricted :
    44 / 100 ≤ mean (iid (uniform Band) 57) (fun xs ↦ if eligible (embed ∘ xs) then 1 else 0) := by
  have h := mean_mono (iid (uniform Band) 57) accounted
  rw [mean_const, mean_add, mean_add, mean_add] at h
  have h₁ := count_eq _ _ _ first (fun n ↦ decide (14 < n))
  have h₂ := count_eq _ _ _ second (fun n ↦ decide (n < 25 ∨ 40 < n))
  simp only [decide_eq_true_eq] at h₁ h₂
  rw [h₁, h₂] at h
  have hc := collision_bound _ _ one_block 57
  rw [Nat.choose_eq_fast_choose] at hc
  have hb := (Rat.cast_le (K := ℝ)).mpr charge_le
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast,
    Rat.cast_pow] at hb
  linarith only [h, hc, hb]

/-- All strings of independent uniform draws have equal mass. -/
private theorem uniform_iid (R : Type*) [Fintype R] [Nonempty R] (n : ℕ) :
    iid (uniform R) n = uniform (Fin n → R) := by
  refine Law.ext_mass fun xs ↦ ?_
  simp only [iid, uniform, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow, inv_pow]

/-- Count only the points in an injective image under a uniform law. -/
private theorem restrict [Nonempty R] [Nonempty S] (e : R → S) (he : Function.Injective e)
    (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ((Fintype.card R : ℝ) / Fintype.card S) * mean (uniform R) (fun x ↦ f (e x)) ≤
      mean (uniform S) f := by
  have h : ∑ x, f (e x) ≤ ∑ y, f y := by
    refine le_trans (Finset.sum_map Finset.univ (⟨e, he⟩ : R ↪ S) f).symm.le ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hf x
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mean, uniform, ← Finset.mul_sum]
  rw [div_eq_inv_mul, mul_assoc, ← mul_assoc (Fintype.card R : ℝ), mul_inv_cancel₀ hR, one_mul]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- On 57 independent uniform 28-bit positions, the actual low test keeps at
least 44 percent of the mass of the low interval to the 57th power. -/
theorem eligible_lower :
    (7 / 2048 : ℝ) ^ 57 * (44 / 100) ≤ mean positions (fun xs ↦ if eligible xs then 1 else 0) := by
  have he : Function.Injective (fun xs : Fin 57 → Band ↦ embed ∘ xs) := by
    intro xs ys h
    exact funext fun i ↦ injective (congrFun h i)
  have h := restrict _ he (fun xs ↦ if eligible xs then 1 else 0)
    (by intro xs; split <;> simp)
  have hr : ((Fintype.card (Fin 57 → Band) : ℝ) / Fintype.card Positions) =
      (7 / 2048 : ℝ) ^ 57 := by
    simp only [Positions, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← div_pow]
    norm_num [Position, Band]
  rw [hr, ← uniform_iid, ← uniform_iid] at h
  exact (mul_le_mul_of_nonneg_left restricted (by positivity : 0 ≤ (7 / 2048 : ℝ) ^ 57)).trans h

open LowSelection (loss)

/-- Remaining rejection allowance per eligible list, including the joint
out-of-domain test from `twice.md` in addition to the costs from `single.py`. -/
def other : ℚ :=
  let q : ℚ := 2 ^ 192
  let scalar := loss 29 + 15 * 2 ^ 120 * 17 / (q - 1) + q / ((q - 1) * 2 ^ 16)
  let tests := (494 + 6) * scalar + loss 19 + loss 30 +
    (12 * 12 * 7 * 2 ^ 128 + 12 * 8 * 2 ^ 144 + 15 * 4 * 2 ^ 16) / (q - 1)
  tests + loss 25 + loss 30 + loss 12 + loss 22 + 2 ^ 28 / q +
    2 ^ 30 / 2 ^ 64 + 2 ^ 100 / q + loss 56

/-- The algebraic allowance per eligible list, before dividing by its chance
of passing. This includes the extra rank tests for the common placement. -/
def algebra : ℚ :=
  let q : ℚ := 2 ^ 192
  let tree := 8 * loss 170 + (7 * 7 + 11 + 3 * 15 + 3) * loss 192
  let small := 4 * 12 * (loss 147 + 10 * loss 150) + 44 * 4096 * loss 160
  let markov := 68 * 4096 * loss 160
  let lists := 12 * ((8 + 20) * 13 / 2 * 2 ^ 33 + 132 * 1280 * 2 ^ 14 + 2 ^ 38) * loss 192
  let rare := small + markov + lists + loss 170 + 3 * (4096 * loss 158 + 12 * loss 154) +
    15 * (4096 * loss 160 + 12 * loss 153) + 32 / q + loss 141 + 2 ^ 28 / q +
    loss 144 + (2 ^ 27 + 2 ^ 12) / q
  loss 140 + loss 150 + tree + loss 169 + rare + (2 ^ 32 + 2 ^ 25) / q

/-- The charged tests cost at most eight thousandths of the eligible lists. -/
theorem other_le : (other : ℝ) ≤ 8 / 1000 := by
  have h : other ≤ 8 / 1000 := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h

/-- Keeping at least four fifths of the eligible lists suffices to divide the
charged comparison by the overall chance of passing. -/
theorem algebra_le : (algebra : ℝ) ≤ 4 / 5 * (1 / 2 : ℝ) ^ 137 := by
  have h : algebra ≤ 4 / 5 * (1 / 2 : ℚ) ^ 137 := by decide +kernel
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr h

variable {C X : Type*} [Fintype C] [Fintype X]

/-- After each query list, draw the remaining tape, returning `none` on
rejection. Charge rejection and algebraic error separately at each eligible list.
The mass of retained tapes, before normalizing, is `p` times the comparison law. -/
def Retention (p : ℝ) (tape : Law C) (K L : C → Law X) : Prop :=
  ∃ row : Positions → Law (Option C),
    (∀ i, ¬eligible i → reject (row i) = 1) ∧
    (∀ i, eligible i → reject (row i) ≤ other) ∧
    (∀ i, eligible i → ∑ c, (row i).mass (some c) * tv (K c) (L c) ≤ algebra) ∧
    (∀ c, (step positions row).mass (some c) = p * tape.mass c)

/-- A rejection-only row contributes no distance on successful tapes. -/
private theorem empty_row (r : Law (Option C)) (h : reject r = 1) (K L : C → Law X) :
    ∑ c, r.mass (some c) * tv (K c) (L c) ≤ 0 := by
  refine le_trans (Finset.sum_le_sum (g := fun c ↦ r.mass (some c)) ?_) ?_
  · intro c _
    exact mul_le_of_le_one_right (r.nonneg _) (tv_le_one _ _)
  rw [sum_success, h, sub_self]

/-- Combine pointwise fees on retained tapes before normalizing the aggregate law. -/
private theorem retained_cost (u : Law R) (row : R → Law (Option C))
    (tape : Law C) (cost : C → ℝ) {p b : ℝ}
    (hm : ∀ c, (step u row).mass (some c) = p * tape.mass c)
    (hp : p = 1 - reject (step u row)) (hpos : 0 < p)
    (hc : ∀ i, ∑ c, (row i).mass (some c) * cost c ≤ (1 - reject (row i)) * b) :
    mean tape cost ≤ b := by
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ∑ c, (step u row).mass (some c) * cost c := by
      simp only [hm, mean, Finset.mul_sum, mul_assoc]
    _ = mean u (fun i ↦ ∑ c, (row i).mass (some c) * cost c) := by
      simp only [mean, step, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ mean u (fun i ↦ (1 - reject (row i)) * b) := mean_mono u hc
    _ = p * b := by simp only [hp, pass_step, mean, Finset.sum_mul, mul_assoc]

/-- The exact low list test and the two per-list budgets give both the mass
needed in the moment estimate and the distance on the retained tape. -/
theorem Retention.bound {p : ℝ} {tape : Law C} {K L : C → Law X} (h : Retention p tape K L) :
    (7 / 2048 : ℝ) ^ 57 / 4 ≤ p ∧ p ≤ 1 ∧
      mean tape (fun c ↦ tv (K c) (L c)) ≤ (1 / 2 : ℝ) ^ 137 := by
  obtain ⟨row, off, tests, cost, hm⟩ := h
  have hp : p = 1 - reject (step positions row) := by
    rw [← sum_success]
    simp only [hm, ← Finset.mul_sum, tape.total, mul_one]
  have hpass (i : Positions) (hi : eligible i) : 4 / 5 ≤ 1 - reject (row i) :=
    le_sub_comm.mpr ((tests i hi).trans (other_le.trans (by norm_num)))
  have hl : (7 / 2048 : ℝ) ^ 57 / 4 ≤ p := by
    rw [hp]
    refine le_trans ?_ (pass_lower positions row
      (w := fun i ↦ if eligible i then 1 else 0) (b := 4 / 5) ?_)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right eligible_lower (by norm_num))
      rw [div_eq_mul_one_div, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    intro i
    by_cases hi : eligible i
    · rw [ite_eq_left hi, one_mul]
      exact hpass i hi
    rw [ite_eq_right hi, zero_mul]
    exact (pass_bounds _).1
  refine ⟨hl, hp.le.trans (pass_bounds _).2, ?_⟩
  refine retained_cost positions row tape _ hm hp (lt_of_lt_of_le (by positivity) hl) ?_
  intro i
  by_cases hi : eligible i
  · exact (cost i hi).trans (algebra_le.trans
      (mul_le_mul_of_nonneg_right (hpass i hi) (by positivity)))
  rw [off i hi, sub_self, zero_mul]
  exact empty_row (row i) (off i hi) K L

end

end LeanVM.Privacy.LowQueries
