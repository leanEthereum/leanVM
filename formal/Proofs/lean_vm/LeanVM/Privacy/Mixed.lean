module

public import LeanVM.Privacy.FastSelection
public import LeanVM.Privacy.Routes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Synthetic and real lists of mixed query positions

The selector in `doc/zk/recursion/prototype/src/profiles/joint.rs`, `fast_route`,
skips positions below the cutoff or repeating a quotient. The real test in
`doc/zk/recursion/mixed.md` rejects the list on either event. For any final test of
a complete list, the real success probability is at least `972 / 1000` times the
synthetic one, even with its draw limit. The independent raw draws are uniform
28-bit positions. A shortfall stops the selector on the slow route.
-/

@[expose] public section

namespace LeanVM.Privacy.Mixed

noncomputable section

/-- One index in the domain of the first 57 queries. -/
abbrev Position := Fin (2 ^ 28)

/-- The 57 raw positions in the independent experiment. -/
abbrev Positions := Fin 57 → Position

/-- The quotient by sixteen decides whether two positions use the same block. -/
def quotient (x : Position) : ℕ := x.val / 16

/-- The next position meets the cutoff and uses a new quotient. -/
def allowed (past : List Position) (x : Position) : Bool :=
  decide (2 ^ 17 ≤ x.val ∧ quotient x ∉ past.map quotient)

/-- The three tail counts in the mixed range, followed by the public rank test. -/
def criteria (rank : List Position → Bool) (xs : List Position) : Bool :=
  decide (xs.length = 57 ∧
    xs.countP (fun x ↦ decide (x.val < 2 ^ 18)) ≤ 14 ∧
    xs.countP (fun x ↦ decide (x.val < 2 ^ 19)) ≤ 40 ∧
    xs.countP (fun x ↦ decide (2 ^ 19 ≤ x.val ∧ x.val < 2 ^ 20)) ≤ 32) && rank xs

/-- Fill the remaining slots in order. A synthetic list skips disallowed draws.
The real list rejects on the first such draw. Exhausting the draws early gives `none`. -/
def fill (test : List Position → Bool) (skip : Bool) :
    List Position → ℕ → List Position → Option Bool
  | _, 0, past => some (test past)
  | [], _ + 1, _ => none
  | x :: xs, k + 1, past =>
    if allowed past x then fill test skip xs k (past ++ [x])
    else if skip then fill test skip xs (k + 1) past
    else some false

/-- The raw lists used for the independent one-attempt comparison. -/
def positions : Law Positions := iid (uniform Position) 57

/-- Real eligibility tests the raw positions in their original order. -/
def eligible (test : List Position → Bool) (xs : Positions) : Bool :=
  (fill test false (List.ofFn xs) 57 []).getD false

/-- A synthetic list uses at most 256 independent raw draws to fill 57 slots. -/
def synthetic (test : List Position → Bool) : Law (Option Bool) :=
  trial (iid (uniform Position) 256) fun xs ↦ fill test true (List.ofFn xs) 57 []

/-- The success bit for one synthetic list. A shortfall counts as failure. -/
def testLaw (test : List Position → Bool) : Law Bool :=
  step (synthetic test) fun x ↦ fixed (x.getD false)

/-- Read list outcomes until the required number pass, a shortfall occurs or
the available outcomes run out. -/
def choose : List (Option Bool) → ℕ → Bool
  | _, 0 => true
  | [], _ + 1 => false
  | none :: _, _ + 1 => false
  | some true :: xs, k + 1 => choose xs k
  | some false :: xs, k + 1 => choose xs (k + 1)

/-- The private route bit uses up to 1024 independent synthetic lists and needs
64 passes before the first shortfall to take the fast route. -/
def choice (test : List Position → Bool) : Law Bool :=
  step (iid (synthetic test) 1024) fun xs ↦ fixed (choose (List.ofFn xs) 64)

/-- Given distinct quotients so far, the raw scan succeeds exactly on completing
the cutoff and distinctness checks and passing the final test. -/
private theorem raw_iff (test : List Position → Bool) (xs past : List Position)
    (hp : (past.map quotient).Nodup) :
    (fill test false xs xs.length past).getD false = true ↔
      (∀ x ∈ xs, 2 ^ 17 ≤ x.val) ∧ ((past ++ xs).map quotient).Nodup ∧
      test (past ++ xs) = true := by
  induction xs generalizing past with
  | nil => simp [fill, hp]
  | cons x xs ih =>
    rw [List.length_cons, fill]
    by_cases hx : allowed past x
    · rw [ite_eq_left hx]
      have ha : 2 ^ 17 ≤ x.val ∧ quotient x ∉ past.map quotient := of_decide_eq_true hx
      have hd : ((past ++ [x]).map quotient).Nodup := by
        rw [List.map_append, List.nodup_append_comm]
        simp [hp, ha.2]
      rw [ih _ hd]
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.forall_mem_cons, ha.1, true_and]
    rw [ite_eq_right hx]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some, false_iff]
    rintro ⟨hl, hd, _⟩
    rw [List.map_append, List.map_cons, List.nodup_append] at hd
    exact hx (decide_eq_true ⟨hl x List.mem_cons_self,
      fun h ↦ hd.2.2 _ h _ List.mem_cons_self rfl⟩)

/-- A raw list must meet the cutoff, have 57 distinct quotients and pass the
specified final test on the very same positions. -/
theorem eligible_iff (test : List Position → Bool) (xs : Positions) :
    eligible test xs = true ↔ (∀ i, 2 ^ 17 ≤ (xs i).val) ∧
      ((List.ofFn xs).map quotient).Nodup ∧ test (List.ofFn xs) = true := by
  have h := raw_iff test (List.ofFn xs) [] (by simp)
  rw [List.length_ofFn, List.nil_append] at h
  rw [eligible, h]
  refine and_congr_left' ⟨fun hl i ↦ hl _ (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
  intro hl x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact hl i

/-- An upper bound on how many raw positions fail the next cutoff or quotient check. -/
private theorem blocked_card (past : List Position) (hp : past.length ≤ 56) :
    (Finset.univ.filter fun x ↦ ¬allowed past x).card ≤ 2 ^ 17 + 56 * 16 := by
  let block (q : ℕ) := Finset.Ico (q * 16) (q * 16 + 16)
  let used := (past.map quotient).toFinset
  let cover := Finset.range (2 ^ 17) ∪ used.biUnion block
  have hsize : cover.card ≤ 2 ^ 17 + 56 * 16 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (Finset.card_range _).le
    have hu : used.card ≤ 56 :=
      (List.toFinset_card_le _).trans (by simpa using hp)
    refine Finset.card_biUnion_le.trans ?_
    simpa [block, Nat.card_Ico] using Nat.mul_le_mul_right 16 hu
  refine le_trans (Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn) hsize
  intro x hx
  have h := (Finset.mem_filter.mp hx).2
  refine Finset.mem_union.mpr ?_
  rcases lt_or_ge x.val (2 ^ 17) with hl | hl
  · exact Or.inl (Finset.mem_range.mpr hl)
  have hu : quotient x ∈ used := by
    rw [List.mem_toFinset]
    by_contra hn
    exact h (decide_eq_true ⟨hl, hn⟩)
  refine Or.inr (Finset.mem_biUnion.mpr ⟨quotient x, hu, Finset.mem_Ico.mpr ?_⟩)
  exact ⟨Nat.div_mul_le_self _ _, by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mp (Nat.lt_succ_self _)⟩

/-- A common lower bound on the mass of allowed draws while filling a list. -/
private def allowance : ℝ := 1 - (2 ^ 17 + 56 * 16) / (2 ^ 28 : ℝ)

/-- The uniform draw pays for at most the cutoff and sixteen positions per used quotient. -/
private theorem blocked_bound (past : List Position) (hp : past.length ≤ 56) :
    mean (uniform Position) (fun x ↦ if allowed past x then 0 else 1) ≤ 1 - allowance := by
  have hs : (∑ x, if allowed past x then (0 : ℝ) else 1) =
      ((Finset.univ.filter fun x ↦ ¬allowed past x).card : ℝ) := by
    simpa only [ite_not] using
      Finset.sum_boole (R := ℝ) (fun x ↦ ¬allowed past x) Finset.univ
  simp only [mean, uniform, ← Finset.mul_sum, hs]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (blocked_card past hp))
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  norm_num [Position, allowance]

/-- Success from an existing list, with `k` slots and `n` fresh raw draws remaining. -/
private def chance (test : List Position → Bool) (skip : Bool) (past : List Position)
    (k n : ℕ) : ℝ :=
  mean (iid (uniform Position) n) fun xs ↦
    if (fill test skip (List.ofFn xs) k past).getD false then 1 else 0

/-- The remaining success mass is nonnegative. -/
private theorem chance_nonneg (test : List Position → Bool) (skip : Bool)
    (past : List Position) (k n : ℕ) : 0 ≤ chance test skip past k n :=
  (mean_bounds _ (by intro xs; split <;> simp)).1

/-- With no slots left, both samplers test exactly the accumulated list. -/
private theorem chance_done (test : List Position → Bool) (skip : Bool)
    (past : List Position) (n : ℕ) :
    chance test skip past 0 n = if test past then 1 else 0 := by
  simp only [chance, fill, Option.getD_some, mean_const]

/-- One fresh draw either fills a slot, restarts the same slot or fails the raw list. -/
private theorem chance_succ (test : List Position → Bool) (skip : Bool)
    (past : List Position) (k n : ℕ) :
    chance test skip past (k + 1) (n + 1) = mean (uniform Position) fun x ↦
      if allowed past x then chance test skip (past ++ [x]) k n
      else if skip then chance test skip past (k + 1) n else 0 := by
  rw [chance, mean_iid_succ]
  refine congrArg (mean (uniform Position)) (funext fun x ↦ ?_)
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, fill]
  by_cases hx : allowed past x
  · simp only [hx, ↓reduceIte, chance]
  cases skip <;> simp [hx, chance, mean_const]

/-- Average a pointwise comparison whose two terms account for allowed and skipped draws. -/
private theorem weighted_step {R : Type*} [Fintype R] (p : Law R) (f g bad : R → ℝ)
    {a b rest : ℝ} (h : ∀ x, a * f x ≤ b * g x + bad x * rest) :
    a * mean p f ≤ b * mean p g + mean p bad * rest := by
  unfold mean
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [mul_left_comm a, mul_left_comm b, mul_assoc (p.mass x), ← mul_add]
  exact mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

/-- With at most 57 slots in total, the raw sampler pays at most one factor of
`allowance` per remaining slot against the synthetic sampler, for every draw limit. -/
private theorem dominate (test : List Position → Bool) (past : List Position) (k n : ℕ)
    (h : past.length + k ≤ 57) :
    allowance ^ k * chance test true past k n ≤ chance test false past k k := by
  induction n generalizing past k with
  | zero =>
    cases k with
    | zero => rw [chance_done, chance_done, pow_zero, one_mul]
    | succ k =>
      have empty : chance test true past (k + 1) 0 = 0 := by
        simp only [chance, List.ofFn_zero, fill, Option.getD_none, Bool.false_eq_true,
          ↓reduceIte, mean_const]
      rw [empty, mul_zero]
      exact chance_nonneg _ _ _ _ _
  | succ n ih =>
    cases k with
    | zero => rw [chance_done, chance_done, pow_zero, one_mul]
    | succ k =>
      let real := chance test false past (k + 1) (k + 1)
      let raw (x : Position) :=
        if allowed past x then chance test false (past ++ [x]) k k else 0
      have hr : mean (uniform Position) raw = real := by
        unfold real
        rw [chance_succ]
        simp only [raw, Bool.false_eq_true, ↓reduceIte]
      rw [chance_succ]
      refine (weighted_step (uniform Position) _ raw
        (fun x ↦ if allowed past x then 0 else 1) (b := allowance) (rest := real) ?_).trans ?_
      · intro x
        by_cases hx : allowed past x
        · simp only [raw, hx, ↓reduceIte, zero_mul, add_zero, pow_succ', mul_assoc]
          have hlen : (past ++ [x]).length + k ≤ 57 := by
            rw [List.length_append, List.length_singleton]
            omega
          exact mul_le_mul_of_nonneg_left (ih _ _ hlen) (by norm_num [allowance])
        simp only [raw, hx, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, one_mul]
        exact ih _ _ h
      rw [hr]
      have h₀ : 0 ≤ real := chance_nonneg _ _ _ _ _
      have hb := mul_le_mul_of_nonneg_right (blocked_bound past (by omega)) h₀
      refine (add_le_add_right hb (allowance * real)).trans_eq ?_
      rw [← add_mul, add_sub_cancel, one_mul]

/-- Any final test, including the rank and tail tests, passes on raw positions
with probability at least `972 / 1000` times its bounded synthetic frequency. -/
theorem eligible_lower (test : List Position → Bool) :
    972 / 1000 * (testLaw test).mass true ≤
      mean positions (fun xs ↦ if eligible test xs then 1 else 0) := by
  have ha : 972 / 1000 ≤ allowance ^ 57 := by norm_num [allowance]
  have hs : (testLaw test).mass true = chance test true [] 57 256 :=
    mean_trial (iid (uniform Position) 256) (fun xs ↦ fill test true (List.ofFn xs) 57 [])
      (fun x ↦ if x.getD false then 1 else 0)
  refine (mul_le_mul_of_nonneg_right ha ((testLaw test).nonneg true)).trans ?_
  rw [hs]
  exact dominate test [] 57 256 (by simp)

/-- A fast decision requires at least the threshold number of passes even if one
counts all unused outcomes and treats every shortfall as an ordinary rejection. -/
private theorem enough {n k : ℕ} (xs : Fin n → Option Bool)
    (h : choose (List.ofFn xs) k = true) :
    k ≤ passes (fun i ↦ (xs i).getD false) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => simp [choose] at h
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [List.ofFn_succ] at h
      rw [passes, Fin.sum_univ_succ]
      cases hx : xs 0 with
      | none => simp [hx, choose] at h
      | some b =>
        cases b with
        | false =>
          rw [hx, choose] at h
          simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, zero_add]
          exact ih _ h
        | true =>
          rw [hx, choose] at h
          simp only [Option.getD_some, ↓reduceIte, Nat.add_comm 1]
          exact Nat.succ_le_succ (ih _ h)

/-- Mapping independent outcomes to success bits gives the product law used in
the selector estimate. -/
private theorem mapped_mean (p : Law (Option Bool)) (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    mean (outcomes n (step p fun x ↦ fixed (x.getD false))) f =
      mean (iid p n) (fun xs ↦ f (fun i ↦ (xs i).getD false)) := by
  change mean (iid (step p fun x ↦ fixed (x.getD false)) n) f = _
  induction n with
  | zero =>
    have unique {A : Type} [Fintype A] [Unique A] (q : Law A) (g : A → ℝ) :
        mean q g = g default := by
      have hq := q.total
      rw [Fintype.sum_unique] at hq
      rw [mean, Fintype.sum_unique, hq, one_mul]
    rw [unique, unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    have point (b : Bool) (g : Bool → ℝ) : mean (fixed b) g = g b := by simp [mean, fixed]
    rw [mean_iid_succ, mean_iid_succ, mean_step]
    refine congrArg (mean p) (funext fun x ↦ ?_)
    rw [point, ih]
    refine congrArg (mean (iid p n)) (funext fun xs ↦ congrArg f ?_)
    funext i
    cases i using Fin.cases <;> simp

/-- The full list of independent pass bits bounds the stopped decision for every cap. -/
private theorem choose_le (p : Law (Option Bool)) (n k : ℕ) :
    (step (iid p n) fun xs ↦ fixed (choose (List.ofFn xs) k)).mass true ≤
      mean (outcomes n (step p fun x ↦ fixed (x.getD false))) fun x ↦
        if k ≤ passes x then 1 else 0 := by
  rw [mapped_mean]
  refine Finset.sum_le_sum fun xs _ ↦ mul_le_mul_of_nonneg_left ?_ ((iid p n).nonneg xs)
  change (if choose (List.ofFn xs) k then (1 : ℝ) else 0) ≤
    if k ≤ passes (fun i ↦ (xs i).getD false) then 1 else 0
  split
  · next h => rw [ite_eq_left (enough xs h)]
  split <;> simp

/-- Stopping at a shortfall can only decrease the probability of choosing the fast path.
The upper bound is the ordinary 64-pass event on 1024 independent list outcomes. -/
theorem choice_le (test : List Position → Bool) :
    (choice test).mass true ≤
      mean (outcomes 1024 (testLaw test)) (fun x ↦ if 64 ≤ passes x then 1 else 0) :=
  choose_le (synthetic test) 1024 64

variable {C X Y : Type*} [Fintype C] [Fintype X] [Fintype Y] [DecidableEq X]

/-- The fast comparison for the actual raw position law and a given final list test.
It requires the conditional algebraic and pass estimates on each eligible list,
common rejection, a native coupling with failure and the final simulation estimate. -/
def Comparison (test : List Position → Bool) (oracle : Law C)
    (attempt : C → Law (Option X)) (observe : C → Option X → Law Y) (sim : Law Y) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z)
      (K L : Positions → Law (Option Z)) (complete : Option Z → Law Y),
    (∀ i, reject (K i) = reject (L i)) ∧
    (∀ i, tv (K i) (L i) ≤ if eligible test i then 124 / 125 * (1 / 2 : ℝ) ^ 137 else 0) ∧
    (∀ i, eligible test i → 124 / 125 ≤ 1 - reject (K i)) ∧
    tv (attempts oracle attempt (fun q ↦ tagView (observe q)) (2 ^ 26))
      (step (retry (step positions K) (2 ^ 26)) (tagView complete)) ≤ fastNative ∧
    tv (step (retry (step positions L) (2 ^ 26)) complete) sim ≤ (1 / 2 : ℝ) ^ 134

/-- Use the actual bounded synthetic frequency in the fast comparison, without
assuming the law of an ideal sampler conditioned on cutoff and distinctness. -/
theorem Comparison.core {test : List Position → Bool} {oracle : Law C}
    {attempt : C → Law (Option X)} {observe : C → Option X → Law Y} {sim : Law Y}
    (hc : Comparison test oracle attempt observe sim) :
    fastCore oracle attempt observe sim ((testLaw test).mass true) := by
  obtain ⟨Z, _, _, K, L, complete, h⟩ := hc
  exact ⟨Positions, Z, inferInstance, inferInstance, inferInstance, positions, K, L,
    eligible test, complete, eligible_lower test, h⟩

end

end LeanVM.Privacy.Mixed
