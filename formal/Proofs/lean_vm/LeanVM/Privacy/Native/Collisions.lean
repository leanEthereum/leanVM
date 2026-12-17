module

public import LeanVM.Privacy.Completions
public import LeanVM.Privacy.Duplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Union and birthday bounds for replies drawn in order

The reference experiment of `Stopped.lean` feeds a querier a list of independent uniform
states (`Querier.memo_indep_eq_feed`). The bad events of the native layer
(`doc/zk/recursion/paper/10-native.md`, N.3.3 and N.3.10) are events on that list: two
replies with the same capacity or digest, a reply with zero capacity, more marked replies
than allowed. This module bounds them.

`replies K n` draws `n` replies in order, the reply at index `i` from `K h`, where `h` is
the list of the replies before it (`before`). Independent draws are the case of a constant
`K` (`replies_const`). A history dependent `K` models forcing (N.3.9): which reply is a
window draw depends on the replies before it. `prob p E` is the probability of an event.

* `prob_exists_le` is the union bound along the replies: the event at index `i` may depend
  on the replies before it, and its conditional probability is at most `ε` of them. Its
  specializations: `prob_hit_le` for a target set chosen from the earlier replies,
  `prob_collision_le` for two replies with the same projection `f`, each for a reply law
  whose projection takes every value with probability at most `ρ h`, and their forms at a
  constant `ρ` (`collision_le_const`, `mem_le_const`, `hit_le_const`).
* `prob_eq_le_of_density` gives that point bound `D / B` for a law whose masses are at most
  `D` times uniform, when every fiber of `f` holds at most a `1 / B` share. With `D = 1`,
  independent uniform replies give `n (n - 1) / (2 B)`, `n m / B` and `n / B`
  (`iid_collision_le`, `iid_mem_le`, `iid_hit_le`). In a collision only the later reply's
  bound enters, so two forced replies cost one density factor, not two.
* `prob_marks_le` bounds the probability that more than `k` replies are marked by
  `choose n (k + 1) * q ^ (k + 1)`, if each reply is marked with conditional probability at
  most `q`, through the binomial moment of the number of marks (`mean_choose_marks_le`).
* `capacity` (lanes `17` to `24`, the last 512 bits) and `digest` (lanes `0` to `3`, the
  first 256 bits) of a `KeccakState`, their fibers, `cap_le` (`n^2 / 2^513 + n / 2^512` for
  any reply laws with uniform capacity), `cap_le_iid` and `dig_le_iid` (`n^2 / 2^257`).
* Forcing: the capacity of `Duplex.fill`, `Duplex.fiber` and a uniform reply is uniform
  (`prob_capacity_fill`, `prob_capacity_step_fill`, `prob_capacity_fiber`,
  `prob_capacity_uniform`); `density_step_fill` and `density_step_fiber` bound their
  densities at a challenge of density `D`; `forcedChallenge`, uniform on the challenges
  whose six windows lie in `window`, has density `a^-6` (`density_forced`), `a = 7 / 2048`,
  so a forced winner has density `2^17 a^-6` (`density_forced_fill`); a uniform or
  conditional reply is `Marked` with probability `a^6` (`prob_marked`,
  `prob_marked_conditional`), and `iid_marked_le` is the mark bound for uniform replies.
* `native_terms_le_fastNative` and `low_terms_le` with `low_collision_le_clean` compare the
  sums of these bounds with `fastNative` and with the `collision` part of
  `LowSelection.clean`.
-/

@[expose] public section

namespace LeanVM.Privacy.Collisions

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Semantics

noncomputable section

/-! ## Events -/

section Events

variable {X : Type*} [Fintype X]

open Classical in
/-- The probability of an event under a finite law: the mean of its indicator. -/
def prob (p : Law X) (E : X → Prop) : ℝ := mean p fun x ↦ if E x then 1 else 0

/-- The probability of an event is the mean of its indicator, for any decision procedure. -/
theorem prob_eq_mean (p : Law X) (E : X → Prop) [DecidablePred E] :
    prob p E = mean p fun x ↦ if E x then 1 else 0 := by
  unfold prob
  refine congrArg (mean p) (funext fun x ↦ ?_)
  by_cases h : E x <;> simp [h]

/-- A pointwise larger test has a larger mean. -/
theorem mean_le_mean (p : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean p f ≤ mean p g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

/-- A test bounded on the support of a law has its mean bounded by the same constant. -/
theorem mean_le_of_support (p : Law X) {f : X → ℝ} {b : ℝ}
    (h : ∀ x, p.mass x ≠ 0 → f x ≤ b) : mean p f ≤ b := by
  refine le_of_le_of_eq (Finset.sum_le_sum fun x _ ↦ ?_) (mean_const p b)
  by_cases hx : p.mass x = 0
  · rw [hx, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hx) (p.nonneg x)

/-- The mean is additive. -/
private theorem mean_add (p : Law X) (f g : X → ℝ) :
    mean p (fun x ↦ f x + g x) = mean p f + mean p g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

/-- A constant factor leaves the mean. -/
private theorem mean_mul_const (p : Law X) (f : X → ℝ) (c : ℝ) :
    mean p (fun x ↦ f x * c) = mean p f * c := by
  simp only [mean, ← mul_assoc, Finset.sum_mul]

/-- The mean of a fixed input is the test's value there. -/
private theorem mean_fixed [DecidableEq X] (x : X) (f : X → ℝ) : mean (fixed x) f = f x := by
  simp [mean, fixed]

/-- The mass of an outcome is the mean of its indicator. -/
private theorem mass_eq_mean [DecidableEq X] (p : Law X) (x : X) :
    p.mass x = mean p fun y ↦ if y = x then 1 else 0 := by
  simp only [mean, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- An indicator is nonnegative. -/
private theorem ind_nonneg (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by
  split <;> norm_num

/-- Probabilities are nonnegative. -/
theorem prob_nonneg (p : Law X) (E : X → Prop) : 0 ≤ prob p E := by
  classical
  rw [prob_eq_mean]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (p.nonneg x) (ind_nonneg (E x))

/-- A larger event has a larger probability. -/
theorem prob_mono (p : Law X) {E F : X → Prop} (h : ∀ x, E x → F x) : prob p E ≤ prob p F := by
  classical
  rw [prob_eq_mean, prob_eq_mean]
  refine mean_le_mean p fun x ↦ ?_
  by_cases hE : E x
  · simp [hE, h x hE]
  · by_cases hF : F x <;> simp [hE, hF]

/-- The indicator of an event implying `A ∨ B` is at most the sum of their indicators. -/
private theorem ind_le_add {P A B : Prop} [Decidable P] [Decidable A] [Decidable B]
    (h : P → A ∨ B) :
    (if P then (1 : ℝ) else 0) ≤ (if A then 1 else 0) + if B then 1 else 0 := by
  by_cases hP : P
  · rcases h hP with hA | hB
    · by_cases hB : B <;> simp [hP, hA, hB]
    · by_cases hA : A <;> simp [hP, hA, hB]
  · by_cases hA : A <;> by_cases hB : B <;> simp [hP, hA, hB]

/-- The union bound for two events. -/
theorem prob_or_le (p : Law X) (E F : X → Prop) :
    prob p (fun x ↦ E x ∨ F x) ≤ prob p E + prob p F := by
  classical
  rw [prob_eq_mean, prob_eq_mean, prob_eq_mean, ← mean_add]
  exact mean_le_mean p fun x ↦ ind_le_add id

/-- A law has an outcome. -/
private theorem nonempty_of_law (p : Law X) : Nonempty X := by
  rcases isEmpty_or_nonempty X with h | h
  · have ht := p.total
    simp at ht
  · exact h

end Events

/-! ## One reply -/

section One

variable {α γ : Type*} [Fintype α]

/-- A density bound at most `D` times uniform has `0 ≤ D`. -/
theorem density_nonneg (p : Law α) {D : ℝ} (hp : ∀ x, p.mass x ≤ D / Fintype.card α) :
    0 ≤ D := by
  obtain ⟨x⟩ := nonempty_of_law p
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have h : 0 ≤ D / Fintype.card α * Fintype.card α :=
    mul_nonneg ((p.nonneg x).trans (hp x)) hN.le
  rwa [div_mul_cancel₀ _ hN.ne'] at h

/-- **A target set.** If the projection `f` of a reply takes each value with probability at
most `ρ`, it falls in a set `T` with probability at most `|T| ρ`. -/
theorem prob_mem_le [DecidableEq γ] (p : Law α) (f : α → γ) {ρ : ℝ}
    (hρ : ∀ c, prob p (fun x ↦ f x = c) ≤ ρ) (T : Finset γ) :
    prob p (fun x ↦ f x ∈ T) ≤ T.card * ρ := by
  have h : prob p (fun x ↦ f x ∈ T) = ∑ c ∈ T, prob p (fun x ↦ f x = c) := by
    simp only [prob_eq_mean, mean]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_ite_eq]
  rw [h, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun c _ ↦ hρ c

/-- **A point of a projection, from a density.** If every fiber of `f` holds at most a
`1 / B` share of `α`, a reply whose masses are at most `D` times uniform has `f` equal to a
given value with probability at most `D / B`. -/
theorem prob_eq_le_of_density [DecidableEq γ] (p : Law α) (f : α → γ) {B : ℕ} (hB : 0 < B)
    (hf : ∀ c, fiberSize f c * B ≤ Fintype.card α) {D : ℝ}
    (hp : ∀ x, p.mass x ≤ D / Fintype.card α) (c : γ) :
    prob p (fun x ↦ f x = c) ≤ D / B := by
  have hD := density_nonneg p hp
  have hN : (0 : ℝ) < Fintype.card α := by
    have := nonempty_of_law p
    exact_mod_cast Fintype.card_pos
  have hfib : (fiberSize f c : ℝ) ≤ Fintype.card α / B := by
    rw [le_div_iff₀ (by exact_mod_cast hB)]
    exact_mod_cast hf c
  have hcount : (∑ x : α, if f x = c then (1 : ℝ) else 0) = fiberSize f c := by
    rw [Finset.sum_boole, fiberSize]
  rw [prob_eq_mean]
  calc mean p (fun x ↦ if f x = c then 1 else 0)
      ≤ ∑ x : α, D / Fintype.card α * (if f x = c then 1 else 0) :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_right (hp x) (ind_nonneg (f x = c))
    _ = D / Fintype.card α * fiberSize f c := by rw [← Finset.mul_sum, hcount]
    _ ≤ D / Fintype.card α * (Fintype.card α / B) :=
        mul_le_mul_of_nonneg_left hfib (div_nonneg hD hN.le)
    _ = D / B := by field_simp

end One

/-! ## Replies drawn in order -/

section Replies

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **`n` replies drawn in order**: the reply at index `i` is drawn from `K h`, where `h` is
the list of the replies before it. -/
def replies (K : List α → Law α) : (n : ℕ) → Law (Fin n → α)
  | 0 => fixed Fin.elim0
  | n + 1 => step (K []) fun a ↦
      step (replies (fun h ↦ K (a :: h)) n) fun us ↦ fixed (Fin.cons a us)

/-- The replies before index `i`, in order. -/
def before {α : Type*} {n : ℕ} (us : Fin n → α) (i : ℕ) : List α := (List.ofFn us).take i

/-- No reply comes before the first. -/
theorem before_zero {α : Type*} {n : ℕ} (us : Fin n → α) : before us 0 = [] := List.take_zero

/-- The replies before index `i + 1` of `a` followed by `us` are `a` and those before `i`. -/
theorem before_cons_succ {α : Type*} {n : ℕ} (a : α) (us : Fin n → α) (i : ℕ) :
    before (Fin.cons a us : Fin (n + 1) → α) (i + 1) = a :: before us i := by
  simp [before, List.ofFn_succ]

/-- The replies before index `i < n` number `i`. -/
theorem length_before {α : Type*} {n : ℕ} (us : Fin n → α) (i : Fin n) :
    (before us i).length = i := by
  simp [before, i.isLt.le]

/-- The mean of no replies. -/
theorem mean_replies_zero (K : List α → Law α) (g : (Fin 0 → α) → ℝ) :
    mean (replies K 0) g = g Fin.elim0 :=
  mean_fixed _ _

/-- The mean of `n + 1` replies: the first, then the others given it. -/
theorem mean_replies_succ (K : List α → Law α) (n : ℕ) (g : (Fin (n + 1) → α) → ℝ) :
    mean (replies K (n + 1)) g = mean (K []) fun a ↦
      mean (replies (fun h ↦ K (a :: h)) n) fun us ↦ g (Fin.cons a us) := by
  simp only [replies, mean_step, mean_fixed]

/-- **Independent replies** are replies drawn in order from a law ignoring the history. -/
theorem replies_const (p : Law α) (n : ℕ) : replies (fun _ ↦ p) n = iid p n := by
  induction n with
  | zero =>
    refine Law.ext_mass fun us ↦ ?_
    simp [replies, fixed, iid, Subsingleton.elim Fin.elim0 us]
  | succ n ih =>
    refine Law.ext_mass fun us ↦ ?_
    rw [mass_eq_mean, mass_eq_mean (iid p _), mean_replies_succ, mean_iid_succ]
    simp only [ih]

omit [Fintype α] [DecidableEq α] in
/-- An event at some index of `a` followed by `us`: at the first, or at a later one. -/
private theorem exists_cons {n : ℕ} (E : List α → α → Prop) (a : α) (us : Fin n → α) :
    (∃ i : Fin (n + 1), E (before (Fin.cons a us : Fin (n + 1) → α) i)
        ((Fin.cons a us : Fin (n + 1) → α) i)) →
      E [] a ∨ ∃ i : Fin n, E (a :: before us i) (us i) := by
  rintro ⟨i, hi⟩
  refine Fin.cases (fun h ↦ Or.inl ?_) (fun j h ↦ Or.inr ⟨j, ?_⟩) i hi
  · simpa [before_zero] using h
  · simpa [Fin.val_succ, before_cons_succ] using h

omit [Fintype α] [DecidableEq α] in
/-- A sum over the indices of `a` followed by `us`: the first, then the later ones. -/
private theorem sum_cons {n : ℕ} (ε : List α → ℝ) (a : α) (us : Fin n → α) :
    ∑ i : Fin (n + 1), ε (before (Fin.cons a us : Fin (n + 1) → α) i) =
      ε [] + ∑ i : Fin n, ε (a :: before us i) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, before_zero, Fin.val_succ, before_cons_succ]

/-- **The union bound along the replies.** Let the event at index `i` depend on the reply
there and on the replies before it, and let its probability under `K h` be at most `ε h`
for every history `h`. Then some event occurs with probability at most the mean of the sum
of `ε` over the histories of the `n` indices. -/
theorem prob_exists_le (K : List α → Law α) (E : List α → α → Prop) (ε : List α → ℝ)
    (hε : ∀ h, prob (K h) (E h) ≤ ε h) (n : ℕ) :
    prob (replies K n) (fun us ↦ ∃ i : Fin n, E (before us i) (us i)) ≤
      mean (replies K n) fun us ↦ ∑ i : Fin n, ε (before us i) := by
  classical
  induction n generalizing K E ε with
  | zero =>
    rw [prob_eq_mean, mean_replies_zero, mean_replies_zero]
    simp
  | succ n ih =>
    rw [prob_eq_mean, mean_replies_succ, mean_replies_succ]
    have later (a : α) := ih (fun h ↦ K (a :: h)) (fun h ↦ E (a :: h)) (fun h ↦ ε (a :: h))
      (fun h ↦ hε (a :: h))
    have first (a : α) :
        (mean (replies (fun h ↦ K (a :: h)) n) fun us ↦
          if ∃ i : Fin (n + 1), E (before (Fin.cons a us : Fin (n + 1) → α) i)
            ((Fin.cons a us : Fin (n + 1) → α) i) then 1 else 0) ≤
        (if E [] a then 1 else 0) + mean (replies (fun h ↦ K (a :: h)) n) fun us ↦
          ∑ i : Fin n, ε (a :: before us i) := by
      refine (mean_le_mean _ fun us ↦ ind_le_add (exists_cons E a us)).trans ?_
      rw [mean_add, mean_const]
      have h := later a
      rw [prob_eq_mean] at h
      exact add_le_add_right h _
    refine (mean_le_mean _ first).trans ?_
    rw [mean_add, ← prob_eq_mean]
    refine (add_le_add_left (hε []) _).trans (le_of_eq ?_)
    rw [← mean_const (K []) (ε []), ← mean_add]
    refine congrArg (mean (K [])) (funext fun a ↦ ?_)
    rw [← mean_const (replies (fun h ↦ K (a :: h)) n) (ε []), ← mean_add]
    exact congrArg (mean _) (funext fun us ↦ (sum_cons ε a us).symm)

/-- The union bound along the replies, with a bound on the sum on the support. -/
theorem prob_exists_le_of_budget (K : List α → Law α) (E : List α → α → Prop)
    (ε : List α → ℝ) (hε : ∀ h, prob (K h) (E h) ≤ ε h) (n : ℕ) {b : ℝ}
    (hb : ∀ us, (replies K n).mass us ≠ 0 → ∑ i : Fin n, ε (before us i) ≤ b) :
    prob (replies K n) (fun us ↦ ∃ i : Fin n, E (before us i) (us i)) ≤ b :=
  (prob_exists_le K E ε hε n).trans (mean_le_of_support _ hb)

variable {γ : Type*} [DecidableEq γ]

/-- **Hitting a target set chosen from the earlier replies.** If under `K h` the projection
`f` takes each value with probability at most `ρ h`, the probability that some reply has
`f` in the set `T h` of its history `h` is at most the mean of `∑ i, |T h_i| ρ h_i`. -/
theorem prob_hit_le (K : List α → Law α) (f : α → γ) (ρ : List α → ℝ)
    (hρ : ∀ h c, prob (K h) (fun x ↦ f x = c) ≤ ρ h) (T : List α → Finset γ) (n : ℕ) :
    prob (replies K n) (fun us ↦ ∃ i : Fin n, f (us i) ∈ T (before us i)) ≤
      mean (replies K n) fun us ↦ ∑ i : Fin n, (T (before us i)).card * ρ (before us i) :=
  prob_exists_le K (fun h x ↦ f x ∈ T h) (fun h ↦ (T h).card * ρ h)
    (fun h ↦ prob_mem_le (K h) f (hρ h) (T h)) n

omit [Fintype α] [DecidableEq α] in
/-- A reply whose projection equals that of an earlier reply. -/
private theorem collision_hit {n : ℕ} (f : α → γ) (us : Fin n → α) {i j : Fin n} (hij : i < j)
    (h : f (us i) = f (us j)) : f (us j) ∈ ((before us j).map f).toFinset := by
  have hi : i.val < (before us j).length := by rw [length_before]; exact hij
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨us i, List.mem_iff_getElem.mpr ⟨i, hi, ?_⟩, h⟩)
  simp [before]

/-- **Collisions of a projection.** If under `K h` the projection `f` takes each value with
probability at most `ρ h ≥ 0`, two replies have the same projection with probability at
most the mean of `∑ j, j ρ h_j`: the reply at index `j` against the `j` before it. -/
theorem prob_collision_le (K : List α → Law α) (f : α → γ) (ρ : List α → ℝ)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hρ : ∀ h c, prob (K h) (fun x ↦ f x = c) ≤ ρ h) (n : ℕ) :
    prob (replies K n) (fun us ↦ ∃ i j : Fin n, i < j ∧ f (us i) = f (us j)) ≤
      mean (replies K n) fun us ↦ ∑ j : Fin n, (j : ℝ) * ρ (before us j) := by
  refine (prob_mono _ fun us ⟨i, j, hij, h⟩ ↦ ⟨j, collision_hit f us hij h⟩).trans
    ((prob_hit_le K f ρ hρ (fun h ↦ (h.map f).toFinset) n).trans
      (mean_le_mean _ fun us ↦ Finset.sum_le_sum fun j _ ↦ ?_))
  refine mul_le_mul_of_nonneg_right ?_ (hρ0 _)
  have h := (List.toFinset_card_le (List.map f (before us j))).trans_eq (List.length_map _)
  rw [length_before] at h
  exact_mod_cast h

/-- The indices below `n` sum to `n (n - 1) / 2`. -/
theorem sum_fin_val (n : ℕ) : ∑ j : Fin n, (j : ℝ) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ)) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Collisions at a constant point bound.** If under every `K h` the projection takes each
value with probability at most `ρ`, two of `n` replies have the same projection with
probability at most `n (n - 1) / 2 * ρ`. -/
theorem collision_le_const (K : List α → Law α) (f : α → γ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ h c, prob (K h) (fun x ↦ f x = c) ≤ ρ) (n : ℕ) :
    prob (replies K n) (fun us ↦ ∃ i j : Fin n, i < j ∧ f (us i) = f (us j)) ≤
      n * (n - 1) / 2 * ρ := by
  refine (prob_collision_le K f (fun _ ↦ ρ) (fun _ ↦ hρ0) hρ n).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, sum_fin_val, mean_const]

/-- **Target sets at a constant point bound.** If under every `K h` the projection takes each
value with probability at most `ρ`, and each set chosen from the earlier replies has at most
`m` values, some of `n` replies hits its set with probability at most `n m ρ`. -/
theorem mem_le_const (K : List α → Law α) (f : α → γ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ h c, prob (K h) (fun x ↦ f x = c) ≤ ρ) (T : List α → Finset γ) {m : ℕ}
    (hT : ∀ h, (T h).card ≤ m) (n : ℕ) :
    prob (replies K n) (fun us ↦ ∃ i : Fin n, f (us i) ∈ T (before us i)) ≤ n * m * ρ := by
  refine (prob_exists_le K (fun h x ↦ f x ∈ T h) (fun _ ↦ m * ρ) (fun h ↦ ?_) n).trans
    (le_of_eq ?_)
  · exact (prob_mem_le _ f (hρ h) (T h)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hT h) hρ0)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean_const]
    ring

/-- **A fixed value at a constant point bound.** Some of `n` replies has projection `c` with
probability at most `n ρ`. -/
theorem hit_le_const (K : List α → Law α) (f : α → γ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ h c, prob (K h) (fun x ↦ f x = c) ≤ ρ) (c : γ) (n : ℕ) :
    prob (replies K n) (fun us ↦ ∃ i : Fin n, f (us i) = c) ≤ n * ρ := by
  refine (prob_mono _ fun us ⟨i, h⟩ ↦ ⟨i, Finset.mem_singleton.mpr h⟩).trans
    ((mem_le_const K f hρ0 hρ (fun _ ↦ {c}) (m := 1)
      (fun _ ↦ le_of_eq (Finset.card_singleton c)) n).trans (le_of_eq ?_))
  simp

variable [Nonempty α]

omit [DecidableEq α] in
/-- A uniform reply has density one. -/
theorem uniform_density (x : α) : (uniform α).mass x ≤ 1 / Fintype.card α := by
  simp [uniform]

omit [DecidableEq α] in
/-- A uniform reply has each projection value with probability at most `1 / B`. -/
theorem uniform_point (f : α → γ) {B : ℕ} (hB : 0 < B)
    (hf : ∀ c, fiberSize f c * B ≤ Fintype.card α) (c : γ) :
    prob (uniform α) (fun x ↦ f x = c) ≤ 1 / B :=
  prob_eq_le_of_density _ f hB hf uniform_density c

/-- **The birthday bound.** Among `n` independent uniform replies, two have the same
projection with probability at most `n (n - 1) / (2 B)`, when every fiber of the projection
holds at most a `1 / B` share. -/
theorem iid_collision_le (f : α → γ) {B : ℕ} (hB : 0 < B)
    (hf : ∀ c, fiberSize f c * B ≤ Fintype.card α) (n : ℕ) :
    prob (iid (uniform α) n) (fun us ↦ ∃ i j : Fin n, i < j ∧ f (us i) = f (us j)) ≤
      n * (n - 1) / (2 * B) := by
  rw [← replies_const]
  refine (collision_le_const _ f (by positivity) (fun _ ↦ uniform_point f hB hf) n).trans
    (le_of_eq ?_)
  field_simp

/-- **A target set chosen from the earlier replies, for independent uniform replies.** If
each set has at most `m` values, some reply hits its set with probability at most
`n m / B`. -/
theorem iid_mem_le (f : α → γ) {B : ℕ} (hB : 0 < B)
    (hf : ∀ c, fiberSize f c * B ≤ Fintype.card α) (T : List α → Finset γ) {m : ℕ}
    (hT : ∀ h, (T h).card ≤ m) (n : ℕ) :
    prob (iid (uniform α) n) (fun us ↦ ∃ i : Fin n, f (us i) ∈ T (before us i)) ≤
      n * m / B := by
  rw [← replies_const]
  refine (mem_le_const _ f (by positivity) (fun _ ↦ uniform_point f hB hf) T hT n).trans
    (le_of_eq ?_)
  ring

/-- **A fixed value.** Some of `n` independent uniform replies has projection `c` with
probability at most `n / B`. -/
theorem iid_hit_le (f : α → γ) {B : ℕ} (hB : 0 < B)
    (hf : ∀ c, fiberSize f c * B ≤ Fintype.card α) (c : γ) (n : ℕ) :
    prob (iid (uniform α) n) (fun us ↦ ∃ i : Fin n, f (us i) = c) ≤ n / B := by
  rw [← replies_const]
  refine (hit_le_const _ f (by positivity) (fun _ ↦ uniform_point f hB hf) c n).trans
    (le_of_eq ?_)
  ring

end Replies

/-! ## Marks -/

section Marks

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
/-- The number of marked replies: the indices whose reply satisfies `E` at its history. -/
def marks {n : ℕ} (E : List α → α → Prop) (us : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ E (before us i) (us i)).card

omit [Fintype α] [DecidableEq α] in
/-- The marks of `a` followed by `us`: that of the first, then those of the later ones. -/
theorem marks_cons {n : ℕ} (E : List α → α → Prop) [∀ h, DecidablePred (E h)] (a : α)
    (us : Fin n → α) :
    marks E (Fin.cons a us : Fin (n + 1) → α) =
      (if E [] a then 1 else 0) + marks (fun h ↦ E (a :: h)) us := by
  classical
  have h (m : ℕ) (F : Fin m → Prop) [DecidablePred F] :
      (Finset.univ.filter F).card = ∑ i, if F i then 1 else 0 := by
    rw [Finset.card_filter]
  simp only [marks]
  rw [h, h, Fin.sum_univ_succ]
  simp only [Fin.val_zero, before_zero, Fin.cons_zero, Fin.val_succ, before_cons_succ,
    Fin.cons_succ]

/-- **The binomial moment of the marks.** If each reply is marked with probability at most
`q` given the replies before it, the mean of `choose (marks) j` is at most
`choose n j * q ^ j`. -/
theorem mean_choose_marks_le (K : List α → Law α) (E : List α → α → Prop) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : ∀ h, prob (K h) (E h) ≤ q) (n j : ℕ) :
    mean (replies K n) (fun us ↦ ((marks E us).choose j : ℝ)) ≤ n.choose j * q ^ j := by
  classical
  induction n generalizing K E j with
  | zero =>
    rw [mean_replies_zero]
    cases j <;> simp [marks]
  | succ n ih =>
    rw [mean_replies_succ]
    cases j with
    | zero => simp [mean_const]
    | succ k =>
      have inner (a : α) :
          (mean (replies (fun h ↦ K (a :: h)) n) fun us ↦
            ((marks E (Fin.cons a us : Fin (n + 1) → α)).choose (k + 1) : ℝ)) ≤
          n.choose (k + 1) * q ^ (k + 1) + (if E [] a then 1 else 0) * (n.choose k * q ^ k) := by
        have h₁ := ih (fun h ↦ K (a :: h)) (fun h ↦ E (a :: h)) (fun h ↦ hq (a :: h)) (k + 1)
        have h₂ := ih (fun h ↦ K (a :: h)) (fun h ↦ E (a :: h)) (fun h ↦ hq (a :: h)) k
        simp only [marks_cons]
        by_cases ha : E [] a
        · have pascal (c : ℕ) :
              ((1 + c).choose (k + 1) : ℝ) = (c.choose (k + 1) : ℝ) + c.choose k := by
            rw [add_comm, Nat.choose_succ_succ']
            push_cast
            ring
          simp only [ha, ↓reduceIte, one_mul, pascal]
          rw [mean_add]
          linarith
        · simp only [ha, ↓reduceIte, zero_add, zero_mul, add_zero]
          exact h₁
      refine (mean_le_mean _ inner).trans ?_
      rw [mean_add, mean_const, mean_mul_const, ← prob_eq_mean, Nat.choose_succ_succ']
      have hc : (0 : ℝ) ≤ n.choose k * q ^ k := by positivity
      have h := mul_le_mul_of_nonneg_right (hq []) hc
      have hs : q * (n.choose k * q ^ k) = n.choose k * q ^ (k + 1) := by ring
      push_cast
      linarith

/-- **More than `k` marks.** If each reply is marked with probability at most `q` given the
replies before it, more than `k` of `n` replies are marked with probability at most
`choose n (k + 1) * q ^ (k + 1)`. -/
theorem prob_marks_le (K : List α → Law α) (E : List α → α → Prop) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ h, prob (K h) (E h) ≤ q) (n k : ℕ) :
    prob (replies K n) (fun us ↦ k < marks E us) ≤ n.choose (k + 1) * q ^ (k + 1) := by
  refine le_trans ?_ (mean_choose_marks_le K E hq0 hq n (k + 1))
  rw [prob_eq_mean]
  refine mean_le_mean _ fun us ↦ ?_
  split_ifs with h
  · exact Nat.one_le_cast.mpr (Nat.choose_pos h)
  · positivity

/-- More than `k` marks, with `choose n (k + 1) ≤ n ^ (k + 1)`. -/
theorem prob_marks_le_pow (K : List α → Law α) (E : List α → α → Prop) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ h, prob (K h) (E h) ≤ q) (n k : ℕ) :
    prob (replies K n) (fun us ↦ k < marks E us) ≤ (n * q) ^ (k + 1) := by
  refine (prob_marks_le K E hq0 hq n k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n (k + 1))
    (by positivity)

end Marks

/-! ## Laws through kernels -/

section Kernels

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The probability of an output event: the mean of its conditional probability. -/
theorem prob_step (p : Law X) (K : X → Law Y) (E : Y → Prop) :
    prob (step p K) E = mean p fun x ↦ prob (K x) E := by
  classical
  simp only [prob_eq_mean, mean_step]

/-- The probability of an event of a function of the input. -/
theorem prob_map [DecidableEq Y] (p : Law X) (g : X → Y) (E : Y → Prop) :
    prob (step p fun x ↦ fixed (g x)) E = prob p fun x ↦ E (g x) := by
  classical
  rw [prob_step, prob_eq_mean]
  refine congrArg (mean p) (funext fun x ↦ ?_)
  rw [prob_eq_mean, mean_fixed]

/-- An event of conditional probability at most `ρ` at every input has probability at most
`ρ`. -/
theorem prob_step_le (p : Law X) (K : X → Law Y) (E : Y → Prop) {ρ : ℝ}
    (h : ∀ x, prob (K x) E ≤ ρ) : prob (step p K) E ≤ ρ := by
  rw [prob_step]
  exact mean_le_of_support p fun x _ ↦ h x

/-- A function of the first component of an equivalence, at a uniform input, has the law of
the first factor's. -/
theorem prob_uniform_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α]
    [Nonempty β] (e : α ≃ β × γ) (P : β → Prop) :
    prob (uniform α) (fun a ↦ P (e a).1) = prob (uniform β) P := by
  classical
  have : Nonempty γ := ⟨(e (Classical.arbitrary α)).2⟩
  have hγ : (Fintype.card γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ a : α, if P (e a).1 then (1 : ℝ) else 0) =
      Fintype.card γ * ∑ b : β, if P b then (1 : ℝ) else 0 := by
    rw [Fintype.sum_equiv e _ (fun z : β × γ ↦ if P z.1 then (1 : ℝ) else 0) (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : P b <;> simp [hb]
  simp only [prob_eq_mean, mean, uniform, ← Finset.mul_sum]
  rw [hsum, Fintype.card_congr e, Fintype.card_prod]
  push_cast
  field_simp

/-- A function of the second component of an equivalence, at a uniform input, has the law
of the second factor's. -/
theorem prob_uniform_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α]
    [Nonempty γ] (e : α ≃ β × γ) (P : γ → Prop) :
    prob (uniform α) (fun a ↦ P (e a).2) = prob (uniform γ) P :=
  prob_uniform_fst (e.trans (Equiv.prodComm β γ)) P

/-- A uniform input equals a given value with probability one over the size. -/
theorem prob_uniform_eq {α : Type*} [Fintype α] [Nonempty α] (c : α) :
    prob (uniform α) (fun x ↦ x = c) = 1 / Fintype.card α := by
  classical
  simp [prob_eq_mean, mean, uniform]

/-- A fiber of the second component of an equivalence has the size of the first factor. -/
theorem fiberSize_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (e : α ≃ β × γ) (g : α → γ) (hg : ∀ a, g a = (e a).2) (c : γ) :
    fiberSize g c = Fintype.card β := by
  rw [fiberSize, Finset.card_filter,
    Fintype.sum_equiv e _ (fun z : β × γ ↦ if z.2 = c then 1 else 0) (fun a ↦ by rw [hg]),
    Fintype.sum_prod_type]
  simp

/-- A law uniform on a nonempty set has density the inverse of its share. -/
theorem density_uniformOn {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {s : Finset X}
    (hs : s.Nonempty) (x : X) :
    (uniformOn s).mass x ≤ Fintype.card X / s.card / Fintype.card X := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [uniformOn_mass hs, div_div_cancel_left₀ hX]
  split
  · exact le_rfl
  · positivity

end Kernels

/-! ## Projections of a Keccak state -/

section Keccak

/-- The capacity of a state: its last 512 bits, lanes `17` to `24`. -/
def capacity (u : KeccakState) : Fin 8 → UInt64 := fun i ↦ Keccak.lane u (17 + i)

/-- The digest of a state: its first 256 bits, lanes `0` to `3`. -/
def digest (u : KeccakState) : Fin 4 → UInt64 := fun i ↦ Keccak.lane u i

/-- `2^(64 m)` values of `m` lanes. -/
private theorem card_lanes (m : ℕ) : Fintype.card (Fin m → UInt64) = 2 ^ (64 * m) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_uint64, ← pow_mul]

/-- A capacity is the value of `2^1088` states. -/
theorem fiber_capacity (c : Fin 8 → UInt64) :
    fiberSize capacity c * 2 ^ 512 = Fintype.card KeccakState := by
  have h := fiberSize_snd (splitEquiv 17 (by norm_num) :
      KeccakState ≃ (Fin 17 → UInt64) × (Fin 8 → UInt64)) capacity
    (fun u ↦ funext fun i ↦ (splitEquiv_snd 17 (by norm_num) u i).symm) c
  rw [h, card_lanes, card_kstate, ← pow_add]

/-- A digest is the value of `2^1344` states. -/
theorem fiber_digest (c : Fin 4 → UInt64) :
    fiberSize digest c * 2 ^ 256 = Fintype.card KeccakState := by
  have h := fiberSize_snd ((splitEquiv 4 (by norm_num)).trans (Equiv.prodComm _ _) :
      KeccakState ≃ (Fin 21 → UInt64) × (Fin 4 → UInt64)) digest
    (fun u ↦ funext fun i ↦ (splitEquiv_fst 4 (by norm_num) u i).symm) c
  rw [h, card_lanes, card_kstate, ← pow_add]

/-- A reply whose masses are at most `D` times uniform has a given digest with probability
at most `D / 2^256`. -/
theorem prob_digest_le {p : Law KeccakState} {D : ℝ}
    (hp : ∀ x, p.mass x ≤ D / Fintype.card KeccakState) (c : Fin 4 → UInt64) :
    prob p (fun u ↦ digest u = c) ≤ D / 2 ^ 256 := by
  have h := prob_eq_le_of_density p digest (B := 2 ^ 256) (by positivity)
    (fun c ↦ (fiber_digest c).le) hp c
  exact_mod_cast h

/-- The 21 lanes after the challenge's four: lanes `4` to `16`, then the capacity. -/
def restEquiv : Duplex.Rest ≃ (Fin 13 → UInt64) × (Fin 8 → UInt64) :=
  (Equiv.arrowCongr (finSumFinEquiv (m := 13) (n := 8)).symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- The second part of `restEquiv` is lanes `17` to `24` of the state. -/
theorem restEquiv_snd (r : Duplex.Rest) (i : Fin 8) :
    (restEquiv r).2 i = r ⟨13 + i, by omega⟩ := by
  change r (finSumFinEquiv (Sum.inr i)) = _
  rw [finSumFinEquiv_apply_right]
  rfl

/-- The last part of `powEquiv` is that of `splitEquiv 4`. -/
private theorem powEquiv_snd (u : KeccakState) :
    (powEquiv u).2 = (splitEquiv 4 (by norm_num) u).2 := rfl

/-- Lane `4 + k` of an assembled state is lane `k` of its last part. -/
theorem lane_powEquiv_symm (z : (E × UInt64) × Duplex.Rest) (k : ℕ) (hk : k < 21) :
    Keccak.lane (powEquiv.symm z) (4 + k) = z.2 ⟨k, hk⟩ := by
  have h := splitEquiv_snd 4 (by norm_num) (powEquiv.symm z) ⟨k, hk⟩
  rw [← powEquiv_snd, Equiv.apply_symm_apply] at h
  exact h.symm

/-- The capacity of an assembled state is read from its last part. -/
theorem capacity_powEquiv_symm (z : (E × UInt64) × Duplex.Rest) :
    capacity (powEquiv.symm z) = (restEquiv z.2).2 := by
  funext i
  rw [restEquiv_snd, capacity, show 17 + (i : ℕ) = 4 + (13 + i) by omega,
    lane_powEquiv_symm z (13 + i) (by omega)]

/-- **The capacity of a filled reply is uniform**, whatever its work bit and challenge. -/
theorem prob_capacity_fill (b : Bool) (x : E) (c : Fin 8 → UInt64) :
    prob (Duplex.fill b x) (fun u ↦ capacity u = c) = (1 / 2) ^ 512 := by
  have hr : prob (uniform Duplex.Rest) (fun r ↦ (restEquiv r).2 = c) = (1 / 2) ^ 512 := by
    rw [prob_uniform_snd restEquiv (fun d ↦ d = c), prob_uniform_eq, card_lanes,
      show 64 * 8 = 512 from rfl, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
  rw [Duplex.fill, prob_step]
  refine (congrArg (mean _) (funext fun w ↦ ?_)).trans (mean_const _ ((1 / 2) ^ 512))
  rw [prob_map]
  simp only [capacity_powEquiv_symm]
  exact hr

/-- The capacity of a reply filled at a drawn challenge is uniform. -/
theorem prob_capacity_step_fill (q : Law E) (b : Bool) (c : Fin 8 → UInt64) :
    prob (step q (Duplex.fill b)) (fun u ↦ capacity u = c) = (1 / 2) ^ 512 := by
  rw [prob_step]
  exact (congrArg (mean q) (funext fun x ↦ prob_capacity_fill b x c)).trans (mean_const _ _)

/-- The capacity of a uniform reply with a given challenge is uniform. -/
theorem prob_capacity_fiber (x : E) (c : Fin 8 → UInt64) :
    prob (Duplex.fiber x) (fun u ↦ capacity u = c) = (1 / 2) ^ 512 := by
  rw [Duplex.fiber, prob_step]
  exact (congrArg (mean _) (funext fun b ↦ prob_capacity_fill b x c)).trans (mean_const _ _)

/-- The capacity of a uniform reply is uniform. -/
theorem prob_capacity_uniform (c : Fin 8 → UInt64) :
    prob (uniform KeccakState) (fun u ↦ capacity u = c) = (1 / 2) ^ 512 := by
  rw [Duplex.uniform_eq, prob_step]
  exact (congrArg (mean _) (funext fun x ↦ prob_capacity_fiber x c)).trans (mean_const _ _)

/-- `2^512` is twice `2^511`, and so on: the powers of two the bounds below compare. -/
private theorem two_pow_succ (k : ℕ) : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k

/-- Half the ordered pairs, at a point bound `1 / t`, are at most `n^2 / (2 t)`. -/
private theorem pairs_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (n : ℝ) * (n - 1) / 2 * (1 / t) ≤ n ^ 2 / (2 * t) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [show (n : ℝ) * (n - 1) / 2 * (1 / t) = (n ^ 2 - n) / (2 * t) by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **`Cap` for replies drawn in order** (N.3.3, N.3.10). If the capacity of every reply is
uniform given the replies before it, two of `n` replies have the same capacity, or one has
capacity zero, with probability at most `n^2 / 2^513 + n / 2^512`. This holds for uniform
replies, for `Duplex.fill`, `Duplex.fiber` and `Duplex.conditional` at any challenge, forced
or not (`prob_capacity_uniform`, `prob_capacity_step_fill`, `prob_capacity_fiber`). -/
theorem cap_le (K : List KeccakState → Law KeccakState)
    (hK : ∀ h c, prob (K h) (fun u ↦ capacity u = c) ≤ (1 / 2) ^ 512) (n : ℕ) :
    prob (replies K n) (fun us ↦ (∃ i j : Fin n, i < j ∧ capacity (us i) = capacity (us j)) ∨
      ∃ i : Fin n, capacity (us i) = 0) ≤ n ^ 2 / 2 ^ 513 + n / 2 ^ 512 := by
  refine (prob_or_le _ _ _).trans (add_le_add
    ((collision_le_const K capacity (by positivity) hK n).trans ?_)
    ((hit_le_const K capacity (by positivity) hK 0 n).trans (le_of_eq ?_)))
  · rw [one_div_pow, two_pow_succ 512]
    exact pairs_le n (by positivity)
  · rw [one_div_pow, mul_one_div]

/-- **`Cap` for independent uniform replies**: at most `n^2 / 2^513 + n / 2^512`. -/
theorem cap_le_iid (n : ℕ) :
    prob (iid (uniform KeccakState) n) (fun us ↦
      (∃ i j : Fin n, i < j ∧ capacity (us i) = capacity (us j)) ∨
        ∃ i : Fin n, capacity (us i) = 0) ≤ n ^ 2 / 2 ^ 513 + n / 2 ^ 512 := by
  rw [← replies_const]
  exact cap_le _ (fun _ c ↦ (prob_capacity_uniform c).le) n

/-- **`Dig` for independent uniform replies** (N.3.3): two of `n` replies have the same
digest with probability at most `n^2 / 2^257`. -/
theorem dig_le_iid (n : ℕ) :
    prob (iid (uniform KeccakState) n) (fun us ↦
      ∃ i j : Fin n, i < j ∧ digest (us i) = digest (us j)) ≤ n ^ 2 / 2 ^ 257 := by
  refine (iid_collision_le digest (B := 2 ^ 256) (by positivity)
    (fun c ↦ (fiber_digest c).le) n).trans ?_
  have h := pairs_le n (t := 2 ^ 256) (by positivity)
  rw [mul_one_div, div_div] at h
  rw [Nat.cast_pow, Nat.cast_ofNat, two_pow_succ 256]
  exact h

/-! ## Forcing -/

/-- The states number the challenges times the values of lane `3` times the other lanes. -/
private theorem card_state_split : (Fintype.card KeccakState : ℝ) =
    Fintype.card E * Fintype.card UInt64 * Fintype.card Duplex.Rest := by
  rw [Fintype.card_congr powEquiv, Fintype.card_prod, Fintype.card_prod]
  push_cast
  ring

/-- **The density of a filled reply.** At a challenge drawn with density at most `D` times
uniform, the reply filled with work bit `b` has density at most `D / bit.mass b`: `2^17 D`
for the winner of a grind. -/
theorem density_step_fill {p : Law E} {D : ℝ} (hp : ∀ x, p.mass x ≤ D / Fintype.card E)
    (b : Bool) (u : KeccakState) :
    (step p (Duplex.fill b)).mass u ≤ D / Duplex.bit.mass b / Fintype.card KeccakState := by
  have hD := density_nonneg p hp
  have hβ := Duplex.bit_pos b
  have hE : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hU : (Fintype.card UInt64 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hR : (Fintype.card Duplex.Rest : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmass : (step p (Duplex.fill b)).mass u = p.mass (challengeOf u) *
      ((Duplex.powLane b).mass (Keccak.lane u 3) * (Fintype.card Duplex.Rest : ℝ)⁻¹) := by
    simp only [step, Duplex.fill_mass, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hlane : (Duplex.powLane b).mass (Keccak.lane u 3) ≤
      (Fintype.card UInt64 : ℝ)⁻¹ / Duplex.bit.mass b := by
    rw [le_div_iff₀ hβ, mul_comm, Duplex.bit_mul_powLane]
    split
    · exact le_rfl
    · positivity
  rw [hmass, card_state_split]
  calc _ ≤ D / Fintype.card E * ((Fintype.card UInt64 : ℝ)⁻¹ / Duplex.bit.mass b *
        (Fintype.card Duplex.Rest : ℝ)⁻¹) :=
      mul_le_mul (hp _) (mul_le_mul_of_nonneg_right hlane (by positivity))
        (mul_nonneg ((Duplex.powLane b).nonneg _) (by positivity))
        (div_nonneg hD (Nat.cast_nonneg _))
    _ = _ := by field_simp

/-- **The density of a reply with a drawn challenge.** At a challenge drawn with density at
most `D` times uniform, the uniform reply with that challenge has density at most `D`. -/
theorem density_step_fiber {p : Law E} {D : ℝ} (hp : ∀ x, p.mass x ≤ D / Fintype.card E)
    (u : KeccakState) : (step p Duplex.fiber).mass u ≤ D / Fintype.card KeccakState := by
  have hE : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS : (Fintype.card KeccakState : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmass : (step p Duplex.fiber).mass u = p.mass (challengeOf u) *
      ((Fintype.card KeccakState : ℝ)⁻¹ * Fintype.card E) := by
    simp only [step, Duplex.fiber_mass, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [hmass]
  calc _ ≤ D / Fintype.card E * ((Fintype.card KeccakState : ℝ)⁻¹ * Fintype.card E) :=
      mul_le_mul_of_nonneg_right (hp _) (by positivity)
    _ = _ := by field_simp

/-- The positions a forced window takes: from `2^17` to `2^20`. -/
def window : Finset Mixed.Position := Finset.Ico ⟨2 ^ 17, by norm_num⟩ ⟨2 ^ 20, by norm_num⟩

/-- A window is forced when its position is at least `2^17` and below `2^20`. -/
theorem mem_window (x : Mixed.Position) : x ∈ window ↔ 2 ^ 17 ≤ x.val ∧ x.val < 2 ^ 20 := by
  simp only [window, Finset.mem_Ico, Fin.le_def, Fin.lt_def]

/-- `7 * 2^17` positions are forced, a share `a = 7 / 2048` of `2^28`. -/
theorem card_window : window.card = 7 * 2 ^ 17 := by
  rw [window, Fin.card_Ico]
  rfl

/-- The six 28-bit windows of a challenge: the positions `QueryBits.decode` reads from it. -/
def windows (x : E) : Fin 6 → Mixed.Position := (QueryBits.block x).2

/-- A challenge is forced when its six windows lie in `window`. -/
def Forced (x : E) : Prop := ∀ i, windows x i ∈ window

/-- The windows are the first part of `QueryBits.block` after the swap. -/
theorem block_swap_fst (x : E) :
    ((QueryBits.block.trans (Equiv.prodComm _ _)) x).1 = windows x := by
  simp [windows]

/-- A reply is marked when its challenge is forced (N.3.7, (S3)). -/
def Marked (u : KeccakState) : Prop := Forced (challengeOf u)

/-- A uniform input lies in a set with probability its share. -/
theorem prob_uniform_mem {α : Type*} [Fintype α] [Nonempty α] (s : Finset α) :
    prob (uniform α) (fun x ↦ x ∈ s) = s.card / Fintype.card α := by
  classical
  rw [prob_eq_mean]
  simp only [mean, uniform, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  ring

/-- A constant factor leaves the mean, on the left. -/
private theorem mean_const_mul {X : Type*} [Fintype X] (p : Law X) (f : X → ℝ) (c : ℝ) :
    mean p (fun x ↦ c * f x) = c * mean p f := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

/-- The mean of a product of tests of independent draws is the product of their means. -/
theorem mean_iid_prod {R : Type*} [Fintype R] (p : Law R) (n : ℕ) (g : R → ℝ) :
    mean (iid p n) (fun x ↦ ∏ i, g (x i)) = mean p g ^ n := by
  induction n with
  | zero => simp [mean_const]
  | succ n ih =>
    rw [mean_iid_succ]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mean_const_mul, ih]
    rw [mean_mul_const, pow_succ']

/-- **A uniform challenge is forced with probability `a^6`**, `a = 7 / 2048`. -/
theorem prob_forced : prob (uniform E) Forced = (7 / 2048) ^ 6 := by
  classical
  have h := prob_uniform_fst (QueryBits.block.trans (Equiv.prodComm _ _))
    (fun w : Fin 6 → Mixed.Position ↦ ∀ i, w i ∈ window)
  simp only [block_swap_fst] at h
  have hP : prob (uniform (Fin 6 → Mixed.Position)) (fun w ↦ ∀ i, w i ∈ window) =
      prob (uniform Mixed.Position) (fun x ↦ x ∈ window) ^ 6 := by
    rw [← iid_uniform, prob_eq_mean, prob_eq_mean, ← mean_iid_prod]
    refine congrArg (mean _) (funext fun w ↦ ?_)
    by_cases hw : ∀ i, w i ∈ window
    · simp [hw]
    · obtain ⟨i, hi⟩ := not_forall.mp hw
      simp only [hw, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  rw [show Forced = fun x ↦ ∀ i, windows x i ∈ window from rfl, h, hP, prob_uniform_mem,
    card_window, Fintype.card_fin]
  norm_num

/-- **A uniform reply is marked with probability `a^6`.** -/
theorem prob_marked : prob (uniform KeccakState) Marked = (7 / 2048) ^ 6 := by
  have h := prob_uniform_fst challengeEquiv Forced
  simp only [challengeEquiv_fst] at h
  exact h.trans prob_forced

/-- **A conditional reply is marked with probability `a^6`**: the grind's winner and its
failed candidates have a uniform challenge. -/
theorem prob_marked_conditional (b : Bool) :
    prob (Duplex.conditional b) Marked = (7 / 2048) ^ 6 := by
  classical
  rw [← prob_forced, Duplex.conditional_eq, prob_step, prob_eq_mean]
  refine congrArg (mean _) (funext fun x ↦ ?_)
  rw [prob_eq_mean]
  refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (mean_const (Duplex.fill b x) _)
  by_cases hu : (Duplex.fill b x).mass u = 0
  · rw [hu, zero_mul, zero_mul]
  · simp only [Marked, Duplex.fill_challenge hu]

open Classical in
/-- The forced challenges. -/
def forcedSet : Finset E := Finset.univ.filter Forced

/-- The forced challenges are a share `a^6` of all. -/
theorem card_forcedSet : (forcedSet.card : ℝ) = (7 / 2048) ^ 6 * Fintype.card E := by
  have hE : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : prob (uniform E) (fun x ↦ x ∈ forcedSet) = prob (uniform E) Forced := by
    refine congrArg (prob _) (funext fun x ↦ ?_)
    simp [forcedSet]
  rw [prob_uniform_mem, prob_forced] at h
  field_simp at h
  linarith

/-- The challenge of a forced window draw: uniform on the forced challenges (N.3.9). -/
def forcedChallenge : Law E := uniformOn forcedSet

/-- **The forced challenge has density `a^-6`.** -/
theorem density_forced (x : E) : forcedChallenge.mass x ≤ (2048 / 7) ^ 6 / Fintype.card E := by
  have hE : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hne : forcedSet.Nonempty := by
    rw [← Finset.card_pos]
    have h : (0 : ℝ) < forcedSet.card := by rw [card_forcedSet]; positivity
    exact_mod_cast h
  refine (density_uniformOn hne x).trans (le_of_eq ?_)
  rw [card_forcedSet]
  field_simp

/-- **The density of a forced winner** (N.3.10): a reply filled with a successful work bit
at a forced challenge has density at most `2^17 a^-6`. -/
theorem density_forced_fill (u : KeccakState) :
    (step forcedChallenge (Duplex.fill true)).mass u ≤
      2 ^ 17 * (2048 / 7) ^ 6 / Fintype.card KeccakState := by
  refine (density_step_fill density_forced true u).trans (le_of_eq ?_)
  rw [show Duplex.bit.mass true = (1 / 2) ^ 17 from rfl, one_div_pow, div_div_eq_mul_div,
    div_one, mul_comm ((2048 / 7 : ℝ) ^ 6)]

/-- **The density of a forced draw**: a uniform reply at a forced challenge has density at
most `a^-6`. -/
theorem density_forced_fiber (u : KeccakState) :
    (step forcedChallenge Duplex.fiber).mass u ≤ (2048 / 7) ^ 6 / Fintype.card KeccakState :=
  density_step_fiber density_forced u

/-- A uniform reply has a given digest with probability at most `2^-256`. -/
theorem prob_digest_uniform (c : Fin 4 → UInt64) :
    prob (uniform KeccakState) (fun u ↦ digest u = c) ≤ 1 / 2 ^ 256 :=
  prob_digest_le uniform_density c

/-- A forced winner has a given digest with probability at most `2^17 a^-6 2^-256`. -/
theorem prob_digest_forced_fill (c : Fin 4 → UInt64) :
    prob (step forcedChallenge (Duplex.fill true)) (fun u ↦ digest u = c) ≤
      2 ^ 17 * (2048 / 7) ^ 6 / 2 ^ 256 :=
  prob_digest_le density_forced_fill c

/-- **Marks among independent uniform replies**: more than `k` of `n` replies are marked
with probability at most `(n a^6)^(k + 1)`. -/
theorem iid_marked_le (n k : ℕ) :
    prob (iid (uniform KeccakState) n) (fun us ↦ k < marks (fun _ ↦ Marked) us) ≤
      (n * (7 / 2048) ^ 6) ^ (k + 1) := by
  rw [← replies_const]
  exact prob_marks_le_pow _ _ (by positivity) (fun _ ↦ prob_marked.le) n k

end Keccak

/-! ## The budgets -/

section Budget

/-- At `n` replies, the capacity, zero capacity and digest bounds sum to at most the first
term of `fastCharge n`. -/
theorem native_terms_le (n : ℕ) :
    (n : ℝ) ^ 2 / 2 ^ 513 + n / 2 ^ 512 + n ^ 2 / 2 ^ 257 ≤ 32 * n ^ 2 * (1 / 2) ^ 256 := by
  have hn : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have h512 : (2 : ℝ) ^ 512 = (2 ^ 256) ^ 2 := by rw [← pow_mul]
  rw [two_pow_succ 512, h512, two_pow_succ 256, one_div_pow]
  generalize ht : (2 : ℝ) ^ 256 = t
  have ht1 : 1 ≤ t := ht ▸ one_le_pow₀ (by norm_num)
  have ht0 : 0 < t := by linarith
  have hsq : t ≤ t ^ 2 := by nlinarith
  calc (n : ℝ) ^ 2 / (2 * t ^ 2) + n / t ^ 2 + n ^ 2 / (2 * t)
      ≤ n ^ 2 / (2 * t) + n ^ 2 / t + n ^ 2 / (2 * t) := by gcongr
    _ = 2 * n ^ 2 * (1 / t) := by field_simp; ring
    _ ≤ 32 * n ^ 2 * (1 / t) := by gcongr; norm_num

/-- **The fast route.** With at most `2^58` replies, the capacity, zero capacity and digest
bounds fit `fastNative`. -/
theorem native_terms_le_fastNative {n : ℕ} (hn : n ≤ 2 ^ 58) :
    (n : ℝ) ^ 2 / 2 ^ 513 + n / 2 ^ 512 + n ^ 2 / 2 ^ 257 ≤ fastNative := by
  refine (native_terms_le n).trans (le_trans ?_ (fastCharge_le hn))
  have h₁ : (0 : ℝ) ≤ n * 2 ^ 28 * (1 / 2) ^ 240 := by positivity
  have h₂ : (0 : ℝ) ≤ 2 ^ 26 * 6 * (1 / 2) ^ 360 := by positivity
  unfold fastCharge
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right h₁) h₂

/-- **The low route.** For one or two attempts, `m ≤ 2^34` replies of which at most
`k ≤ 20` are forced: the capacity and zero capacity bound of `cap_le`, and the digest bound
of `prob_collision_le` with a point bound `2^17 / 2^256` at every reply and
`2^17 a^-6 / 2^256` at the forced ones, fit the first two terms of `collision` in
`LowSelection.clean`, `n^2 (2^-512 + 2^-239) + 20 n 2^-239 a^-6` at `n = 2^34`. -/
theorem low_terms_le {m k : ℕ} (hm : m ≤ 2 ^ 34) (hk : k ≤ 20) :
    (m : ℝ) ^ 2 / 2 ^ 513 + m / 2 ^ 512 +
        (2 ^ 17 * (m * (m - 1) / 2) + k * m * (2 ^ 17 * (2048 / 7) ^ 6)) / 2 ^ 256 ≤
      (2 ^ 34) ^ 2 * ((1 / 2) ^ 512 + (1 / 2) ^ 239) +
        20 * 2 ^ 34 * (1 / 2) ^ 239 * (2048 / 7) ^ 6 := by
  have hx0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx : (m : ℝ) ≤ 2 ^ 34 := by exact_mod_cast hm
  have hk' : (k : ℝ) ≤ 20 := by exact_mod_cast hk
  have h256 : (2 : ℝ) ^ 256 = 2 ^ 17 * 2 ^ 239 := by rw [← pow_add]
  rw [two_pow_succ 512, h256, one_div_pow, one_div_pow]
  generalize hQ : (2 : ℝ) ^ 512 = Q
  generalize hP : (2 : ℝ) ^ 239 = P
  generalize hC : (2048 / 7 : ℝ) ^ 6 = C
  have hQ0 : 0 < Q := hQ ▸ by positivity
  have hP0 : 0 < P := hP ▸ by positivity
  have hC0 : 0 ≤ C := hC ▸ by positivity
  have b1 : (m : ℝ) ^ 2 / 2 + m ≤ (2 ^ 34) ^ 2 := by nlinarith
  have b2 : (m : ℝ) * (m - 1) / 2 ≤ (2 ^ 34) ^ 2 := by nlinarith
  have b3 : (k : ℝ) * m * C ≤ 20 * 2 ^ 34 * C :=
    mul_le_mul_of_nonneg_right (mul_le_mul hk' hx hx0 (by norm_num)) hC0
  have e : (m : ℝ) ^ 2 / (2 * Q) + m / Q +
      (2 ^ 17 * (m * (m - 1) / 2) + k * m * (2 ^ 17 * C)) / (2 ^ 17 * P) =
        (m ^ 2 / 2 + m) / Q + m * (m - 1) / 2 / P + k * m * C / P := by
    field_simp
    ring
  have e' : ((2 : ℝ) ^ 34) ^ 2 * (1 / Q + 1 / P) + 20 * 2 ^ 34 * (1 / P) * C =
      (2 ^ 34) ^ 2 / Q + (2 ^ 34) ^ 2 / P + 20 * 2 ^ 34 * C / P := by
    field_simp
  rw [e, e']
  gcongr

/-- **The low route's budget.** The first two terms of `collision`, sixteen times as
`LowSelection.clean` charges `collision`, fit `clean`. -/
theorem low_collision_le_clean :
    16 * ((2 ^ 34 : ℝ) ^ 2 * ((1 / 2) ^ 512 + (1 / 2) ^ 239) +
      20 * 2 ^ 34 * (1 / 2) ^ 239 * (2048 / 7) ^ 6) ≤ (LowSelection.clean : ℝ) := by
  have h : 16 * ((2 ^ 34 : ℚ) ^ 2 * ((1 / 2) ^ 512 + (1 / 2) ^ 239) +
      20 * 2 ^ 34 * (1 / 2) ^ 239 * (2048 / 7) ^ 6) ≤ LowSelection.clean := by
    decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat] using h'

end Budget

end

end LeanVM.Privacy.Collisions
