module

public import LeanVM.Privacy.Lazy
public import LeanVM.Privacy.Eligibility
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Lazy sampling against independent replies

`Querier.indep` answers every query with an independent uniform element, as if each query
reached a fresh random function. Against a uniform permutation, a record of `k` queries at
distinct inputs with distinct outputs has probability `1 / (N (N - 1) ... (N - k + 1))`
(`Querier.descFactorial_mul_lazy`), and probability zero if two of its distinct inputs
share an output. For a querier that never asks what its earlier answers determine, each
probability under the permutation is at most `∏ i < n, (1 - i / N)⁻¹` times the one under
independent replies (`Querier.lazy_le_indep_nil`), and the total variation between the two
laws is at most `n (n - 1) / (2 N)` (`Querier.tv_lazy_indep_nil`). Both cover forward and
inverse queries.
-/

@[expose] public section

namespace LeanVM.Privacy

universe u

noncomputable section

variable {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]

/-- The uniform law outside `s` is within `|s| / N` of the uniform law. -/
theorem tv_uniformOn_compl (s : Finset α) :
    tv (uniformOn sᶜ) (uniform α) ≤ s.card / Fintype.card α := by
  have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rcases sᶜ.eq_empty_or_nonempty with he | hne
  · have hu : uniformOn sᶜ = uniform α := Law.ext_mass fun y ↦ by
      simp [uniformOn, he, uniform]
    rw [hu, tv]
    simp only [sub_self, abs_zero, Finset.sum_const_zero, zero_div]
    positivity
  · have hc : (0 : ℝ) < (sᶜ).card := Nat.cast_pos.mpr hne.card_pos
    have pointwise : ∀ y, |(uniformOn sᶜ).mass y - (uniform α).mass y| =
        ((uniformOn sᶜ).mass y - (uniform α).mass y) +
          2 * (if y ∈ s then (Fintype.card α : ℝ)⁻¹ else 0) := by
      intro y
      rw [uniformOn_mass hne]
      simp only [uniform, Finset.mem_compl]
      by_cases hy : y ∈ s
      · simp only [hy, not_true_eq_false, ↓reduceIte, zero_sub, abs_neg,
          abs_of_pos (inv_pos.mpr hN)]
        ring
      · simp only [hy, not_false_eq_true, ↓reduceIte, mul_zero, add_zero]
        refine abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hc ?_))
        exact_mod_cast Finset.card_le_univ _
    rw [tv, Finset.sum_congr rfl fun y _ ↦ pointwise y, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Law.total, Law.total, sub_self, zero_add, ← Finset.mul_sum,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    apply le_of_eq
    field_simp

namespace Querier

variable {β : Type u} [Fintype β] [DecidableEq β]

/-- Answer every query with an independent uniform element. -/
def indep : Querier α β → Law β
  | done b => fixed b
  | forward _ f => step (uniform α) fun y ↦ (f y).indep
  | inverse _ f => step (uniform α) fun x ↦ (f x).indep

/-- At a forward query no known pair answers, the lazy reply is uniform on the unused
outputs. -/
theorem forwardReply_fresh {σ : List (α × α)} {x : α} (hx : x ∉ σ.map Prod.fst) :
    forwardReply σ x = uniformOn (outputs σ)ᶜ := by
  have hn : σ.find? (fun p ↦ p.1 = x) = none :=
    List.find?_eq_none.mpr fun p hp h ↦ hx (List.mem_map.mpr ⟨p, hp, by simpa using h⟩)
  simp only [forwardReply, hn]

/-- At an inverse query no known pair answers, the lazy reply is uniform on the unused
inputs. -/
theorem inverseReply_fresh {σ : List (α × α)} {y : α} (hy : y ∉ σ.map Prod.snd) :
    inverseReply σ y = uniformOn (inputs σ)ᶜ := by
  rw [inverseReply, forwardReply_fresh (by simpa [Function.comp_def] using hy), outputs_swap]

/-- A mean of values at most `c` is at most `c`. -/
private theorem mean_le {X : Type*} [Fintype X] (p : Law X) {f : X → ℝ} {c : ℝ}
    (h : ∀ x, f x ≤ c) : mean p f ≤ c :=
  (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (p.nonneg x)).trans
    (by rw [← Finset.sum_mul, p.total, one_mul])

/-- One query: the distance of the replies plus the largest distance of the continuations. -/
private theorem tv_step_le {X Y : Type*} [Fintype X] [Fintype Y] (A B : Law X)
    (K L : X → Law Y) {c : ℝ} (h : ∀ x, tv (K x) (L x) ≤ c) :
    tv (step A K) (step B L) ≤ c + tv A B :=
  (tv_triangle _ (step A L) _).trans
    (add_le_add ((tv_mixture A K L).trans (mean_le A h)) (tv_postprocess A B L))

/-- From known pairs `σ`, a querier asking no determined question within `n` queries is
within `∑ i < n, (|σ| + i) / N` of the querier answered independently. -/
theorem tv_lazy_indep {q : Querier α β} {n : ℕ} (hq : q.AtMost n) {σ : List (α × α)}
    (hf : q.Fresh σ) :
    tv (q.lazy σ) q.indep ≤
      ∑ i ∈ Finset.range n, ((σ.length : ℝ) + i) / Fintype.card α := by
  induction q generalizing n σ with
  | done b =>
    rw [lazy, indep, tv]
    simp only [sub_self, abs_zero, Finset.sum_const_zero, zero_div]
    exact Finset.sum_nonneg fun i _ ↦ by positivity
  | forward x f ih =>
    obtain ⟨hn, hq⟩ := hq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have next : ∀ y, tv ((f y).lazy ((x, y) :: σ)) (f y).indep ≤
        ∑ i ∈ Finset.range m, ((σ.length : ℝ) + 1 + i) / Fintype.card α := fun y ↦ by
      have h := ih y (n := m) (hq y) (hf.2 y)
      rwa [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    rw [lazy, indep, forwardReply_fresh hf.1, Finset.sum_range_succ', Nat.cast_zero, add_zero]
    refine (tv_step_le _ _ _ _ next).trans (add_le_add (le_of_eq ?_) ?_)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    · exact (tv_uniformOn_compl _).trans (div_le_div_of_nonneg_right
        (by exact_mod_cast card_outputs_le σ) (Nat.cast_nonneg _))
  | inverse y f ih =>
    obtain ⟨hn, hq⟩ := hq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have next : ∀ x, tv ((f x).lazy ((x, y) :: σ)) (f x).indep ≤
        ∑ i ∈ Finset.range m, ((σ.length : ℝ) + 1 + i) / Fintype.card α := fun x ↦ by
      have h := ih x (n := m) (hq x) (hf.2 x)
      rwa [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    rw [lazy, indep, inverseReply_fresh hf.1, Finset.sum_range_succ', Nat.cast_zero, add_zero]
    refine (tv_step_le _ _ _ _ next).trans (add_le_add (le_of_eq ?_) ?_)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    · exact (tv_uniformOn_compl _).trans (div_le_div_of_nonneg_right
        (by exact_mod_cast card_inputs_le σ) (Nat.cast_nonneg _))

/-- The sum of the first `n` naturals, divided by `N`. -/
private theorem sum_range_div (n : ℕ) (N : ℝ) :
    ∑ i ∈ Finset.range n, (i : ℝ) / N = n * (n - 1) / (2 * N) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- A querier asking no determined question within `n` queries is within
`n (n - 1) / (2 N)` of the querier answered independently. -/
theorem tv_lazy_indep_nil {q : Querier α β} {n : ℕ} (hq : q.AtMost n) (hf : q.Fresh []) :
    tv (q.lazy []) q.indep ≤ n * (n - 1) / (2 * Fintype.card α) := by
  simpa [sum_range_div] using tv_lazy_indep hq hf

/-- The uniform law on the unused elements gives each at most `1 / (N - k)` when at most
`k < N` elements are used. -/
private theorem uniformOn_compl_le {s : Finset α} {k : ℕ} (hs : s.card ≤ k)
    (hk : k < Fintype.card α) (y : α) :
    (uniformOn sᶜ).mass y ≤ ((Fintype.card α : ℝ) - k)⁻¹ := by
  have hc : (sᶜ).Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
  have hle : (Fintype.card α : ℝ) - k ≤ (sᶜ).card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ s)]
    exact sub_le_sub_left (by exact_mod_cast hs) _
  have hpos : (0 : ℝ) < Fintype.card α - k := sub_pos.mpr (by exact_mod_cast hk)
  rw [uniformOn_mass hc]
  split_ifs
  · exact inv_anti₀ hpos hle
  · exact inv_nonneg.mpr hpos.le

omit [DecidableEq α] [Nonempty α] in
/-- Each factor `N / (N - k - i)` is at least one while `k + n ≤ N`. -/
private theorem one_le_prod {k n : ℕ} (h : k + n ≤ Fintype.card α) :
    (1 : ℝ) ≤ ∏ i ∈ Finset.range n, (Fintype.card α : ℝ) / (Fintype.card α - (k + i)) := by
  have factor : ∀ i ∈ Finset.range n, (1 : ℝ) ≤
      (Fintype.card α : ℝ) / (Fintype.card α - (k + i)) := fun i hi ↦ by
    have : k + i < Fintype.card α := by
      have := Finset.mem_range.mp hi
      omega
    rw [one_le_div (sub_pos.mpr (by exact_mod_cast this))]
    exact sub_le_self _ (by positivity)
  exact Finset.one_le_prod₀ factor

omit [DecidableEq α] [DecidableEq β] in
/-- One fresh query: a reply of mass at most `1 / (N - k)` against a uniform reply. -/
private theorem step_le_step {k m : ℕ} (hk : k + (m + 1) ≤ Fintype.card α) (A : Law α)
    (hA : ∀ y, A.mass y ≤ ((Fintype.card α : ℝ) - k)⁻¹) (L I : α → Law β) (b : β)
    (h : ∀ y, (L y).mass b ≤ (∏ i ∈ Finset.range m,
      (Fintype.card α : ℝ) / (Fintype.card α - ((k + 1 : ℕ) + i))) * (I y).mass b) :
    (step A L).mass b ≤ (∏ i ∈ Finset.range (m + 1),
      (Fintype.card α : ℝ) / (Fintype.card α - (k + i))) * (step (uniform α) I).mass b := by
  set P := ∏ i ∈ Finset.range m, (Fintype.card α : ℝ) / (Fintype.card α - ((k + 1 : ℕ) + i))
  have hP : 0 ≤ P := zero_le_one.trans (one_le_prod (by omega))
  have hpos : (0 : ℝ) < Fintype.card α - k := sub_pos.mpr (by exact_mod_cast (by omega))
  have hN0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprod : ∏ i ∈ Finset.range (m + 1),
      (Fintype.card α : ℝ) / (Fintype.card α - (k + i)) =
      P * ((Fintype.card α : ℝ) / (Fintype.card α - k)) := by
    rw [Finset.prod_range_succ']
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring_nf
    · simp
  calc (step A L).mass b
      = ∑ y, A.mass y * (L y).mass b := rfl
    _ ≤ ∑ y, ((Fintype.card α : ℝ) - k)⁻¹ * (P * (I y).mass b) :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul (hA y) (h y) ((L y).nonneg b)
          (inv_nonneg.mpr hpos.le)
    _ = _ := by
        rw [hprod]
        simp only [step, uniform, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        field_simp

/-- From known pairs `σ`, with `|σ| + n ≤ N`, each probability of a querier asking no
determined question within `n` queries is at most `∏ i < n, N / (N - |σ| - i)` times its
probability under independent replies. -/
theorem lazy_le_indep {q : Querier α β} {n : ℕ} (hq : q.AtMost n) {σ : List (α × α)}
    (hf : q.Fresh σ) (hN : σ.length + n ≤ Fintype.card α) (b : β) :
    (q.lazy σ).mass b ≤ (∏ i ∈ Finset.range n,
      (Fintype.card α : ℝ) / (Fintype.card α - (σ.length + i))) * q.indep.mass b := by
  induction q generalizing n σ with
  | done b' => exact le_mul_of_one_le_left ((fixed b').nonneg b) (one_le_prod hN)
  | forward x f ih =>
    obtain ⟨hn, hq⟩ := hq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine step_le_step hN _ (fun y ↦ ?_) _ _ b fun y ↦ ?_
    · rw [forwardReply_fresh hf.1]
      exact uniformOn_compl_le (card_outputs_le σ) (by omega) y
    · exact ih y (hq y) (hf.2 y) (by simp only [List.length_cons]; omega)
  | inverse y f ih =>
    obtain ⟨hn, hq⟩ := hq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine step_le_step hN _ (fun x ↦ ?_) _ _ b fun x ↦ ?_
    · rw [inverseReply_fresh hf.1]
      exact uniformOn_compl_le (card_inputs_le σ) (by omega) x
    · exact ih x (hq x) (hf.2 x) (by simp only [List.length_cons]; omega)

/-- With no known pairs and `n ≤ N`, each probability of a querier asking no determined
question within `n` queries is at most `∏ i < n, (1 - i / N)⁻¹` times its probability
under independent replies. -/
theorem lazy_le_indep_nil {q : Querier α β} {n : ℕ} (hq : q.AtMost n) (hf : q.Fresh [])
    (hN : n ≤ Fintype.card α) (b : β) :
    (q.lazy []).mass b ≤
      (∏ i ∈ Finset.range n, (1 - (i : ℝ) / Fintype.card α)⁻¹) * q.indep.mass b := by
  have hN0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := lazy_le_indep hq hf (by simpa using hN) b
  simp only [List.length_nil, Nat.cast_zero, zero_add] at h
  refine h.trans_eq (congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_))
  rw [one_sub_div hN0, inv_div]

omit [Nonempty α] in
/-- With no known pairs, the permutations completing a record are those extending its
pairs. -/
theorem completions_after_nil (t : List (Exchange α)) :
    completions (after [] t) = completions (pairs t) := by
  ext π
  simp only [mem_completions, extends_after]
  exact and_iff_left fun p hp ↦ absurd hp List.not_mem_nil

/-- Against a uniform permutation, a record of `k` exchanges at distinct inputs with
distinct outputs that the querier follows has probability `1 / (N (N - 1) ... (N - k + 1))`.
-/
theorem descFactorial_mul_lazy {q : Querier α β} {n : ℕ} (hq : q.AtMost n)
    (r : Transcript α n × β) (h₁ : ((pairs r.1.1).map Prod.fst).Nodup)
    (h₂ : ((pairs r.1.1).map Prod.snd).Nodup) :
    ((Fintype.card α).descFactorial r.1.1.length : ℝ) * ((q.trace n).lazy []).mass r =
      if q.replay r.1.1 = some r.2 then 1 else 0 := by
  have key := card_mul_lazy_trace hq [] r
  rw [completions_nil, Finset.card_univ, Fintype.card_perm, completions_after_nil,
    card_completions h₁ h₂, pairs, List.length_map] at key
  have hlen : r.1.1.length ≤ Fintype.card α := by
    simpa [pairs] using h₁.length_le_card
  have hf := Nat.factorial_mul_descFactorial hlen
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero (Fintype.card α - r.1.1.length))) ?_
  rw [← mul_assoc, ← Nat.cast_mul, hf, key]
  split_ifs <;> simp

/-- A record whose distinct inputs share an output has probability zero against a
permutation. -/
theorem lazy_eq_zero_of_collision {q : Querier α β} {n : ℕ} (hq : q.AtMost n)
    (r : Transcript α n × β) (h₁ : ((pairs r.1.1).map Prod.fst).Nodup)
    (h₂ : ¬((pairs r.1.1).map Prod.snd).Nodup) : ((q.trace n).lazy []).mass r = 0 := by
  have hc : completions (pairs r.1.1) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun π h ↦ h₂ <| by
      rw [map_snd_of_extends (mem_completions.mp h)]
      exact h₁.map π.injective
  have key := card_mul_lazy_trace hq [] r
  rw [completions_after_nil, hc, Finset.card_empty, Nat.cast_zero, ite_self] at key
  exact (mul_eq_zero.mp key).resolve_left (Nat.cast_ne_zero.mpr
    (Finset.card_ne_zero.mpr ⟨1, by simp [completions_nil]⟩))

end Querier

end

end LeanVM.Privacy
