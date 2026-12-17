module

public import LeanVM.Privacy.Attempts
public import LeanVM.Privacy.Reduction
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Completions of a partial permutation

A list of pairs `(x, y)` records what is known about a permutation `π` with `π x = y`.
Its completions are the permutations agreeing with every pair. The list may repeat a pair.
A list with distinct inputs and distinct outputs of length `k` has `(N - k)!` completions,
where `N` is the size of the alphabet.

A fresh forward query splits the completions by its answer. Exchanging two unused outputs
maps one part bijectively onto another, so every unused output receives the same share
and a listed output none. The inverse query is the forward query of the inverse
permutation. This is the posterior law that justifies lazy sampling.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

section Steps

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- A kernel applied to a fixed input is its row. -/
theorem fixed_step [DecidableEq X] (x : X) (K : X → Law Y) : step (fixed x) K = K x :=
  Law.ext_mass fun y ↦ by simp [step, fixed]

/-- Two successive kernels compose. -/
theorem step_assoc (p : Law X) (K : X → Law Y) (L : Y → Law Z) :
    step (step p K) L = step p fun x ↦ step (K x) L :=
  Law.ext_mass fun z ↦ by
    simp only [step, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

end Steps

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Uniform on a finite set, and on all outcomes when the set is empty. -/
def uniformOn [Nonempty X] (s : Finset X) : Law X where
  mass x := if s.Nonempty then (if x ∈ s then (s.card : ℝ)⁻¹ else 0)
    else (Fintype.card X : ℝ)⁻¹
  nonneg x := by
    split_ifs
    all_goals first | exact le_rfl | exact inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    split_ifs with h
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.card_pos.ne')]
    · exact (uniform X).total

/-- On a nonempty set the uniform law gives each member the inverse of its size. -/
theorem uniformOn_mass [Nonempty X] {s : Finset X} (h : s.Nonempty) (x : X) :
    (uniformOn s).mass x = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  simp only [uniformOn, h, ↓reduceIte]

/-- Scaling by the size of the set turns the uniform law into the indicator of the set. -/
theorem card_mul_uniformOn [Nonempty X] (s : Finset X) (x : X) :
    (s.card : ℝ) * (uniformOn s).mass x = if x ∈ s then 1 else 0 := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  · rw [uniformOn_mass h]
    split_ifs
    · exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.card_pos.ne')
    · exact mul_zero _

variable {α : Type*}

/-- A permutation extends a list of pairs if it sends each input to its output. -/
def Extends (π : Equiv.Perm α) (σ : List (α × α)) : Prop := ∀ p ∈ σ, π p.1 = p.2

variable {π : Equiv.Perm α} {σ : List (α × α)}

/-- One more pair adds one more equation. -/
theorem extends_cons {p : α × α} : Extends π (p :: σ) ↔ π p.1 = p.2 ∧ Extends π σ :=
  List.forall_mem_cons

/-- Two lists of pairs are extended exactly when both are. -/
theorem extends_append {τ : List (α × α)} :
    Extends π (τ ++ σ) ↔ Extends π τ ∧ Extends π σ :=
  List.forall_mem_append

/-- A permutation extends a list exactly when its inverse extends the exchanged list. -/
theorem extends_swap : Extends π.symm (σ.map Prod.swap) ↔ Extends π σ := by
  simp only [Extends, List.forall_mem_map, Prod.fst_swap, Prod.snd_swap]
  exact forall₂_congr fun p _ ↦ (Equiv.symm_apply_eq π).trans eq_comm

/-- A permutation sends the inputs of the pairs it extends to their outputs. -/
theorem map_snd_of_extends (h : Extends π σ) : σ.map Prod.snd = (σ.map Prod.fst).map π := by
  rw [List.map_map]
  exact List.map_congr_left fun p hp ↦ (h p hp).symm

variable [Fintype α] [DecidableEq α]

instance (π : Equiv.Perm α) (σ : List (α × α)) : Decidable (Extends π σ) :=
  inferInstanceAs (Decidable (∀ p ∈ σ, π p.1 = p.2))

/-- The permutations extending a list of pairs. -/
def completions (σ : List (α × α)) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun π ↦ Extends π σ

/-- The inputs of a list of pairs. -/
def inputs (σ : List (α × α)) : Finset α := (σ.map Prod.fst).toFinset

/-- The outputs of a list of pairs. -/
def outputs (σ : List (α × α)) : Finset α := (σ.map Prod.snd).toFinset

omit [Fintype α] in
/-- A list has at most as many outputs as pairs. -/
theorem card_outputs_le (σ : List (α × α)) : (outputs σ).card ≤ σ.length :=
  (List.toFinset_card_le _).trans (List.length_map _).le

omit [Fintype α] in
/-- A list has at most as many inputs as pairs. -/
theorem card_inputs_le (σ : List (α × α)) : (inputs σ).card ≤ σ.length :=
  (List.toFinset_card_le _).trans (List.length_map _).le

/-- Membership in the completions is the extension property. -/
@[simp] theorem mem_completions : π ∈ completions σ ↔ Extends π σ := by
  simp [completions]

/-- Every permutation completes the empty list. -/
theorem completions_nil : completions ([] : List (α × α)) = Finset.univ := by
  ext π
  simp [Extends]

/-- The completions of a longer list are those of the shorter one with the new equation. -/
theorem completions_cons (p : α × α) (σ : List (α × α)) :
    completions (p :: σ) = (completions σ).filter fun π ↦ π p.1 = p.2 := by
  ext π
  simp [extends_cons, and_comm]

/-- Inverting the permutations counts the completions of the exchanged list. -/
theorem card_completions_swap (σ : List (α × α)) :
    (completions (σ.map Prod.swap)).card = (completions σ).card :=
  Finset.card_nbij' (fun π ↦ π.symm) (fun π ↦ π.symm)
    (fun π h ↦ mem_completions.mpr ((extends_swap (π := π.symm)).mp
      (by rw [Equiv.symm_symm]; exact mem_completions.mp h)))
    (fun π h ↦ mem_completions.mpr (extends_swap.mpr (mem_completions.mp h)))
    (fun π _ ↦ π.symm_symm) (fun π _ ↦ π.symm_symm)

omit [Fintype α] in
/-- The inputs of the exchanged list are the outputs. -/
theorem inputs_swap (σ : List (α × α)) : inputs (σ.map Prod.swap) = outputs σ := by
  simp [inputs, outputs, Function.comp_def]

omit [Fintype α] in
/-- The outputs of the exchanged list are the inputs. -/
theorem outputs_swap (σ : List (α × α)) : outputs (σ.map Prod.swap) = inputs σ := by
  simp [inputs, outputs, Function.comp_def]

/-- Exchanging two unused outputs exchanges the completions with the two answers. -/
theorem card_completions_answer {x y y' : α} (hy : y ∉ outputs σ) (hy' : y' ∉ outputs σ) :
    (completions ((x, y) :: σ)).card = (completions ((x, y') :: σ)).card := by
  have fix : ∀ p ∈ σ, Equiv.swap y y' p.2 = p.2 := fun p hp ↦
    Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hy (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hp)))
      (fun h ↦ hy' (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hp)))
  have maps {a b : α} (hab : Equiv.swap y y' a = b) :
      ∀ π ∈ completions ((x, a) :: σ), Equiv.swap y y' * π ∈ completions ((x, b) :: σ) := by
    intro π h
    simp only [mem_completions, extends_cons] at h ⊢
    refine ⟨by simp [h.1, hab], fun p hp ↦ ?_⟩
    simp [h.2 p hp, fix p hp]
  exact Finset.card_nbij' (fun π ↦ Equiv.swap y y' * π) (fun π ↦ Equiv.swap y y' * π)
    (maps (Equiv.swap_apply_left y y')) (maps (Equiv.swap_apply_right y y'))
    (fun π _ ↦ Equiv.swap_mul_self_mul y y' π) (fun π _ ↦ Equiv.swap_mul_self_mul y y' π)

/-- A fresh input cannot be sent to a listed output. -/
theorem completions_used {x y : α} (hx : x ∉ inputs σ) (hy : y ∈ outputs σ) :
    completions ((x, y) :: σ) = ∅ := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  refine Finset.eq_empty_of_forall_notMem fun π h ↦ ?_
  simp only [mem_completions, extends_cons] at h
  have hpx : p.1 = x := π.injective (h.2 p hp ▸ h.1).symm
  exact hx (hpx ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hp))

/-- The completions split by the answer at a fresh input, over the unused outputs. -/
theorem card_completions_split {x : α} (hx : x ∉ inputs σ) :
    (completions σ).card = ∑ y ∈ (outputs σ)ᶜ, (completions ((x, y) :: σ)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun π ↦ π x) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), ← Finset.sum_compl_add_sum (outputs σ)]
  have used : ∑ y ∈ outputs σ, ((completions σ).filter fun π ↦ π x = y).card = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      rw [← completions_cons (x, y), completions_used hx hy, Finset.card_empty]
  rw [used, add_zero]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [completions_cons]

/-- Each unused answer of a fresh forward query has the same share of the completions. -/
theorem card_completions_forward {x y : α} (hx : x ∉ inputs σ) (hy : y ∉ outputs σ) :
    (completions σ).card = (Fintype.card α - (outputs σ).card) *
      (completions ((x, y) :: σ)).card := by
  rw [card_completions_split hx, Finset.sum_congr rfl fun y' h' ↦
    card_completions_answer (Finset.mem_compl.mp h') hy, Finset.sum_const, smul_eq_mul,
    Finset.card_compl]

/-- Each unused answer of a fresh inverse query has the same share of the completions. -/
theorem card_completions_inverse {x y : α} (hx : x ∉ inputs σ) (hy : y ∉ outputs σ) :
    (completions σ).card = (Fintype.card α - (inputs σ).card) *
      (completions ((x, y) :: σ)).card := by
  have h := card_completions_forward (σ := σ.map Prod.swap) (x := y) (y := x)
    (by rwa [inputs_swap]) (by rwa [outputs_swap])
  have hl : (y, x) :: σ.map Prod.swap = ((x, y) :: σ).map Prod.swap := rfl
  rwa [outputs_swap, hl, card_completions_swap, card_completions_swap] at h

/-- A partial bijection with `k` pairs has `(N - k)!` completions. -/
theorem card_completions {σ : List (α × α)} (h₁ : (σ.map Prod.fst).Nodup)
    (h₂ : (σ.map Prod.snd).Nodup) :
    (completions σ).card = (Fintype.card α - σ.length).factorial := by
  induction σ with
  | nil => simp [completions_nil, Fintype.card_perm]
  | cons p σ ih =>
    simp only [List.map_cons, List.nodup_cons] at h₁ h₂
    have hx : p.1 ∉ inputs σ := fun h ↦ h₁.1 (List.mem_toFinset.mp h)
    have hy : p.2 ∉ outputs σ := fun h ↦ h₂.1 (List.mem_toFinset.mp h)
    have split := card_completions_forward (y := p.2) hx hy
    rw [ih h₁.2 h₂.2, outputs, List.toFinset_card_of_nodup h₂.2, List.length_map] at split
    have hk : σ.length < Fintype.card α :=
      Nat.lt_of_succ_le (by simpa using (List.nodup_cons.mpr h₁).length_le_card)
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card α - σ.length = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hk)).symm⟩
    rw [hm, Nat.factorial_succ] at split
    rw [List.length_cons, show Fintype.card α - (σ.length + 1) = m by omega]
    exact (Nat.eq_of_mul_eq_mul_left m.succ_pos split).symm

/-- The permutation drawn uniformly among the completions of a list of pairs. -/
def given (σ : List (α × α)) : Law (Equiv.Perm α) := uniformOn (completions σ)

/-- The answer at a fresh input, conditional on the listed pairs, is uniform on the
unused outputs. -/
theorem given_forward {x : α} (hσ : (completions σ).Nonempty) (hx : x ∉ inputs σ) (y : α) :
    (step (given σ) fun π ↦ fixed (π x)).mass y =
      if y ∈ outputs σ then 0 else ((Fintype.card α - (outputs σ).card : ℕ) : ℝ)⁻¹ := by
  have hc : ((completions σ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hσ.card_pos.ne'
  have count : (step (given σ) fun π ↦ fixed (π x)).mass y =
      ((completions ((x, y) :: σ)).card : ℝ) / (completions σ).card := by
    simp only [step, given, uniformOn_mass hσ, fixed, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, Finset.sum_boole,
      completions_cons, div_eq_inv_mul]
  rw [count]
  split_ifs with hy
  · simp [completions_used hx hy]
  · have split := card_completions_forward hx hy
    have hc' : ((completions ((x, y) :: σ)).card : ℝ) ≠ 0 := by
      intro h
      apply hc
      rw [split, Nat.cast_mul, h, mul_zero]
    rw [split, Nat.cast_mul, div_mul_eq_div_div_swap, div_self hc', one_div]

end

end LeanVM.Privacy
