/-
  Rv64mc.Proof.Bus.BusBalW.Block.Model

  Mirror facts the block loop of `verify_bus_balance` needs: `Model.addScaledRust` keeps a monomial index bound
  (every monomial of the sum is one of either form's), so `Model.blockFormRust`'s monomials are its coordinates'
  and `Model.sideStepRust` keeps the bound on the forms (`MonoOk`, `FormsOk`); the fold of the first `j + 1`
  blocks is one step past the fold of the first `j` (`fold_succ`).

  ## Main definitions

  * `MonoOk`, `FormsOk`

  ## Main results

  * `addTerm_mono`, `addScaled_monoOk`, `blockForm_monoOk`, `formsOk_step`, `fold_succ`
-/

import Rv64mc.Model.Bus

namespace Rv64mc.Proof.Bus.BusBalW.Block

open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier

/-- Every monomial index of `f` below `2^64`. -/
def MonoOk (f : Form) : Prop := ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64

/-- Every form of every row below `2^64` in its indices. -/
def FormsOk (forms : List (List Form)) : Prop := ∀ row ∈ forms, ∀ f ∈ row, MonoOk f

/-- **`addTermRust` adds the monomial or keeps the terms' monomials.** -/
theorem addTerm_mono (terms : List (List Nat × E)) (mo : List Nat) (c : E) :
    ∀ t ∈ addTermRust terms mo c, (∃ t' ∈ terms, t.1 = t'.1) ∨ t.1 = mo := by
  intro t ht
  have hle := partitionPointRust_le terms fun t => decide (t.1 < mo)
  unfold addTermRust at ht
  generalize partitionPointRust terms (fun t => decide (t.1 < mo)) = idx at ht hle
  dsimp only at ht
  have hins : t ∈ terms.insertIdx idx (mo, c) → (∃ t' ∈ terms, t.1 = t'.1) ∨ t.1 = mo := fun h => by
    rcases (List.mem_insertIdx hle).1 h with h | h
    · exact .inr (by rw [h])
    · exact .inl ⟨t, h, rfl⟩
  split at ht
  · rename_i m c' he
    split at ht
    · rcases List.mem_or_eq_of_mem_set ht with h | h
      · exact .inl ⟨t, h, rfl⟩
      · subst h
        exact .inl ⟨(m, c'), List.mem_of_getElem? he, rfl⟩
    · exact hins ht
  · exact hins ht

/-- **`addScaledRust` keeps the bound.** -/
theorem addScaled_monoOk {f g : Form} (w : E) (hf : MonoOk f) (hg : MonoOk g) : MonoOk (addScaledRust f g w) := by
  unfold addScaledRust MonoOk
  simp only
  suffices h : ∀ (os : List (List Nat × E)) (acc : List (List Nat × E)),
      (∀ t ∈ os, ∀ i ∈ t.1, i < 2 ^ 64) →
      (∀ t ∈ acc, ∀ i ∈ t.1, i < 2 ^ 64) →
      ∀ t ∈ os.foldl (fun terms t ↦ addTermRust terms t.1 (w * t.2)) acc, ∀ i ∈ t.1, i < 2 ^ 64 from
    h g.terms f.terms hg hf
  intro os
  induction os with
  | nil => intro acc _ ha; exact ha
  | cons o os ih =>
    intro acc ho ha
    refine ih _ (fun t ht => ho t (List.mem_cons_of_mem _ ht)) ?_
    intro t ht i hi
    rcases addTerm_mono acc o.1 (w * o.2) t ht with ⟨t', ht', e⟩ | e
    · rw [e] at hi; exact ha t' ht' i hi
    · rw [e] at hi; exact ho o (List.mem_cons_self ..) i hi

/-- **A block's form has its coordinates' monomials**, so their bound. -/
theorem blockForm_monoOk (b : BusBlock) (w : List E) (beta : E) (hb : ∀ f ∈ b.coordinates, MonoOk f) :
    MonoOk (blockFormRust b w beta) := by
  unfold blockFormRust
  suffices h : ∀ (cs : List (Form × Nat)) (acc : Form), (∀ c ∈ cs, MonoOk c.1) → MonoOk acc →
      MonoOk (cs.foldl (fun form (coordinate, slot) ↦ addScaledRust form coordinate (w.getD slot 0)) acc) by
    refine h _ _ (fun ⟨x, i⟩ hc => ?_) ?_
    · obtain ⟨h1, h2⟩ := List.mem_zipIdx' hc
      rw [h2]; exact hb _ (List.getElem_mem _)
    intro t ht i hi
    simp only [constantRust, List.mem_singleton] at ht
    subst ht
    simp at hi
  intro cs
  induction cs with
  | nil => intro acc _ ha; exact ha
  | cons c cs ih =>
    intro acc hc ha
    exact ih _ (fun c' h => hc c' (List.mem_cons_of_mem _ h)) (addScaled_monoOk _ ha (hc c (List.mem_cons_self ..)))

theorem mem_modify' {α : Type} {f : α → α} {l : List α} {i : Nat} {x : α} (h : x ∈ l.modify i f) :
    x ∈ l ∨ ∃ y ∈ l, x = f y := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
  rw [List.getElem_modify]
  split
  · exact .inr ⟨_, List.getElem_mem _, rfl⟩
  · exact .inl (List.getElem_mem _)

/-- **A side's step keeps the forms' bound.** -/
theorem formsOk_step (tables : List TableRust) (point : List E) (side : Nat) (w : List E) (beta : E)
    (acc : List (List Form) × E) (sb : E × BusBlock) (ha : FormsOk acc.1)
    (hb : ∀ f ∈ sb.2.coordinates, MonoOk f) : FormsOk (sideStepRust tables point side w beta acc sb).1 := by
  intro row hrow f hf
  simp only [sideStepRust] at hrow
  rcases mem_modify' hrow with h | ⟨r0, hr0, e⟩
  · exact ha row h f hf
  · subst e
    rcases mem_modify' hf with h | ⟨f0, hf0, e⟩
    · exact ha r0 hr0 f h
    · subst e
      exact addScaled_monoOk _ (ha r0 hr0 f0 hf0) (blockForm_monoOk _ _ _ hb)

/-- **The fold of the first `j + 1` pairs** is one step past the first `j`'s. -/
theorem fold_succ {α β : Type} (f : β → α → β) (b : β) (l : List α) (j : Nat) (hj : j < l.length) :
    (l.take (j + 1)).foldl f b = f ((l.take j).foldl f b) l[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]
  rfl

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.formsOk_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.formsOk_step
