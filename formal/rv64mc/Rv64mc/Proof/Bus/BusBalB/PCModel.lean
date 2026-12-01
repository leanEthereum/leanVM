/-
  Rv64mc.Proof.Bus.BusBalB.PCModel

  The Model sizes `verify_bus_balance`'s side loop with no abort (`BusBalB.PartC`) carries, from `LayoutOkI.shape`
  (`blockShapesRust`) and `blockShapesRust_bounds`:

  * side `k`'s blocks (`sideBl`) have the shapes `shp k` (`sideBl_shape`): owners below `6`, at most `16`
    coordinates, `5` terms a coordinate and `2` columns a monomial (`blk_bounds`);
  * `TS k o j`, the block-form terms owner `o`'s form of side `k` gains from the first `j` blocks, at most `258`
    (`TS_le`), monotone in `j` (`TS_mono`), one block at a time (`TS_succ`);
  * `BD k j s`, the blocks of side `s` done at side `k`'s block `j`, and `FB k j o s`, the bound on form `(o, s)`
    there (`FB_le`, `FB_step`, `FB_next`);
  * `CT cs i`, the block form's terms after `i` coordinates (`CT_le`, `CT_succ`, `CT_full`).

  ## Main definitions

  * `shp`, `sideBl`, `TS`, `BD`, `FB`, `CT`

  ## Main results

  * `sideBl_shape`, `blk_shape`, `blk_bounds`, `TS_zero`, `TS_mono`, `TS_le`, `TS_succ`, `FB_le`, `FB_step`,
    `FB_next`, `FB_zero`, `CT_le`, `CT_succ`, `CT_full`
-/

import Rv64mc.Proof.Layout.LayoutOkI

namespace Rv64mc.Proof.Bus.BusBalB.PC

open Rv64mc.Proof.Layout.LayoutOkB (blockShape blockShapes blockShapesRust shapeTerms LayoutOkI blockShapesRust_bounds)
open LeanVM.Protocol.Verifier (Form BusBlock)

/-! ## The sides' shapes -/

/-- Side `k`'s block shapes (`push`, `pull`, `count`). -/
def shp (k : Nat) : List (List Form × ℕ) :=
  match k with
  | 0 => blockShapesRust.1
  | 1 => blockShapesRust.2.1
  | _ => blockShapesRust.2.2

/-- Side `k`'s blocks of the layout `l`. -/
def sideBl (l : Model.LayoutRust) (k : Nat) : List BusBlock :=
  match k with
  | 0 => l.push
  | 1 => l.pull
  | _ => l.count

/-- **Side `k`'s blocks have the shapes `shp k`.** -/
theorem sideBl_shape {l : Model.LayoutRust} (h : LayoutOkI l) (k : Nat) : (sideBl l k).map blockShape = shp k := by
  have e := h.shape
  unfold blockShapes at e
  match k with
  | 0 => exact congrArg Prod.fst e
  | 1 => exact congrArg (fun x => x.2.1) e
  | _ + 2 => exact congrArg (fun x => x.2.2) e

theorem sideBl_length {l : Model.LayoutRust} (h : LayoutOkI l) (k : Nat) : (sideBl l k).length = (shp k).length := by
  rw [← sideBl_shape h k, List.length_map]

/-- **Block `j` of side `k`**: its coordinates and owner are `shp k`'s `j`-th. -/
theorem blk_shape {l : Model.LayoutRust} (h : LayoutOkI l) {k j : Nat} (hj : j < (sideBl l k).length) :
    ((sideBl l k)[j].coordinates, (sideBl l k)[j].owner) = (shp k)[j]'(by rw [← sideBl_length h]; exact hj) := by
  have e := sideBl_shape h k
  have : ((sideBl l k).map blockShape)[j]'(by rw [List.length_map]; exact hj) =
      (shp k)[j]'(by rw [← sideBl_length h]; exact hj) := by simp only [e]
  rw [List.getElem_map] at this
  exact this

theorem shp_mem {k : Nat} {s : List Form × ℕ} (hs : s ∈ shp k) :
    s ∈ blockShapesRust.1 ++ blockShapesRust.2.1 ++ blockShapesRust.2.2 := by
  match k with
  | 0 => exact List.mem_append_left _ (List.mem_append_left _ hs)
  | 1 => exact List.mem_append_left _ (List.mem_append_right _ hs)
  | _ + 2 => exact List.mem_append_right _ hs

/-- **A block's sizes**: its owner below `6`, at most `16` coordinates, `5` terms each, `2` columns a monomial. -/
theorem blk_bounds {l : Model.LayoutRust} (h : LayoutOkI l) {k j : Nat} (hj : j < (sideBl l k).length) :
    (sideBl l k)[j].owner < 6 ∧ (sideBl l k)[j].coordinates.length ≤ 16 ∧
      ∀ c ∈ (sideBl l k)[j].coordinates, c.terms.length ≤ 5 ∧ ∀ t ∈ c.terms, t.1.length ≤ 2 := by
  have e := blk_shape h hj
  have hm := shp_mem (List.getElem_mem (l := shp k) (by rw [← sideBl_length h]; exact hj))
  rw [← e] at hm
  exact blockShapesRust_bounds.2.2.2.1 _ hm

/-! ## The forms' sizes -/

/-- Sums of a sublist are no larger. -/
theorem sum_sublist {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

/-- **The terms owner `o`'s form of side `k` gains from the first `j` blocks.** -/
def TS (k o j : Nat) : Nat := ((((shp k).take j).filter (·.2 = o)).map shapeTerms).sum

theorem TS_zero (k o : Nat) : TS k o 0 = 0 := by simp [TS]

theorem TS_mono {k o j j' : Nat} (h : j ≤ j') : TS k o j ≤ TS k o j' :=
  sum_sublist (((List.take_sublist_take_left h).filter _).map _)

theorem TS_le {k o : Nat} (hk : k < 3) (ho : o < 6) (j : Nat) : TS k o j ≤ 258 := by
  have h1 : TS k o j ≤ ((((shp k)).filter (·.2 = o)).map shapeTerms).sum :=
    sum_sublist (((List.take_sublist _ _).filter _).map _)
  have h2 := blockShapesRust_bounds.2.2.2.2 o ho
  match k, hk with
  | 0, _ => exact le_trans h1 h2.1
  | 1, _ => exact le_trans h1 h2.2.1
  | 2, _ => exact le_trans h1 h2.2.2

theorem TS_succ {k o j : Nat} (hj : j < (shp k).length) :
    TS k o (j + 1) = TS k o j + if (shp k)[j].2 = o then shapeTerms (shp k)[j] else 0 := by
  unfold TS
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append, List.map_append,
    List.sum_append]
  congr 1
  by_cases e : (shp k)[j].2 = o
  · simp [e]
  · simp [e]

/-- **Side `s`'s blocks done** at side `k`'s block `j`: all before `k`, `j` at `k`, none after. -/
def BD (k j s : Nat) : Nat := if s < k then (shp s).length else if s = k then j else 0

/-- **The bound on form `(o, s)`** at side `k`'s block `j`. -/
def FB (k j o s : Nat) : Nat := TS s o (BD k j s)

theorem FB_le {k j o s : Nat} (ho : o < 6) (hs : s < 3) : FB k j o s ≤ 258 := TS_le hs ho _

theorem FB_zero {o s : Nat} : FB 0 0 o s = 0 := by
  unfold FB BD; simp [TS_zero]

/-- **One block of side `k`**: owner `o0`'s form of side `k` gains block `j`'s terms, the others nothing. -/
theorem FB_step {k j o s : Nat} (hj : j < (shp k).length) :
    FB k (j + 1) o s = FB k j o s + if s = k ∧ (shp k)[j].2 = o then shapeTerms (shp k)[j] else 0 := by
  unfold FB BD
  by_cases h1 : s < k
  · simp [h1, show s ≠ k by omega]
  · by_cases h2 : s = k
    · subst h2; simp only [h1, ite_false, ite_true, true_and]; exact TS_succ hj
    · simp [h1, h2]

/-- **The next side**: side `k` done after any `j` blocks bounds alike or more. -/
theorem FB_next {k j o s : Nat} (hj : j ≤ (shp k).length) : FB k j o s ≤ FB (k + 1) 0 o s := by
  unfold FB BD
  by_cases h1 : s < k
  · simp [h1, show s < k + 1 by omega]
  · by_cases h2 : s = k
    · subst h2; simp only [h1, ite_false, ite_true, show s < s + 1 by omega]; exact TS_mono hj
    · simp [h1, h2, show ¬ s < k + 1 by omega, TS_zero]

/-! ## The block form's size -/

/-- **The block form's terms after `i` coordinates** at most: the constant and theirs. -/
def CT (cs : List Form) (i : Nat) : Nat := 1 + ((cs.take i).map fun c => c.terms.length).sum

theorem CT_succ {cs : List Form} {i : Nat} (hi : i < cs.length) :
    CT cs (i + 1) = CT cs i + cs[i].terms.length := by
  unfold CT
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem CT_full (cs : List Form) (o : Nat) : CT cs cs.length = shapeTerms (cs, o) := by
  unfold CT shapeTerms; rw [List.take_length]

/-- `CT` at most `1 + 5 i`, every coordinate of at most `5` terms. -/
theorem CT_le {cs : List Form} (h : ∀ c ∈ cs, c.terms.length ≤ 5) (i : Nat) : CT cs i ≤ 1 + 5 * i := by
  unfold CT
  suffices ∀ (cs : List Form), (∀ c ∈ cs, c.terms.length ≤ 5) → ∀ i,
      ((cs.take i).map fun c => c.terms.length).sum ≤ 5 * i by have := this cs h i; omega
  intro cs
  induction cs with
  | nil => intro _ i; simp
  | cons c cs ih =>
    intro h i
    cases i with
    | zero => simp
    | succ i =>
      rw [List.take_succ_cons, List.map_cons, List.sum_cons]
      have := h c List.mem_cons_self
      have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) i
      omega

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.TS_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.TS_le
