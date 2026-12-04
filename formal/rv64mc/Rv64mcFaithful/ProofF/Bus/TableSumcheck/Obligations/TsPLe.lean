/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Obligations.TsPLe

  **`table_sumcheck`'s peak at its allowance** (track E's `TsPLe`, owed by B): `tableSumcheckP ≤ 14,000,000` at the
  forms `verify_bus_balance` returns for a layout `build_layout` made. It feeds E's `walkP_le`, a `BoolVerdict` and
  `CompleteVerdict` fact; no `Ok` or safety module imports it.

  `tsAllow`, `TsPLe` and `BuiltFor` are E's (`Walk/Budget.lean`, `Walk/Stages.lean`).

  **The bound.** A built layout has the six tables of `tables()`, each at most 128 columns wide, and six heights, each
  at most `30` (`builtFor_heights_le`); `verify_bus_balance` returns a row of three forms per table
  (`vbb_forms`, from restatements of `Model/Complete/A3`'s lemmas). Every allocation is charged `allocP x ≤ x + 24` or
  `alignSize x ≤ x + 24`. Each table's row (a prefix of at most 30 scalars and `next_scalars(width)`, at most
  `collectP 128`) dominates.

  ## Main results

  * `vbb_forms`, `maxHeight_le`, `tableSumcheckP_le`
  * `tsPLe : TsPLe`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Defs
import Rv64mcFaithful.ProofF.Bus.Obligations.Built
import Rv64mcFaithful.ProofF.Walk.Budget

namespace Rv64mc.ProofF.Bus.TableSumcheck.Obligations

open Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
  Rv64mc.ProofF.Bus.TableSumcheck Rv64mc.ProofF.Bus.Obligations
open Rv64mc.ProofF.Walk (BuiltFor TsPLe tsAllow)

/-! ## The forms -/

/-- Forms a row of three per table: restates `Model/Complete/A3`'s `Model.FormsShaped`, so this module needs no
completeness import. -/
private def FormsShaped (n : Nat) (forms : List (List Form)) : Prop :=
  forms.length = n ∧ ∀ f ∈ forms, f.length = 3

/-- Restates `Model/Complete/A3`'s private `FormsShaped.modify`, so this module needs no completeness import. -/
private theorem FormsShaped.modify {n : Nat} {forms : List (List Form)} (h : FormsShaped n forms)
    (i side : Nat) (g : Form → Form) : FormsShaped n (forms.modify i fun row => row.modify side g) := by
  refine ⟨by rw [List.length_modify, h.1], fun f hf => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  rw [List.getElem_modify]
  split
  · rw [List.length_modify]
    exact h.2 _ (List.getElem_mem _)
  · exact h.2 _ (List.getElem_mem _)

/-- Restates `Model/Complete/A3`'s private `sideFold_shaped`, so this module needs no completeness import. -/
private theorem sideFold_shaped (tables : List Model.TableRust) (point : List E) (side : Nat)
    (sw : List E) (beta : E) (n : Nat) :
    ∀ (zs : List (E × BusBlock)) (acc : List (List Form) × E), FormsShaped n acc.1 →
      FormsShaped n (zs.foldl (Model.sideStepRust tables point side sw beta) acc).1
  | [], _, h => h
  | _ :: zs, _, h => sideFold_shaped tables point side sw beta n zs _ (h.modify _ _ _)

/-- Restates `Model/Complete/A3`'s `Model.Returns.ofOption`, so this module needs no completeness import. -/
private theorem returns_ofOption {α : Type} (o : Option α) :
    Model.Returns (Model.TM.ofOption o) fun a => o = some a := by
  intro t a t' h
  cases o with
  | none => cases h
  | some b =>
    simp only [Model.TM.ofOption, StateT.run_pure, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [h.1]

/-- Restates `Model/Complete/A3`'s `Model.sideRust_shaped`, so this module needs no completeness import. -/
private theorem sideRust_shaped {tables : List Model.TableRust} {point treeValues : List E}
    {forms : List (List Form)} {side : Nat} {blocks : List BusBlock} {sl : Model.BusLayoutRust}
    {fps sw : List E} {beta : E} {n : Nat} {f : List (List Form)} {t : E}
    (h : Model.sideRust tables point treeValues forms side blocks sl fps sw beta = some (f, t))
    (hf : FormsShaped n forms) : FormsShaped n f := by
  unfold Model.sideRust at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, _, -, rfl, -⟩ := h
  exact sideFold_shaped _ _ _ _ _ n _ _ hf

/-- **`verify_bus_balance` returns a row of three forms per table**, at every layout. -/
theorem vbb_forms (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    Model.Returns (Model.verifyBusBalanceRust l bc) fun bus => ∀ f ∈ bus.forms, f.length = 3 := by
  unfold Model.verifyBusBalanceRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ =>
    Model.Returns.bindAll fun _ => Model.Returns.bindAll fun g => ?_
  obtain ⟨_, point, treeValues⟩ := g
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ =>
    Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun sc => ?_
  obtain ⟨_, _⟩ := sc
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ =>
    Model.Returns.bindAll fun _ => ?_
  have h0 : FormsShaped l.tables.length (List.replicate l.tables.length (List.replicate 3 ({} : Form))) :=
    ⟨List.length_replicate, fun f hf => by rw [List.eq_of_mem_replicate hf, List.length_replicate]⟩
  refine Model.Returns.bind (returns_ofOption _) fun ft1 h1 => ?_
  obtain ⟨f1, _⟩ := ft1
  refine Model.Returns.bind (returns_ofOption _) fun ft2 h2 => ?_
  obtain ⟨f2, _⟩ := ft2
  refine Model.Returns.bind (returns_ofOption _) fun ft3 h3 => ?_
  obtain ⟨f3, _⟩ := ft3
  exact Model.Returns.pure (sideRust_shaped h3 (sideRust_shaped h2 (sideRust_shaped h1 h0))).2

/-! ## The peak -/

/-- `n_rounds` is at most a bound of every height. -/
theorem maxHeight_le {hs : List Nat} {B : Nat} (h : ∀ x ∈ hs, x ≤ B) : maxHeight hs ≤ B := by
  unfold maxHeight
  suffices ∀ a, a ≤ B → hs.foldl max a ≤ B from this 0 (Nat.zero_le _)
  induction hs with
  | nil => intro a ha; exact ha
  | cons x hs ih =>
    intro a ha
    exact ih (fun y hy => h y (by simp [hy])) _ (max_le ha (h x (by simp)))

private theorem width_le : ∀ t ∈ Model.tablesRust, t.width ≤ 128 := by decide +kernel

/-- **`table_sumcheck`'s peak** on `tables()`, heights at most `30`, rows of three forms: at most `31000`. -/
theorem tableSumcheckP_le {hs : List Nat} {fs : List (List Form)} (hh : ∀ x ∈ hs, x ≤ 30)
    (hf : ∀ f ∈ fs, f.length = 3) : tableSumcheckP Model.tablesRust hs fs ≤ 31000 := by
  have hm := maxHeight_le hh
  have h1 := busAllocP_le (24 * maxHeight hs)
  have h2 : sumcheckP 4 (maxHeight hs) ≤ 16 * maxHeight hs + 248 := by
    have := busAllocP_le (16 * maxHeight hs)
    have := collectP_le_four (n := 4 - 1) (by omega)
    have := busAlignSize_le (2 * 16)
    have := busAllocP_le (16 * 4)
    unfold sumcheckP; simp only [GenF.Layouts.E.byteSize]; split <;> omega
  have h3 := busAllocP_le (16 * maxHeight hs)
  have h4 := busAllocP_le (16 * 6)
  have h5 := busAllocP_le (48 * 6)
  have h6 := sum_map_le (Model.tablesRust.zip hs)
    (fun x => allocP (16 * x.2) + collectP x.1.width) 4536 fun x hx => by
      have := busAllocP_le (16 * x.2)
      have := hh _ (List.of_mem_zip hx).2
      have := collectP_le (width_le _ (List.of_mem_zip hx).1)
      omega
  have h7 := sum_map_le (Model.tablesRust.zip fs)
    (fun x => (if x.1.opcode = 4 then alignSize (2 * 16) else 0) + allocP (16 * x.2.length)) 128 fun x hx => by
      have := busAlignSize_le (2 * 16)
      have := busAllocP_le (16 * x.2.length)
      have := hf _ (List.of_mem_zip hx).2
      split <;> omega
  have hz1 : (Model.tablesRust.zip hs).length ≤ 6 := by rw [List.length_zip]; exact min_le_left _ _
  have hz2 : (Model.tablesRust.zip fs).length ≤ 6 := by rw [List.length_zip]; exact min_le_left _ _
  have h6' := Nat.mul_le_mul_right 4536 hz1
  have h7' := Nat.mul_le_mul_right 128 hz2
  have ht : Model.tablesRust.length = 6 := rfl
  unfold tableSumcheckP
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.OptionE.byteSize, GenF.Layouts.VecEVecE.byteSize, ht]
  omega

/-- **`table_sumcheck`'s peak fits `14,000,000`** (E's `TsPLe`): `tableSumcheckP_le` at a built layout's tables and
heights and the forms `vbb_forms` gives. -/
theorem tsPLe : TsPLe := by
  intro n l bc t t' bus hb hrun
  obtain ⟨-, -, -, -, -, -, -, htab, -, -⟩ := builtFor_eq hb
  have := tableSumcheckP_le (builtFor_heights_le hb) (vbb_forms l bc t bus t' hrun)
  rw [htab]; unfold tsAllow; omega

example : Rv64mc.ProofF.Walk.TsPLe := tsPLe

end Rv64mc.ProofF.Bus.TableSumcheck.Obligations

/--
info: 'Rv64mc.ProofF.Bus.TableSumcheck.Obligations.tsPLe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.Obligations.tsPLe
