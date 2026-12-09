/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.SemL0

  The semantic contracts' obligations (`CoreMode.SemF`) of the level-0 row functions.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.OpenSemDefs
import LeanVM.Guest.B1.Opening.Level0Fns
public import LeanVM.Guest.Memory.Straight
public import LeanVM.Guest.B1.Opening.Level0T
public import LeanVM.Guest.B1.Opening.QueriesLoops
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.CoreData
import Mathlib.Data.List.GetD

/-!
# `level0_row` and `level0_rows`: the folds stored

The bodies are atoms then `ret` (`B1.l0RowT z`, `B1.l0RowsT z`), so they have no calls. Their contracts
(`l0RowSem`, `l0RowsSem`) have no entry set, and a return set the folds' cells, each written by its store atom, a
`load` of the query's cell `qFold` (`Writes`).

* `l0Row_semF`, `l0Rows_semF`: the obligations of core data whose body is the template.
* `l0Row_semAt`, `l0Rows_semAt`: at the deployed functions, from the registry's contracts.
* `level0RowFns_idx`, `level0RowsFns_idx`: a listed function is an entry `z < 32`.
-/

namespace LeanVM.Guest.CoreMode.Own.opening_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1 (qFold l0RowT l0RowsT l0RowA l0RowE l0RowsA l0RowsE l0RowParams l0RowsParams l0Val l0F1 l0F2
  l0RK l0Dig l0K1 l0B1 l0RowA_atoms l0RowsA_atoms level0RowFns level0RowsFns AllAtoms allAtoms_append)

public section

/-- A path whose atoms are all there is has only atom events. -/
theorem atom_of_mem_flatMap {σ : Val} {ss : List Stmt} (h : AllAtoms ss) {e : Ev} (he : e ∈ ss.flatMap (slEvs σ)) :
    ∃ a, e = .atom a := by
  obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
  obtain ⟨a, rfl⟩ := h s hs
  rw [slEvs, List.mem_singleton] at hes
  exact ⟨a, hes⟩

/-- A block of atoms then a return walks to its atoms' events. -/
theorem walk_atoms_ret (σ : Val) {ss : List Stmt} (h : AllAtoms ss) (vs : List V) :
    walk σ (ss ++ [.ret vs]) = .ret (ss.flatMap (slEvs σ)) vs :=
  walk_straight σ vs ss (List.all_eq_true.mpr fun s hs ↦ by obtain ⟨a, rfl⟩ := h s hs; rfl)

/-- The body's split: its atoms, then its return. -/
theorem l0RowT_split (z : ℕ) : l0RowT z = (l0RowA z ++ (l0RowE z).dropLast) ++ [.ret
    [.n (l0RK z 1 (l0F1 z) 6), .n (l0RK z 1 (l0F1 z) 6 + 1)]] := by
  simp [l0RowT, l0RowE, List.append_assoc]

theorem l0RowsT_split (z : ℕ) : l0RowsT z = (l0RowsA z ++ (l0RowsE z).dropLast) ++ [.ret
    [.n (l0RK z 2 (l0F2 z) 6), .n (l0RK z 2 (l0F2 z) 6 + 1), .n (l0RK z 2 (l0F2 z) 6 + 2),
      .n (l0RK z 2 (l0F2 z) 6 + 3)]] := by
  simp [l0RowsT, l0RowsE, List.append_assoc]

/-! ## The obligations -/

/-- **`level0_row`'s obligations** at core data whose body is the template at `z`, whose contract is `l0RowSem`: its
return set is its query's fold cell, the cell its store writes. -/
theorem l0Row_semF {rd : Reader} {Cf : CFun} {σ : Val} {z : ℕ} (hbody : Cf.fn.body = l0RowT z)
    (hpar : Cf.fn.params = l0RowParams) (hsm : Cf.sm Cf.fn.id = some l0RowSem) (hxpre : Cf.xpre = [])
    (hxpost : Cf.xpost = []) (hwo : Cf.H.wordOnly = true) : SemF Cf rd σ := by
  have hat : AllAtoms (l0RowA z ++ (l0RowE z).dropLast) :=
    allAtoms_append (l0RowA_atoms z) fun s hs ↦ by
      simp only [l0RowE, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hw := walk_atoms_ret σ hat [.n (l0RK z 1 (l0F1 z) 6), .n (l0RK z 1 (l0F1 z) 6 + 1)]
  rw [← l0RowT_split, ← hbody] at hw
  have hev : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs →
      es = (l0RowA z ++ (l0RowE z).dropLast).flatMap (slEvs σ) ∧
        vs = [.n (l0RK z 1 (l0F1 z) 6), .n (l0RK z 1 (l0F1 z) 6 + 1)] := fun h ↦ by
    rw [hw, Out.ret.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  have hcall : ∀ {es vs g args rets} {pre : List Ev} {es' : List Ev}, walk σ Cf.fn.body = .ret es vs →
      es = pre ++ Ev.call g args rets :: es' → False := fun h he ↦ by
    obtain ⟨a, ha⟩ := atom_of_mem_flatMap hat
      (((hev h).1 ▸ he) ▸ List.mem_append_right _ List.mem_cons_self)
    cases ha
  refine
    { own := fun S hS ↦ ?_
      call := fun t g _ _ pre args rets es vs S hwk _ ↦ (hcall hwk rfl).elim
      tail := fun pre args es vs S hwk _ ↦ (hcall hwk rfl).elim
      ret := fun es vs S hwk hS y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    exact ⟨by rw [hpar]; rfl, fun es vs hwk ↦ by rw [(hev hwk).2]; rfl⟩
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨rfl, rfl⟩ := hev hwk
    rw [hpar] at hy
    refine .inl (.inr ⟨.atom (.load (.n (l0Val z 1 (l0F1 z) 0)) (.n 1) qFold),
      atom_mem_slEvs (List.mem_append_right _ (by simp [l0RowE])), HCert.kindOk_of_wordOnly hwo _, ?_⟩)
    exact hy

/-- **`level0_rows`' obligations** at core data whose body is the template at `z`, whose contract is `l0RowsSem`: its
return set is its queries' fold cells, the cells its stores write. -/
theorem l0Rows_semF {rd : Reader} {Cf : CFun} {σ : Val} {z : ℕ} (hbody : Cf.fn.body = l0RowsT z)
    (hpar : Cf.fn.params = l0RowsParams) (hsm : Cf.sm Cf.fn.id = some l0RowsSem) (hxpre : Cf.xpre = [])
    (hxpost : Cf.xpost = []) (hwo : Cf.H.wordOnly = true) : SemF Cf rd σ := by
  have hat : AllAtoms (l0RowsA z ++ (l0RowsE z).dropLast) :=
    allAtoms_append (l0RowsA_atoms z) fun s hs ↦ by
      simp only [l0RowsE, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hw := walk_atoms_ret σ hat [.n (l0RK z 2 (l0F2 z) 6), .n (l0RK z 2 (l0F2 z) 6 + 1),
    .n (l0RK z 2 (l0F2 z) 6 + 2), .n (l0RK z 2 (l0F2 z) 6 + 3)]
  rw [← l0RowsT_split, ← hbody] at hw
  have hev : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs →
      es = (l0RowsA z ++ (l0RowsE z).dropLast).flatMap (slEvs σ) ∧
        vs = [.n (l0RK z 2 (l0F2 z) 6), .n (l0RK z 2 (l0F2 z) 6 + 1), .n (l0RK z 2 (l0F2 z) 6 + 2),
          .n (l0RK z 2 (l0F2 z) 6 + 3)] := fun h ↦ by
    rw [hw, Out.ret.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  have hcall : ∀ {es vs g args rets} {pre : List Ev} {es' : List Ev}, walk σ Cf.fn.body = .ret es vs →
      es = pre ++ Ev.call g args rets :: es' → False := fun h he ↦ by
    obtain ⟨a, ha⟩ := atom_of_mem_flatMap hat
      (((hev h).1 ▸ he) ▸ List.mem_append_right _ List.mem_cons_self)
    cases ha
  refine
    { own := fun S hS ↦ ?_
      call := fun t g _ _ pre args rets es vs S hwk _ ↦ (hcall hwk rfl).elim
      tail := fun pre args es vs S hwk _ ↦ (hcall hwk rfl).elim
      ret := fun es vs S hwk hS y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    exact ⟨by rw [hpar]; rfl, fun es vs hwk ↦ by rw [(hev hwk).2]; rfl⟩
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨rfl, rfl⟩ := hev hwk
    rw [hpar] at hy
    rcases hy with hy | hy
    · exact .inl (.inr ⟨.atom (.load (.n (l0Val z 2 (l0F2 z) 0)) (.n 1) qFold),
        atom_mem_slEvs (List.mem_append_right _ (by simp [l0RowsE])), HCert.kindOk_of_wordOnly hwo _, hy⟩)
    · exact .inl (.inr ⟨.atom (.load (.n (l0Val z 2 (l0F2 z) 1)) (.n 2) qFold),
        atom_mem_slEvs (List.mem_append_right _ (by simp [l0RowsE])), HCert.kindOk_of_wordOnly hwo _, hy⟩)

/-! ## The deployed functions -/

/-- **`level0_row`'s obligations at its deployed specialization `z`**, for core data of it with the registry's
contract and no exempt run. -/
theorem l0Row_semAt {z : ℕ} (hz : z < 32) {Cf : CFun}
    (hfind : coreProgram.find? (B1.level0RowFns.getD z 1) = some Cf.fn)
    (hsm : Cf.sm (B1.level0RowFns.getD z 1) = some l0RowSem) (hxpre : ∀ q ∈ Cf.xpre, false = true)
    (hxpost : ∀ q ∈ Cf.xpost, false = true) (hwo : Cf.H.wordOnly = true) {rd : Reader} {σ : Val} :
    SemF Cf rd σ := by
  obtain ⟨fr, frs, hf, hp, hb, -⟩ := B1.l0All.fns z hz
  obtain rfl : fr = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hid := Program.id_of_find? hfind
  exact l0Row_semF hb hp (by rw [hid]; exact hsm)
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq))
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)) hwo

/-- **`level0_rows`' obligations at its deployed specialization `z`.** -/
theorem l0Rows_semAt {z : ℕ} (hz : z < 32) {Cf : CFun}
    (hfind : coreProgram.find? (B1.level0RowsFns.getD z 1) = some Cf.fn)
    (hsm : Cf.sm (B1.level0RowsFns.getD z 1) = some l0RowsSem) (hxpre : ∀ q ∈ Cf.xpre, false = true)
    (hxpost : ∀ q ∈ Cf.xpost, false = true) (hwo : Cf.H.wordOnly = true) {rd : Reader} {σ : Val} :
    SemF Cf rd σ := by
  obtain ⟨fr, frs, -, -, -, hf, hp, hb⟩ := B1.l0All.fns z hz
  obtain rfl : frs = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hid := Program.id_of_find? hfind
  exact l0Rows_semF hb hp (by rw [hid]; exact hsm)
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq))
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)) hwo

/-- A listed `level0_row` specialization is an entry `z < 32`. -/
theorem level0RowFns_idx : ∀ f ∈ B1.level0RowFns, ∃ z < 32, B1.level0RowFns.getD z 1 = f := fun f hf ↦ by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hl : i < 32 := by have := B1.l0All.row_len; unfold B1.l0Zeros at this; omega
  exact ⟨i, hl, by rw [List.getD_eq_getElem _ _ hi]⟩

/-- A listed `level0_rows` specialization is an entry `z < 32`. -/
theorem level0RowsFns_idx : ∀ f ∈ B1.level0RowsFns, ∃ z < 32, B1.level0RowsFns.getD z 1 = f := fun f hf ↦ by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hl : i < 32 := by have := B1.l0All.rows_len; unfold B1.l0Zeros at this; omega
  exact ⟨i, hl, by rw [List.getD_eq_getElem _ _ hi]⟩

end

end LeanVM.Guest.CoreMode.Own.opening_queries
