module

public import ProverAsm.Model.Execute.Rel
import Mathlib.Tactic.SplitIfs

/-!
# The Rust's memory is the statement's

The model's `Mem` (`execute.rs`'s `Mem`: cells, links, `spread`) against the statement's
`Exec.Mem` (cells, link classes): under `MemRel` every operation of one is the other's
(`memFacts`). The heart is `spread`: a write to a linked cell walks the links depth first and
writes the cell's class, which `MemRel.conn` makes the set the links reach.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {T : Type}

/-! ## The Rust's memory -/

namespace Mem

variable {m : Mem T}

theorem ensure_of_lt {c : Nat} (h : c < m.used) : m.ensure c = m := by
  unfold Mem.ensure; exact ite_eq_right (by omega)

@[simp] theorem cells_ensure (c : Nat) : (m.ensure c).cells = m.cells := by
  unfold Mem.ensure Mem.grow Mem.reserve; split <;> rfl
@[simp] theorem links_ensure (c : Nat) : (m.ensure c).links = m.links := by
  unfold Mem.ensure Mem.grow Mem.reserve; split <;> rfl
@[simp] theorem g_ensure (c : Nat) : (m.ensure c).g = m.g := by
  unfold Mem.ensure Mem.grow Mem.reserve; split <;> rfl
theorem used_ensure (c : Nat) : (m.ensure c).used = max m.used (c + 1) := by
  unfold Mem.ensure
  split
  · show c + 1 = _; omega
  · omega

theorem pages_ensure (h : m.used ≤ m.pages * page) (c : Nat) :
    (m.ensure c).used ≤ (m.ensure c).pages * page := by
  unfold Mem.ensure Mem.grow Mem.reserve
  split
  · dsimp only
    have : c + 1 ≤ (c / page + 1) * page := by unfold page pageLog; omega
    exact le_trans this (Nat.mul_le_mul_right _ (le_max_right _ _))
  · exact h

@[simp] theorem cells_setCell (c : Nat) (x : Cell) (i : Nat) :
    (m.setCell c x).cells i = if i = c then x else m.cells i := rfl
@[simp] theorem links_setCell (c : Nat) (x : Cell) : (m.setCell c x).links = m.links := rfl
@[simp] theorem used_setCell (c : Nat) (x : Cell) : (m.setCell c x).used = m.used := rfl
@[simp] theorem pages_setCell (c : Nat) (x : Cell) : (m.setCell c x).pages = m.pages := rfl
@[simp] theorem g_setCell (c : Nat) (x : Cell) : (m.setCell c x).g = m.g := rfl
@[simp] theorem cells_setLinks (c : Nat) (l : List Nat) : (m.setLinks c l).cells = m.cells := rfl
@[simp] theorem links_setLinks (c : Nat) (l : List Nat) (i : Nat) :
    (m.setLinks c l).links i = if i = c then l else m.links i := rfl
@[simp] theorem used_setLinks (c : Nat) (l : List Nat) : (m.setLinks c l).used = m.used := rfl
@[simp] theorem pages_setLinks (c : Nat) (l : List Nat) : (m.setLinks c l).pages = m.pages := rfl
@[simp] theorem g_setLinks (c : Nat) (l : List Nat) : (m.setLinks c l).g = m.g := rfl

end Mem

/-! ## The statement's state of a cell -/

theorem sstate_eq_written {sm : Exec.Mem} {c : Nat} : sstate sm c = .written ↔ (sm.get c).isSome := by
  unfold sstate; split <;> simp_all; split <;> simp

theorem sstate_of_get_none {sm : Exec.Mem} {c : Nat} (h : sm.get c = none) :
    sstate sm c = if (sm.clsOf c).isSome then .linked else .unwritten := by
  unfold sstate; rw [h]

theorem sstate_of_get_some {sm : Exec.Mem} {c : Nat} {v : E} (h : sm.get c = some v) :
    sstate sm c = .written := by
  unfold sstate; rw [h]

/-! ## `MemRel`'s first facts -/

namespace MemRel

variable {rm : Mem T} {sm : Exec.Mem}

theorem get_of_used_le (h : MemRel rm sm) {c : Nat} (hc : rm.used ≤ c) : sm.get c = none :=
  (h.above c (h.used ▸ hc)).1

theorem lt_of_get {h : MemRel rm sm} {c : Nat} {v : E} (hv : sm.get c = some v) : c < rm.used := by
  by_contra hc; rw [h.get_of_used_le (by omega)] at hv; cases hv

theorem lt_of_clsOf {h : MemRel rm sm} {c k : Nat} (hk : sm.clsOf c = some k) : c < rm.used := by
  by_contra hc; rw [(h.above c (h.used ▸ by omega)).2] at hk; cases hk

theorem ensure (h : MemRel rm sm) (c : Nat) : MemRel (rm.ensure c) (sm.ensure c) where
  used := by rw [Mem.used_ensure, Exec.Mem.ensure_used, h.used]
  pages := Mem.pages_ensure h.pages c
  wf := h.wf.ensure c
  state i := by rw [Mem.cells_ensure, h.state]; rfl
  word i := by rw [Mem.cells_ensure, h.word]; rfl
  above i hi := by
    rw [Exec.Mem.ensure_used] at hi
    exact h.above i (by omega)
  links x y hy := by rw [Mem.links_ensure] at hy; exact h.links x y hy
  conn x y k hx hy hk := by rw [Mem.links_ensure]; exact h.conn x y k hx hy hk
  reads := by rw [Mem.reads_ensure, h.reads]

theorem word_eq (h : MemRel rm sm) (c : Nat) : rm.word c = sm.peek c := by
  unfold Mem.word Mem.covered
  split_ifs with hc
  · exact h.word c
  · rw [Exec.Mem.peek_eq, h.get_of_used_le (by omega)]; rfl

theorem isWritten_eq (h : MemRel rm sm) (c : Nat) : rm.isWritten c = sm.written c := by
  unfold Mem.isWritten Mem.covered
  rw [Exec.Mem.written_eq]
  split_ifs with hc
  · dsimp only
    rw [h.state c]
    by_cases hw : sstate sm c = .written
    · rw [hw, sstate_eq_written.1 hw]; rfl
    · rw [Bool.eq_false_iff.2 (fun e ↦ hw (sstate_eq_written.2 e))]
      cases hs : sstate sm c <;> simp_all
  · rw [h.get_of_used_le (by omega)]; rfl

end MemRel

end

end ProverAsm.Model.Execute
