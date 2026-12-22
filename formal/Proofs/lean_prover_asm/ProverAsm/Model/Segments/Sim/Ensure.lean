module

public import ProverAsm.Model.Segments.SegSim

/-!
# `ensure` keeps the lockstep relation (C1)

`Machine::ensure` covers a cell: the serial memory's `used` and the segment's `used` rise to
`c + 1`, which is the one place the relation reads them (`used`), and the statement's memory
`ensure`s the same cell, its record's `used` along (`Models`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState GPowTable LawfulGPowTable MemRel Machine)
open Reorder

@[expose] public section

namespace Sim

variable {T : Type}

/-- A written cell lies below `used`. -/
theorem isWritten_lt {m : Mem T} {k : Nat} (h : m.isWritten k = true) : k < m.used := by
  by_contra hn
  simp [Mem.isWritten, Mem.covered, hn] at h

/-- `ensure` keeps what a cell reads as, if it was covered. -/
theorem covered_ensure {m : Mem T} {k : Nat} (c : Nat) (h : k < m.used) :
    (m.ensure c).covered k = m.covered k := by
  have h' : k < (m.ensure c).used := by rw [Mem.used_ensure]; omega
  simp [Mem.covered, h, h']

theorem isWritten_ensure {m : Mem T} {k : Nat} (c : Nat) (h : m.isWritten k = true) :
    (m.ensure c).isWritten k = true ∧ (m.ensure c).word k = m.word k := by
  have hk := isWritten_lt h
  unfold Mem.isWritten Mem.word
  rw [covered_ensure c hk]
  exact ⟨h, rfl⟩

/-- On a clean memory, `ensure` writes no cell. -/
theorem isWritten_ensure_false {m : Mem T} {k : Nat} (hm : m.Clean) (c : Nat)
    (h : m.isWritten k = false) : (m.ensure c).isWritten k = false := by
  by_cases hk : k < m.used
  · unfold Mem.isWritten at h ⊢
    rw [covered_ensure c hk]
    exact h
  · have hc : (m.ensure c).cells k = Cell.unwritten := by
      rw [Mem.cells_ensure]; exact hm k (Nat.le_of_not_lt hk)
    unfold Mem.isWritten Mem.covered
    rw [hc]
    split_ifs <;> rfl

theorem counts_ensure (m : Mem T) (c : Nat) : (m.ensure c).counts = m.counts := by
  unfold Mem.ensure Mem.grow Mem.reserve; split <;> rfl

/-- The record after `ensure`: `used` raised. -/
def absEnsure (s : Abs) (c : Nat) : Abs := { s with used := max s.used (c + 1) }

theorem models_ensure {m : Exec.Mem} {s : Abs} (h : Models m s) (c : Nat) :
    Models (m.ensure c) (absEnsure s c) where
  good := ⟨h.good.wf.ensure c, fun x hx ↦ by
    rw [Exec.Mem.ensure_used] at hx
    exact h.good.above x (by omega)⟩
  get x v := h.get x v
  used := by rw [Exec.Mem.ensure_used, h.used]; rfl
  cls x y hx := h.cls x y hx

end Sim

open Sim in
/-- **C1.** `ensure` keeps the lockstep relation. -/
theorem sim_ensure {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
    [LawfulSharedGPowTable T] (ctx : SegCtx T) {u : Mem T} {y : SegMem T} (h : SegSim ctx u y) (c : Nat) :
    SegEsc ctx (Machine.ensure y c) ∨ SegSim ctx (Machine.ensure u c) (Machine.ensure y c) := by
  refine .inr ?_
  show SegSim ctx (u.ensure c) (y.ensure c)
  obtain ⟨σ, s, hσ, hs, hsub, hl, hst, hpe, hle⟩ := h.spec
  exact
  { ownEq := fun k hk hne ↦ by rw [Mem.cells_ensure]; exact h.ownEq k hk hne
    ownCount := fun k hk ↦ by rw [Mem.cells_ensure]; exact h.ownCount k hk
    overWritten := fun k o hk ho hw ↦ by
      obtain ⟨h1, h2⟩ := h.overWritten k o hk ho hw
      obtain ⟨h3, h4⟩ := isWritten_ensure c h1
      exact ⟨h3, by unfold Mem.word at h2 ⊢; rw [← h2]; exact h4⟩
    unwrittenZero := h.unwrittenZero
    heldUnwritten := fun k hk ho hv ↦
      isWritten_ensure_false h.cleanU c (h.heldUnwritten k hk ho hv)
    heldLinks := fun k j hk ho hv ↦ by rw [Mem.links_ensure]; exact h.heldLinks k j hk ho hv
    overOwn := h.overOwn
    overUsed := fun k o ho hc ↦
      lt_of_lt_of_le (h.overUsed k o ho hc) (show y.seg.used ≤ max y.seg.used (c + 1) by omega)
    heldNext := h.heldNext
    untouched := fun k hk ho ht hl hl' ↦ by
      rw [Mem.cells_ensure]; exact h.untouched k hk ho ht hl hl'
    overMono := h.overMono
    overKeys := h.overKeys
    overCount := fun k o hk ho ↦ by rw [Mem.cells_ensure]; exact h.overCount k o hk ho
    freshCount := fun k hk ho ↦ by rw [Mem.cells_ensure]; exact h.freshCount k hk ho
    freshWritten := fun k hk ho hw ↦ by
      obtain ⟨h1, h2⟩ := h.freshWritten k hk ho hw
      obtain ⟨h3, h4⟩ := isWritten_ensure c h1
      exact ⟨h3, h4.trans h2⟩
    used := by
      rw [Mem.used_ensure, h.used]
      show _ = max _ (max _ _)
      omega
    counts := by rw [counts_ensure]; exact h.counts
    reads := by rw [Mem.reads_ensure]; exact h.reads
    spec := ⟨σ.ensure c, absEnsure s c, hσ.ensure c, models_ensure hs c, hsub, hl, hst, hpe, hle⟩
    own := h.own
    cleanU := h.cleanU.ensure c
    cleanY := h.cleanY.ensure c
    tableU := by rw [Mem.g_ensure]; exact h.tableU
    shared := h.shared
    sharedInv := h.sharedInv
    cache := h.cache }

end

end ProverAsm.Model.Segments
