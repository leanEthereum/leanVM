module

public import ProverAsm.Model.Witness.Columns.Cols
import Mathlib.Tactic.SplitIfs

/-!
# The stack of an execution's columns

`buildLayout`'s layout (`buildLayout_some`) and the stack `stackArray` writes from `colsOf` at it
(`stackArray_colsOf`): each placed column's words where it is placed, below the total of the
blocks, and zeros from the total on.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover

/-- The log-sizes of the columns of a layout. -/
abbrev kappasOf (L : Layout) : List Nat := columnKappas L.logMemory L.logBytecode L.tableLogHeights

/-- **`buildLayout`'s layout**: its memory's log-size, its tables' heights, and its placements,
stack log-size and lanes `placementsOf`'s. -/
theorem buildLayout_some {bytecode : List K} {κ : Nat} {rows : List Nat} {L : Layout}
    (h : buildLayout bytecode κ rows = some L) :
    L.logMemory = κ ∧ minLogMem ≤ κ ∧ rows.length = 6 ∧
      L.tableLogHeights = List.zipWith (fun r f ↦ max (log2Ceil r) f) rows tableLogFloors ∧
      L.placements = (placementsOf (kappasOf L)).1 ∧ L.stackLog = (placementsOf (kappasOf L)).2.1 ∧
      L.stackLanes = (placementsOf (kappasOf L)).2.2 := by
  unfold buildLayout at h
  split at h
  · cases h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  exact ⟨rfl, hc.2.1, hc.2.2.2.2.2.trans rfl, rfl, rfl, rfl, rfl⟩

section

variable (acc : Rows) (L : Layout)

theorem qkeccak_mem_blockColsOf (κ' lb : Nat) (hs : List Nat) :
    qkeccak ∈ blockColsOf (columnKappas κ' lb hs) := by
  rw [mem_blockColsOf_kappas]; decide

/-- **The stack of an execution's columns.** -/
theorem stackArray_colsOf (hL : L.placements = (placementsOf (kappasOf L)).1)
    (hlog : L.stackLog = (placementsOf (kappasOf L)).2.1)
    (hmem : acc.mem.size = 2 ^ L.logMemory) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    (img : MemoryImage L.logMemory) :
    (stackArray L (colsOf img acc L.tableLogHeights)).size = 2 ^ L.stackLog ∧
    (∀ c pl, L.placements.getD c none = some pl → ∀ j < 2 ^ pl.variableCount,
      pl.index + j < placedTotal (kappasOf L) ∧
        (stackArray L (colsOf img acc L.tableLogHeights)).getD (pl.index + j) 0 =
          ((colsOf img acc L.tableLogHeights).getD c #[]).getD j 0) ∧
    (∀ p, placedTotal (kappasOf L) ≤ p →
      (stackArray L (colsOf img acc L.tableLogHeights)).getD p 0 = 0) := by
  have hlen := columnKappas_length L.logMemory L.logBytecode L.tableLogHeights
  refine stackArray_placed (kappasOf L) L _ hL hlog (by simp [colsOf, hlen]) (fun c hc ↦ ?_)
    (qkeccak_mem_blockColsOf _ _ _) (fun c s hc hs ↦ ?_)
  · have hc' : c < 210 := by simpa [colsOf] using hc
    rw [size_colsOf img acc L.tableLogHeights hmem hbc hc', columnKappas_getD _ _ _ _ hc']
  · rw [hlen] at hc
    rw [columnKappas_getD _ _ _ _ hc, columnKappas_getD _ _ _ _ (by decide)]
    exact colsOf_slot img acc L.tableLogHeights hc hs

end

end ProverAsm.Model.Witness.Columns

end
