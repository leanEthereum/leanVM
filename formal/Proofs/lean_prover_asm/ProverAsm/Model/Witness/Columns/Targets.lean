module

public import ProverAsm.Model.Witness.Columns.Stacked
public import ProverAsm.Model.Witness.Columns.BuildWindows
import Common.Log2Ceil
import Mathlib.Tactic.SplitIfs

/-!
# What each window of `build` holds

At the layout of an execution's sizes, the words each window of `build` should hold: the stack's
(`stackArray` of `colsOf`), a `KECCAK` word's buffer its column. `window_target`: a window's slot
`j` of column `c` holds word `j` of column `c` of `colsOf`.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover

/-- The words the buffers should hold: the stack's, and each `KECCAK` word's column. -/
def target (L : Layout) (cols : Array (Array K)) : Buf → Nat → K
  | .stack, p => (stackArray L cols).getD p 0
  | .word w, j => (cols.getD (116 + w) #[]).getD j 0
  | .input v, j => (cols.getD (152 + v) #[]).getD j 0

/-- The `KECCAK` table's log-height. -/
abbrev keccakLog (L : Layout) : Nat := L.tableLogHeights.getD opKeccak 0

section

variable (L : Layout) (acc : Rows)

theorem kappasOf_getD {c : Nat} (hc : c < 210) :
    (kappasOf L).getD c 0 = kappaAt L.logMemory L.logBytecode L.tableLogHeights c :=
  columnKappas_getD _ _ _ c hc

theorem mem_blockColsOf_layout (c : Nat) : c ∈ blockColsOf (kappasOf L) ↔
    c < 210 ∧ ¬ (73 ≤ c ∧ c < 87) ∧ ¬ (91 ≤ c ∧ c < 179) := mem_blockColsOf_kappas _ _ _ c

/-- A column with a block of its own is placed at it. -/
theorem placement_block (hL : L.placements = (placementsOf (kappasOf L)).1) {c : Nat}
    (hc : c ∈ blockColsOf (kappasOf L)) :
    L.placements.getD c none = some ⟨(kappasOf L).getD c 0, offOf (kappasOf L) c⟩ := by
  obtain ⟨h1, h2, h3⟩ := (mem_blockColsOf _).mp hc
  rw [hL, placementsOf_getD]
  simp only [h1, ↓reduceIte, placementOf, h2, h3]

/-- A spare slot's column is placed at its slot of `q_keccak`. -/
theorem placement_spare (hL : L.placements = (placementsOf (kappasOf L)).1) {c : Nat}
    (h1 : 73 ≤ c) (h2 : c < 87) :
    L.placements.getD c none =
      some ⟨keccakLog L, offOf (kappasOf L) qkeccak + (c - 23) * 2 ^ keccakLog L⟩ := by
  have hk : (kappasOf L).getD c 0 = keccakLog L := by
    rw [kappasOf_getD L (by omega)]; exact kappaAt_keccak _ h1 (by omega)
  have hlen : c < (kappasOf L).length := by rw [columnKappas_length]; omega
  have hs : keccakSlot c = some (c - 23) := by rw [keccakSlot_eq]; simp [h1, h2]
  rw [hL, placementsOf_getD]
  simp only [hlen, ↓reduceIte, placementOf, hs, hk]

/-- The stack's fold over the columns of `colsOf`. -/
theorem stack_colsOf (hL : L.placements = (placementsOf (kappasOf L)).1)
    (hlog : L.stackLog = (placementsOf (kappasOf L)).2.1)
    (hmem : acc.mem.size = 2 ^ L.logMemory) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    (img : MemoryImage L.logMemory) {c : Nat} {pl : Placement} (hpl : L.placements.getD c none = some pl)
    {j : Nat} (hj : j < 2 ^ pl.variableCount) :
    (stackArray L (colsOf img acc L.tableLogHeights)).getD (pl.index + j) 0 =
      ((colsOf img acc L.tableLogHeights).getD c #[]).getD j 0 :=
  ((stackArray_colsOf acc L hL hlog hmem hbc img).2.1 c pl hpl j hj).2

/-- **A window's slot `j` of column `c` holds word `j` of column `c`.** -/
theorem window_target (hL : L.placements = (placementsOf (kappasOf L)).1)
    (hlog : L.stackLog = (placementsOf (kappasOf L)).2.1)
    (hmem : acc.mem.size = 2 ^ L.logMemory) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    (img : MemoryImage L.logMemory) {c : Nat} (hc : c < 210) {j : Nat}
    (hj : j < (buildWinOf (kappasOf L) (2 ^ keccakLog L) c).len) :
    target L (colsOf img acc L.tableLogHeights) (buildWinOf (kappasOf L) (2 ^ keccakLog L) c).buf
      ((buildWinOf (kappasOf L) (2 ^ keccakLog L) c).off + j) =
      ((colsOf img acc L.tableLogHeights).getD c #[]).getD j 0 := by
  unfold buildWinOf at hj ⊢
  by_cases h1 : 73 ≤ c ∧ c < 87
  · simp only [h1, and_self, ↓reduceIte] at hj ⊢
    have := stack_colsOf L acc hL hlog hmem hbc img (placement_spare L hL h1.1 h1.2) (j := j) hj
    rw [← this]
    simp only [target]
    congr 1
    rw [qkeccakSlots_eq, show c - 23 = 50 + (c - 73) by omega, Nat.add_mul]
    omega
  simp only [h1, ↓reduceIte] at hj ⊢
  by_cases h2 : 116 ≤ c ∧ c < 152
  · simp only [h2, and_self, ↓reduceIte, target, Nat.zero_add] at hj ⊢
    rw [show 116 + (c - 116) = c by omega]
  simp only [h2, ↓reduceIte] at hj ⊢
  by_cases h3 : 152 ≤ c ∧ c < 179
  · simp only [h3, and_self, ↓reduceIte, target, Nat.zero_add] at hj ⊢
    rw [show 152 + (c - 152) = c by omega]
  simp only [h3, ↓reduceIte] at hj ⊢
  by_cases h4 : c ∈ blockColsOf (kappasOf L) ∧ c ≠ qkeccak
  · have h4' : ¬ c = qkeccak := h4.2
    simp only [h4.1, h4', ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hj ⊢
    exact stack_colsOf L acc hL hlog hmem hbc img (placement_block L hL h4.1) hj
  · simp only [h4, ↓reduceIte, Win.empty] at hj
    omega

end

end ProverAsm.Model.Witness.Columns

end
