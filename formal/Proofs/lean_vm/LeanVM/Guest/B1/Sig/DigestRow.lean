/-
  LeanVM.Guest.B1.Sig.DigestRow

  A fresh `KECCAK` in the even layout, as either scheme's message digest reads its input: the state
  it permutes is its nine cells' bytes.
-/

module

public import LeanVM.Core.Value.KeccakLayout
public import LeanVM.Core
import LeanVM.Core.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# A fresh even row

A message digest's input is nine cells read in the even layout over a zero capacity: eight of sixteen
bytes, then the block's last eight bytes. `evenRow_iff`: under any write mode, the row holds exactly when
the cells hold so many bytes and it writes one permutation of them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Core.Value.Keccak

@[expose] public section

/-- **A fresh even row**, under any write mode: its cells hold sixteen bytes each, the last one eight. -/
theorem evenRow_iff {w : KeccakWrite} {cells outs : List E} (hc : cells.length = 9) :
    KeccakHolds ⟨.even, w⟩ (cells ++ [0, 0, 0, 0]) outs ↔
      ((∀ c ∈ cells, c.limb 2 = 0) ∧ (cells.getD 8 0).limb 1 = 0) ∧
        KeccakWrites ⟨.even, w⟩ (keccakF1600 (xorRate zeroState (cellsBytes cells))) outs := by
  have hI : ∀ c : Fin 13, cellsOf (cells ++ [0, 0, 0, 0]) c = if c.val < 9 then cells.getD c 0 else 0 := by
    intro c
    rw [cellsOf]
    split
    · exact List.getD_append _ _ _ _ (by omega)
    · rw [List.getD_append_right _ _ _ _ (by omega), hc]
      rw [show [(0 : E), 0, 0, 0] = List.replicate 4 0 from rfl, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
  have hcond : (TopsZero (cellsOf (cells ++ [0, 0, 0, 0])) ∧
      (cellsOf (cells ++ [0, 0, 0, 0]) (halfCell false)).limb 1 = 0) ↔
      (∀ c ∈ cells, c.limb 2 = 0) ∧ (cells.getD 8 0).limb 1 = 0 := by
    refine and_congr ⟨fun h c hm ↦ ?_, fun h c ↦ ?_⟩ (by rw [hI]; rfl)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
      have := h ⟨k, by omega⟩
      rwa [hI, ite_eq_left (by show k < 9; omega), List.getD_eq_getElem _ _ hk] at this
    · rw [hI]
      split
      · rw [List.getD_eq_getElem _ _ (by omega)]
        exact h _ (List.getElem_mem _)
      · exact limb_zero 2
  -- word `8` is its own first half
  have hs : (∀ c ∈ cells, c.limb 2 = 0) ∧ (cells.getD 8 0).limb 1 = 0 →
      stateOfCells (cellsOf (cells ++ [0, 0, 0, 0])) false = xorRate zeroState (cellsBytes cells) := by
    rintro ⟨h2, h1⟩
    refine stateOfCells_xor (S := zeroState) (odd := false) (blk := cells) fun c ↦ ?_
    rw [cellsOfState_zero, zero_add, hI]
    split
    · unfold blockWord
      rw [ite_eq_right (fun h ↦ Bool.false_ne_true h.1)]
      split
      · rename_i h8
        rw [h8.2]
        have h2 : (cells.getD 8 0).limb 2 = 0 := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact h2 _ (List.getElem_mem _)
        apply E.ext
        intro i
        fin_cases i
        exacts [rfl, h1, h2]
      · rfl
    · rfl
  have hin : ∀ input, keccakInput .even (cellsOf (cells ++ [0, 0, 0, 0])) = some input ↔
      ((∀ c ∈ cells, c.limb 2 = 0) ∧ (cells.getD 8 0).limb 1 = 0) ∧
        input = xorRate zeroState (cellsBytes cells) := fun input ↦
    (keccakInput_cells (odd := false)).trans
      ⟨fun ⟨h, hi⟩ ↦ ⟨hcond.mp h, hi.trans (hs (hcond.mp h))⟩, fun ⟨h, hi⟩ ↦ ⟨hcond.mpr h, hi.trans (hs h).symm⟩⟩
  unfold KeccakHolds
  generalize xorRate zeroState (cellsBytes cells) = input at hin ⊢
  constructor
  · rintro ⟨i, hi, hw⟩
    obtain ⟨h, rfl⟩ := (hin i).mp hi
    exact ⟨h, hw⟩
  · exact fun ⟨h, hw⟩ ↦ ⟨input, (hin input).mpr ⟨h, rfl⟩, hw⟩

end
end LeanVM.Guest.B1.Sig
