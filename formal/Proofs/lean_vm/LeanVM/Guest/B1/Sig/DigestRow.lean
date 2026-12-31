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

/-!
# A fresh even row

A message digest's input is nine cells of sixteen bytes, read in the even layout over a zero capacity.
`evenRow_iff`: under any write mode, the row holds exactly when the cells' top limbs are zero and it
writes one permutation of the cells' bytes. Word `8` is a half word: the block ends at byte `8` of it.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Core.Value.Keccak

@[expose] public section

/-- **A fresh even row**, under any write mode. -/
theorem evenRow_iff {w : KeccakWrite} {cells outs : List E} (hc : cells.length = 9) :
    KeccakHolds ⟨.even, w⟩ (cells ++ [0, 0, 0, 0]) outs ↔ (∀ c ∈ cells, c.limb 2 = 0) ∧
      KeccakWrites ⟨.even, w⟩ (keccakF1600 (xorRate zeroState (cellsBytes cells))) outs := by
  have hI : ∀ c : Fin 13, cellsOf (cells ++ [0, 0, 0, 0]) c =
      cellsOfState zeroState false c + if c.val < 9 then cells.getD c 0 else 0 := by
    intro c
    rw [cellsOfState_zero, zero_add, cellsOf]
    split
    · exact List.getD_append _ _ _ _ (by omega)
    · rw [List.getD_append_right _ _ _ _ (by omega), hc]
      rw [show [(0 : E), 0, 0, 0] = List.replicate 4 0 from rfl, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
  have ht : TopsZero (cellsOf (cells ++ [0, 0, 0, 0])) ↔ ∀ c ∈ cells, c.limb 2 = 0 := by
    constructor
    · intro h c hm
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
      have := h ⟨k, by omega⟩
      rwa [hI, cellsOfState_zero, zero_add, ite_eq_left (by show k < 9; omega), List.getD_eq_getElem _ _ hk] at this
    · intro h c
      rw [hI, cellsOfState_zero, zero_add]
      split
      · rw [List.getD_eq_getElem _ _ (by omega)]
        exact h _ (List.getElem_mem _)
      · exact limb_zero 2
  have hs := stateOfCells_xor (S := zeroState) (odd := false) (blk := cells) hI
  have hin : ∀ input, keccakInput .even (cellsOf (cells ++ [0, 0, 0, 0])) = some input ↔
      (∀ c ∈ cells, c.limb 2 = 0) ∧ input = xorRate zeroState (cellsBytes cells) := fun input ↦ by
    refine (keccakInput_cells (odd := false)).trans (and_congr ht ?_)
    rw [hs, blockBytes, ite_eq_right Bool.false_ne_true]
  generalize xorRate zeroState (cellsBytes cells) = input at hin ⊢
  constructor
  · rintro ⟨i, hi, hw⟩
    obtain ⟨h, rfl⟩ := (hin i).mp hi
    exact ⟨h, hw⟩
  · exact fun ⟨h, hw⟩ ↦ ⟨input, (hin input).mpr ⟨h, rfl⟩, hw⟩

end
end LeanVM.Guest.B1.Sig
