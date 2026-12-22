module

public import ProverAsm.Model.Witness.Tables.Model
import ProverAsm.Heavy
meta import ProverAsm.Model.Witness.Tables.Model
meta import Spec.Verifier.Layout

/-!
# The tables' shapes are the verifier's

Each table's committed columns (`Table::n_committed_columns`), read-count columns
(`Table::count_columns`) and padding row (`Table::padding`) are those of the specification's table
of its opcode (`tables` of `Spec/Verifier/Layout.lean`), the padding row's words lifted to `E`.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- The tables' widths are the verifier's. -/
theorem nCommittedColumns_eq :
    tables.map TableKind.nCommittedColumns = LeanVM.Protocol.Verifier.tables.map Table.width := by
  heavy_decide

/-- The tables' read-count columns are the verifier's, the columns named `cnt…`: `simp` reads each
column name's prefix. -/
theorem countColumns_eq :
    tables.map TableKind.countColumns =
      LeanVM.Protocol.Verifier.tables.map Table.countColumns := by
  simp [tables, TableKind.countColumns, LeanVM.Protocol.Verifier.tables, Table.countColumns,
    arithColumns, setColumns, derefColumns, jumpColumns, keccakColumns, keccakHead, laneNames,
    List.range_succ, decimalNumeral, keccakOutputWords, keccakInputWords, keccakCounts, keccakCnt,
    keccakInw, keccakOut, keccakIn, windowOffsets, iwPartLo, keccakFlagCount, valueWords,
    keccakReadCells, keccakStateCells, keccakReads, keccakCapCells, keccakSlotCells]

/-- The padding rows of the tables but `KECCAK`, zero, are the verifier's. -/
theorem padding_eq_of_lt (i : Fin 5) :
    (tables.getD i .keccak).padding.toList.map ofK =
      (LeanVM.Protocol.Verifier.tables.getD i default).padding := by
  revert i
  heavy_decide

/-- `KECCAK`'s padding row, the zero state's output words, is the verifier's. -/
theorem padding_keccak :
    TableKind.keccak.padding.toList.map ofK =
      (LeanVM.Protocol.Verifier.tables.getD 5 default).padding := by
  have hw : (LeanVM.Protocol.Verifier.tables.getD 5 default).width = keccakN := by heavy_decide
  have ho : (LeanVM.Protocol.Verifier.tables.getD 5 default).opcode = opKeccak := rfl
  unfold Table.padding
  rw [hw, ho]
  apply List.ext_getElem
  · simp [TableKind.padding]
  · intro i h₁ h₂
    simp only [TableKind.padding, Array.toList_ofFn, List.getElem_map, List.getElem_ofFn,
      List.getElem_range, true_and]
    by_cases hi : keccakOut ≤ i ∧ i < keccakInw
    · rw [ite_eq_left hi, ite_eq_left (by unfold keccakInw at hi; exact hi)]
      simp [eOfNat, K.ofBits]
    · rw [ite_eq_right hi, ite_eq_right (by unfold keccakInw at hi; exact hi)]
      rfl

end ProverAsm.Model.Witness.Tables

end
