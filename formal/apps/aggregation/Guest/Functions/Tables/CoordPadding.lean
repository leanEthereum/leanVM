/-
  Guest.Functions.Tables.CoordPadding

  A table's padding row (`Table.padding`) with `keccakF1600` of the zero state evaluated
  (`keccakF_zero`), so that the padding tie (`Vt.FormsPad`) is a kernel evaluation.
-/

module

public import Guest.Functions.Tables.InterfaceP
public import Guest.Value.KeccakConst

/-!
# The padding row

A table's padding row is zero but for the `KECCAK` table's output lanes, `keccakF1600` of the zero
state. `paddingRow` is the row with that value written out; `padding_eq` (`keccakF_zero`). The
baked `COORD_PADDING` is tied to it in `Vt.FormsPad`, and `Vt.SpecTotals` uses it for the padding sums.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters

@[expose] public section

/-- `Table.padding` with `keccakF1600` of zeros evaluated. -/
def paddingRow (t : Table) : List E :=
  (List.range t.width).map fun i ↦
    if t.opcode = opKeccak ∧ keccakOut ≤ i ∧ i < keccakOut + 25 then
      eOfNat (Keccak.lane Keccak.keccakFZero (i - keccakOut)).toNat
    else 0

theorem padding_eq (t : Table) : t.padding = paddingRow t := by
  unfold Table.padding paddingRow
  rw [show (Vector.replicate 25 0 : KeccakState) = Keccak.zeroState from rfl, Keccak.keccakF_zero]

end
end LeanVM.Guest.Functions.Tables
