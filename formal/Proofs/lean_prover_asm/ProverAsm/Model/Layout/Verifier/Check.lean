import ProverAsm.Model.Layout.Verifier.KeccakColumn
import ProverAsm.Model.Layout.Verifier.Whir
import Fast.FieldCopy
import Fast.Copy

/-!
# The verifier's tables and words on concrete inputs

`layout::tables()` against `tables` (each table whole, then each form's value at a test row, the
Rust's term order against the specification's), the constants, and a step's output and input words
on a test state; `keccak_column` on every column; `derive_config` on a few sizes and rates. Each runs on the copies of the specification and the model compiled with the
fields' fast forms.
-/

fast_copy_modules_complete Spec.Verifier ProverAsm.Model.Layout.Verifier

namespace ProverAsm.Model.Layout.Verifier.Check

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- Column `i` of a test row. -/
def row (i : Nat) : E := ⟨K.ofBits (i * 0x9e3779b97f4a7c15 + 7), K.ofBits (i + 3), 0⟩

/-- A test state. -/
def state : Vector UInt64 25 := Vector.ofFn fun i ↦ (i.val.toUInt64 + 1) * 0x9e3779b97f4a7c15

#guard tablesRs == tables.map TableRs.ofTable

#guard (tablesRs.zip tables).all fun (r, t) ↦
  (r.flushes.push ++ r.flushes.pull).flatten.map (·.evaluate row) ==
    (t.flushes.push ++ t.flushes.pull).flatten.map (·.evaluate row)

#guard tableWidthsRs == tableWidths
#guard globalColumnBasesRs == globalColumnBases
#guard globalColumnBasesRs == [6, 21, 36, 44, 59, 73]
#guard nColumnsRs == 73 + keccakCnt + keccakCounts + 1
#guard tableLogFloorsRs == tableLogFloors

#guard (List.range (nColumnsRs + 4)).all fun c ↦
  keccakColumnRs c == match keccakSlot c with
    | some s => some (.slot s)
    | none => if c ∈ keccakVirtualColumns then some .virtual else none

#guard outputWordsRs state == outputWords state
#guard inputWordsRs state 0x1fff 0x123456789abcdef 0xfedcba9876543210 ==
  inputWords state 0x1fff 0x123456789abcdef 0xfedcba9876543210

#guard deriveConfigRs 18 1 == some ⟨[1, 4, 7], [6, 4, 4], [223, 56, 32]⟩
#guard (List.range 33).all fun logN ↦ (List.range 6).all fun rate ↦
  deriveConfigRs logN rate == (Whir.ladder logN rate).map WhirConfigRs.ofLadder
#guard deriveConfigRs 15 1 == none && deriveConfigRs 20 0 == none && deriveConfigRs 31 2 == none

end ProverAsm.Model.Layout.Verifier.Check
