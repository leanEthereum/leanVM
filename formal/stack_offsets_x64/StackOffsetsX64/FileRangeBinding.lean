module

public import StackOffsetsX64.EntrySetup
public import StackOffsetsX64.FileRanges

/-!
# The pinned statements read the file at the named ranges

The statements of `EntrySetup.lean`, `StubFileBinding.lean`, `StockStubText.lean`, `AdmissionImage.lean`,
`AdmissionRun.lean` and `CaseArgumentBridge.lean` read the file and memory at offsets and addresses written as
literals. Each example below applies one of them, or one of its definitions, to a premise written with the names of
`FileRanges.lean`, or restates one of its terms with them: it type-checks only if the literal is the name's value, so a
change to either side fails the build. The names are those that `lake exe image-ranges` prints and that
`replay/replay-image-ranges.sh` compares with `replay/check-image.py`'s constants.

| statement or definition | term | name |
| --- | --- | --- |
| `stockStubFileEntryOutcome`, `stockStubFileAdmissionOutcome`, `stockStubFilePlacements`, `stockStubFileCliPlacements`, `stockStubFileAdmissionSlice`, `stockEntryFileSatisfiable` | `(file.drop 0x2f0).take 555` | `stubRange.slice` |
| `stockEntryFile` | `0x2f0`, `0x51b` | `stubRange.offset`, plus `stubRange.length` |
| `stockStubAdmissionSlice` | `(stockStubBytes.drop 0xe1).take 120` | `admissionRange` relative to `stubRange` |
| `stockStubTextAdmissionPlacement`, `stockStubFileAdmissionSlice`, `readStockAdmissionFile`, `stockAdmissionPlacementOfFile` | `(file.drop 0x3d1).take 120` | `admissionRange.slice` |
| `StockEntryImage`, `StockHostAt` | `(file.drop 0x49f8).take 784`, `0x4049f8 + i`, `0x49f8 + i` | `stackTableRange.slice`, `stackTableRange.Mapped` |
| `StockEntryImage`, `StockHostAt` | `0x405028#64` | `bssRange.address + 32` |
| `stockCaseRecordOffset`, `stockCaseRecordAddress` | `0x3000`, `0x403000` | `caseRecordsRange` |

Two controls check that the type checker does not accept another value: the stub's offset `0x2f1` and the table's
`0x49f9` must each fail.
-/

namespace StackOffsetsX64.Admission

variable (file : List UInt8) {e : Executable}

example (accepted : stockStubOfSlice (stubRange.slice file) = some e) :=
  stockStubFileEntryOutcome file accepted

example (accepted : stockStubOfSlice (stubRange.slice file) = some e) :=
  stockStubFileAdmissionOutcome file accepted

example (accepted : stockStubOfSlice (stubRange.slice file) = some e) :=
  stockStubFilePlacements file accepted

example (accepted : stockStubOfSlice (stubRange.slice file) = some e) :=
  stockStubFileCliPlacements file accepted

example (stub : stubRange.slice file = stockStubBytes) : admissionRange.slice file = stockAdmissionBytes :=
  stockStubFileAdmissionSlice file stub

example : stockStubOfSlice (stubRange.slice stockEntryFile) = some stockStubText ∧
    StockEntryImage stockEntryFile stockEntryState.dmem :=
  stockEntryFileSatisfiable

example : stockEntryFile =
    stockHostFile.take stubRange.offset ++ stockStubBytes ++ stockHostFile.drop (stubRange.offset + stubRange.length) :=
  rfl

example : (stockStubBytes.drop (admissionRange.offset - stubRange.offset)).take admissionRange.length =
    stockAdmissionBytes :=
  stockStubAdmissionSlice

example (slice : admissionRange.slice file = stockAdmissionBytes) :=
  stockStubTextAdmissionPlacement file slice

example (slice : admissionRange.slice file = stockAdmissionBytes) :=
  stockAdmissionFileBytesAt file slice

example (slice : admissionRange.slice file = stockAdmissionBytes) :=
  stockAdmissionPlacementOfFile e file slice

example : readStockAdmissionFile file = readStockAdmissionSlice (admissionRange.slice file) :=
  rfl

example {m : Mem 64} (image : StockEntryImage file m) :
    stackTableRange.slice file = stockTableBytes ∧ stackTableRange.Mapped file m ∧
      ∃ old, m.loadInt (BitVec.ofNat 64 (bssRange.address + 32)) 8 = some old :=
  ⟨image.tableFile, image.tableMapped, image.selectedSlot⟩

example {s : MachineData} {index : Fin stockCaseArguments.length} (host : StockHostAt file s index) :
    stackTableRange.slice file = stockTableBytes ∧ stackTableRange.Mapped file s.dmem ∧
      ∃ old, s.dmem.loadInt (BitVec.ofNat 64 (bssRange.address + 32)) 8 = some old :=
  ⟨host.tableFile, host.tableMapped, host.selectedSlot⟩

example (index : Fin stockCaseArguments.length) :
    stockCaseRecordOffset index = caseRecordsRange.offset + 32 * index.val ∧
      stockCaseRecordAddress index = BitVec.ofNat 64 (caseRecordsRange.address + 32 * index.val) :=
  ⟨rfl, rfl⟩

example : True := by
  fail_if_success
    have : ∀ (file : List UInt8) (m : Mem 64), StockEntryImage file m →
        ({ stackTableRange with offset := 0x49f9 } : FileRange).slice file = stockTableBytes :=
      fun _ _ image => image.tableFile
  trivial

example : True := by
  fail_if_success
    have := fun (file : List UInt8) (e : Executable)
      (accepted : stockStubOfSlice (({ stubRange with offset := 0x2f1 } : FileRange).slice file) = some e) =>
        stockStubFileEntryOutcome file accepted
  trivial

end StackOffsetsX64.Admission
