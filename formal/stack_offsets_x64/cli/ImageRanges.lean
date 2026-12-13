module

import StackOffsetsX64.FileRanges

/-!
# The named ranges and the run image's bytes

`lake exe image-ranges DIR` prints the named ranges of `StackOffsetsX64/FileRanges.lean`, one per line, and the two
words that `StockSmallCaseRunImage` takes by value, and writes the bytes of the two ranges that `check-image.py` pins
by digest for a run for the cases 0 to 2, `stockCaseRecordBytes` to `DIR/case-records.bin` and `stockSmallCaseBytes`
to `DIR/small-case-data.bin`. Each line is tab-separated: `file`, the range's name, its address, its file offset and its
length; `memory`, the name, its address and its length, for a range that the file does not back; or `word`, the name
and its value. `replay/replay-image-ranges.sh`, in the gate, compares the lines with `replay/check-image.py`'s
`STUB`, `STUB_OFFSET`, `LINKED_RANGES`, `CASE_RECORDS`, `MEMSET_SLOT`, `NEXT`, `RESULT_BSS`, `MEMSET_ENTRY` and
`HEAP_START`, and the SHA-256 of the two files with the pinned digests that `check-image.py` checks in both linked
images.
-/

open StackOffsetsX64.Admission

/-- The file-backed ranges, by the names that `replay-image-ranges.sh` reads. -/
def namedFileRanges : List (String × FileRange) :=
  [("stub", stubRange), ("admission", admissionRange), ("case records", caseRecordsRange),
    ("small case data", smallCaseDataRange), ("stack table", stackTableRange), ("memset GOT slot", memsetSlotRange),
    ("NEXT", nextRange)]

/-- `n` in hexadecimal, with the prefix `0x`. -/
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- Prints the named ranges and words and writes the two byte ranges into the directory named by the one argument. -/
public def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "Expected an output directory")
  for (name, range) in namedFileRanges do
    IO.println s!"file\t{name}\t{hex range.address}\t{hex range.offset}\t{range.length}"
  IO.println s!"memory\tresult and selected_case\t{hex bssRange.address}\t{bssRange.length}"
  IO.println s!"word\tmemset entry\t{hex memsetEntryWord.toNat}"
  IO.println s!"word\tHEAP_START\t{hex heapStartWord.toNat}"
  IO.FS.writeBinFile (System.FilePath.mk directory / "case-records.bin") ⟨stockCaseRecordBytes.toArray⟩
  IO.FS.writeBinFile (System.FilePath.mk directory / "small-case-data.bin") ⟨stockSmallCaseBytes.toArray⟩
