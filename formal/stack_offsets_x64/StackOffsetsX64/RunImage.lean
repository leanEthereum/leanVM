module

public import StackOffsetsX64.EntrySetup
public import StackOffsetsX64.FileRanges
import all StackOffsetsX64.AdmissionRun
import all Kraken.Mem

/-!
# The image premises of a whole run

A run from `_start` through the body and back reads more of the image than the stub's admission does
(`StockEntryImage`): the body reads the cursor `NEXT` and the input word, `__rust_alloc_zeroed` jumps through the GOT
slot of `memset`, the body writes the result buffer in `.bss`, and the checks after the return read the expected
offsets and log size of the case record. `StockRunImage file m` states these facts of the stock image, each as a
premise of the kind that `StockEntryImage` makes: the file holds these bytes in a named range (`FileRanges.lean`) and
memory `m` returns them at the range's addresses, or, for `.bss`, memory reads zero.

- `NEXT`: the file holds `heapStartWord`, `0x20000000`, at `nextRange`.
- The GOT slot: the file holds `memsetEntryWord`, `0x400640`, at `memsetSlotRange`.
- The input words: the file holds `stockSmallCaseBytes`, the inputs and expected offsets of the cases 0 to 2, at
  `smallCaseDataRange`.
- The result buffer: the 40 bytes of `bssRange`, the result buffer and the `selected_case` slot, read zero.
- The case records: the file holds `stockCaseRecordBytes`, all four words of each of the eleven records, at
  `caseRecordsRange`.

With the stack table at `stackTableRange`, which the admission reads, these give `StockEntryImage`
(`StockRunImage.entryImage`), so the stub theorems apply under `StockRunImage`. `StockRunImage.nextWord`,
`StockRunImage.memsetSlotWord`, `StockRunImage.smallCaseWord`, `StockRunImage.expectedOffsetsWord`,
`StockRunImage.expectedLogWord` and `StockRunImage.bssPresent` give the loads that the run reads, in the form that
`Singleton.SingletonEntry` and the checks after the return take. `stockRunImageSatisfiable` shows that the premises
hold together, for the synthetic file `stockRunFile` mapped at `0x400000`, which is not the linked image.

`replay/check-image.py` checks each file fact in both linked images: the GOT word and the initial word of `NEXT` by
value, the case records and the small case data by the pinned digests of `stockCaseRecordBytes` and
`stockSmallCaseBytes`, and the result buffer and `selected_case` in the zero-fill part of the writable segment;
`replay/replay-image-ranges.sh`, in the gate, compares the named ranges, the two words and the digests of the bytes
that `lake exe image-ranges` writes with `check-image.py`'s constants. The direction flag, which the comparison after
the return reads, is a premise on the entry state, not on the image, and is not stated here. The loader is not
modeled: that memory returns the file's bytes is a premise.
-/

@[expose] public section

namespace StackOffsetsX64.Admission

/-- The facts of the stock image that a whole run reads, for the file `file` and the entry memory `m`. -/
structure StockRunImage (file : List UInt8) (m : Mem 64) : Prop where
  /-- The file holds the eleven case records, all four words of each. -/
  recordsFile : caseRecordsRange.slice file = stockCaseRecordBytes
  /-- Memory returns the case records' file bytes. -/
  recordsMapped : caseRecordsRange.Mapped file m
  /-- The file holds the input words and the expected offsets of the cases 0 to 2. -/
  smallCasesFile : smallCaseDataRange.slice file = stockSmallCaseBytes
  /-- Memory returns those file bytes. -/
  smallCasesMapped : smallCaseDataRange.Mapped file m
  /-- The file holds the stack table. -/
  tableFile : stackTableRange.slice file = stockTableBytes
  /-- Memory returns the stack table's file bytes. -/
  tableMapped : stackTableRange.Mapped file m
  /-- The file holds `memset`'s entry in its GOT slot. -/
  memsetSlotFile : memsetSlotRange.slice file = encodeWord memsetEntryWord
  /-- Memory returns the GOT slot's file bytes. -/
  memsetSlotMapped : memsetSlotRange.Mapped file m
  /-- The file holds `HEAP_START` as the initial word of `NEXT`. -/
  nextFile : nextRange.slice file = encodeWord heapStartWord
  /-- Memory returns the initial word of `NEXT`. -/
  nextMapped : nextRange.Mapped file m
  /-- The result buffer and the `selected_case` slot, in `.bss`, read zero. -/
  bssZero : ∀ i : Nat, i < bssRange.length → m.get? (BitVec.ofNat 64 (bssRange.address + i)) = some 0

/-! ## Loads from a mapped range -/

/-- The `n` bytes of a slice from its offset `o`, within the slice, are the file's `n` bytes at the range's offset
plus `o`. -/
theorem FileRange.slice_drop_take (r : FileRange) (file : List UInt8) {o n : Nat} (fits : o + n ≤ r.length) :
    ((r.slice file).drop o).take n = (file.drop (r.offset + o)).take n := by
  simp only [FileRange.slice, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega), Nat.add_comm]

/-- If the file holds `bs` in the range `r` and memory returns the range's file bytes, then the `n` bytes at the
range's address plus `o`, within `bs`, load as the bytes of `bs` from `o`. -/
theorem FileRange.loadBytes_of_mapped {r : FileRange} {file : List UInt8} {m : Mem 64} {bs : List UInt8}
    (sliced : r.slice file = bs) (mapped : r.Mapped file m) {o n : Nat} (fits : o + n ≤ bs.length) :
    m.loadBytes (BitVec.ofNat 64 (r.address + o)) n = some ((bs.drop o).take n) := by
  have size : ((bs.drop o).take n).length = n := by
    simp only [List.length_take, List.length_drop]
    omega
  have within : bs.length ≤ r.length := by
    rw [← sliced, FileRange.slice, List.length_take]
    exact Nat.min_le_left _ _
  have load := loadBytesOfLookups m (BitVec.ofNat 64 (r.address + o)) ((bs.drop o).take n) (by
    intro i inWord
    rw [size] at inWord
    rw [← BitVec.ofNat_add, Nat.add_assoc, mapped _ (by omega), List.getElem?_take_of_lt inWord,
      List.getElem?_drop, ← sliced, FileRange.slice, List.getElem?_take_of_lt (by omega), List.getElem?_drop])
  rwa [size] at load

/-- The eight-byte load at the range's address plus `o`, within `bs`, returns the bytes of `bs` from `o`. -/
theorem FileRange.loadInt_of_mapped {r : FileRange} {file : List UInt8} {m : Mem 64} {bs : List UInt8}
    (sliced : r.slice file = bs) (mapped : r.Mapped file m) {o : Nat} (fits : o + 8 ≤ bs.length) :
    m.loadInt (BitVec.ofNat 64 (r.address + o)) 8 = some (Int.ofBytes ((bs.drop o).take 8)) := by
  rw [Mem.loadInt, FileRange.loadBytes_of_mapped sliced mapped fits, Option.map_some]

/-! ## The stub's premises -/

private theorem stockCaseRecordArguments (index : Fin stockCaseArguments.length) :
    (stockCaseRecordBytes.drop (32 * index.val)).take 16 = stockCaseArgumentBytes index := by
  revert index
  decide +kernel

private theorem stockCaseRecordBytesLength : stockCaseRecordBytes.length = 352 := by
  decide +kernel

/-- `StockRunImage` gives `StockEntryImage`: the first two words of each case record from `recordsFile` and
`recordsMapped`, the stack table from `tableFile` and `tableMapped`, and the `selected_case` slot from `bssZero`. -/
theorem StockRunImage.entryImage {file : List UInt8} {m : Mem 64} (image : StockRunImage file m) :
    StockEntryImage file m := by
  have caseFile : ∀ index, stockCaseFileArguments file index = stockCaseArgumentBytes index := by
    intro index
    have bound : index.val < 11 := index.isLt
    rw [← stockCaseRecordArguments, ← image.recordsFile,
      caseRecordsRange.slice_drop_take file (show 32 * index.val + 16 ≤ 352 by omega)]
    rfl
  refine ⟨caseFile, fun index => ?_, image.tableFile, image.tableMapped, ?_⟩
  · have bound : index.val < 11 := index.isLt
    have words := fun o (fits : o + 8 ≤ 352) =>
      FileRange.loadBytes_of_mapped image.recordsFile image.recordsMapped (o := o) (n := 8)
        (by rw [stockCaseRecordBytesLength]; exact fits)
    have first := words (32 * index.val) (by omega)
    have second := words (32 * index.val + 8) (by omega)
    refine ⟨?_, ?_⟩
    · rw [caseFile, ← stockCaseRecordArguments, List.take_take, Nat.min_eq_left (by omega)]
      exact first
    · rw [caseFile, ← stockCaseRecordArguments, List.drop_take, List.drop_drop]
      have address : stockCaseRecordAddress index + 8#64 =
          BitVec.ofNat 64 (caseRecordsRange.address + (32 * index.val + 8)) := by
        rw [stockCaseRecordAddress, ← BitVec.ofNat_add]
        rfl
      rw [address, second]
  · refine ⟨Int.ofBytes (List.replicate 8 0), ?_⟩
    rw [Mem.loadInt, show (8 : Nat) = (List.replicate 8 (0 : UInt8)).length from rfl,
      loadBytesOfLookups m 0x405028#64 (List.replicate 8 0) fun i inWord => by
        rw [List.length_replicate] at inWord
        have zero := image.bssZero (32 + i) (by change 32 + i < 40; omega)
        rw [← BitVec.ofNat_add, show (0x405028 + i : Nat) = bssRange.address + (32 + i) by
          change _ = 0x405008 + (32 + i); omega, zero, List.getElem?_replicate_of_lt inWord]]
    rfl

/-! ## The loads of the run -/

/-- Under `StockRunImage`, `NEXT` at `0x405000` holds `HEAP_START`, `0x20000000`. -/
theorem StockRunImage.nextWord {file : List UInt8} {m : Mem 64} (image : StockRunImage file m) :
    m.loadInt 0x405000#64 8 = some ((0x20000000 : Nat) : Int) :=
  (FileRange.loadInt_of_mapped image.nextFile image.nextMapped (o := 0) (by decide)).trans (by decide)

/-- Under `StockRunImage`, the GOT slot at `0x404d10` holds `memset`'s entry, `0x400640`, in the form that
`Singleton.SingletonEntry` takes. -/
theorem StockRunImage.memsetSlotWord {file : List UInt8} {m : Mem 64} (image : StockRunImage file m) :
    m.loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int) :=
  (FileRange.loadInt_of_mapped image.memsetSlotFile image.memsetSlotMapped (o := 0) (by decide)).trans (by decide)

private theorem stockSmallCaseWordBytes (j : Fin 6) :
    Int.ofBytes ((stockSmallCaseBytes.drop (8 * j.val)).take 8) = (stockSmallCaseWords[j.val]'j.isLt).toNat := by
  revert j
  decide +kernel

/-- Under `StockRunImage`, the word `j` of `smallCaseDataRange`, at `0x403d70 + 8 j`, holds the word `j` of
`stockSmallCaseWords`: case 1's input `0` at `0x403d80`, case 2's input `63` at `0x403d90`, and their expected offsets
`0` at `0x403d88` and `0x403d98`. -/
theorem StockRunImage.smallCaseWord {file : List UInt8} {m : Mem 64} (image : StockRunImage file m) (j : Fin 6) :
    m.loadInt (BitVec.ofNat 64 (0x403d70 + 8 * j.val)) 8 = some ((stockSmallCaseWords[j.val]'j.isLt).toNat : Int) := by
  have bound := j.isLt
  rw [← stockSmallCaseWordBytes]
  exact FileRange.loadInt_of_mapped image.smallCasesFile image.smallCasesMapped
    (by rw [show stockSmallCaseBytes.length = 48 by decide]; omega)

private theorem stockCaseRecordExpected (index : Fin stockCaseArguments.length) :
    Int.ofBytes ((stockCaseRecordBytes.drop (32 * index.val + 16)).take 8) =
        ((stockCaseExpectedWords index).1.toNat : Int) ∧
      Int.ofBytes ((stockCaseRecordBytes.drop (32 * index.val + 24)).take 8) =
        ((stockCaseExpectedWords index).2.toNat : Int) := by
  revert index
  decide +kernel

/-- Under `StockRunImage`, word 2 of case record `index`, 16 bytes past its address, holds the case's expected
offsets pointer. -/
theorem StockRunImage.expectedOffsetsWord {file : List UInt8} {m : Mem 64} (image : StockRunImage file m)
    (index : Fin stockCaseArguments.length) :
    m.loadInt (stockCaseRecordAddress index + 16#64) 8 = some ((stockCaseExpectedWords index).1.toNat : Int) := by
  have bound : index.val < 11 := index.isLt
  rw [← (stockCaseRecordExpected index).1, stockCaseRecordAddress, ← BitVec.ofNat_add]
  exact FileRange.loadInt_of_mapped image.recordsFile image.recordsMapped (o := 32 * index.val + 16)
    (by rw [stockCaseRecordBytesLength]; omega)

/-- Under `StockRunImage`, word 3 of case record `index`, 24 bytes past its address, holds the case's expected log
size. -/
theorem StockRunImage.expectedLogWord {file : List UInt8} {m : Mem 64} (image : StockRunImage file m)
    (index : Fin stockCaseArguments.length) :
    m.loadInt (stockCaseRecordAddress index + 24#64) 8 = some ((stockCaseExpectedWords index).2.toNat : Int) := by
  have bound : index.val < 11 := index.isLt
  rw [← (stockCaseRecordExpected index).2, stockCaseRecordAddress, ← BitVec.ofNat_add]
  exact FileRange.loadInt_of_mapped image.recordsFile image.recordsMapped (o := 32 * index.val + 24)
    (by rw [stockCaseRecordBytesLength]; omega)

/-- Under `StockRunImage`, the 32 bytes of the result buffer at `0x405008` and the eight of the `selected_case` slot
after them are present. -/
theorem StockRunImage.bssPresent {file : List UInt8} {m : Mem 64} (image : StockRunImage file m) :
    (m.loadInt 0x405008#64 40).isSome := by
  rw [Mem.loadInt, show (40 : Nat) = (List.replicate 40 (0 : UInt8)).length from rfl,
    loadBytesOfLookups m 0x405008#64 (List.replicate 40 0) fun i inWord => by
      rw [List.length_replicate] at inWord
      rw [← BitVec.ofNat_add, show (0x405008 + i : Nat) = bssRange.address + i from rfl,
        image.bssZero i (by change i < 40; exact inWord), List.getElem?_replicate_of_lt inWord]]
  rfl

/-! ## A file and a memory that meet every premise -/

/-- A synthetic `0x5030`-byte file: the case records at `0x3000`, the small case data at `0x3d70`, the stack table at
`0x49f8`, `memset`'s entry at `0x4d10`, `HEAP_START` at `0x5000`, and zeros elsewhere, the 40 bytes of `bssRange`'s
offsets among them. It is not the linked image. -/
def stockRunFile : List UInt8 :=
  List.replicate 0x3000 0 ++ stockCaseRecordBytes ++ List.replicate (0x3d70 - 0x3160) 0 ++ stockSmallCaseBytes ++
    List.replicate (0x49f8 - 0x3da0) 0 ++ stockTableBytes ++ List.replicate 8 0 ++ encodeWord memsetEntryWord ++
    List.replicate (0x5000 - 0x4d18) 0 ++ encodeWord heapStartWord ++ List.replicate 40 0

/-- A range that ends within `l` holds the same bytes in `l ++ post` as in `l`. -/
private theorem FileRange.slice_append_of_le {r : FileRange} {l : List UInt8} (post : List UInt8)
    (within : r.offset + r.length ≤ l.length) : r.slice (l ++ post) = r.slice l := by
  rw [FileRange.slice, FileRange.slice, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

/-- A range whose offset is the length of `pre` and whose length is the length of `bs` holds `bs` in `pre ++ bs`. -/
private theorem FileRange.slice_end {r : FileRange} {pre bs : List UInt8} (offset : pre.length = r.offset)
    (length : bs.length = r.length) : r.slice (pre ++ bs) = bs := by
  rw [FileRange.slice, ← offset, ← length, List.drop_left, List.take_of_length_le (Nat.le_refl _)]

private theorem stockTableBytesLength : stockTableBytes.length = 784 := by
  decide +kernel

private theorem stockSmallCaseBytesLength : stockSmallCaseBytes.length = 48 := by
  decide +kernel

/-- Closes a goal on the lengths of parts of `stockRunFile` and the bounds of a range. -/
local macro "file_lengths" : tactic => `(tactic| (
  simp only [List.length_append, List.length_replicate, stockCaseRecordBytesLength, stockSmallCaseBytesLength,
    stockTableBytesLength, encodeWord, Int.toBytes_length] <;>
  first | decide | omega))

/-- Proves `r.slice stockRunFile = bs` for the range `r` at which `stockRunFile` places `bs`, from the lengths of the
parts of `stockRunFile`, without evaluating it: the parts after the range are dropped one at a time. -/
local macro "file_slice" : tactic => `(tactic| (
  rw [stockRunFile]
  repeat (rw [FileRange.slice_append_of_le]; rotate_left; file_lengths)
  exact FileRange.slice_end (by file_lengths) (by file_lengths)))

private theorem stockRunFileLength : stockRunFile.length = 0x5030 := by
  rw [stockRunFile]
  file_lengths

/-- `stockRunFile` mapped at `0x400000` returns each of its bytes at its address. -/
private theorem stockRunFileAt (k : Nat) (inFile : k < 0x5030) :
    (stockRunFile.At 0x400000#64).get? (BitVec.ofNat 64 (0x400000 + k)) = stockRunFile[k]? := by
  have offset : (BitVec.ofNat 64 (0x400000 + k) - 0x400000#64).toNat = k := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [Std.ExtHashMap.get?_eq_getElem?, get?_At _ _ _ (by rw [stockRunFileLength]; decide), offset]

/-- A range of the file at `0x400000 +` its offset, inside `stockRunFile`, is mapped by `stockRunFile.At 0x400000`. -/
private theorem stockRunFileMapped (r : FileRange) (address : r.address = 0x400000 + r.offset)
    (inside : r.offset + r.length ≤ 0x5030) : r.Mapped stockRunFile (stockRunFile.At 0x400000#64) := by
  intro i inRange
  rw [address, Nat.add_assoc]
  exact stockRunFileAt _ (by omega)

/-- `stockRunFile` and its mapping at `0x400000` meet every premise of `StockRunImage`. -/
theorem stockRunImageSatisfiable : StockRunImage stockRunFile (stockRunFile.At 0x400000#64) where
  recordsFile := by file_slice
  recordsMapped := stockRunFileMapped caseRecordsRange rfl (by decide)
  smallCasesFile := by file_slice
  smallCasesMapped := stockRunFileMapped smallCaseDataRange rfl (by decide)
  tableFile := by file_slice
  tableMapped := stockRunFileMapped stackTableRange rfl (by decide)
  memsetSlotFile := by file_slice
  memsetSlotMapped := stockRunFileMapped memsetSlotRange rfl (by decide)
  nextFile := by file_slice
  nextMapped := stockRunFileMapped nextRange rfl (by decide)
  bssZero i inRange := by
    change i < 40 at inRange
    rw [show bssRange.address + i = 0x400000 + (0x5008 + i) by change 0x405008 + i = _; omega,
      stockRunFileAt _ (by omega), stockRunFile, List.getElem?_append_right (by file_lengths)]
    simp only [List.length_append, List.length_replicate, stockCaseRecordBytesLength, stockSmallCaseBytesLength,
      stockTableBytesLength, encodeWord, Int.toBytes_length]
    exact List.getElem?_replicate_of_lt (by omega)

end StackOffsetsX64.Admission
