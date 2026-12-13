module

public import StackOffsetsX64.CaseArgumentBridge

/-!
# The named ranges of the stock image

The statements about the stock image read its file at fixed offsets. This module names each such range once, by its
virtual address, its file offset and its length (`FileRange`): the stub (`stubRange`), the admission bytes inside it
(`admissionRange`), the eleven case records (`caseRecordsRange`), the inputs and expected offsets of the cases 0 to 2
(`smallCaseDataRange`), the stack table (`stackTableRange`), the GOT slot of `memset` (`memsetSlotRange`) and the
initial word of the bump cursor `NEXT` (`nextRange`). The result buffer and the `selected_case` slot lie in `.bss`,
which the file does not back: `bssRange` names them by address and length alone. `FileRange.slice` is a range's bytes
in a file, and `FileRange.Mapped` states that memory returns them at the range's address.

The module also gives the bytes that the linked image holds in the two ranges that `replay/check-image.py` pins by
digest for a run for the cases 0 to 2, `stockCaseRecordBytes` and `stockSmallCaseBytes`, and the two words it checks
by value, `memsetEntryWord` and `heapStartWord`.

`FileRangeBinding.lean` proves that the pinned statements read the file at these names, and `lake exe image-ranges`
(`cli/ImageRanges.lean`) prints them, with the bytes, for `replay/replay-image-ranges.sh`, which compares them with
`check-image.py`'s constants.
-/

@[expose] public section

namespace StackOffsetsX64.Admission

/-- A range of the stock image: its virtual address, its file offset and its length in bytes. -/
structure FileRange where
  /-- The virtual address of the range's first byte. -/
  address : Nat
  /-- The file offset of the range's first byte. -/
  offset : Nat
  /-- The number of bytes. -/
  length : Nat

/-- The bytes of `file` in the range `r`. -/
def FileRange.slice (r : FileRange) (file : List UInt8) : List UInt8 :=
  (file.drop r.offset).take r.length

/-- Memory `m` returns the bytes of `file` in the range `r` at the range's addresses. -/
def FileRange.Mapped (r : FileRange) (file : List UInt8) (m : Mem 64) : Prop :=
  ∀ i : Nat, i < r.length → m.get? (BitVec.ofNat 64 (r.address + i)) = file[r.offset + i]?

/-- A range of memory that the file does not back: its virtual address and its length in bytes. -/
structure MemRange where
  /-- The virtual address of the range's first byte. -/
  address : Nat
  /-- The number of bytes. -/
  length : Nat

/-- The stock `_start` stub, `[0x4002f0, 0x40051b)`. -/
def stubRange : FileRange := ⟨0x4002f0, 0x2f0, 555⟩

/-- The 16 admission instructions of the stub, `[0x4003d1, 0x400449)`. -/
def admissionRange : FileRange := ⟨0x4003d1, 0x3d1, 120⟩

/-- The eleven 32-byte case records, `[0x403000, 0x403160)`: input pointer, length, expected offsets pointer and
expected log size. -/
def caseRecordsRange : FileRange := ⟨0x403000, 0x3000, 352⟩

/-- The input words and the expected offsets of the cases 0 to 2, `[0x403d70, 0x403da0)`. -/
def smallCaseDataRange : FileRange := ⟨0x403d70, 0x3d70, 48⟩

/-- The stack table, `[0x4049f8, 0x404d08)`: 98 eight-byte entries. -/
def stackTableRange : FileRange := ⟨0x4049f8, 0x49f8, 784⟩

/-- The GOT slot of `memset`, `[0x404d10, 0x404d18)`, which the tail jump of `__rust_alloc_zeroed` reads. -/
def memsetSlotRange : FileRange := ⟨0x404d10, 0x4d10, 8⟩

/-- The file-backed initial word of the bump cursor `NEXT`, `[0x405000, 0x405008)`. -/
def nextRange : FileRange := ⟨0x405000, 0x5000, 8⟩

/-- The result buffer and the `selected_case` slot in `.bss`, `[0x405008, 0x405030)`. -/
def bssRange : MemRange := ⟨0x405008, 40⟩

/-- `memset`'s entry, the word in its GOT slot. -/
def memsetEntryWord : UInt64 := 0x400640

/-- The runtime's `HEAP_START`, the initial word of `NEXT`. -/
def heapStartWord : UInt64 := 0x20000000

/-- The expected offsets pointer and the expected log size of each of the 11 stock case records, words 2 and 3, in
record order. -/
def stockCaseExpected : List (UInt64 × UInt64) :=
  [ (0x403d78, 0)
  , (0x403d88, 0)
  , (0x403d98, 63)
  , (0x403dc0, 4)
  , (0x4040e0, 10)
  , (0x4046f0, 7)
  , (0x4046f0, 7)
  , (0x4046f0, 0)
  , (0x403450, 13)
  , (0x4038f0, 12)
  , (0x403c08, 12) ]

/-- `stockCaseExpected` has one entry per case record. -/
theorem stockCaseExpectedLength : stockCaseExpected.length = stockCaseArguments.length := rfl

/-- The expected offsets pointer and the expected log size of case `index`. -/
def stockCaseExpectedWords (index : Fin stockCaseArguments.length) : UInt64 × UInt64 :=
  stockCaseExpected[index.val]'(by rw [stockCaseExpectedLength]; exact index.isLt)

/-- The 32 bytes of case record `index`: its input pointer, its length, its expected offsets pointer and its
expected log size, little-endian. -/
def stockCaseRecordWords (index : Fin stockCaseArguments.length) : List UInt8 :=
  stockCaseArgumentBytes index ++ encodeWord (stockCaseExpectedWords index).1 ++
    encodeWord (stockCaseExpectedWords index).2

/-- The 352 bytes of the eleven case records, in record order. -/
def stockCaseRecordBytes : List UInt8 :=
  (List.finRange stockCaseArguments.length).flatMap stockCaseRecordWords

/-- The six words of `smallCaseDataRange`: the zero word at case 0's input, which has no element, and case 0's
expected offsets, which has none either, then case 1's input `[0]` and its expected offsets `[0]`, and case 2's
input `[63]` and its expected offsets `[0]`. -/
def stockSmallCaseWords : List UInt64 := [0, 0, 0, 0, 63, 0]

/-- The 48 bytes of `smallCaseDataRange`. -/
def stockSmallCaseBytes : List UInt8 := stockSmallCaseWords.flatMap encodeWord

end StackOffsetsX64.Admission
