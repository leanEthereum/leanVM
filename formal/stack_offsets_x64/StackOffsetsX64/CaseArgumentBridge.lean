module

public import StackOffsetsX64.CallSetup
import all Kraken.Mem

/-!
# The stock case records and their argument words

The stock image holds 11 case records at virtual address `0x403000`, file offset `0x3000`, with a 32-byte
stride. The first 16 bytes of each record are its input pointer and its length, the two words that the
admission and the call setup read (`stockCaseArguments`). `replay/check-image.py` checks that both linked
images hold these words in a file-backed, read-only load segment.

`stockCaseArgumentSpan` proves the address and file-offset arithmetic for each record.
`stockCaseLoadsOfMappedFile` assumes that the file holds the record's words and that Kraken's memory
returns the file's bytes at the record (`StockCaseArgumentsMapped`). It derives the unsigned `Mem.loadInt`
results for both words. `stockCaseInputOfMappedFile` gives the pointer read of the call setup when R12
holds the record's address.

The loader's mapping and read permissions are premises here, not proved. The input bytes that the pointer
names are not covered.
-/

@[expose] public section

namespace StackOffsetsX64.Admission

/-- The input pointer and the length of each of the 11 stock case records, in record order. Cases 5, 6
and 7 have lengths 97, 98 and `2^57`, which the admission rejects. -/
def stockCaseArguments : List (UInt64 × UInt64) :=
  [ (0x403d70, 0)
  , (0x403d80, 1)
  , (0x403d90, 1)
  , (0x403da0, 4)
  , (0x403de0, 96)
  , (0x4043e0, 97)
  , (0x4043e0, 98)
  , (0x4043e0, 0x200000000000000)
  , (0x403160, 94)
  , (0x403740, 54)
  , (0x403aa0, 45) ]

/-- The virtual address of case record `index`: `0x403000 + 32 * index`. -/
def stockCaseRecordAddress (index : Fin stockCaseArguments.length) : BitVec 64 :=
  BitVec.ofNat 64 (0x403000 + 32 * index.val)

/-- The file offset of case record `index`: `0x3000 + 32 * index`. -/
def stockCaseRecordOffset (index : Fin stockCaseArguments.length) : Nat :=
  0x3000 + 32 * index.val

/-- The input pointer of case `index`. -/
def stockCasePointer (index : Fin stockCaseArguments.length) : UInt64 :=
  stockCaseArguments[index.val].1

/-- The input length of case `index`, in 64-bit elements. -/
def stockCaseLength (index : Fin stockCaseArguments.length) : UInt64 :=
  stockCaseArguments[index.val].2

/-- The eight little-endian bytes of `word`. -/
def encodeWord (word : UInt64) : List UInt8 := Int.toBytes 8 (word.toNat : Int)

private theorem encodeWordLength (word : UInt64) : (encodeWord word).length = 8 :=
  Int.toBytes_length 8 _

private theorem decodeWord (word : UInt64) : Int.ofBytes (encodeWord word) = (word.toNat : Int) := by
  have bound := word.toNat_lt_size
  change word.toNat < 2 ^ 64 at bound
  unfold encodeWord
  rw [ofBytes_toBytes, Int.take]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The 16 bytes of case record `index` that hold its pointer and its length, little-endian. -/
def stockCaseArgumentBytes (index : Fin stockCaseArguments.length) : List UInt8 :=
  encodeWord (stockCasePointer index) ++ encodeWord (stockCaseLength index)

/-- The 16 bytes of `file` at the offset of case record `index`. -/
def stockCaseFileArguments (file : List UInt8) (index : Fin stockCaseArguments.length) : List UInt8 :=
  (file.drop (stockCaseRecordOffset index)).take 16

/-- Memory `m` returns the file's bytes at case record `index`: the eight bytes at the record's address
are the first eight of `stockCaseFileArguments file index`, and the eight bytes after them are the rest. -/
def StockCaseArgumentsMapped (file : List UInt8) (m : Mem 64)
    (index : Fin stockCaseArguments.length) : Prop :=
  m.loadBytes (stockCaseRecordAddress index) 8 =
    some ((stockCaseFileArguments file index).take 8) ∧
  m.loadBytes (stockCaseRecordAddress index + 8#64) 8 =
    some ((stockCaseFileArguments file index).drop 8)

/-- Each case record lies in `[0x403000, 0x403160)`, its file offset is its distance from `0x403000` plus
`0x3000`, and adding 8 to its address does not wrap. -/
theorem stockCaseArgumentSpan (index : Fin stockCaseArguments.length) :
    let address := (stockCaseRecordAddress index).toNat
    0x403000 ≤ address ∧ address + 16 ≤ 0x403160 ∧
    0x3000 + (address - 0x403000) = stockCaseRecordOffset index ∧
    (stockCaseRecordAddress index + 8#64).toNat = address + 8 := by
  have bound : index.val < 11 := index.isLt
  dsimp only [stockCaseRecordAddress, stockCaseRecordOffset]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 0x403000 + 32 * index.val < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt (show 0x403000 + 32 * index.val + 8 < 2 ^ 64 by omega)]
  omega

/-- If the file's bytes at case record `index` are `stockCaseArgumentBytes index` and `m` returns them
(`StockCaseArgumentsMapped`), then the eight-byte loads at the record and eight bytes past it return the
case's pointer and its length, unsigned. -/
theorem stockCaseLoadsOfMappedFile (file : List UInt8) (m : Mem 64)
    (index : Fin stockCaseArguments.length)
    (fileSlice : stockCaseFileArguments file index = stockCaseArgumentBytes index)
    (mapped : StockCaseArgumentsMapped file m index) :
    m.loadInt (stockCaseRecordAddress index) 8 = some (stockCasePointer index).toBitVec.unsigned ∧
    m.loadInt (stockCaseRecordAddress index + 8#64) 8 = some (stockCaseLength index).toBitVec.unsigned := by
  obtain ⟨pointer, length⟩ := mapped
  rw [fileSlice, stockCaseArgumentBytes, List.take_left' (encodeWordLength _)] at pointer
  rw [fileSlice, stockCaseArgumentBytes, List.drop_left' (encodeWordLength _)] at length
  constructor
  · rw [Mem.loadInt, pointer, Option.map_some, decodeWord]
    rfl
  · rw [Mem.loadInt, length, Option.map_some, decodeWord]
    rfl

/-- If the file's bytes at case record `index` are `stockCaseArgumentBytes index`, the memory of `s`
returns them, and R12 holds the record's address, then the eight-byte load at R12 returns the case's
pointer. -/
theorem stockCaseInputOfMappedFile (file : List UInt8) (s : MachineData)
    (index : Fin stockCaseArguments.length)
    (fileSlice : stockCaseFileArguments file index = stockCaseArgumentBytes index)
    (mapped : StockCaseArgumentsMapped file s.dmem index)
    (selected : s.regs.r12.toBitVec = stockCaseRecordAddress index) :
    s.dmem.loadInt s.regs.r12.toBitVec 8 = some (stockCasePointer index).toBitVec.unsigned := by
  rw [selected]
  exact (stockCaseLoadsOfMappedFile file s.dmem index fileSlice mapped).1

end StackOffsetsX64.Admission
