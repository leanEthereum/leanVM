module

public import Statement.Keccak

/-!
# Preparing a program

Models `program.rs`: the program a proof is about, prepared once (`prepare`) as words the verifier
reads in place:

- words `0 .. 3`, the Fiat-Shamir IV (`fiatShamirIv`): Keccak-256 of the tag `leanvm-v1` then the
  bytecode's words, as one run of words in memory (`ivWords`: the tag's first eight bytes, then
  each word shifted up a byte past the tag's ninth), `9 + 8n` bytes of it;
- word `4`, the bytecode's word count;
- then each block of `2^blockLog` consecutive bytecode words, in order: the count of its distinct
  nonzero values, then each value, the count of its positions in the block, and the positions,
  16 bits each, four a word from the low bits. A block's values are in the order of their position
  counts, the fewest first, then of the values.
-/

@[expose] public section

namespace NativeVm.Model

open LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-! ## The IV -/

/-- The first eight bytes of `leanvm-v1`, little-endian. -/
def tagLow : UInt64 := 0x762d6d766e61656c

/-- The tag's ninth byte, `1`. -/
def tagLast : UInt64 := 0x31

/-- The words holding `leanvm-v1` then the bytecode's words: `tagLow`, then word `k + 1` the top
byte of the previous word (the tag's ninth for `k = 0`) and the low seven of word `k`. -/
def ivWords (bytecode : Array UInt64) : Array UInt64 :=
  let ext := #[tagLast <<< 56] ++ bytecode ++ #[0]
  #[tagLow] ++ (Array.range (bytecode.size + 1)).map fun k ↦
    (ext.getD k 0 >>> 56) ||| (ext.getD (k + 1) 0 <<< 8)

/-- `fiatShamirIv`: Keccak-256 of the tag and the bytecode. -/
def fiatShamirIv (bytecode : Array UInt64) : Digest256 :=
  keccak256 (((ivWords bytecode).toList.flatMap wordBytes).take (9 + 8 * bytecode.size))

/-! ## The prepared words -/

/-- `BLOCK_LOG`: the low coordinates a block spans. -/
def blockLog : Nat := 14

/-- `HEADER`: the words before the blocks. -/
def programHeader : Nat := 5

/-- `PACKED`: the positions a word packs. -/
def packedPositions : Nat := 4

/-- The consecutive runs of `n` entries of `l`, the last one shorter (`chunks`). -/
def chunksOf {α : Type} (n : Nat) (l : List α) : List (List α) :=
  if _h : n = 0 ∨ l = [] then [] else l.take n :: chunksOf n (l.drop n)
termination_by l.length
decreasing_by
  have : l.length ≠ 0 := by simp_all
  simp only [List.length_drop]
  omega

/-- A block's distinct nonzero values, ascending, each with its positions in the block, ascending;
then ordered by their position counts, the fewest first (a stable sort). -/
def blockMembers (block : List UInt64) : List (UInt64 × List Nat) :=
  let values := ((block.filter (· != 0)).eraseDups).mergeSort (· ≤ ·)
  let members := values.map fun value ↦
    (value, (block.zipIdx.filter (·.1 == value)).map (·.2))
  members.mergeSort fun a b ↦ a.2.length ≤ b.2.length

/-- Four positions in a word, the first in the low 16 bits. -/
def packPositions (four : List Nat) : UInt64 :=
  four.foldr (fun position word ↦ (word <<< 16) ||| position.toUInt64) 0

/-- A block's words: its count of values, then each value, its count of positions, the
positions packed. -/
def blockWords (block : List UInt64) : List UInt64 :=
  let members := blockMembers block
  members.length.toUInt64 :: members.flatMap fun (value, positions) ↦
    value :: positions.length.toUInt64 :: (chunksOf packedPositions positions).map packPositions

/-- **`prepare`**: the prepared words of the bytecode: its IV, its count, its blocks. -/
def prepare (bytecode : List UInt64) : List UInt64 :=
  (fiatShamirIv bytecode.toArray).toList ++ bytecode.length.toUInt64 ::
    (chunksOf (2 ^ blockLog) bytecode).flatMap blockWords

end NativeVm.Model
