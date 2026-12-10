module

public import NativeVm.Model.Field
public import Native.Keccak.Words

/-!
# The prepared program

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

`Program.evaluate` is the bytecode's multilinear extension at a point, read off these words: the
low coordinates' equality weights (`eqKernelScaled`) weigh each block's values
(`Program.blockValue`), the high coordinates weigh the blocks. It is `none` where the words end
early or late.
-/

@[expose] public section

namespace NativeVm.Model

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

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
  keccak256 ((Native.Keccak.wordsBytes (ivWords bytecode).toList).take (9 + 8 * bytecode.size))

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

/-! ## Reading them -/

/-- `Program`: a prepared program's words. -/
structure Program where
  words : Array UInt64
  deriving Inhabited

namespace Program

/-- `Program::new`: the program of `words`, which hold at least the header. -/
def new (words : Array UInt64) : Option Program :=
  if programHeader ≤ words.size then some ⟨words⟩ else none

/-- `iv`: the Fiat-Shamir IV. -/
def iv (p : Program) : Vector UInt64 4 :=
  #v[p.words.getD 0 0, p.words.getD 1 0, p.words.getD 2 0, p.words.getD 3 0]

/-- `len`: the bytecode's word count. -/
def len (p : Program) : UInt64 := p.words.getD 4 0

/-- The sum of the weights `low` of `left` positions, packed four a word from word `start`, added
to `sum`; and the word after them. -/
def positionsSum (p : Program) (low : Array EW) (left start : Nat) (sum : EW) :
    Option (EW × Nat) :=
  if h : left = 0 then some (sum, start)
  else do
    let packed ← p.words[start]?
    let n := min left packedPositions
    let sum ← (List.range n).foldlM (fun sum k ↦ do
      let weight ← low[((packed >>> (16 * k).toUInt64) &&& 0xffff).toNat]?
      pure (sum + weight)) sum
    positionsSum p low (left - n) (start + 1) sum
termination_by left
decreasing_by simp only [packedPositions]; omega

/-- `count` values from word `start`, each its value times the sum of its positions' weights,
added to `block`; and the word after them. -/
def valuesSum (p : Program) (low : Array EW) : (count start : Nat) → EW → Option (EW × Nat)
  | 0, start, block => some (block, start)
  | count + 1, start, block => do
    let value ← p.words[start]?
    let left ← p.words[start + 1]?
    let (sum, start) ← p.positionsSum low left.toNat (start + 2) 0
    p.valuesSum low count start (block + EW.scale value sum)

/-- `block_value`: the block's value at the low coordinates, whose equality weights are `low`:
each distinct value times the sum of its positions' weights; and the word after the block. -/
def blockValue (p : Program) (start : Nat) (low : Array EW) : Option (EW × Nat) := do
  let count ← p.words[start]?
  p.valuesSum low count.toNat (start + 1) 0

/-- **`evaluate`**: the bytecode's multilinear extension at the lowest-coordinate-first `point`
(`Bytecode::evaluate`): the low coordinates' equality weights weigh the values of a block, and the
high coordinates weigh the blocks; `none` unless the words end exactly after the last block. -/
def evaluate (p : Program) (point : Array EW) : Option EW := do
  if point.size < 64 ∧ p.len.toNat = 2 ^ point.size then
    let lowPoint := point.extract 0 (min point.size blockLog)
    let highPoint := point.extract (min point.size blockLog) point.size
    let low := eqKernelScaled lowPoint
    let (total, stop) ← (List.range (2 ^ highPoint.size)).foldlM (fun (acc : EW × Nat) block ↦ do
      let weight := eqEval (selectorPoint block highPoint.size) highPoint
      let (value, next) ← p.blockValue acc.2 low
      pure (acc.1 + weight * value, next)) (0, programHeader)
    if stop = p.words.size then some total else none
  else none

end Program

end NativeVm.Model
