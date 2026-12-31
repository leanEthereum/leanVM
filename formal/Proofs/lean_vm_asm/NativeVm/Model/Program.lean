module

public import NativeVm.Model.Field
public import Bridge.NativeVm.Model.Program.Prepare

/-!
# The prepared program

Reads the prepared words specified by `NativeVm.Model.prepare`.

`Program.evaluate` is the bytecode's multilinear extension at a point, read off these words: the
low coordinates' equality weights (`eqKernelScaled`) weigh each block's values
(`Program.blockValue`), the high coordinates weigh the blocks. It is `none` where the words end
early or late.
-/

@[expose] public section

namespace NativeVm.Model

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
