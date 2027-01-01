/-
  LeanVM.Dsl.Keccak

  The Keccak builtins of the embedded guest language, `keccak` (and its duplex step, `state`),
  `keccak_cells` and `keccak_row`, on the builder.
-/

module

public import LeanVM.Dsl.Hints

/-!
# Keccak

A `KECCAK`'s layouts are the rows of the statement's `keccakInputLayouts` and `keccakOutputLayouts`, the bytes each word
holds. What programs use them for, output layouts `0` to `7` being the state for a next block in that input layout:

| input | block |
| ---: | --- |
| 0, 1 | an even and an odd block of a message in 16-byte cells |
| 2 | a signature hash's first block: a 42-byte header in three words, then 20-byte values |
| 3 to 7 | its later blocks, whose first word is the last 2, 6, 10, 14 or 18 bytes of a value |

| output | words |
| ---: | --- |
| 8 | a 32-byte digest, in two 16-byte cells |
| 9 | a 20-byte value |
| 10 to 14 | a 20-byte value cut in two after 2, 6, 10, 14 or 18 bytes, where a block of its stream ends |

The builtins, as builder actions. Every `KECCAK` (`Atom.keccak`) reads thirteen values: words 0 to 8, each at its own
offset, then words 9 to 12, one run:

* `B.keccak a b out tail len state`: the Keccak-256 of the first `len` bytes of `a ‖ b ‖ tail`. With `state`, the
  overwrite duplex step: the message's eight cells replace the state's first eight, its cells `8` to `12` are kept, and
  the thirteen-cell `out` takes the new state, in output layout `0` (`len` is then ignored);
* `B.keccakCells cells out state len final padFirst output`: the Keccak-256 of the first `len` bytes of the cells, one
  `KECCAK` a block of `136` bytes, continuing a thirteen-cell `state` if given. `final := false` absorbs the cells
  zero-extended to whole blocks, unpadded; `padFirst` is the padding's first byte (`0x1F` for SHAKE256); `output` is the
  output layout of a thirteen-cell `out`. The cells can be a list comprehension, a Lean `List.mapM`;
* `B.keccakRow words out input output cap`: one `KECCAK` with every operand and both layouts named, and no padding.

`B.keccak` and `B.keccakCells` read a message in sixteen-byte cells. A block is eight and a half cells: block `k` starts
in the middle of cell `17k/2` if `k` is odd, and is read in input layout `k mod 2`. The cell that an even block shares
with the odd one after it is split into its two halves, each a word of its own block (`B.splitHalves`), unless the
message ends in its low half (`messageBlocks`). A block after the first is added, one `XOR` a word, to words 0 to 8 of
the state that the block before it wrote in a fresh run, whose words 9 to 12 its `KECCAK` reads in place. The padding is
added to the blocks' words as a constant, or by one `XOR` with a constant cell (`xorByte`). The last block writes `out`:
a frame run in place, a heap run through a fresh run copied out afterwards (`dest`, `finish`).

The run `[0x01, 0, 0, 0, 0]` is set at its first use in a scope (`padRun`, `Kind.padRun`; `B.block` restores it, so it
is local to a block): its four zeros are words 9 to 12 of a first block, and the first of them any other zero word.

An operand, a state or a destination is given as `Cells` (frame values, or a heap slice the builtin reads or writes
through fresh values) or, for an operand, as words (`Msg`) the caller has already computed. The builder does not fail. A
destination of another size, or a number that is no layout, gives a `KECCAK` the back end refuses. Other wrong shapes
(an operand of the wrong length, a length ending before a word that is not zero, a `KECCAK` writing a value it reads)
are elaborated as written, and the proofs about the compiled guest are what rule them out. A length that ends inside a
word adds the padding to that word, whose bytes past the length are then hashed as they are: the caller must prove them
zero, as `level0Leaf` does (`Guest/Program/StackedWhirOpening.lean`).
-/

namespace LeanVM.Dsl

open LeanVM.Parameters LeanVM.Core LeanVM.Compiler

@[expose] public section

/-- A word a `KECCAK` reads: a literal zero, a constant, or a value. -/
inductive Msg where
  | zero
  | const (c : E)
  | cell (v : V)
  deriving Inhabited

/-- A run of cells: frame values (a `StackBuf` or a slice of one), or `len` heap words from
`ptr·g^lo` (a `HeapBuf` slice). -/
inductive Cells where
  | frame (vs : List V)
  | heap (ptr : V) (lo len : Nat)
  deriving Inhabited

/-- An operand: words already computed (a list literal, a literal `0` a known zero), or a run of cells. -/
inductive Operand where
  | words (ws : List Msg)
  | cells (c : Cells)
  deriving Inhabited

/-- The halves `(lo, hi)` of a sixteen-byte cell, the words of its bytes `0` to `7` and `8` to `15`: hinted, and tied to
it by `lo + y·hi = c`. Nothing here makes them the cell's limbs: the caller has a `KECCAK` read each as a word of
eight bytes (word 8 in input layout 0, word 0 in input layout 1), so each is in `K` and the cell's top limb is zero. -/
def B.splitHalves (c : Word) : B (Word × Word) := do
  let halves ← B.freshRun 2
  let lo : Word := ⟨halves.getD 0 default⟩
  let hi : Word := ⟨halves.getD 1 default⟩
  B.hintLimbs c halves
  B.addInto c lo (← B.mul (← B.const (word 0 1)) hi)
  return (lo, hi)

namespace Keccak

/-- Word 8 of a 64-byte message's one block, the padding's closing `0x80` byte. -/
def twoToOneClose : E := word (0x80 * 2 ^ 56) 0 0

/-- `len` heap words from `ptr·g^lo` read into a fresh run, one `DEREF` each (`B.deref`). -/
def loadRun (ptr : V) (lo len : Nat) : B (List V) := do
  let t ← B.freshRun len
  t.zipIdx.forM fun (d, k) => B.deref d ptr (lo + k)
  return t

/-- The words of an operand: a heap slice is read into a fresh run. -/
def resolve : Operand → B (List Msg)
  | .words ws => pure ws
  | .cells (.frame vs) => pure (vs.map .cell)
  | .cells (.heap ptr lo len) => do return (← loadRun ptr lo len).map .cell

/-- The padding values `[0x01, 0, 0, 0, 0]`: the message's first padding byte, then zeros. -/
def padValues : List E := [keccakPadValue, 0, 0, 0, 0]

/-- The run of `padValues` that every `KECCAK` of this scope shares, set at the first. -/
def padRun : B (List V) := do
  if let some o := (← get).keccakPad then return o
  let o ← B.freshRun padValues.length .padRun
  (o.zip padValues).forM fun (v, c) => do
    B.atom (.const v c)
    B.poolConst c
  modify fun st => { st with keccakPad := some o }
  return o

/-- Words 9 to 12 of a first block: the padding run's zeros. -/
def zeroCap : B (List V) := return (← padRun).drop 1

/-- A value holding a word. -/
def spongeCell : Msg → B V
  | .zero => return (← padRun).getD 1 default
  | .const c => do
      if c == keccakPadValue then return (← padRun).getD 0 default
      return (← B.const c).v
  | .cell o => pure o

/-- `state + c`: for a zero `c`, the state value itself. -/
def spongeXor (state : V) : Msg → B V
  | .zero => pure state
  | c => do
      let other ← spongeCell c
      let d ← B.fresh
      B.atom (.add d state other)
      return d

/-- A block's nine words as a `KECCAK`'s operands, a missing one the zero word. -/
def blockOperands (block : List Msg) : B (List V) :=
  (List.range blockCells).mapM fun i => spongeCell (block.getD i .zero)

/-- A block's nine words added to the words of the state `st` they line up with, as a `KECCAK`'s operands: for a
known-zero word, the state's word itself. -/
def blockOperandsInto (block : List Msg) (st : List V) : B (List V) :=
  (List.range blockCells).mapM fun i => spongeXor (st.getD i default) (block.getD i .zero)

/-- The two halves of a cell two blocks share: a constant's by computation, a value's by `B.splitHalves`. A constant's
top limb, if it is not zero, goes with the high half, which then holds more than eight bytes: the `KECCAK` that reads it
refuses it. -/
def splitCell : Msg → B (Msg × Msg)
  | .zero => pure (.zero, .zero)
  | .const c =>
      let (lo, hi, top) := limbsOf c
      let half (l t : Nat) : Msg := if l = 0 && t = 0 then .zero else .const (word l t)
      pure (half lo 0, half hi top)
  | .cell c => do
      let (lo, hi) ← B.splitHalves ⟨c⟩
      return (.cell lo.v, .cell hi.v)

/-- The blocks' words, nine a block, of a message of `bytes` bytes in sixteen-byte cells, zeros past them: each pair of
blocks reads seventeen cells, the ninth in halves (`splitCell`). A message that ends in that cell's low half has no byte
in the other one: the cell is the even block's word itself. -/
def messageBlocks (cells : List Msg) (bytes : Nat) : Nat → B (List (List Msg))
  | 0 => pure []
  | 1 => pure [(List.range blockCells).map (cells.getD · .zero)]
  | n + 2 => do
      let cell (i : Nat) : Msg := cells.getD i .zero
      let (lo, hi) ← if bytes ≤ 136 then pure (cell 8, .zero) else splitCell (cell 8)
      let rest ← messageBlocks (cells.drop 17) (bytes - 272) n
      return ((List.range 8).map cell ++ [lo]) :: (hi :: (List.range 8).map fun i => cell (9 + i)) :: rest

/-- XOR the byte `v` into byte `pos` of a block's words, read in input layout `1` if `odd`, else `0`: into a constant,
or by one `XOR` with a constant cell. -/
def xorByte (block : List Msg) (odd : Bool) (pos v : Nat) : B (List Msg) := do
  -- In input layout 1, word 0 holds the block's first eight bytes, and word `i > 0` starts at byte `16 i - 8`.
  let (i, at_) := if odd && pos ≥ 8 then ((pos + 8) / 16, pos + 8) else (pos / 16, pos)
  let w := byteWord at_ v
  let c ← match block.getD i .zero with
    | .zero => pure (Msg.const w)
    | .const c => pure (.const (c + w))
    | .cell o => do
        let k ← B.const w
        let dst ← B.fresh
        B.atom (.add dst o k.v)
        pure (.cell dst)
  return block.set i c

/-- A `KECCAK` in the input and the output layout of these numbers. A number that is no layout gives a `KECCAK` writing
nothing, which the back end refuses. -/
def keccakAtom (ins out : List V) (input output : Nat) : Atom :=
  if h : input < 8 ∧ output < 15 then .keccak ins out ⟨⟨input, h.1⟩, ⟨output, h.2⟩⟩ else .keccak ins [] ⟨0, 0⟩

/-- The `KECCAK` atoms of a message's blocks, the first, read in input layout `1` if `odd`, else `0`, into `state` (the
zero state if `none`), each later one into the state the block before it wrote. Each block but the last writes its
state, in a fresh run, in the next one's layout; the last writes `out`, a thirteen-cell one in output layout `output`,
else the digest (output layout 8), two cells: the back end refuses an `out` of another length. -/
def absorbBlocks (out : List V) (output : Nat) :
    List (List Msg) → Bool → Option (List V) → B Unit
  | [], _, _ => pure ()
  | block :: rest, odd, state => do
    let m ← match state with
      | none => blockOperands block
      | some st => blockOperandsInto block st
    let cap ← match state with
      | none => zeroCap
      | some st => pure (st.drop blockCells)
    -- the cells written, and their layout
    let (c, layout) ←
      if !rest.isEmpty then pure (← B.freshRun stateCells, if odd then 0 else 1)
      else pure (out, if out.length == stateCells then output else 8)
    B.atom (keccakAtom (m ++ cap) c (if odd then 1 else 0) layout)
    absorbBlocks out output rest (!odd) (some c)

/-- The `KECCAK` atoms absorbing `cells` into `state` (the zero state if `none`), the last writing the cells `out`
(`absorbBlocks`). With `finalLen` the message is the cells' first `finalLen` bytes, padded, the padding's first byte
`padFirst`, in `finalLen / rate + 1` blocks; without, the cells zero-extended to whole blocks. -/
def absorb (cells : List Msg) (finalLen : Option Nat) (state : Option (List V)) (out : List V)
    (padFirst : Nat := Protocol.KeccakHash.padFirst.toNat) (output : Nat := 0) : B Unit := do
  let rate := Protocol.KeccakHash.rate
  let bytes := finalLen.getD (16 * cells.length)
  let count := if finalLen.isSome then bytes / rate + 1 else (bytes + rate - 1) / rate
  let blocks ← messageBlocks cells bytes count
  let blocks ← if finalLen.isSome then do
      let odd := (count - 1) % 2 == 1
      let last ← xorByte (blocks.getD (count - 1) []) odd (bytes % rate) padFirst
      let last ← xorByte last odd (rate - 1) Protocol.KeccakHash.padLast.toNat
      pure (blocks.set (count - 1) last)
    else pure blocks
  absorbBlocks out output blocks false state

/-- Where a `keccak` writes: a frame run in place; a heap run's cells through a fresh run of its size, with the
heap slice to copy them out to. -/
def dest : Cells → B (List V × Option (V × Nat))
  | .frame cs => pure (cs, none)
  | .heap ptr lo len => do return (← B.freshRun len, some (ptr, lo))

/-- Copy what `dest` wrote out to a heap destination. -/
def finish : List V × Option (V × Nat) → B Unit
  | (_, none) => pure ()
  | (state, some (ptr, lo)) => state.zipIdx.forM fun (s, k) => B.deref s ptr (lo + k)

/-- Cells `from_` to `12` of a thirteen-cell state: a frame run's, or a heap run's read into a fresh run (a
pointer to a state is the heap run of thirteen words from it). -/
def stateRun (st : Cells) (from_ : Nat) : B (List V) :=
  match st with
  | .frame cs => pure (cs.drop from_)
  | .heap ptr lo _ => loadRun ptr (lo + from_) (stateCells - from_)

end Keccak

namespace B

open Keccak

/-- The Keccak-256 of the first `len` bytes of `a ‖ b ‖ tail` (all of them by default) into `out`; with `state`, the
overwrite duplex step: the message's cells, zeros past them up to eight, then the state's cells `8` to `12`, into the
thirteen-cell `out`. -/
def keccak (a b : Operand) (out : Cells) (tail : Option Operand := none) (len : Option Nat := none)
    (state : Option Cells := none) : B Unit := do
  let a ← resolve a
  let b ← resolve b
  let t ← match tail with
    | some t => resolve t
    | none => pure []
  let cells := a ++ b ++ t
  match state with
  | some st => do
      let kept ← stateRun st (blockCells - 1)
      let cells := cells ++ List.replicate (blockCells - 1 - cells.length) Msg.zero ++
        [.cell (kept.getD 0 default)]
      let o ← dest out
      let m ← blockOperands cells
      atom (.keccak (m ++ kept.drop 1) o.1 ⟨0, 0⟩)
      Keccak.finish o
  | none => do
      let len := len.getD (16 * cells.length)
      let o ← dest out
      absorb cells (some len) none o.1
      Keccak.finish o

/-- The Keccak-256 of the first `len` bytes of the cells (all of them by default) into `out`, continuing `state` if
given; `final := false` absorbs the cells zero-extended to whole blocks, unpadded. `padFirst` is the padding's first
byte (`0x1F` for SHAKE256), and a thirteen-cell `out` takes the state in output layout `output`. -/
def keccakCells (cells : Operand) (out : Cells) (state : Option Cells := none)
    (len : Option Nat := none) (final : Bool := true) (padFirst : Nat := Protocol.KeccakHash.padFirst.toNat)
    (output : Nat := 0) : B Unit := do
  let cs ← resolve cells
  let finalLen := if final then some (len.getD (16 * cs.length)) else none
  let st ← match state with
    | some s => some <$> stateRun s 0
    | none => pure none
  let o ← dest out
  absorb cs finalLen st o.1 padFirst output
  Keccak.finish o

/-- One `KECCAK` with every operand named and no padding: `words` its words 0 to 8 (the zero word past the operand's),
`cap` the run of its words 9 to 12 (zeros by default, a heap run through a fresh run), the frame run `out` of the words
written, and the numbers of the input and output layouts (`keccakAtom`). -/
def keccakRow (words : Operand) (out : List V) (input : Nat := 0) (output : Nat) (cap : Option Cells := none) :
    B Unit := do
  let m ← blockOperands (← resolve words)
  let capRun ← match cap with
    | some (.frame vs) => pure vs
    | some (.heap ptr lo _) => loadRun ptr lo capCells
    | none => zeroCap
  atom (keccakAtom (m ++ capRun) out input output)

end B

end
end LeanVM.Dsl
