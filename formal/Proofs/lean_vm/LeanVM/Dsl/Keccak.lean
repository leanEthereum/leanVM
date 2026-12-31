/-
  LeanVM.Dsl.Keccak

  The Keccak builtins of the embedded guest language, `keccak` (and its duplex step, `state`),
  `keccak_cells` and `keccak_row`, on the builder.
-/

module

public import LeanVM.Dsl.Hints

/-!
# Keccak

The builtins, as builder actions. Every `KECCAK` reads thirteen values: a block's nine message words, each at its
own offset, then the four capacity cells, one run (`Atom.keccak`):

* `B.keccak a b out tail len state`: the Keccak-256 of the first `len` bytes of `a ‖ b ‖ tail`; with
  `state`, the overwrite duplex step: the eight message cells are the rate, the state's cells `8` to `12` kept,
  and the thirteen-cell `out` takes the new state, its rate in the even layout. `len` is then
  ignored;
* `B.keccakCells cells out state len final`: the Keccak-256 of the first `len` bytes of the cells,
  `136` bytes a `KECCAK`, continuing a thirteen-cell `state` if given; `final := false` absorbs the
  cells zero-extended to whole blocks, unpadded, and writes the state into a thirteen-cell `out`; `padFirst` and
  `outOdd` make it SHAKE256, its state in the odd layout. A list
  comprehension over it is a Lean `List.mapM` building the cells;
* `B.keccakRow words out flags cap`: one `KECCAK` with every operand and flag named and no padding: the nine
  message words in the read layout (`KeccakLayout`), the capacity run, and the run `out` of the words its write mode
  writes (`KeccakWrite`).

`keccak` and `keccak_cells` read sixteen-byte cells: one `KECCAK` atom per block of `136` bytes, eight and a half
cells, block `k` from the middle of cell `17k/2` if it is odd, in the layout of its parity. The cell an even block and the
odd one after it share is split into two words of eight bytes, its limbs, each read by its own block (`B.splitHalves`), unless
the message ends in its low half (`messageBlocks`). Each block after the first is
added, one `XOR` a word, to the rate of the thirteen-cell state the block before it wrote in a fresh run, and reads
that state's capacity cells. The padding is XORed into the blocks' words as constants or by one `XOR` with a
constant cell (`xorByte`). The run `[0x01, 0, 0, 0, 0]` is set at its first use in a scope (`padRun`,
`Kind.padRun`, local to a block as `B.block` restores it): its zeros are the zero capacity and the zero message
word. The last block writes the two or thirteen cells its destination holds (a one-cell destination through a
fresh run of two under `two`, its first cell, the digest's bytes `0` to `15`, copied out): a heap destination
through a fresh run of its size, copied out afterwards (`finish`).

An operand, a state or a destination is given as `Cells` (frame values, or a heap slice the
builtin reads or writes through fresh values) or, for a message operand, as words (`Msg`) the
caller has already computed, in this order: `a`, then `b`, then the tail. The
builder does not fail: a destination of another size, or options that name no flags, give a `KECCAK` the back end
refuses; other wrong shapes (an operand of the wrong length, a length ending before a word that is not zero, a
`KECCAK` writing a value it reads) are elaborated as written, and the proofs about the compiled guest are what
rule them out.
-/

namespace LeanVM.Dsl

open LeanVM.Parameters LeanVM.Core LeanVM.Compiler

@[expose] public section

/-- One message cell: a literal zero, a constant, or a value. -/
inductive Msg where
  | zero
  | const (c : E)
  | cell (v : V)
  deriving Inhabited

/-- Whether a message cell is a literal zero. -/
def Msg.isZero : Msg → Bool
  | .zero => true
  | _ => false

/-- A run of cells: frame values (a `StackBuf` or a slice of one), or `len` heap words from
`ptr·g^lo` (a `HeapBuf` slice). -/
inductive Cells where
  | frame (vs : List V)
  | heap (ptr : V) (lo len : Nat)
  deriving Inhabited

/-- A message operand: words already computed (a list literal, a literal `0` a known zero), or a
run of cells. -/
inductive Operand where
  | words (ws : List Msg)
  | cells (c : Cells)
  deriving Inhabited

/-- A word of a `keccak_row` list, read where the list is lowered: a literal zero, a constant,
or a value an action computes. -/
inductive RowWord where
  | zero
  | const (c : E)
  | act (m : B V)
  deriving Inhabited

/-- A `keccak_row` operand: a list of words, or a run of cells. -/
inductive RowCells where
  | words (ws : List RowWord)
  | cells (c : Cells)
  deriving Inhabited

/-- The halves `(lo, hi)` of a sixteen-byte cell, the words of its bytes `0` to `7` and `8` to `15`: hinted, and tied to it
by `lo + y·hi = c`. Nothing here says that they are the cell's limbs: the caller has a `KECCAK` read each as a word of
eight bytes (the even layout's last, the odd one's first), which leaves each its low limb, so the cell a zero top limb. -/
def B.splitHalves (c : Word) : B (Word × Word) := do
  let halves ← B.freshRun 2
  let lo : Word := ⟨halves.getD 0 default⟩
  let hi : Word := ⟨halves.getD 1 default⟩
  B.hintLimbs c halves
  B.addInto c lo (← B.mul (← B.const (word 0 1)) hi)
  return (lo, hi)

namespace Keccak

/-- The last rate lane of a 64-byte message's one block, the padding's closing `0x80` byte. -/
def twoToOneClose : E := word (0x80 * 2 ^ 56) 0 0

/-- `len` heap words from `ptr·g^lo` read into a fresh run, one `DEREF` each (`B.deref`). -/
def loadRun (ptr : V) (lo len : Nat) : B (List V) := do
  let t ← B.freshRun len
  t.zipIdx.forM fun (d, k) => B.deref d ptr (lo + k)
  return t

/-- The message cells of an operand: a heap slice is read into a fresh run. -/
def resolve : Operand → B (List Msg)
  | .words ws => pure ws
  | .cells (.frame vs) => pure (vs.map .cell)
  | .cells (.heap ptr lo len) => do return (← loadRun ptr lo len).map .cell

/-- The padding values `[0x01, 0, 0, 0, 0]`: the message's first padding byte, then zeros. -/
def padValues : List E := [keccakPadValue, 0, 0, 0, 0]

/-- Set a fresh padding run and make it the scope's. -/
def setPadRun : B (List V) := do
  let o ← B.freshRun 5 .padRun
  o.zipIdx.forM fun (v, k) => do
    B.atom (.const v (padValues.getD k 0))
    B.poolConst (padValues.getD k 0)
  modify fun st => { st with keccakPad := some o }
  return o

/-- The run `[0x01, 0, 0, 0, 0]` every `keccak` of this scope shares, set at the first. -/
def padRun : B (List V) := do
  if let some o := (← get).keccakPad then return o
  setPadRun

/-- A value holding a message cell. -/
def spongeCell : Msg → B V
  | .zero => padRun >>= fun p => pure (p.getD 1 default)
  | .const c =>
      if c == keccakPadValue then padRun >>= fun p => pure (p.getD 0 default)
      else B.const c >>= fun w => pure w.v
  | .cell o => pure o

/-- `state + c`, into `dst` if given: a zero `c` is the state value itself,
or a copy of it into `dst`. -/
def spongeXor (state : V) (c : Msg) (dst : Option V) : B V := do
  match c with
  | .zero =>
      match dst with
      | some d => do
          B.atom (.copy d state)
          return d
      | none => return state
  | c => do
      let other ← spongeCell c
      let d ← match dst with
        | some d => pure d
        | none => B.fresh
      B.atom (.add d state other)
      return d

/-- A block's nine message words as a `KECCAK`'s operands, a missing one the zero word. -/
def blockOperands (block : List Msg) : B (List V) :=
  (List.range blockCells).mapM fun i => spongeCell (block.getD i .zero)

/-- A block's nine cells added to the rate cells of the state `st` they line up with, as a `KECCAK`'s
operands: a known-zero cell is the state cell itself. -/
def blockOperandsInto (block : List Msg) (st : List V) : B (List V) :=
  (List.range blockCells).mapM fun i => spongeXor (st.getD i default) (block.getD i .zero) none

/-- The two halves of a cell two blocks share: a constant's by computation, a value's by `B.splitHalves`. -/
def splitCell : Msg → B (Msg × Msg)
  | .zero => pure (.zero, .zero)
  | .const c =>
      let (lo, hi, _) := limbsOf c
      let half (l : Nat) : Msg := if l = 0 then .zero else .const (word l 0)
      pure (half lo, half hi)
  | .cell c => do
      let (lo, hi) ← B.splitHalves ⟨c⟩
      return (.cell lo.v, .cell hi.v)

/-- The blocks' words, nine a block, of a message of `bytes` bytes in sixteen-byte cells, zeros past them: each pair of
blocks reads seventeen cells, the ninth in halves (`splitCell`). A message that ends in that cell's low half has no byte in
the other one: the cell is the even block's word itself. -/
def messageBlocks (cells : List Msg) (bytes : Nat) : Nat → B (List (List Msg))
  | 0 => pure []
  | 1 => pure [(List.range blockCells).map (cells.getD · .zero)]
  | n + 2 => do
      let cell (i : Nat) : Msg := cells.getD i .zero
      let (lo, hi) ← if bytes ≤ 136 then pure (cell 8, .zero) else splitCell (cell 8)
      let rest ← messageBlocks (cells.drop 17) (bytes - 272) n
      return ((List.range 8).map cell ++ [lo]) :: (hi :: (List.range 8).map fun i => cell (9 + i)) :: rest

/-- XOR the byte `v` into byte `pos` of a block's words, read in the odd layout if `odd`: into a constant, or
by one `XOR` with a constant cell. -/
def xorByte (block : List Msg) (odd : Bool) (pos v : Nat) : B (List Msg) := do
  -- The odd layout's words start eight bytes earlier, but for the first, eight bytes from the block's start.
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

/-- The `KECCAK` atoms of a message's blocks, the first, read in the odd layout if `odd`, into `state` (the zero state if
`none`), each later one into the state the block before it wrote. Each block but the last writes its state, in a
fresh run, in the next one's layout; the last writes the state into a thirteen-cell `out`, in the odd layout if
`outOdd`, its first two cells into a two-cell one, or those into a fresh run of two whose first cell a copy moves into
a one-cell `out`. An `out` of another length gives a `KECCAK` writing nothing, which the back end refuses. -/
def absorbBlocks (out : List V) (outOdd : Bool) : List (List Msg) → Bool → Option (List V) → B Unit
  | [], _, _ => pure ()
  | block :: rest, odd, state => do
    let m ← match state with
      | none => blockOperands block
      | some st => blockOperandsInto block st
    let cap ← match state with
      | none => padRun >>= fun p => pure (p.drop 1)
      | some st => pure (st.drop blockCells)
    -- the cells written, the write mode, and whether the first is then copied into a one-cell `out`
    let (c, write, moved) ← if !rest.isEmpty then do
        pure (← B.freshRun stateCells, LeanVM.Semantics.KeccakWrite.state (if odd then .even else .odd), false)
      else if out.length == stateCells then pure (out, .state (if outOdd then .odd else .even), false)
      else if out.length == 2 then pure (out, .two, false)
      else if out.length == 1 then do pure (← B.freshRun 2, .two, true)
      else pure ([], .two, false)
    B.atom (.keccak (m ++ cap) c ⟨if odd then .odd else .even, write⟩)
    if moved then B.atom (.copy (out.getD 0 default) (c.getD 0 default))
    absorbBlocks out outOdd rest (!odd) (some c)

/-- The `KECCAK` atoms absorbing `cells` into `state` (the zero state if `none`), the last writing
the cells `out` (`absorbBlocks`). With `finalLen` the message is the cells' first `finalLen` bytes, padded, the padding's
first byte `padFirst`, in `finalLen / rate + 1` blocks; without, the cells zero-extended to whole blocks. -/
def absorb (cells : List Msg) (finalLen : Option Nat) (state : Option (List V)) (out : List V)
    (padFirst : Nat := Protocol.KeccakHash.padFirst.toNat) (outOdd : Bool := false) : B Unit := do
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
  absorbBlocks out outOdd blocks false state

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

/-- A message word of a `keccak_row` list: a literal `0` the zero word, a constant set, any other word its
value. -/
def rowCell : RowWord → B Msg
  | .zero => pure .zero
  | .const c => do return .cell (← B.const c).v
  | .act m => do return .cell (← m)

/-- The `p` with `packOffset p = s`, if `s` is one of `2, 6, 10, 14, 18`. -/
def packIdx? (s : Nat) : Option (Fin 5) :=
  (List.finRange 5).find? fun p => LeanVM.Semantics.packOffset p == s

end Keccak

/-- The options of a `keccak_row`: the read layout (`odd`, `head`, or `packed`, the bytes `s` of its first word), the
write mode (`state`, `two`, `value`, or `cut`, the byte `t` the value is cut at) and `state`'s output layout
(`outOdd`, or `outPacked`). A `packed`, `outPacked` or `cut` of `0` is an option not given. -/
structure RowFlags where
  odd : Bool := false
  head : Bool := false
  packed : Nat := 0
  outOdd : Bool := false
  outPacked : Nat := 0
  state : Bool := false
  two : Bool := false
  value : Bool := false
  cut : Nat := 0
  deriving Inhabited

/-- The instruction's flags, if the options name at most one read layout (none is the even one), exactly one write
mode, and at most one output layout (none is the even one), with `state` only. -/
def RowFlags.flags? (o : RowFlags) : Option LeanVM.Semantics.KeccakFlags := do
  let read ← match o.odd, o.head, o.packed with
    | false, false, 0 => some .even
    | true, false, 0 => some .odd
    | false, true, 0 => some .head
    | false, false, s => .packed <$> Keccak.packIdx? s
    | _, _, _ => none
  let write ← match o.state, o.two, o.value, o.cut, o.outOdd, o.outPacked with
    | true, false, false, 0, false, 0 => some (.state .even)
    | true, false, false, 0, true, 0 => some (.state .odd)
    | true, false, false, 0, false, s => (.state <| .packed ·) <$> Keccak.packIdx? s
    | false, true, false, 0, false, 0 => some .two
    | false, false, true, 0, false, 0 => some .value
    | false, false, false, t, false, 0 => .cut <$> Keccak.packIdx? t
    | _, _, _, _, _, _ => none
  return ⟨read, write⟩

namespace B

open Keccak

/-- The Keccak-256 of the first `len` bytes of `a ‖ b ‖ tail` (all of
them by default) into `out`; with `state`, the overwrite duplex step, the eight message cells (zero past them)
over the state's cells `8` to `12`, into the thirteen-cell `out`. -/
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
      -- the state's cells 8 to 12: `b8`, then the capacity
      let kept ← stateRun st (blockCells - 1)
      let cells := cells ++ List.replicate (blockCells - 1 - cells.length) Msg.zero ++
        [.cell (kept.getD 0 default)]
      let o ← dest out
      let m ← blockOperands cells
      atom (.keccak (m ++ kept.drop 1) o.1 ⟨.even, .state .even⟩)
      Keccak.finish o
  | none => do
      let len := len.getD (16 * cells.length)
      let o ← dest out
      absorb cells (some len) none o.1
      Keccak.finish o

/-- The Keccak-256 of the first `len` bytes of the cells (all
of them by default) into `out`, continuing `state` if given; `final := false` absorbs the cells zero-extended to
whole blocks, unpadded. `padFirst` is the padding's first byte (`0x1F` for SHAKE256), and with `outOdd` a thirteen-cell
`out` takes the state in the odd layout. -/
def keccakCells (cells : Operand) (out : Cells) (state : Option Cells := none)
    (len : Option Nat := none) (final : Bool := true) (padFirst : Nat := Protocol.KeccakHash.padFirst.toNat)
    (outOdd : Bool := false) : B Unit := do
  let cs ← resolve cells
  let finalLen := if final then some (len.getD (16 * cs.length)) else none
  let st ← match state with
    | some s => some <$> stateRun s 0
    | none => pure none
  let o ← dest out
  absorb cs finalLen st o.1 padFirst outOdd
  Keccak.finish o

/-- One `KECCAK` with every operand named and no padding: the nine message words (a list lowered in order,
`rowCell`, one shorter than nine padded with the zero word, or a run), the frame run `out` its write mode writes,
`cap` the four capacity cells (the shared zero run by default, a heap run through a fresh run), in this order.
Options that name no flags give a `KECCAK` writing nothing, which the back end refuses. -/
def keccakRow (cells : RowCells) (out : List V) (flags : RowFlags) (cap : Option Cells := none) : B Unit := do
  let cs ← match cells with
    | .words ws => ws.mapM rowCell
    | .cells c => resolve (.cells c)
  let m ← blockOperands cs
  let capRun ← match cap with
    | some (.frame vs) => pure vs
    | some (.heap ptr lo _) => loadRun ptr lo capCells
    | none => padRun >>= fun p => pure (p.drop 1)
  match flags.flags? with
  | some f => atom (.keccak (m ++ capRun) out f)
  | none => atom (.keccak (m ++ capRun) [] ⟨.even, .two⟩)

end B

end
end LeanVM.Dsl
