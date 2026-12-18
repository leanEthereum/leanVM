/-
  LeanVM.Dsl.Keccak

  The Keccak builtins of the embedded guest language, `keccak` (and its duplex step, `state=`),
  `keccak_cells` and `keccak_row`, on the builder: what the zkDSL's lowering emits for them, without a
  source text.
-/

module

public import LeanVM.Dsl.Builder

/-!
# Keccak

The zkDSL's builtins (`lower/builtins.rs`), as builder actions emitting the same statements and trace. Every
`KECCAK` reads seventeen values: a block's nine message cells (`m0`..`m3`, the `tail` run of four, `b8`), the
four capacity cells, and the two value slots of two cells each (`Atom.keccak`):

* `B.keccak a b out tail len state`: the Keccak-256 of the first `len` bytes of `a ‖ b ‖ tail`; with
  `state`, the overwrite duplex step: the eight message cells are the rate, the state's cells `8` to `12` kept,
  and the thirteen-cell `out` takes the new state, its rate in the even layout. It takes no length: the zkDSL
  rejects `state=` with `len=`, here there is no way to write it;
* `B.keccakCells cells out state len final`: the Keccak-256 of the first `len` bytes of the cells,
  `136` bytes a `KECCAK`, continuing a thirteen-cell `state` if given; `final := false` absorbs the
  cells zero-extended to whole blocks, unpadded, and writes the state into a thirteen-cell `out`. A list
  comprehension over it is a Lean `List.mapM` building the cells;
* `B.keccakRow cells out cap x0 x1 flags`: one `KECCAK` with every operand and flag named and no padding, its
  value slots (`x0`, `x1`) runs of two or two words.

One `KECCAK` atom per block of `136` bytes: block `k` reads nine cells from cell `17k/2` in the layout of its
parity; each block after the first is added, one `XOR` a cell, to the rate of the thirteen-cell state the block
before it wrote in a fresh run, and reads that state's capacity cells. The padding is XORed into the message
cells as constants or by one `XOR` with a constant cell (`xorByte`). The run `[0x01, 0, 0, 0, 0]` is set at its
first use in a scope (`padRun`, `Kind.padRun`, local to a block as `B.block` restores it), its windows being the
zero `tail` runs, the zero capacity and the zero value slots. Message cells not already one run are copied into
one (`spongeRun`, `Kind.joined`), and the last block writes the two or thirteen cells its destination holds (a
one-cell destination through a fresh run of two, its first cell copied out): a heap destination through a fresh
run of its size, copied out afterwards (`finish`).

An operand, a state or a destination is given as `Cells` (frame values, or a heap slice the
builtin reads or writes through fresh values) or, for a message operand, as words (`Msg`) the
caller has already computed, in the zkDSL's evaluation order: `a`, then `b`, then the tail. The
builder does not fail: the shapes the zkDSL rejects (an operand of the wrong length, a destination
of another size, a length ending before a word that is not zero, invalid flags, a `KECCAK` writing a
value it reads) are elaborated as written: the guest's compiled code and its proofs are what pin the
faithful ones.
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

/-- A value as a message cell. -/
def Msg.of {τ : Ty} (x : Var τ) : Msg := .cell x.v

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

/-- A frame run as an operand. -/
abbrev Operand.frame (vs : List V) : Operand := .cells (.frame vs)

/-- A heap slice as an operand. -/
abbrev Operand.heap (ptr : V) (lo len : Nat) : Operand := .cells (.heap ptr lo len)

/-- A word of a `keccak_row` list, as the zkDSL reads it where the list is lowered: a literal zero, a constant,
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

/-- What the zkDSL sets above a `match` whose arms are all `@inline` calls and which no earlier
`match` enters: the padding run and a two-to-one hash's closing lane. -/
def inlineArms : B Unit := do
  discard padRun
  discard <| B.const twoToOneClose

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

/-- Whether values are one run of consecutive cells. -/
def isRun : List V → Bool
  | a :: b :: vs => a.adjacent b && isRun (b :: vs)
  | _ => true

/-- The value a message cell is, if it is one. -/
def Msg.val? : Msg → Option V
  | .cell o => some o
  | _ => none

/-- Whether message cells are the padding's first byte, then zeros. -/
def padHead : List Msg → Bool
  | .const c :: rest => c == keccakPadValue && rest.all (·.isZero)
  | _ => false

/-- A fresh run holding the message cells: a constant set, a value copied. -/
def copyRun (cells : List Msg) : B (List V) := do
  let t ← B.freshRun cells.length .joined
  (cells.zip t).forM fun (c, d) =>
    match c with
    | .zero => B.atom (.const d 0)
    | .const v => B.atom (.const d v)
    | .cell o => B.atom (.copy d o)
  return t

/-- Consecutive values holding the message cells, a block's four `tail` cells or a value slot's two: where
they already lie, a window of the padding run, or a fresh copy. -/
def spongeRun (cells : List Msg) : B (List V) :=
  let vals := cells.filterMap Msg.val?
  if vals.length == cells.length && isRun vals then pure vals
  else if cells.all (·.isZero) then padRun >>= fun p => pure ((p.drop 1).take cells.length)
  else if padHead cells then padRun >>= fun p => pure (p.take cells.length)
  else copyRun cells

/-- The shared zero run's first two values, a zero value slot. -/
def zeroSlot : B (List V) := padRun >>= fun p => pure ((p.drop 1).take 2)

/-- A block's nine cells as a `KECCAK`'s operands: the four `m` values, the `tail` run of cells `4` to `7`,
and `b8`. -/
def blockOperands (block : List Msg) : B (List V × List V × V) := do
  let m ← (List.range 4).mapM fun i => spongeCell (block.getD i .zero)
  let tail ← spongeRun ((List.range' 4 4).map fun i => block.getD i .zero)
  return (m, tail, ← spongeCell (block.getD 8 .zero))

/-- A block's nine cells added to the rate cells of the state `st` they line up with, as a `KECCAK`'s
operands: a known-zero cell is the state cell itself. -/
def blockOperandsInto (block : List Msg) (st : List V) : B (List V × List V × V) := do
  let m ← (List.range 4).mapM fun i => spongeXor (st.getD i default) (block.getD i .zero) none
  let tail ← if (List.range' 4 4).all fun i => (block.getD i .zero).isZero then
      pure ((st.drop 4).take 4)
    else do
      let t ← B.freshRun 4
      (List.range 4).forM fun j =>
        discard <| spongeXor (st.getD (4 + j) default) (block.getD (4 + j) .zero) (t.getD j default)
      pure t
  return (m, tail, ← spongeXor (st.getD 8 default) (block.getD 8 .zero) none)

/-- XOR the byte `v` into byte `pos` of the message cells: into a constant, or
by one `XOR` with a constant cell. -/
def xorByte (cells : List Msg) (pos v : Nat) : B (List Msg) := do
  let i := pos / 16
  let w := byteWord pos v
  let c ← match cells.getD i .zero with
    | .zero => pure (Msg.const w)
    | .const c => pure (.const (c + w))
    | .cell o => do
        let k ← B.const w
        let dst ← B.fresh
        B.atom (.add dst o k.v)
        pure (.cell dst)
  return cells.set i c

/-- The flags of a flag combination: the bits, when they are a valid combination, else the `state` write mode
(the zkDSL rejects such a `KECCAK`). -/
def flagsOf (b : LeanVM.Semantics.KeccakFlagBits) : LeanVM.Semantics.KeccakFlags :=
  if h : b.valid = true then ⟨b, h⟩ else { state := true }

/-- The `KECCAK` atoms of blocks `k`, `k + 1`, ... (`fuel` of them) of `blocks`, the first into `state` (the
zero state if `none`), each later one into the state the block before it wrote: block `k` read from cell
`17k/2` in the layout of its parity; each block but the last writes its state, in a fresh run, in the next
one's layout; the last writes the state into a thirteen-cell `out`, its first two cells into a two-cell one, or
those into a fresh run of two whose first cell a copy moves into a one-cell `out`. -/
def absorbFrom (cells : List Msg) (blocks : Nat) (out : List V) :
    Nat → Option (List V) → Nat → B Unit
  | 0, _, _ => pure ()
  | fuel + 1, state, k => do
    let last := k + 1 == blocks
    let block := (cells.drop (17 * k / 2)).take blockCells
    let (m, tail, b8) ← match state with
      | none => blockOperands block
      | some st => blockOperandsInto block st
    let cap ← match state with
      | none => padRun >>= fun p => pure (p.drop 1)
      | some st => pure (st.drop blockCells)
    let odd := k % 2 == 1
    -- the cells written, their flags, and whether the first is then copied into a one-cell `out`
    let (c, bits, moved) ← if !last then do
        pure (← B.freshRun stateCells, ({ odd := odd, state := true, outOdd := k % 2 == 0 } :
          LeanVM.Semantics.KeccakFlagBits), false)
      else if out.length == stateCells then
        pure (out, { odd := odd, state := true }, false)
      else if out.length == 2 then pure (out, { odd := odd, two := true }, false)
      else do pure (← B.freshRun 2, { odd := odd, two := true }, true)
    let zero ← zeroSlot
    B.atom (.keccak (m ++ tail ++ [b8] ++ cap ++ zero ++ zero) c (flagsOf bits))
    if moved then B.atom (.copy (out.getD 0 default) (c.getD 0 default))
    absorbFrom cells blocks out fuel (some c) (k + 1)

/-- The `KECCAK` atoms absorbing `cells` into `state` (the zero state if `none`), the last writing
the cells `out`. With `finalLen` the message is the cells' first `finalLen` bytes, padded, in
`finalLen / rate + 1` blocks; without, the cells zero-extended to whole blocks. -/
def absorb (cells : List Msg) (finalLen : Option Nat) (state : Option (List V)) (out : List V) :
    B Unit := do
  let blocks := match finalLen with
    | some len => len / Protocol.KeccakHash.rate + 1
    | none => (16 * cells.length + Protocol.KeccakHash.rate - 1) / Protocol.KeccakHash.rate
  let read := 17 * (blocks - 1) / 2 + blockCells
  let cells := cells ++ List.replicate (read - cells.length) Msg.zero
  let cells ← match finalLen with
    | some len => do
        let cells ← xorByte cells len Protocol.KeccakHash.padFirst.toNat
        xorByte cells (blocks * Protocol.KeccakHash.rate - 1) Protocol.KeccakHash.padLast.toNat
    | none => pure cells
  absorbFrom cells blocks out blocks state 0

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

/-- A message cell of a `keccak_row` list at position `i`: a literal `0` the zero cell; a constant in a `tail`
cell (`4` to `7`) the first time its constant goes into a tail run, which the compiler's copy pass moves into
the run's cell (`runConsts`); any other word its value, a constant set. -/
def rowCell (w : RowWord) (i : Nat) : B Msg := do
  match w with
  | .zero => pure .zero
  | .const c => do
      if 4 ≤ i && i < 8 && !(← get).runConsts.contains c then
        modify fun st => { st with runConsts := c :: st.runConsts }
        return .const c
      return .cell (← B.const c).v
  | .act m => return .cell (← m)

/-- A word of a value slot: a zero, a constant, or its value. -/
def slotCell : RowWord → B Msg
  | .zero => pure .zero
  | .const c => pure (if c == 0 then .zero else .const c)
  | .act m => do return .cell (← m)

/-- A `keccak_row` value slot: a run of two in place (a heap run read into a fresh run), two words gathered as
`spongeRun` does (`[0, 0]` the shared zero run, `[1, 0]` the padding run), the shared zero run when omitted. -/
def valueSlot : Option RowCells → B (List V)
  | none => zeroSlot
  | some (.words ws) => do spongeRun (← ws.mapM slotCell)
  | some (.cells (.frame cs)) => pure cs
  | some (.cells (.heap ptr lo _)) => loadRun ptr lo 2

end Keccak

namespace B

open Keccak

/-- `keccak(a, b, out, tail=, len=, state=)`: the Keccak-256 of the first `len` bytes of `a ‖ b ‖ tail` (all of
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
      let (m, tl, b8) ← blockOperands cells
      let zero ← zeroSlot
      atom (.keccak (m ++ tl ++ [b8] ++ kept.drop 1 ++ zero ++ zero) o.1 (flagsOf { state := true }))
      Keccak.finish o
  | none => do
      let len := len.getD (16 * cells.length)
      let o ← dest out
      absorb cells (some len) none o.1
      Keccak.finish o

/-- `keccak_cells(cells, out, state=, len=, final=)`: the Keccak-256 of the first `len` bytes of the cells (all
of them by default) into `out`, continuing `state` if given; `final := false` absorbs the cells zero-extended to
whole blocks, unpadded. -/
def keccakCells (cells : Operand) (out : Cells) (state : Option Cells := none)
    (len : Option Nat := none) (final : Bool := true) : B Unit := do
  let cs ← resolve cells
  let finalLen := if final then some (len.getD (16 * cs.length)) else none
  let st ← match state with
    | some s => some <$> stateRun s 0
    | none => pure none
  let o ← dest out
  absorb cs finalLen st o.1
  Keccak.finish o

/-- `keccak_row(cells, out, cap=, x0=, x1=, <flags>)`: one `KECCAK` with every operand named and no padding:
the nine message cells (a list lowered in order, `rowCell`, or a run), the frame run `out` its flags write,
`cap` the four capacity cells (the shared zero run by default, a heap run through a fresh run), the value slots
`x0` and `x1` (`valueSlot`), in this order. -/
def keccakRow (cells : RowCells) (out : List V) (flags : LeanVM.Semantics.KeccakFlagBits)
    (cap : Option Cells := none) (x0 x1 : Option RowCells := none) : B Unit := do
  let cs ← match cells with
    | .words ws => ws.zipIdx.mapM fun (w, i) => rowCell w i
    | .cells c => resolve (.cells c)
  let (m, tail, b8) ← blockOperands cs
  let capRun ← match cap with
    | some (.frame vs) => pure vs
    | some (.heap ptr lo _) => loadRun ptr lo capCells
    | none => padRun >>= fun p => pure (p.drop 1)
  let s0 ← valueSlot x0
  let s1 ← valueSlot x1
  atom (.keccak (m ++ tail ++ [b8] ++ capRun ++ s0 ++ s1) out (flagsOf flags))

end B

end
end LeanVM.Dsl
