/-
  LeanVM.Compiler.Ir

  The intermediate forms of the guest's compiler: the placed IR (core statements on frame
  cells, every plumbing cell chosen), the labelled code of a function (instructions with symbolic
  immediates) and the assembled program.
-/

module

public import Spec.LeanIsa
public import LeanVM.Core
public import LeanVM.Compiler.Lib

/-!
# The back end's intermediate forms

The back end takes the core IR (`LeanVM.Core`, as a program's elaboration gives it, `Dsl.Program.core`) to
leanISA bytecode in three passes, each a function between two of these forms:

1. `Place` gives every core value a frame cell and every control statement the cells it jumps
   with: the **placed IR**
   (`PStmt`, `PFn`). It is the one pass with state, and the one that reads the expansion's
   allocation trace (`Trace`).
2. `Emit` writes each placed statement as its instructions, by structural recursion and with no
   state but the position: the **labelled code** (`LInstr`, `Lowered`), whose `SET` immediates are
   still symbolic (`KVal`), and the jump tables' slots.
3. `Assemble` lays the functions out and resolves every immediate and hint: the **assembled
   program** (`Assembled`), `OffsetInstruction`s as `Spec/Data/` holds them.

A cell is a frame offset: the operand `g^k` names the word at `fp · g^k`.
-/

namespace LeanVM.Compiler

open LeanVM.Core LeanVM.Semantics

@[expose] public section

/-- A frame cell, as its offset from the frame pointer. -/
abbrev Cell := Nat

/-! ## Labelled code -/

/-- A `SET` immediate before layout (`KVal`). -/
inductive KVal where
  /-- `g^S`, `S` the function's frame size: the stride to the next loop frame. -/
  | frameSize
  /-- A word, by its three limbs. -/
  | const (c0 c1 c2 : Nat)
  /-- The entry of a function. -/
  | entry (f : FnId)
  /-- The halting pc, the last slot of the padded bytecode. -/
  | endSentinel
  /-- Instruction `i` of the function this `SET` is in. -/
  | local (i : Nat)
  /-- Instruction `i` of the function `f`: a `match` arm's entry, in a jump-table slot. -/
  | at (f : FnId) (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Where a computed-advice hint writes (`BitsDest`). -/
inductive BitsDest where
  | stack (base : Cell)
  | heap (ptr : Cell)
  deriving Repr, BEq, Inhabited

/-- A prover hint with every size known (`RHint`, `crates/isa/src/lib.rs`), but
`Print`, which the core IR does not carry. -/
inductive RHint where
  | frameAddress (offset : Nat)
  | allocFrames (ptr : Cell) (size : Nat) (bound : Cell) (startInverse : Nat) (tail : Nat)
  | alloc (ptr : Cell) (size : Nat)
  | allocDyn (ptr size : Cell)
  /-- `sizes[j]` cells where `m[fp+sel] = g^j`: the frame of the callee a dispatch selects. -/
  | allocSel (ptr sel : Cell) (sizes : List Nat)
  | witnessStack (stream : String) (base : Cell) (len : Nat)
  | witnessHeap (stream : String) (ptr : Cell) (lo len : Nat)
  | log2Ceil (bits : BitsDest) (dst : Cell) (nbits floor : Nat)
  | bitDecompose (value : Cell) (bits : BitsDest) (nbits : Nat)
  | bitDecomposeExp (value : Cell) (bits : BitsDest) (nbits : Nat)
  | digitDecomposeExp (value : Cell) (dst : BitsDest) (nbits ndigits digitBits start : Nat)
      (startCell : Option Cell)
  | windowsExp (value : Cell) (dest : BitsDest) (skip start width count : Nat)
  | fieldLimbs (value base : Cell) (len : Nat)
  | inverse (value dst : Cell)
  deriving Repr, BEq, Inhabited

/-- The iterations a loop's frames are reserved for (`LoopCount`). -/
inductive LoopCount where
  | constant (n : Nat)
  /-- From `g^start` to the word of `cell`. -/
  | bound (cell : Cell) (start : Nat)
  deriving Repr, BEq, Inhabited

/-- A hint before layout (`Hint`): the allocation of a frame waits for the callee's frame size. -/
inductive LHint where
  | nextFrameAddress
  | allocLoopFrames (ptr : Cell) (callee : FnId) (count : LoopCount) (tail : Nat)
  | allocFrame (ptr : Cell) (callee : FnId)
  /-- The frame of the callee a dispatch selects by the word `g^j` in cell `sel`: callee `j`'s. -/
  | allocFrameSel (ptr sel : Cell) (callees : List FnId)
  | resolved (h : RHint)
  deriving Repr, BEq, Inhabited

/-- An instruction before layout (`LOp`). -/
inductive LOp where
  /-- A copy into the next loop frame: `c` is an offset in that frame. -/
  | mulNextFrame (a b c : Cell)
  /-- The word of limbs `c0`, `c1`, `c2` written into the next loop frame: `c` is an offset there. -/
  | setNextFrame (c : Cell) (c0 c1 c2 : Nat)
  | set (o : Cell) (k : KVal)
  | xor (a b c : Cell)
  | mul (a b c : Cell)
  | deref (o1 : Cell) (o2 : Nat) (o3 : Cell)
  | jump (oc od of : Cell)
  /-- `dst` is slot `x = g^j` of the jump table at `first`. -/
  | slot (x : Cell) (first : Nat) (dst : Cell)
  | keccak (m0 m1 m2 m3 tail b8 cap out x0 x1 : Cell) (flags : KeccakFlags)
  deriving Inhabited

/-- Whether a labelled instruction is a `JUMP`. -/
def LOp.isJump : LOp → Bool
  | .jump .. => true
  | _ => false

/-- An instruction and the hints that fire before it (`LInstr`). -/
structure LInstr where
  op : LOp
  hints : List LHint
  deriving Inhabited

/-- A function's labelled code (`Lowered`). -/
structure Lowered where
  id : FnId
  code : Array LInstr
  frameSize : Nat
  deriving Inhabited

/-! ## The placed IR -/

/-- The cell of a frame that holds the frame's own pointer (`selffp`), after the return pc and the caller's frame
pointer in cells `0` and `1`. -/
def selfFp : Cell := 2

/-- The first argument cell of a frame. -/
def argBase : Nat := 3

/-- A call's cells: the callee's frame pointer `nfp`, the cell holding its entry, the jump's
condition `oc`, the cells `sfp` and `back` holding the callee's return target (this frame's pointer
and the return address; this frame's own return target for a tail call), and the caller's cells of
its arguments and returns, in the callee's order. -/
structure CallSite where
  callee : FnId
  nfp : Cell
  entry : Cell
  oc : Cell
  sfp : Cell
  back : Cell
  args : List Cell
  rets : List Cell
  /-- The callee is a loop helper whose frames are reserved in one run. -/
  loop : Option LoopCount
  /-- The callee takes over this frame's return target: `sfp` and `back` are this frame's header cells, `1` and `0`,
  and no return address is set. -/
  tail : Bool
  deriving Inhabited

/-- A placed statement: a core statement on frame cells. Every constructor is a fixed run of
instructions (`Emit`), and `hints` fire before its first. -/
inductive PStmt where
  /-- One instruction, never a taken jump. -/
  | op (hints : List LHint) (o : LOp)
  /-- A forward branch on `c`: `SET bdest; JUMP c bdest sfp; zero; [SET edest; JUMP one edest sfp;
  nonzero]`, the bracket when the source has an `else` block (`hasElse`), which may emit
  nothing. -/
  | ite (hints : List LHint) (c bdest sfp : Cell) (zero : List PStmt) (hasElse : Bool)
      (edest one : Cell) (nonzero : List PStmt)
  /-- A chain of `match`es: `SET join; DEREF entry from slot x of table firsts[0]; JUMP one entry sfp`,
  then the arms of each, arm `j` of `match` `k` filling slot `firsts[k] + j`. An arm's block
  holds its exit: the jump to the join, or through the next table. -/
  | chain (hints : List LHint) (join x entry one sfp : Cell) (firsts : List Nat)
      (stages : List (List (List PStmt)))
  /-- A call. -/
  | call (hints : List LHint) (c : CallSite)
  /-- A loop helper's closing call into the next frame of its run: the arguments (a `SET` of the
  limbs `consts` names at an argument's position, else a copy), the copies of the next frame's
  pointer `nfp` and of the return registers, then the jump on `oc`. -/
  | loopNext (hints : List LHint) (callee : FnId) (nfp entry oc one : Cell) (args : List Cell)
      (consts : List (Nat × Nat × Nat × Nat))
  /-- A fused `match` of calls on one shared frame, through the shared table at `first`; `sfp`
  holds this frame's pointer, `back` the return address. -/
  | dispatch (hints : List LHint) (callees : List FnId) (nfp back x entry one sfp : Cell)
      (first : Nat) (args rets : List Cell)
  /-- `return`: `JUMP one 0 1`. -/
  | ret (hints : List LHint) (one : Cell)
  /-- `main`'s end: `SET dest := halting pc; JUMP one dest one`. -/
  | halt (hints : List LHint) (one dest : Cell)
  deriving Inhabited

/-- A placed function. -/
structure PFn where
  id : FnId
  body : List PStmt
  frameSize : Nat
  deriving Inhabited

/-! ## The assembled program -/

/-- An assembled program: the bytecode before its padding to `size` slots with `SET fp[0] = 0`,
the hints by pc, `main`'s frame, and the functions' ranges (`isa::Program`). -/
structure Assembled where
  size : Nat
  code : Array OffsetInstruction
  hints : Array (Nat × List RHint)
  mainFrame : Nat
  /-- Each function's id, entry pc and length. -/
  fns : Array (FnId × Nat × Nat)
  deriving Inhabited

end
end LeanVM.Compiler
