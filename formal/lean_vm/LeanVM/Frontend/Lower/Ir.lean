/-
  LeanVM.Frontend.Lower.Ir

  The back end's intermediate instructions and hints, between the AST and the assembled program
  (`crates/zkdsl_compiler/src/ir.rs` at leanVM `bf12670566`), and the assembled program itself
  (`crates/isa/src/lib.rs`'s `CompiledProgram`, `Op`, `RHint`).
-/

module

public import LeanVM.Frontend.Lower.Field
public import Std.Data.HashMap

/-!
# The intermediate form

A frame offset is an `Off`, a natural number the lowering keeps below `2^32` as the Rust one's
`u32` is. The constructors are those of `ir.rs` and of the ISA crate, field for field.
-/

namespace LeanVM.Frontend.Lower

@[expose] public section

/-- A frame offset (`ir::Off`). -/
abbrev Off := Nat

/-! ## The ISA (`crates/isa`) -/

/-- A `DEREF`'s mode (`DerefMode`); its number in the text format is its position. -/
inductive DerefMode where
  | cell
  | pc
  | fp
  deriving BEq, Inhabited, Repr

/-- The number the text format writes for a mode (`mode as u8`). -/
def DerefMode.toNat : DerefMode → Nat
  | .cell => 0
  | .pc => 1
  | .fp => 2

/-- The output cells a `KECCAK` writes (`OutCells`). -/
inductive OutCells where
  | one
  | two
  | all
  deriving BEq, Inhabited, Repr

/-- The cells written (`OutCells::cells`). -/
def OutCells.cells : OutCells → Nat
  | .one => 1
  | .two => 2
  | .all => 13

/-- Where a computed-advice hint writes (`BitsDest`). -/
inductive BitsDest where
  | stack (base : Off)
  | heap (ptr : Off)
  deriving BEq, Inhabited, Repr

/-- A prover hint, every size known (`RHint`). `startInverse` is the limb of a `K` element. -/
inductive RHint where
  | frameAddress (offset : Nat)
  | allocFrames (ptr : Off) (size : Nat) (end_ : Off) (startInverse : UInt64) (tail : Nat)
  | alloc (ptr : Off) (size : Nat)
  | allocDyn (ptr size : Off)
  | allocArm (ptr sel : Off) (sizes : List Nat)
  | cellAddress (ptr cell : Off)
  | witnessStack (name : String) (base : Off) (len : Nat)
  | witnessHeap (name : String) (ptr : Off) (lo len : Nat)
  | log2Ceil (bits : BitsDest) (dst : Off) (nbits floor : Nat)
  | bitDecompose (value : Off) (bits : BitsDest) (nbits : Nat)
  | bitDecomposeExp (value : Off) (bits : BitsDest) (nbits : Nat)
  | digitDecomposeExp (value : Off) (dst : BitsDest) (nbits ndigits digitBits start : Nat)
      (startCell : Option Off)
  | windowsExp (value : Off) (dest : BitsDest) (at_ start width count : Nat)
  | fieldLimbs (value base : Off) (len : Nat)
  | inverse (value dst : Off)
  | print (label : String) (cell : Off)
  deriving BEq, Inhabited, Repr

/-- An instruction (`Op`). -/
inductive Op where
  | xor (a b c : Off)
  | mul (a b c : Off)
  | set (o : Off) (k : W)
  | deref (o1 o2 o3 : Off) (mode : DerefMode)
  | jump (oc od of : Off)
  | keccak (m : Array Off) (tail b8 cap out : Off) (inOdd outOdd : Bool) (outCells : OutCells)
  deriving BEq, Inhabited, Repr

/-- A compiled program (`CompiledProgram`): the padded bytecode, the hints by pc, `main`'s frame,
the functions' ranges and each instruction's source line. -/
structure CompiledProgram where
  prog : Array Op
  hints : Std.HashMap Nat (List RHint)
  mainFrame : Nat
  fnRanges : Array (String × Nat × Nat)
  srcLines : Array Nat

/-! ## The intermediate instructions (`ir.rs`) -/

/-- A `SET` immediate before layout (`KVal`). -/
inductive KVal where
  /-- The stride to the next frame in a reserved loop run. -/
  | frameSize
  | const (c : W)
  | entry (f : String)
  /-- The halt sentinel pc `g^(B-1)`. -/
  | endSentinel
  /-- Instruction `i` of the function this `SET` belongs to. -/
  | local_ (i : Nat)
  /-- Instruction `i` of the named function: a `match` arm's entry, in its jump-table slot. -/
  | at_ (f : String) (i : Nat)
  deriving BEq, Inhabited, Repr

/-- An intermediate instruction (`LOp`). -/
inductive LOp where
  | set (o : Off) (k : KVal)
  | xor (a b c : Off)
  | mul (a b c : Off)
  /-- `x·b = c`, `c` already written: the `MUL` back-solves the unwritten `x`. -/
  | solve (x b c : Off)
  /-- `dst = src·one`, a copy. -/
  | copy (src one dst : Off)
  | deref (o1 o2 o3 : Off) (mode : DerefMode)
  | jump (oc od of : Off)
  /-- `dst = m[x·g^(base+first)]`: slot `x = g^j` of the jump table at `first`. -/
  | slot (x : Off) (first : Nat) (dst : Off)
  | keccak (m : Array Off) (tail b8 cap c : Off) (inOdd outOdd : Bool) (outCells : OutCells)
  deriving Inhabited, Repr

/-- The iterations a loop's frames are reserved for (`LoopCount`). -/
inductive LoopCount where
  | constant (n : Nat)
  | bound (cell : Off) (start : Nat)
  deriving Inhabited, Repr

/-- A prover hint attached to an instruction (`Hint`): the allocations wait for the layout. -/
inductive Hint where
  | nextFrameAddress
  | allocLoopFrames (ptr : Off) (callee : String) (count : LoopCount) (tail : Nat)
  | allocFrame (ptr : Off) (callee : String)
  | allocArm (ptr sel : Off) (callees : List String)
  | allocBuffer (ptr : Off) (size : Nat)
  | allocBufferDyn (ptr size : Off)
  | resolved (h : RHint)
  deriving Inhabited, Repr

/-- An instruction, its source line, and the hints that fire before it (`LInstr`). -/
structure LInstr where
  op : LOp
  line : Nat
  hints : Array Hint
  deriving Inhabited

/-- A lowered function (`Lowered`). -/
structure Lowered where
  name : String
  code : Array LInstr
  frameSize : Nat
  /-- The cells below this one keep their offsets. -/
  keep : Nat
  /-- The return area `[retsLo, retsHi)`. -/
  retsLo : Nat
  retsHi : Nat
  /-- The frame keeps its layout and its copies (an `addr()` names its cells by offset). -/
  fixed : Bool
  deriving Inhabited

/-- Whether the caller writes cell `x` before the call (`caller_writes`). -/
def Lowered.callerWrites (l : Lowered) (x : Off) : Bool :=
  x < l.keep && !(l.retsLo ≤ x && x < l.retsHi)

/-- The jump tables every `match` dispatches through (`JumpTables`). -/
structure JumpTables where
  slots : Array KVal := #[]
  /-- The table of each dispatched call's callees. -/
  shared : Std.HashMap (List String) Nat := {}
  deriving Inhabited

/-- A run of consecutive cells (`CellRun`). -/
inductive CellRun where
  | stack (base len : Nat)
  | heap (ptr : Off) (lo len : Nat)
  deriving Inhabited

end
end LeanVM.Frontend.Lower
