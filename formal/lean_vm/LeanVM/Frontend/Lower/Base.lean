/-
  LeanVM.Frontend.Lower.Base

  The lowering's state and its primitive steps: the first half of
  `crates/zkdsl_compiler/src/lower.rs` (leanVM `bf12670566`), its types and the methods that emit
  one instruction or manage the scope, which every other part of the lowering uses.
-/

module

public import LeanVM.Frontend.Lower.Ast
public import LeanVM.Frontend.Lower.Ir
public import Std.Data.HashSet

/-!
# The lowering's state

`FnLower` is one function's lowering: the scope (`Scope`, what a name means here, reverting at a
branch join), the next free cell, the code so far, and the program-wide state it extends (the queue
of functions still to lower, the loops whose frames are reserved in one run, the jump tables). Here
it is the state of the monad `M`; what a function's lowering only reads (its name, parameters, the
program's definitions) is its context (`Ctx`). A panic of the Rust compiler is an error of `M`, with
the same message.

The rest of `lower.rs` (the walk: `expr`, `stmt`, `if`, `match`, `for`) is `Lower/Lower.lean`, after
the modules it calls and that call it back (`eval.rs`, `hoist.rs`, `mem.rs`, `call.rs`,
`builtins.rs`); those reach the walk through `Rec`, which `Lower/Lower.lean` ties.
-/

namespace LeanVM.Frontend.Lower

open LeanVM.Frontend.Source

@[expose] public section

/-- Cap on a `β`-folded exponent, inclusive (`FOLD_MAX`). -/
def foldMax : Nat := 2 ^ 16

/-- `2^32`, the bound of an `Off` (`u32`). -/
def u32Bound : Nat := 2 ^ 32

/-- `2^128`, the bound of the compiler's integers (`u128`). -/
def u128Bound : Nat := 2 ^ 128

/-- A value equal to `base·g^exp`, the constant `g^exp` without a base (`GAddr`); `run` is the
frame run an `addr(sb)` pointer names, `(first cell, length)`. -/
structure GAddr where
  base : Option Off
  exp : Nat
  run : Option (Off × Nat) := none
  deriving Inhabited, BEq

/-- The two pure operations worth interning (`PureOp`). -/
inductive PureOp where
  | xor
  | mul
  deriving BEq, Hashable, Inhabited

/-- What a name is bound to (`Binding`). -/
inductive Binding where
  | scalar (o : Off)
  | stack (base len : Nat)
  | gaddr (g : GAddr)
  | fconst (c : W)
  deriving Inhabited

/-- A name's binding and its compile-time integer reading (`Bound`). -/
structure Bound where
  val : Binding
  int : Option Nat := none
  deriving Inhabited

/-- What a name means here, and the lazily set cells; reverts at a branch join (`Scope`). -/
structure Scope where
  names : Std.HashMap String Bound := {}
  selfFpOff : Option Off := none
  pureCells : Std.HashMap (PureOp × Off × Off) Off := {}
  loadCells : Std.HashMap (Off × Nat) Off := {}
  constCells : Std.HashMap W Off := {}
  matCells : Std.HashMap Off (Array (Nat × Off)) := {}
  keccakPad : Option Off := none
  deriving Inhabited

/-- The compile-time readings of an expression (`eval.rs`'s `Known`). -/
structure Known where
  int : Option Nat := none
  field : Option W := none
  addr : Option GAddr := none
  deriving Inhabited

/-- The integer and field readings when both exist and disagree (`diverging_readings`). -/
def Known.diverging (k : Known) : Option (Nat × W) := do
  let n ← k.int
  let f ← k.field
  if f != W.ofNat n then some (n, f) else none

/-- The next `match` of a chain: its scrutinee cell and arm count (`ChainNext`). -/
structure ChainNext where
  xo : Off
  n : Nat

/-- What a chained `match` inherits (`ChainIn`). -/
structure ChainIn where
  first : Nat
  join : Off
  jset : Nat

/-- Where a frame or `HeapBuf` reservation was queued (`hoist.rs`'s `Site`). -/
structure Site where
  stmtStart : Nat × Nat
  line : Nat
  name : Option String
  deriving Inhabited

/-- What one function's lowering reads: its own shape and the program's definitions. -/
structure Ctx where
  /-- The physical width of the argument area. -/
  argCells : Nat
  returnShapes : List Shape
  isMain : Bool
  fnName : String
  params : List Param
  defs : Std.HashMap String Func
  constArrays : Std.HashMap String (Array W)

/-- One function's lowering (`FnLower`), and the program-wide state it extends. -/
structure St where
  scope : Scope
  next : Off
  code : Array LInstr := #[]
  heapSizes : Std.HashMap Off Nat := {}
  curLine : Nat := 0
  pending : Array Hint := #[]
  reservations : Std.HashMap Off Site := {}
  letName : Option String := none
  path : Array (Nat × Nat) := #[]
  codePath : Array (Array (Nat × Nat)) := #[]
  branches : Array Nat := #[]
  stmtStart : Nat × Nat := (0, 0)
  returns : Array Nat := #[]
  nextFrameCopies : Array Nat := #[]
  chainNext : Option ChainNext := none
  chainIn : Option ChainIn := none
  inlineCalls : Array String := #[]
  tailCall : Bool := false
  rebound : Array String := #[]
  dbgLoops : Array String := #[]
  addrTaken : Bool := false
  loopCtr : Nat := 0
  /-- Generated loops that can reserve their run of frames: `(lo, hi)`. -/
  loopBounds : Std.HashMap String (Nat × Option Nat)
  queue : Array Func
  tables : JumpTables

/-- The lowering monad. -/
abbrev M := ReaderT Ctx (StateT St (Except String))

/-! ## The frame's prefix (`Abi`) -/

/-- A call-area offset or width that fits an `Off` below its maximum (`Abi::fit`). -/
def Abi.fit (cells : Nat) : M Off :=
  if cells < u32Bound - 1 then pure cells
  else throw "a call's arguments and returns outgrow 2^32 frame cells"

/-- The cells the shapes occupy (`Abi::width`). -/
def Abi.width (shapes : List Shape) : Nat := (shapes.map Shape.cells).sum

/-- Argument `i` (`Abi::arg`). -/
def Abi.arg (shapes : List Shape) (i : Nat) : M Off := Abi.fit (2 + Abi.width (shapes.take i))

/-- The width of the argument area (`Abi::arg_cells`). -/
def Abi.argCells (shapes : List Shape) : M Nat := Abi.fit (Abi.width shapes)

/-- Return cell `i` (`Abi::ret`). -/
def Abi.ret (argCells i : Nat) : M Off := Abi.fit (2 + argCells + i)

/-- The first local cell (`Abi::end`). -/
def Abi.end_ (argCells nRetCells : Nat) : M Off := Abi.ret argCells nRetCells

/-! ## Primitive steps -/

/-- Abort with a diagnostic naming the source line and function being lowered (`fail`). -/
def fail {α : Type} (msg : String) : M α := do
  let st ← get
  let f := (← read).fnName
  let site := match st.curLine, f with
    | 0, "main" => ""
    | 0, f => s!"in {f}: "
    | n, "main" => s!"line {n}: "
    | n, f => s!"line {n} in {f}: "
  if st.inlineCalls.isEmpty then throw s!"{site}{msg}"
  else throw s!"{site}{msg} (inlined through {" -> ".intercalate st.inlineCalls.toList})"

/-- `n` consecutive fresh cells, their base (`alloc_stack`, `mem.rs`). -/
def allocStack (n : Nat) : M Off := do
  let base := (← get).next
  if base + n ≥ u32Bound then fail "the frame outgrows 2^32 cells"
  modify fun s => { s with next := base + n }
  return base

/-- A fresh cell (`fresh`). -/
def fresh : M Off := allocStack 1

/-- Emit an instruction, with the hints waiting (`emit`). -/
def emit (op : LOp) : M Unit :=
  modify fun s => { s with
    pending := #[]
    codePath := s.codePath.push s.path
    code := s.code.push { op, line := s.curLine, hints := s.pending } }

/-- `SET o k`. -/
def setK (o : Off) (k : KVal) : M Unit := emit (.set o k)

/-- `SET o v`. -/
def setConst (o : Off) (v : W) : M Unit := setK o (.const v)

/-- A `DEREF`; of mode `cell`, the load remembered (`deref`). -/
def deref (o1 o2 o3 : Off) (mode : DerefMode) : M Unit := do
  emit (.deref o1 o2 o3 mode)
  if mode == .cell then
    modify fun s => { s with scope.loadCells :=
      if s.scope.loadCells.contains (o1, o2) then s.scope.loadCells else s.scope.loadCells.insert (o1, o2) o3 }

/-- Queue a hint for the next instruction. -/
def pushHint (h : Hint) : M Unit := modify fun s => { s with pending := s.pending.push h }

/-- A no-op `SET` a pending hint hangs on (`anchor`). -/
def anchor : M Unit := do
  let o ← fresh
  setConst o W.zero

/-- A top-level constant array's name is reserved (`check_not_reserved`). -/
def checkNotReserved (name : String) : M Unit := do
  if (← read).constArrays.contains name then
    fail s!"`{name}` is a top-level constant array, so the name is reserved: rename the local \
or parameter (zkDSL.md §Global constants)"

/-- Replace the binding of `name`, clearing its integer reading (`rebind`). -/
def rebind (name : String) (b : Binding) : M Unit := do
  checkNotReserved name
  modify fun s => { s with scope.names := s.scope.names.insert name { val := b } }

/-- Bind each name to its join cell (`bind_targets`). -/
def bindTargets (binds : List (String × Off)) : M Unit :=
  binds.forM fun (n, c) => rebind n (.scalar c)

/-- A frame cell holding `v`, shared in scope (`const_cell`). -/
def constCell (v : W) : M Off := do
  match (← get).scope.constCells[v]? with
  | some o => return o
  | none =>
      let o ← fresh
      setConst o v
      modify fun s => { s with scope.constCells := s.scope.constCells.insert v o }
      return o

/-- A cell holding `1` (`one`). -/
def one : M Off := constCell W.one

/-- A cell holding `0` (`zero`). -/
def zero : M Off := constCell W.zero

/-- The cell holding `a op b`, computed only if this scope has not already (`pure`). -/
def pure_ (op : PureOp) (a b : Off) : M Off := do
  let st ← get
  if op == .mul then
    if let some o1 := st.scope.constCells[W.one]? then
      if a == o1 || b == o1 then return (if a == o1 then b else a)
  let key := (op, min a b, max a b)
  match st.scope.pureCells[key]? with
  | some o => return o
  | none =>
      let o ← fresh
      match op with
      | .xor => emit (.xor a b o)
      | .mul => emit (.mul a b o)
      modify fun s => { s with scope.pureCells := s.scope.pureCells.insert key o }
      return o

/-- Terminate `main` at the halt sentinel (`halt`). -/
def halt : M Unit := do
  let o ← one
  let dest ← fresh
  setK dest .endSentinel
  emit (.jump o dest o)

/-- Cell `off` of the next loop frame `= src` (`copy_next_frame`). -/
def copyNextFrame (src o off : Off) : M Unit := do
  modify fun s => { s with nextFrameCopies := s.nextFrameCopies.push s.code.size }
  emit (.copy src o off)

/-- `dst = src` (`copy`). -/
def copy (src dst : Off) : M Unit := do
  let o ← one
  emit (.copy src o dst)

/-- A cell holding this function's own `fp` (`self_fp`). -/
def selfFp : M Off := do
  if (← read).isMain then return ← one
  if let some o := (← get).scope.selfFpOff then return o
  let q ← fresh
  let o ← fresh
  pushHint (.resolved (.cellAddress q o))
  deref q 0 0 .fp
  deref q 0 o .cell
  modify fun s => { s with scope.selfFpOff := some o }
  return o

/-- Backpatch a `SET` of a `KVal.local_` to name instruction `target` (`patch_local`). -/
def patchLocal (setIdx target : Nat) : M Unit := do
  let st ← get
  match st.code[setIdx]? with
  | some { op := .set o (.local_ _), line, hints } =>
      set { st with code := st.code.set! setIdx { op := .set o (.local_ target), line, hints } }
  | _ => throw "internal error: patch_local on no local SET"

/-- Run `f` with a branch-local scope, the arm on the path (`scoped`). -/
def scopedArm (arm : Nat × Nat) (f : M Unit) : M Unit := do
  let saved := (← get).scope
  modify fun s => { s with path := s.path.push arm }
  f
  if !(← get).pending.isEmpty then anchor
  modify fun s => { s with path := s.path.pop, scope := saved }

/-- Number a new branch of `arms` arms (`new_branch`). -/
def newBranch (arms : Nat) : M Nat := do
  modify fun s => { s with branches := s.branches.push arms }
  return (← get).branches.size - 1

/-- What `n` is bound to here. -/
def boundVal (n : String) : M (Option Binding) := do
  return ((← get).scope.names[n]?).map Bound.val

/-- A read of a name nothing binds (`unbound`). -/
def unbound {α : Type} (v : String) : M α := do
  if (← read).fnName.startsWith "__loop" then
    fail s!"unbound variable `{v}` in a `for` loop body. If `{v}` names a value from \
outside the loop that this body also assigns to, the loop cannot carry it: \
the helper threads its captures in, not out. Assign to a new name inside \
the body, or carry state through a `HeapBuf`."
  fail s!"unbound variable `{v}`"

/-- Jump through slot `x` of the table at `first` into `entry` (`table_jump_via`). -/
def tableJumpVia (entry xo first o of : Off) : M Unit := do
  emit (.slot xo first entry)
  emit (.jump o entry of)

/-- Jump through slot `x` of the table at `first` (`table_jump`). -/
def tableJump (xo first o of : Off) : M Unit := do
  let entry ← fresh
  tableJumpVia entry xo first o of

/-! ## The walk, as the other parts reach it -/

/-- The walk's methods (`Lower/Lower.lean`), which `mem.rs`, `call.rs` and `builtins.rs` call
back. -/
structure Rec where
  expr : Expr → M Off
  exprInto : Expr → Off → M Unit
  stmt : Source.Stmt → M Unit
  letBinding : Expr → Known → M Binding
  bindingCell : Binding → M Off
  aliasOf : Expr → M (Option Binding)
  retTargets : List Expr → M (List Off × List (String × Off))

instance : Inhabited Rec :=
  ⟨{ expr := fun _ => throw ""
     exprInto := fun _ _ => throw ""
     stmt := fun _ => throw ""
     letBinding := fun _ _ => throw ""
     bindingCell := fun _ => throw ""
     aliasOf := fun _ => throw ""
     retTargets := fun _ => throw "" }⟩

end
end LeanVM.Frontend.Lower
