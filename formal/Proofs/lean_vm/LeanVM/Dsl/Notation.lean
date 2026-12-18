/-
  LeanVM.Dsl.Notation

  The guest's surface syntax: functions and inlined helpers with their parameters and returns (`guest_fn`, `inline_fn`), runtime loops, branches, `match` and dispatch (`for … in mul_range`, `vm_if`, `vm_match`, `vm_dispatch`), field arithmetic on `Ex` written as in the source, frame runs and heap pointers indexed as `r[i]` and `p[GEN ^ k]`, stores `r[i] := e`, Keccak, hints and the source's `assert`s.
-/

module

public import LeanVM.Dsl.Fold
public import LeanVM.Dsl.Mem
public import LeanVM.Dsl.Hints
public import LeanVM.Dsl.Keccak
public import LeanVM.Dsl.Placement
public meta import Lean.Elab.Command

/-!
# The guest's notation

Everything here unfolds to the builder (`Dsl/Builder`, `Dsl/Control`, `Dsl/Placement`, `Dsl/Fold`), so a function written with it emits what the builder calls it abbreviates would, in the same order, and the builder's `Spec` lemmas apply to it. How to read and write a guest with it: `crates/zkdsl/zkDSL.md`. What each form is:

* **Functions.** `guest_fn f (d : Nat) (x y : Word) (r : StackBuf 4) : Word × Ex := do … return (a, e)` is `def f (d : Nat) : GFn` named `instName "f_snake" [.L d]` (`"f_snake"` without compile-time parameters; `named "x"` overrides the derived name, which is the Lean name in snake case), its arity the parameters' cells (a `Word`, `Shifted` or `HeapBuf n` parameter one, a `StackBuf n` one `n`; `f.paramCells` the one-cell parameters' cells by snake-case name), its returns the cells of the return type: a `Word` returned is copied into its cell (`Ret.v`), an `Ex` is written into it (`Ex.ret`), a `Ret` is as it is. It also defines `f.Out`, what a caller gets (`Word`s), and `f.call d x y r : B f.Out` (`callWith`: the return cells, then the arguments lowered left to right, then the call). `inline_fn g (…) : α := do …` is `def g (…) : B α := B.inline "g_snake" do …`.
* **Runtime loops.** `for i in mul_range lo hi carrying a, b do body`: `lo` is `1`, `GEN` or `GEN ^ k` (`g^0`, `g^1`, `g^k`); a bound written `GEN ^ k` is compile time (`B.loopConstF`), any other bound a runtime word (`B.loopRtF`, the bound read through `LoopBound`); the captures `a, b` (words, `HeapBuf`s, frame runs, `Shifted` pointers) are the helper's parameters, their cells made at the call in order (a `Shifted` pointer materialized there, `B.shifted`), rebound in the body under their own names (`CarryAt`; a `Shifted` one as a word).
* **Runtime branches.** `vm_if a == b then … else …` is `B.ite (a + b)` (`B.ite a` at `b = 0`), `then` the zero block; without `else`, `B.ite0`. `vm_if a != b then t else e` is the same branch with the blocks swapped, without `else` an empty zero block. `a` must be a runtime value (`rt_ex%`: a `Nat`, `Prop`, `Bool` or field constant is an error), and a runtime word has no decidable equality, so a Lean `if` on one does not typecheck. `vm_return x` is a runtime `return` (`B.ret`).
* **`match`.** `vm_match log x into t = [_, c] with | 0 => … | 1 => …` (or `for j < n => body`) is `B.matchPlaced x [none, some c]` with arm `j` the `j`-th block: the targets (`_` a fresh cell, `c` an existing cell written again, so asserted) bound as the run `t`, which the arms write. The placement (chaining from a `match` just before, the Keccak constants set before arms that hash) is `Dsl/Placement`'s.
* **Dispatch.** `let (a, b) ← vm_dispatch log x with j < n => f j (u, v)` is a fused `match` of the calls `f j` on `(u, v)` (`B.dispatchInto`): the return cells (`f.Out`'s), then the arguments, then the dispatch. `vm_dispatch log x into t = [c, _] with j < n => f j (u, v)` writes existing cells among the targets and binds the run `t`.
* **Calls by name** (a recursive or forward reference): `call f [a, b]`, `call1 f [a, b]`, `callN f [a, b] n`, `call_into f [a] cells`, `f` a name or a `GFn`.
* **Arithmetic** is `Ex` (`LeanVM.Dsl.Fold`): `a + b`, `a * b`, `a ^ k` (`k` a `Nat`) and `a / b` build an expression that `val` lowers (`Ex.lower`), `fold` binds as an `FW` (`Ex.bind`), and a store writes into its cell (`Ex.into`). Its leaves are coerced: a word is `.w`, a numeral or a `Nat` is `Ex.nat` (the source's integer, a `g`-power when it is a power of two), a field constant `E` is `.c`, an `FW` its expression, a `Shifted` pointer `.sh`, a `GPow` its `g`-power, a `HeapBuf` its pointer, an action `B Word` `.act`. `GEN ^ k` is the constant `g^k` (`.g k`) and `GEN` is `g`. An `FW` is also written as a number (`NatCast`, `OfNat`) or a word.
* **Memory.** `r[i]` is cell `i` of a frame run `r : List V`, `r[lo:hi]` its cells `lo ..< hi`; `p[i]` is the heap word at `p` indexed by the expression `i` (a word, `Shifted` or `HeapBuf`), read where the expression is lowered: the `g`-power factor of `i` folds into the offset and the rest multiplies the pointer, so `p[GEN ^ k]` is `B.load p k` and `p[GEN ^ k * d]` is `B.load (p · d) k`; `p[lo:hi]` is the heap run of words `lo ..< hi` (`HeapRun`). `x[i] := e` writes `e` into the frame cell (`Ex.into`) or stores it in the heap (`B.store`, the address first).
* **Keccak.** `keccak a b out (tail := t) (len := n) (pad_tail := true)` is `B.keccak`, `keccak_duplex a b out (cap := c) (tail := t)` `B.keccakDuplex`, `keccak_cells cells out (state := s) (len := n) (final := false)` `B.keccakCells`. An operand written `[x, y]` is message words (`ToMsg`, lowered in order before the hash: a word, an `FW`, a number, `0` the padding run's zero, any other term an `Ex`); any other operand is a frame run or a heap run.
* **Hints** (advice, unconstrained until a check pins them): `hint_witness "s"` (a fresh cell), `hint_witness dest "s"`, `hint_bits`, `hint_bits_exp`, `hint_log2_ceil`, `hint_limbs`. **Checks**: `assert a == b` (`B.assertEq`), `assert a != b` (`B.assertNe`), `assert log x < n` (a range check at the constant bound `n`: the bound set first, then `x` lowered), `assert log x < log b` (at the runtime bound `b`, `B.rangeCheckRt`), `assert log x ≤ log b` (at the runtime bound `b` itself, `B.rangeCheckK`: the bound lowered first, then `x`), `assert_gpow x`, `assert_in_k a b`.
-/

namespace LeanVM.Dsl

open LeanVM.Parameters LeanVM.Core

@[expose] public section

/-- A constant `g^exp` bound to a name: no value until it is used. -/
structure GPow where
  exp : Nat
  deriving Inhabited

/-- Its value. -/
def GPow.fe (g : GPow) : E := gpowE g.exp

/-- A shifted pointer `base·g^exp` bound to a name: materialized where it is used (`B.shifted`). -/
structure Shifted where
  base : Word
  exp : Nat
  deriving Inhabited

/-- A word as a pointer shifted by `0`: where a name is a word in some instances and a shifted pointer in others, it is written as the pointer (`B.shifted p 0` is `p`). -/
def Shifted.of (w : Word) : Shifted := ⟨w, 0⟩

instance : Add Ex := ⟨Ex.add⟩
instance : Mul Ex := ⟨Ex.mul⟩
instance : HPow Ex Nat Ex := ⟨Ex.pow⟩
instance {n : Nat} : OfNat Ex n := ⟨Ex.nat n⟩
instance : NatCast Ex := ⟨Ex.nat⟩
instance {τ : Ty} : CoeOut (Var τ) Ex := ⟨fun x => .w ⟨x.v⟩⟩
instance : Coe FW Ex := ⟨FW.ex⟩
instance : Coe E Ex := ⟨Ex.c⟩
instance : Coe Shifted Ex := ⟨fun p => .sh p.base p.exp⟩
instance : Coe GPow Ex := ⟨fun g => .g g.exp⟩
instance : Coe (B Word) Ex := ⟨Ex.act⟩

/-- Field division (`B.fdiv`), the operands lowered left to right where the quotient is. -/
instance : Div Ex := ⟨fun a b => .act do B.fdiv (← a.lower) (← b.lower)⟩

/-- The generator `g`. `GEN ^ k` is the constant `g^k` (`Ex.g k`), which shifts a pointer it multiplies, not a power of `GEN`. -/
def GEN : Ex := .g 1

macro_rules
  | `($x ^ $k) => do
      unless x.raw.isIdent && x.raw.getId == `GEN do Lean.Macro.throwUnsupported
      `(Ex.g $k)

/-- An expression's value (`Ex.lower`). -/
abbrev val (e : Ex) : B Word := e.lower

/-- An expression as an `FW` (`Ex.bind`): a constant stays one, emitting nothing. -/
abbrev fold (e : Ex) : B FW := e.bind

/-- Cell `i` of a frame run, as a word. -/
scoped instance (priority := high) : GetElem (List V) Nat Word (fun _ _ => True) :=
  ⟨fun r i _ => ⟨r.getD i default⟩⟩

/-- Cells `lo ..< hi` of a frame run. -/
def runSlice (r : List V) (lo hi : Nat) : List V := (r.drop lo).take (hi - lo)

/-- `len` heap words from `ptr·g^lo`: a hint's destination, a Keccak operand or output (`p[lo:hi]` for a pointer `p`). -/
structure HeapRun where
  ptr : V
  lo : Nat
  len : Nat

instance : Coe HeapRun Dest := ⟨fun r => .heap r.ptr r.lo r.len⟩
instance : Coe HeapRun Cells := ⟨fun r => .heap r.ptr r.lo r.len⟩
instance : Coe HeapRun Operand := ⟨fun r => .cells (.heap r.ptr r.lo r.len)⟩
instance : Coe (List V) Dest := ⟨.stack⟩

/-- What `x[lo:hi]` takes: a frame run's cells `lo ..< hi`, or a pointer's heap words `lo ..< hi` (from `p·g^lo`, unchecked). -/
class Slice (α : Type) (β : outParam Type) where
  slice : α → Nat → Nat → β

instance : Slice (List V) (List V) := ⟨runSlice⟩
instance {τ : Ty} : Slice (Var τ) HeapRun := ⟨fun p lo hi => ⟨p.v, lo, hi - lo⟩⟩
instance {n : Nat} : Slice (HeapBuf n) HeapRun := ⟨fun b lo hi => ⟨b.p.v, lo, hi - lo⟩⟩
instance : Slice Shifted HeapRun := ⟨fun p lo hi => ⟨p.base.v, p.exp + lo, hi - lo⟩⟩

scoped macro_rules
  | `($r[$lo : $hi]) => `(Slice.slice $r $lo $hi)

instance : Coe (List V) Operand := ⟨fun vs => .cells (.frame vs)⟩
instance : Coe (List V) Cells := ⟨.frame⟩
instance : Coe (List Word) Operand := ⟨fun ws => .words (ws.map fun w => .cell w.v)⟩

/-- A heap index split as the zkDSL's lowering folds it: the exponent of its `g`-power factor, and the rest. -/
def Ex.split : Ex → Nat × Option Ex
  | .g k => (k, none)
  | .sh p k => (k, some (.w p))
  | .mul (.g k) r => (k, some r)
  | .mul r (.g k) => (k, some r)
  | i => (0, some i)

/-- The address `base·g^exp` indexed by `i`, as the zkDSL's `heap_addr` makes it: the pointer and the offset.
A constant index folds into the offset, the pointer being `base`, or an `addr` pointer's value this scope made
at `exp` (`B.matAddr`), with the offset the index's alone; an index with a runtime part multiplies the pointer
by it, an `addr` pointer's being the `addr` of its whole run. -/
def heapAt (base : Word) (exp : Nat) (i : Ex) : B (Word × Nat) :=
  match i.split with
  | (k, none) => do
      if (← B.addrRun? base.v).isSome then
        if let some m := (← B.matsOf base.v).find? (·.exp == exp) then return (⟨m.out⟩, k)
      return (base, exp + k)
  | (k, some r) => do
      let i ← r.lower
      let b ← match ← B.addrRun? base.v with
        | some cells => do
            let q ← B.fresh .addr
            B.frameAddr q cells
            pure (⟨q⟩ : Word)
        | none => pure base
      return (← B.mul b i, exp + k)

/-- What a heap index applies to: a word, or a shifted pointer. -/
class HeapPtr (α : Type) where
  addr : α → Ex → B (Word × Nat)

instance {τ : Ty} : HeapPtr (Var τ) := ⟨fun p i => heapAt ⟨p.v⟩ 0 i⟩
instance : HeapPtr Shifted := ⟨fun p i => heapAt p.base p.exp i⟩
instance {n : Nat} : HeapPtr (HeapBuf n) := ⟨fun b i => heapAt b.p 0 i⟩

/-- What indexes the heap: an expression, a word, or a shifted pointer. -/
class HeapIdx (ι : Type) where
  ex : ι → Ex

instance : HeapIdx Ex := ⟨id⟩
instance {τ : Ty} : HeapIdx (Var τ) := ⟨fun x => .w ⟨x.v⟩⟩
instance : HeapIdx Shifted := ⟨fun p => .sh p.base p.exp⟩

/-- The heap word at `p` indexed by `i`, read where the expression is lowered. -/
instance {α ι : Type} [HeapPtr α] [HeapIdx ι] : GetElem α ι Ex (fun _ _ => True) :=
  ⟨fun p i _ => .ld (HeapPtr.addr p (HeapIdx.ex i))⟩

/-- A destination `x[i] := e` writes. -/
class Store (α ι : Type) where
  store : α → ι → Ex → B Unit

instance : Store (List V) Nat := ⟨fun r i e => e.into (⟨r.getD i default⟩ : Word)⟩
instance {α ι : Type} [HeapPtr α] [HeapIdx ι] : Store α ι := ⟨fun p i e => do
  let (q, off) ← HeapPtr.addr p (HeapIdx.ex i)
  B.storeVia q off (← e.lower)⟩


instance {n : Nat} : CoeOut (HeapBuf n) Ex := ⟨fun b => .w b.p⟩
instance : NatCast FW := ⟨fun n => .c (natWord n)⟩
instance {n : Nat} : OfNat FW n := ⟨.c (natWord n)⟩
instance : Coe Word FW := ⟨FW.w⟩

/-- `x[i] := e`: a frame cell or a heap word written (`Store`). -/
syntax (name := storeElem) (priority := high) ident noWs "[" term "]" " := " term : doElem

macro_rules (kind := storeElem)
  | `(doElem| $x:ident[$i] := $e) => `(doElem| Store.store $x $i $e)

/-! ## Calls -/

/-- The values of call arguments, lowered left to right. -/
def args (es : List Ex) : B (List V) := es.mapM fun e => do return (← e.lower).v

/-- A call argument: a scalar, or a frame run passed as its cells. -/
inductive Arg where
  | ex (e : Ex)
  | run (r : List V)

/-- The values of call arguments, lowered left to right, a run's cells as they are. -/
def argsOf (as : List Arg) : B (List V) := do
  let vs ← as.mapM fun
    | .ex e => do return [(← e.lower).v]
    | .run r => pure r
  return vs.flatten

/-- What names a callee: its core name, or the guest function. -/
class CallTarget (α : Type) where
  name : α → String

instance : CallTarget String := ⟨id⟩
instance : CallTarget GFn := ⟨GFn.name⟩

/-- A call of `f` returning values of the shapes `shapes`: their cells allocated first, a fresh cell per scalar and a fresh run per `StackBuf`, then the arguments `as` computes, then the call; the cells per value. -/
def callShapedWith (f : String) (as : B (List V)) (shapes : List Shape) : B (List (List V)) := do
  let rets ← shapes.mapM fun
    | .scalar => do return [← B.fresh]
    | .buf n => B.freshRun n
  let vs ← as
  B.emit (.call (fnCode f) vs rets.flatten)
  return rets

/-- A call of `f` returning `n` values: their cells allocated first, then the arguments `as` computes, then the call. -/
def callWith (f : String) (as : B (List V)) (n : Nat) : B (List Word) := do
  let rets ← (List.range n).mapM fun _ => B.fresh
  let vs ← as
  B.emit (.call (fnCode f) vs rets)
  return rets.map Var.mk

/-- A call of `f` returning nothing, on the expressions `as`. -/
def call {α : Type} [CallTarget α] (f : α) (as : List Ex) : B Unit := do
  let _ ← callWith (CallTarget.name f) (args as) 0

/-- A call of `f` returning one value, on the expressions `as`. -/
def call1 {α : Type} [CallTarget α] (f : α) (as : List Ex) : B Word := do
  return (← callWith (CallTarget.name f) (args as) 1).headD default

/-- A call of `f` returning `n` values, on the expressions `as`. -/
def callN {α : Type} [CallTarget α] (f : α) (as : List Ex) (n : Nat) : B (List Word) :=
  callWith (CallTarget.name f) (args as) n

/-- A call of `f` on the expressions `as`, its returned values written into the cells `dsts` (the arguments lowered first, then the call). -/
def call_into {α : Type} [CallTarget α] (f : α) (as : List Ex) (dsts : List V) : B Unit := do
  B.callInto (CallTarget.name f) (← args as) dsts

/-- A parameter of a guest function, one cell: a word, a shifted pointer, a heap buffer. -/
class Param (α : Type) where
  ofCell : V → α

instance {τ : Ty} : Param (Var τ) := ⟨fun v => ⟨v⟩⟩
instance : Param Shifted := ⟨fun v => Shifted.of ⟨v⟩⟩
instance {n : Nat} : Param (HeapBuf n) := ⟨fun v => ⟨⟨v⟩⟩⟩

/-- What a guest function returns, as its return cells take it: a word copied, an expression written, a `Ret` as it is; a pair, one after the other. -/
class Returns (α : Type) where
  count : Nat
  rets : α → List Ret

instance : Returns Unit := ⟨0, fun _ => []⟩
instance {τ : Ty} : Returns (Var τ) := ⟨1, fun x => [.v x.v]⟩
instance : Returns Ex := ⟨1, fun e => [e.ret]⟩
instance : Returns Ret := ⟨1, fun r => [r]⟩
instance {α β : Type} [Returns α] [Returns β] : Returns (α × β) :=
  ⟨Returns.count α + Returns.count β, fun p => Returns.rets p.1 ++ Returns.rets p.2⟩

/-- What a caller gets of a call's return cells: words, a pair one after the other. -/
class FromCells (β : Type) where
  count : Nat
  ofCells : List Word → β

instance : FromCells Unit := ⟨0, fun _ => ()⟩
instance : FromCells Word := ⟨1, fun l => l.headD default⟩
instance {α β : Type} [FromCells α] [FromCells β] : FromCells (α × β) :=
  ⟨FromCells.count α + FromCells.count β, fun l =>
    (FromCells.ofCells (l.take (FromCells.count α)), FromCells.ofCells (l.drop (FromCells.count α)))⟩

/-! ## Loops -/

/-- A value a loop body takes from outside, as its helper's parameters: a word, a heap buffer, a frame run. -/
class Carry (α : Type) where
  cells : α → List V
  /-- The value of the same shape from the helper's parameters. -/
  rebind : α → List V → α

instance {τ : Ty} : Carry (Var τ) := ⟨fun x => [x.v], fun _ cs => ⟨cs.headD default⟩⟩
instance {n : Nat} : Carry (HeapBuf n) := ⟨fun b => [b.p.v], fun _ cs => ⟨⟨cs.headD default⟩⟩⟩
instance : Carry (List V) := ⟨id, fun r cs => cs.take r.length⟩

/-- The cells a capture takes. -/
abbrev Carry.width {α : Type} [Carry α] (a : α) : Nat := (Carry.cells a).length

/-- A capture as a loop's call passes it: its cells, made at the call (after the entry test), and the value the body sees, rebound from the helper's parameters. A `Carry` value is passed as it is; a `Shifted` pointer is materialized there (`B.shifted`) and seen in the body as a word. -/
class CarryAt (α : Type) (β : outParam Type) where
  width : α → Nat
  cellsAt : α → B (List V)
  rebind : α → List V → β

instance {α : Type} [Carry α] : CarryAt α α := ⟨Carry.width, fun a => pure (Carry.cells a), Carry.rebind⟩
instance : CarryAt Shifted Word :=
  ⟨fun _ => 1, fun p => do return [(← B.shifted p.base p.exp).v], fun _ cs => ⟨cs.headD default⟩⟩

/-- The captures' cells, made at the call in order. -/
def CarryAt.cellsOf (ms : List (B (List V))) : B (List V) := do
  return (← ms.mapM id).flatten

/-- A runtime loop bound: a word, an action computing one (each use runs it), an `FW`, an expression. -/
class LoopBound (α : Type) where
  act : α → B Word

instance {τ : Ty} : LoopBound (Var τ) := ⟨fun x => pure x.word⟩
instance : LoopBound (B Word) := ⟨id⟩
instance : LoopBound FW := ⟨FW.val⟩
instance : LoopBound Ex := ⟨Ex.lower⟩

/-! ## Keccak messages -/

/-- A message word of a Keccak operand written `[x, y]`. -/
class ToMsg (α : Type) where
  msg : α → B Msg

instance {τ : Ty} : ToMsg (Var τ) := ⟨fun x => pure (.cell x.v)⟩
instance : ToMsg FW := ⟨FW.msg⟩
instance : ToMsg Ex := ⟨fun e => do return .cell (← e.lower).v⟩
instance : ToMsg Msg := ⟨pure⟩
/-- A number: `0` the padding run's zero, any other one its value, set where the list is lowered. -/
instance : ToMsg Nat := ⟨fun n => if n = 0 then pure .zero else do return .cell (← B.const (natWord n)).v⟩
instance : ToMsg E := ⟨fun e => if e == 0 then pure .zero else do return .cell (← B.const e).v⟩

/-- A word of a `keccak_row` list or value slot (`RowWord`): a constant is read as one (`0` the zero cell), any
other word lowered where the list is. -/
class ToRow (α : Type) where
  row : α → RowWord

instance {τ : Ty} : ToRow (Var τ) := ⟨fun x => .act (pure x.v)⟩
instance : ToRow Nat := ⟨fun n => if n = 0 then .zero else .const (natWord n)⟩
instance : ToRow E := ⟨fun e => if e == 0 then .zero else .const e⟩
instance : ToRow FW := ⟨fun
  | .c e => if e == 0 then .zero else .const e
  | .w x => .act (pure x.v)⟩
instance : ToRow Ex := ⟨fun e => match e.const? with
  | some c => if c == 0 then .zero else .const c
  | none => .act do return (← e.lower).v⟩

/-- A Keccak state (`state=`): a thirteen-cell frame run, a heap run, or a pointer to one (the heap run of
thirteen words from it). -/
class ToState (α : Type) where
  cells : α → Cells

instance : ToState (List V) := ⟨.frame⟩
instance : ToState HeapRun := ⟨fun r => .heap r.ptr r.lo r.len⟩
instance {τ : Ty} : ToState (Var τ) := ⟨fun p => .heap p.v 0 stateCells⟩

/-! ## Hints and checks -/

/-- `hint_witness`: a stream's next entry into a fresh cell (`hint_witness "s" : B Word`), or into a destination (`hint_witness d "s"`). -/
class HintWitness (α : Type) (β : outParam Type) where
  hint : α → β

instance : HintWitness String (B Word) := ⟨fun s => do return ⟨(← B.witnessCell s).v⟩⟩
instance : HintWitness (List V) (String → B Unit) := ⟨fun d s => B.witness s (.stack d)⟩
instance : HintWitness Dest (String → B Unit) := ⟨fun d s => B.witness s d⟩
instance : HintWitness HeapRun (String → B Unit) := ⟨fun d s => B.witness s d⟩

/-- Advice: a witness stream's next entry (`B.witnessCell`, `B.witness`). -/
abbrev hint_witness {α β : Type} [HintWitness α β] (a : α) : β := HintWitness.hint a
/-- Advice: bits `start ..< start + nbits` of `x` into `d` (`B.hintBits`). -/
abbrev hint_bits {τ : Ty} (d : Dest) (x : Var τ) (start nbits : Nat) : B Unit := B.hintBits d x start nbits
/-- Advice: the `nbits` low bits of `log x` into `d` (`B.hintBitsExpTo`). -/
abbrev hint_bits_exp {τ : Ty} (d : Dest) (x : Var τ) (nbits : Nat) : B Unit := B.hintBitsExpTo d x nbits
/-- Advice: `g^max(⌈log₂ v⌉, floor)` of the `nbits` bits at `bits`, into a fresh cell (`B.hintLog2Ceil`). -/
abbrev hint_log2_ceil (bits : Dest) (nbits floor : Nat) : B Word := do
  return ⟨(← B.hintLog2Ceil bits nbits floor).v⟩
/-- Advice: the limbs of `x` into the frame cells `cells` (`B.hintLimbs`). -/
abbrev hint_limbs {τ : Ty} (x : Var τ) (cells : List V) : B Unit := B.hintLimbs x cells
/-- `assert_gpow(x)`: `x` is a `g`-power below the memory size (`B.assertGpow`). -/
abbrev assert_gpow {τ : Ty} (x : Var τ) : B Unit := discard (B.assertGpow x)
/-- `assert_in_k(a, b)`: both are in `K` (`B.assertInK`). -/
abbrev assert_in_k {σ τ : Ty} (a : Var σ) (b : Var τ) : B Unit := B.assertInK a b

/-- `assert log x < n`: `x = g^k` with `k < n`, at a constant bound (`B.rangeCheckK`, its bound set first). -/
def assertLog (x : Ex) (n : Nat) : B Unit := do
  let k ← B.const (gpowE (n - 1))
  let _ ← B.rangeCheckK (← x.lower) k

/-- `assert log x ≤ log b`: `x = g^k` with `k ≤ log b`, at the runtime bound `b` itself (`B.rangeCheckK`, the bound lowered first). -/
def assertLogLe (x b : Ex) : B Unit := do
  let k ← b.lower
  let _ ← B.rangeCheckK (← x.lower) k

/-! ## Syntax -/

open Lean Elab Term Meta

/-- The source's `assert`: `a == b`, `a != b`, `log x < n`, `log x < log b`, `log x ≤ log b`. -/
syntax (name := assertElem) (priority := high) "assert " term : doElem

macro_rules (kind := assertElem)
  | `(doElem| assert $a == $b) => `(doElem| B.assertEq (← val $a) (← val $b))
  | `(doElem| assert $a != $b) => `(doElem| B.assertNe (← val $a) (← val $b))
  | `(doElem| assert log $x < log $b) => `(doElem| discard <| B.rangeCheckRt (← val $x) (← val $b))
  | `(doElem| assert log $x < $n) => `(doElem| assertLog $x $n)
  | `(doElem| assert log $x ≤ log $b) => `(doElem| assertLogLe $x $b)

/-- The core name a Lean name derives: `verifyMerkleCap` is `verify_merkle_cap`. -/
meta def snakeName (s : String) : String :=
  String.join (s.toList.map fun c => if c.isUpper then "_" ++ c.toLower.toString else c.toString)

/-- A loop or arm variable as a term: the name, or `_`. -/
meta def binderTerm (b : TSyntax ``Lean.binderIdent) : Term :=
  match b with
  | `(binderIdent| $x:ident) => x
  | _ => ⟨mkHole b⟩

/-- A term without its parentheses. -/
meta partial def unparen : Term → Term
  | `(($t)) => unparen t
  | t => t

/-- `k` of a term written `GEN ^ k`. -/
meta def gpowExp? (t : Term) : Option Term :=
  match unparen t with
  | `($x ^ $k) => if x.raw.isIdent && x.raw.getId == `GEN then some k else none
  | _ => none

/-- A runtime branch's operand as an `Ex`: a compile-time value (a `Nat`, `Prop`, `Bool` or field constant) is an error, as a Lean `if` on a runtime word is. -/
elab "rt_ex% " t:term : term => do
  let ty? ← withoutModifyingState do
    try
      let e ← withoutErrToSorry (elabTerm t none)
      synthesizeSyntheticMVarsNoPostponing
      pure (some (← instantiateMVars (← inferType e)))
    catch _ => pure none
  if let some ty := ty? then
    let compileTime := ty.isProp || ty.isConstOf ``Nat || ty.isConstOf ``Bool ||
      ty.isConstOf ``Int || ty.isConstOf ``LeanVM.Parameters.E
    if compileTime then
      throwErrorAt t "`vm_if` branches on a runtime value, and this is a compile-time `{ty}`: use Lean's `if`"
  elabTerm (← `(($t : Ex))) (some (mkConst ``Ex))

/-- The word a runtime branch tests against zero: `a` for `a == 0`, else `a + b`. -/
meta def condOf (a b : Term) : MacroM Term :=
  if b.raw.isNatLit? == some 0 then `(val (rt_ex% $a)) else `(val ((rt_ex% $a) + ($b : Ex)))

/-- A runtime branch: `vm_if a == b then … else …`, `vm_if a != b then … else …`, `else` optional. -/
syntax (name := vmIf) "vm_if " term " then " doSeq (" else " doSeq)? : doElem

macro_rules (kind := vmIf)
  | `(doElem| vm_if $a == $b then $t else $e) => do
      `(doElem| discard <| B.ite (← $(← condOf a b):term) (do $t) (do $e))
  | `(doElem| vm_if $a == $b then $t) => do
      `(doElem| discard <| B.ite0 (← $(← condOf a b):term) (do $t))
  | `(doElem| vm_if $a != $b then $t else $e) => do
      `(doElem| discard <| B.ite (← $(← condOf a b):term) (do $e) (do $t))
  | `(doElem| vm_if $a != $b then $t) => do
      `(doElem| discard <| B.ite (← $(← condOf a b):term) (pure ()) (do $t))

/-- A runtime `return`, from inside a branch (`B.ret`). -/
syntax (name := vmReturn) "vm_return " term : doElem

macro_rules (kind := vmReturn)
  | `(doElem| vm_return $e) => `(doElem| B.ret (Returns.rets $e))

/-- A runtime loop: `for i in mul_range lo hi carrying a, b do body`. -/
syntax (name := mulRange) "for " binderIdent " in " "mul_range " term:max ppSpace term:max
  (" carrying " ident,+)? " do " doSeq : doElem

/-- The exponent a `mul_range` starts at: `1`, `GEN`, `GEN ^ k`. -/
meta def startExp (t : Term) : MacroM Term := do
  let t := unparen t
  if t.raw.isNatLit? == some 1 then `(0)
  else if t.raw.isIdent && t.raw.getId == `GEN then `(1)
  else match gpowExp? t with
    | some k => pure k
    | none => Macro.throwErrorAt t "a `mul_range` starts at `1`, `GEN` or `GEN ^ k`"

macro_rules (kind := mulRange)
  | `(doElem| for $i:binderIdent in mul_range $lo $hi $[carrying $cs?,*]? do $body) => do
    let cs : Array Ident := match cs? with | some cs => cs.getElems | none => #[]
    let lo ← startExp lo
    let caps : Ident := mkIdent `caps
    let mut width : Term ← `(0)
    let mut cells : Array Term := #[]
    for c in cs.reverse do
      width ← `(CarryAt.width $c + $width)
    for c in cs do
      cells := cells.push (← `(CarryAt.cellsAt $c))
    let mut offs : Array Term := #[]
    let mut off : Term ← `(0)
    for c in cs do
      offs := offs.push off
      off ← `($off + CarryAt.width $c)
    let mut fn : Term ← `(do $body)
    for (c, o) in (cs.zip offs).reverse do
      fn ← `(let $c := CarryAt.rebind $c (List.drop $o $caps); $fn)
    let capsAct ← `(CarryAt.cellsOf [$cells,*])
    match gpowExp? hi with
    | some k => `(doElem| B.loopConstF $lo $k $width $capsAct fun $(binderTerm i) $caps => $fn)
    | none =>
      `(doElem| B.loopRtF $lo (LoopBound.act $hi) $width $capsAct fun $(binderTerm i) $caps => $fn)

/-- An arm of a `vm_match`: `| j => body`, the arms `0, 1, …` in order. -/
syntax vmArm := ppDedent(ppLine) "| " num " => " doSeq
/-- The targets of a `match` or dispatch: `into t = [_, c]`, `_` a fresh cell, `c` an existing one. -/
syntax vmInto := &"into " (atomic(ident " = "))? "[" term,* "]"

/-- A runtime `match` with its arms written out. -/
syntax (name := vmMatchWith) "vm_match " &"log " term:max ppSpace vmInto " with" vmArm+ : doElem
/-- A runtime `match` whose arm `j < n` runs `body`. -/
syntax (name := vmMatchFor) "vm_match " &"log " term:max ppSpace vmInto
  ppSpace "for " binderIdent " < " term " => " doSeq : doElem
/-- A fused `match` of calls, returning the callee's values. -/
syntax (name := vmDispatch) "vm_dispatch " &"log " term:max " with " binderIdent " < " term " => " term : term
/-- A fused `match` of calls, returning into targets. -/
syntax (name := vmDispatchInto) "vm_dispatch " &"log " term:max ppSpace vmInto
  " with " binderIdent " < " term " => " term : doElem

/-- `B.targets` of the written targets. -/
meta def targetsOf (ts : Array Term) : MacroM Term := do
  let items ← ts.mapM fun t =>
    if t.raw.isOfKind ``Lean.Parser.Term.hole then `(none) else `(some (Var.v ($t : Word)))
  `(B.targets [$items,*])

/-- The name and the targets of `into t = [...]`. -/
meta def intoParts : TSyntax ``vmInto → MacroM (Ident × Array Term)
  | `(vmInto| into $[$n? =]? [$ts,*]) => pure (n?.getD (mkIdent `targets), ts.getElems)
  | _ => Macro.throwUnsupported

macro_rules (kind := vmMatchWith)
  | `(doElem| vm_match log $x $into:vmInto with $arms:vmArm*) => do
    let (t, ts) ← intoParts into
    let mut bodies : Array Term := #[]
    for arm in arms, j in [0:arms.size] do
      match arm with
      | `(vmArm| | $n:num => $s) =>
        unless n.getNat == j do
          Macro.throwErrorAt n s!"the arms of a `vm_match` are written 0, 1, 2, … in order: {j} expected"
        bodies := bodies.push (← `(fun $t:ident => do $s))
      | _ => Macro.throwUnsupported
    let items ← ts.mapM fun t =>
      if t.raw.isOfKind ``Lean.Parser.Term.hole then `(none) else `(some (Var.v ($t : Word)))
    `(doElem| let $t ← B.matchPlaced $x [$items,*] [$bodies,*])

macro_rules (kind := vmMatchFor)
  | `(doElem| vm_match log $x $into:vmInto for $arm:binderIdent < $n => $s) => do
    let (t, ts) ← intoParts into
    let items ← ts.mapM fun t =>
      if t.raw.isOfKind ``Lean.Parser.Term.hole then `(none) else `(some (Var.v ($t : Word)))
    let arms ← `((List.range $n).map fun $(binderTerm arm) => fun $t:ident => do $s)
    `(doElem| let $t ← B.matchPlaced $x [$items,*] $arms)

/-- A dispatch arm `f j₁ … (u, v)`: the callee `f j₁ …`, its head `f`, the arguments. -/
meta def dispatchArm (t : Term) : MacroM (Term × Ident × Array Term) := do
  let `($f $xs*) := t | Macro.throwErrorAt t "a dispatch arm is a call `f j (u, v)`"
  let some last := xs.back? | Macro.throwErrorAt t "a dispatch arm is a call `f j (u, v)`"
  let as : Array Term ← match last with
    | `(()) => pure #[]
    | `(($a, $as,*)) => pure (#[a] ++ as.getElems)
    | `(($a)) => pure #[a]
    | _ => Macro.throwErrorAt last "a dispatch arm's arguments are a tuple `(u, v)`"
  let fam ← if xs.size == 1 then pure f else `($f $(xs.pop)*)
  let head : Ident ← match f with
    | `($h:ident) => pure h
    | _ => Macro.throwErrorAt f "a dispatch arm calls a guest function by its name"
  return (fam, head, as)

macro_rules (kind := vmDispatch)
  | `(vm_dispatch log $x with $arm:binderIdent < $n => $body) => do
    let (fam, head, as) ← dispatchArm body
    let out := mkIdentFrom head (head.getId ++ `Out)
    `(do
        let cells ← B.targets (List.replicate (FromCells.count (β := $out)) none)
        B.dispatchInto $x ((List.range $n).map fun $(binderTerm arm) => CallTarget.name ($fam))
          (← args [$as,*]) cells
        return (FromCells.ofCells (cells.map Var.mk) : $out))

macro_rules (kind := vmDispatchInto)
  | `(doElem| vm_dispatch log $x $into:vmInto with $arm:binderIdent < $n => $body) => do
    let (fam, _, as) ← dispatchArm body
    let (t, ts) ← intoParts into
    let tg ← targetsOf ts
    `(doElem| let $t ← (do
        let $t ← $tg:term
        B.dispatchInto $x ((List.range $n).map fun $(binderTerm arm) => CallTarget.name ($fam))
          (← args [$as,*]) $t
        pure $t))

/-- An option of a Keccak statement: `(tail := t)`, `(len := n)`, `(state := s)`, `(final := b)`; of a
`keccak_row`, `(cap := c)`, `(x0 := s)`, `(x1 := s)`, `(place := o)` and the flags `(odd := 1)`,
`(out_odd := 1)`, `(val := 1)`, `(state := 1)`, `(two := 1)`. -/
syntax keccakOpt := "(" ident " := " term ")"
/-- `keccak a b out …`: one `KECCAK` of at most 128 bytes, or the duplex step with `state` (`B.keccak`). -/
syntax (name := keccakStmt) "keccak " term:max ppSpace term:max ppSpace term:max (ppSpace keccakOpt)* : doElem
/-- `keccak_cells cells out …`: a message of any compile-time length (`B.keccakCells`). -/
syntax (name := keccakCellsStmt) "keccak_cells " term:max ppSpace term:max (ppSpace keccakOpt)* : doElem
/-- `keccak_row cells out …`: one `KECCAK`, every operand and flag named (`B.keccakRow`). -/
syntax (name := keccakRowStmt) "keccak_row " term:max ppSpace term:max (ppSpace keccakOpt)* : doElem

/-- A message word of `[x, y]`: a number as a number, a name as its type says, anything else an `Ex`. -/
meta def msgOf (e : Term) : MacroM Term :=
  if e.raw.isNatLit?.isSome then `((← ToMsg.msg ($e : Nat)))
  else if e.raw.isIdent then `((← ToMsg.msg $e))
  else `((← ToMsg.msg ($e : Ex)))

/-- A Keccak operand: `[x, y]` message words, anything else a run. -/
meta def operandOf (s : Term) : MacroM Term :=
  match s with
  | `([$xs,*]) => do
    let ms ← xs.getElems.mapM msgOf
    `(Operand.words [$ms,*])
  | _ => `(($s : Operand))

/-- The builder's named arguments of Keccak options. -/
meta def optsOf (os : Array (TSyntax ``keccakOpt)) : MacroM (Array Term) :=
  os.mapM fun o => match o with
    | `(keccakOpt| ($n:ident := $v)) => do
      let a : TSyntax ``Lean.Parser.Term.namedArgument ← match n.getId with
        | `tail => `(Lean.Parser.Term.namedArgument| (tail := some $(← operandOf v)))
        | `len => `(Lean.Parser.Term.namedArgument| (len := some $v))
        | `state => `(Lean.Parser.Term.namedArgument| (state := some (ToState.cells $v)))
        | `final => `(Lean.Parser.Term.namedArgument| (final := $v))
        | _ => Macro.throwErrorAt n "a Keccak option is `tail`, `len`, `state` or `final`"
      pure ⟨a.raw⟩
    | _ => Macro.throwUnsupported

/-- A `keccak_row` word or value slot written as a list: each word as `ToRow` reads it. -/
meta def rowOf (s : Term) : MacroM Term :=
  match s with
  | `([$xs,*]) => do
    let ws ← xs.getElems.mapM fun e =>
      if e.raw.isNatLit?.isSome then `(ToRow.row ($e : Nat))
      else if e.raw.isIdent then `(ToRow.row $e)
      else `(ToRow.row ($e : Ex))
    `(RowCells.words [$ws,*])
  | _ => `(RowCells.cells ($s : Cells))

macro_rules (kind := keccakStmt)
  | `(doElem| keccak $a $b $out $os:keccakOpt*) => do
    `(doElem| B.keccak $(← operandOf a) $(← operandOf b) ($out : Cells) $(← optsOf os)*)

macro_rules (kind := keccakCellsStmt)
  | `(doElem| keccak_cells $c $out $os:keccakOpt*) => do
    `(doElem| B.keccakCells $(← operandOf c) ($out : Cells) $(← optsOf os)*)

macro_rules (kind := keccakRowStmt)
  | `(doElem| keccak_row $c $out $os:keccakOpt*) => do
    let mut args : Array Term := #[]
    let mut bits : Array (Ident × Term) := #[]
    for o in os do
      match o with
      | `(keccakOpt| ($n:ident := $v)) =>
        match n.getId with
        | `cap => args := args.push ⟨(← `(Lean.Parser.Term.namedArgument| (cap := some ($v : Cells)))).raw⟩
        | `x0 => args := args.push ⟨(← `(Lean.Parser.Term.namedArgument| (x0 := some $(← rowOf v)))).raw⟩
        | `x1 => args := args.push ⟨(← `(Lean.Parser.Term.namedArgument| (x1 := some $(← rowOf v)))).raw⟩
        | `place => bits := bits.push (mkIdent `place, ← `(some (Fin.ofNat 8 ($v / 2))))
        | `odd => bits := bits.push (mkIdent `odd, ← `($v == 1))
        | `out_odd => bits := bits.push (mkIdent `outOdd, ← `($v == 1))
        | `val => bits := bits.push (mkIdent `val, ← `($v == 1))
        | `state => bits := bits.push (mkIdent `state, ← `($v == 1))
        | `two => bits := bits.push (mkIdent `two, ← `($v == 1))
        | _ => Macro.throwErrorAt n "a keccak_row option is `cap`, `x0`, `x1`, `place`, or a flag"
      | _ => Macro.throwUnsupported
    let flags ← bits.foldlM (fun (acc : Term) (f, v) => `({ $acc with $f:ident := $v }))
      (← `(({} : LeanVM.Semantics.KeccakFlagBits)))
    `(doElem| B.keccakRow $(← rowOf c) ($out : List V) $flags $args*)

/-- What a caller gets of a return type: an `Ex` or a `Ret` returned is a `Word` to it. -/
meta partial def retOut : Term → MacroM Term
  | `($a × $b) => do `($(← retOut a) × $(← retOut b))
  | t => if t.raw.isIdent && (t.raw.getId == `Ex || t.raw.getId == `Ret) then `(Word) else pure t

/-- A guest function: `guest_fn f (d : Nat) (x : Word) : Word × Word := do …`, a frame of its own, called by `f.call`. -/
syntax (name := guestFn) (docComment)? "guest_fn " ident (&" named " str)? (ppSpace bracketedBinder)*
  " : " term " := " term : command

/-- An inlined helper: `inline_fn g (x : Word) (k : Nat) : Unit := do …`, emitting into its caller's frame. -/
syntax (name := inlineFn) (docComment)? "inline_fn " ident (&" named " str)? (ppSpace bracketedBinder)*
  " : " term " := " term : command

/-- The names and the type of a parameter group `(x y : T)`. -/
meta def binderParts (b : TSyntax ``Lean.Parser.Term.bracketedBinder) : MacroM (Array Ident × Term) :=
  match b with
  | `(bracketedBinder| ($xs:ident* : $ty)) => pure (xs, ty)
  | _ => Macro.throwErrorAt b "a guest function's parameters are written `(x y : T)`"

macro_rules (kind := guestFn)
  | `($[$doc?:docComment]? guest_fn $f:ident $[named $nm?:str]? $bs:bracketedBinder* : $ret := $body) => do
    let base := nm?.map (·.getString) |>.getD (snakeName f.getId.eraseMacroScopes.getString!)
    let ps : Ident := mkIdent `ps
    let mut nats : Array Ident := #[]
    let mut lets : Array (TSyntax `doElem) := #[]
    let mut callBs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
    let mut callArgs : Array Term := #[]
    let mut off : Term ← `(0)
    -- the one-cell parameters' cells while every offset is a numeral (`paramCells`)
    let mut cell : Option Nat := some 0
    let mut cells : Array Term := #[]
    for b in bs do
      let (xs, ty) ← binderParts b
      for x in xs do
        if ty.raw.isIdent && ty.raw.getId == `Nat then
          nats := nats.push x
        else
          match ty with
          | `(StackBuf $n) =>
            lets := lets.push (← `(doElem| let $x : List V := runSlice $ps $off ($off + $n)))
            callBs := callBs.push (← `(bracketedBinder| ($x : List V)))
            callArgs := callArgs.push (← `(Arg.run $x))
            off ← `($off + $n)
            cell := match cell, n.raw.isNatLit? with
              | some c, some k => some (c + k)
              | _, _ => none
          | _ =>
            lets := lets.push (← `(doElem| let $x : $ty := Param.ofCell (List.getD $ps $off default)))
            callBs := callBs.push (← `(bracketedBinder| ($x : Ex)))
            callArgs := callArgs.push (← `(Arg.ex $x))
            off ← `($off + 1)
            if let some c := cell then
              cells := cells.push (← `(($(quote (snakeName x.getId.eraseMacroScopes.getString!)), $(quote c))))
              cell := some (c + 1)
    let natBs ← nats.mapM fun x => `(bracketedBinder| ($x : Nat))
    let nameE ← if nats.isEmpty then `($(quote base)) else do
      let cs ← nats.mapM fun x => `(CArg.L $x)
      `(instName $(quote base) [$cs,*])
    let callId := mkIdentFrom f (f.getId ++ `call)
    let outId := mkIdentFrom f (f.getId ++ `Out)
    let cellsId := mkIdentFrom f (f.getId ++ `paramCells)
    let out ← retOut ret
    let r : Ident := mkIdent `r
    let rs : Ident := mkIdent `rs
    let fnDef ← `($[$doc?:docComment]? def $f $natBs* : GFn :=
      { name := $nameE
        arity := $off
        rets := Returns.count (α := $ret)
        body := fun $ps => do
          $[$lets:doElem]*
          let $r ← ($body : B $ret)
          return Returns.rets $r })
    let outDef ← `(/-- What a caller of the guest function gets: its returned values as words. -/
      abbrev $outId : Type := $out)
    let callDef ← `(/-- A call of the guest function: its return cells, then its arguments lowered left to right, then the call. -/
      def $callId $natBs* $callBs* : B $outId := do
        let $rs ← callWith ($f $nats*).name (argsOf [$callArgs,*]) ($f $nats*).rets
        return FromCells.ofCells $rs)
    let cellsDef ← `(/-- The one-cell parameters' cells, by snake-case name, up to the first whose cell is not a numeral
      (`param%`, `Guest/CoreMode/Fam/ParamRef.lean`). -/
      def $cellsId : List (String × Nat) := [$cells,*])
    return mkNullNode #[fnDef, outDef, callDef, cellsDef]

macro_rules (kind := inlineFn)
  | `($[$doc?:docComment]? inline_fn $f:ident $[named $nm?:str]? $bs:bracketedBinder* : $ret := $body) => do
    let base := nm?.map (·.getString) |>.getD (snakeName f.getId.eraseMacroScopes.getString!)
    `($[$doc?:docComment]? def $f $bs* : B $ret := B.inline $(quote base) $body)

end
end LeanVM.Dsl
