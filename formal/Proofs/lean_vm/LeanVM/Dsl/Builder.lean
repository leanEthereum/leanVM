/-
  LeanVM.Dsl.Builder

  The guest language embedded in Lean: a guest function is a term of the builder monad `B`, and
  elaborating it gives the back end's input, a core function with its allocation trace
  (`Compiler.TracedFn`), without a source text or a parser.
-/

module

public import LeanVM.Core
public import LeanVM.Core.Word
public import LeanVM.Core.Renumber
public import LeanVM.Compiler.Unnamed
public import LeanVM.Compiler.Pooled
public import LeanVM.Compiler.Joined

/-!
# The builder

A guest function is a Lean function from its parameters' values to an action of `B`, which
appends core statements (`Core.Stmt`) and records the allocation trace as it runs. What is decided at compile time
is Lean evaluation:

* a compile-time parameter (`Const`) is a Lean argument, and a function called with one is a Lean
  family of guest functions (`GFn`), one per argument, named by its arguments (`instName`);
* an unrolled loop is a Lean loop over a range, and an inlined function (`inline_fn`) is an ordinary Lean function
  returning a `B` action, which emits into its caller's frame;
* a compile-time integer or field constant is a Lean `Nat` or `E`, folded by Lean, so nothing is
  bound virtually and no `+` means an integer sum in one place and `XOR` in another.

A runtime value is a core value `V`, carried as `Var τ`, whose type `τ` names what the statements
emitted establish of it: a word, or an element of `K`. A hint's output is a word like another: the program
checks it (`LeanVM.Dsl.Hints`). Runtime control is the core IR's: `match` and fused `dispatch` on a selector, calls, and `mul_range` loops
lifted to helper functions (`loopConst`) that take their captured values explicitly.

The builder does not fail: what has no meaning (an index past a run's end, an empty bound) is `noValue`, and so is, in
a loop's body, a value of the enclosing function that the loop does not carry (`B.helper`). `Program.assemble` refuses
a function that uses it.

Each fresh value is `⟨[], t, k⟩` for the `t`-th allocation (`t ≥ 1`), so it never meets a
parameter (`V.param k = ⟨[], 0, k⟩`). The trace records each allocation with its
`Kind`, and the elaborated function goes through three marking passes (`Compiler.markUnnamedLines`, `markPooledLines`,
`markJoinedLines`).
-/

namespace LeanVM.Dsl

open LeanVM.Parameters LeanVM.Core LeanVM.Compiler
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- No value: no function makes it, so one that names it is refused (`Program.assemble`). -/
def noValue : V := ⟨[.e], 0, 0⟩

/-- In the builder, a default value is `noValue`, not a parameter's. -/
scoped instance (priority := high) : Inhabited V := ⟨noValue⟩

/-- A function elaborated, and its source lines (`(n, line)`: the statement at `line` begun when
the trace held `n` events). -/
abbrev Elab := TracedFn × Array (Nat × SrcLine)

/-- A callee's name as an index: the number its UTF-8 bytes spell in base `256` after a leading `1`, which is
injective. A function calls by it until `Program.assemble` numbers the program's functions (`FnId`, one past the
position), so elaborating a function needs nothing of the others. -/
def fnCode (f : String) : FnId := f.toUTF8.foldl (fun n b => n * 256 + b.toNat) 1

/-- The bytes of `c`'s base-`256` digits below its leading one, before `acc`. -/
def codeBytes (c : Nat) (acc : List UInt8) : List UInt8 :=
  if c < 256 then acc else codeBytes (c / 256) ((c % 256).toUInt8 :: acc)
decreasing_by omega

/-- The name `fnCode` spells (an error's message names a callee by it). -/
def codeName (c : FnId) : String := (String.fromUTF8? ⟨(codeBytes c []).toArray⟩).getD s!"#{c}"

/-- A materialized shifted pointer: the value `out` holds `base·g^exp`, made as
`src · g^dist` (`src` the base itself or an earlier materialization of it). -/
structure Mat where
  exp : Nat
  out : V
  src : V
  dist : Nat
  deriving Inhabited

/-- The elaboration state of one function. -/
structure St where
  /-- The tag of the next allocation. -/
  tag : Nat := 1
  out : Array Stmt := #[]
  trace : Array Event := #[]
  lines : Array (Nat × SrcLine) := #[]
  /-- A hint emitted since the last instruction. -/
  pending : Bool := false
  /-- The function's name, which its loop helpers' names extend. -/
  name : String := ""
  /-- The loop helpers made so far, in order. -/
  helpers : Array Elab := #[]
  /-- The loops lowered so far in this function (not in the helpers it made), which number its
  helpers' names. -/
  loopCtr : Nat := 0
  /-- The Keccak padding run set in this scope. -/
  keccakPad : Option (List V) := none
  /-- The conditions `1 + n` of the loops up to `g^n` made ahead of them (`B.guardLoops`), by `n`. -/
  guards : List (V × V) := []
  /-- The constants set in this scope (`B.poolConst`). -/
  consts : List E := []
  /-- The constants a `keccak_row` tail cell has taken (`Keccak.rowCell`): the first use of a constant there sets the
  run's cell itself, a later one copies the constant's pooled cell. Never reverted. -/
  runConsts : List E := []
  /-- The frame cells a store of a literal zero wrote: write-once, each holds
  zero once written. Never reverted. -/
  zeroCells : List V := []
  /-- The shifted pointers materialized in this scope, by base. -/
  mats : List (V × List Mat) := []
  /-- The run each `addr` pointer names. -/
  addrRuns : List (V × List V) := []
  /-- Whether the trace also carries what is advice only to placement: the
  `use` events of aliases and the site values of inlined calls. -/
  faithful : Bool := true
  /-- The last `match` of this block while nothing has been emitted after it (`B.matchPlaced`): the trace's size after its targets, where its `chain` event goes if the next statement is a `match`, and the output's size after it. -/
  lastMatch : Option (Nat × Nat) := none
  deriving Inhabited

/-- The builder. -/
abbrev B := StateM St

/-- What the statements emitted establish of a value. -/
inductive Ty where
  | word
  /-- An element of `K`. -/
  | inK
  deriving DecidableEq, Repr, Inhabited

/-- A runtime value of type `τ`. It has no decidable equality: a Lean `if` on runtime values is a type error, a runtime branch is written `vm_if` (`LeanVM.Dsl.Notation`). -/
structure Var (τ : Ty) where
  v : V
  deriving Repr, Inhabited

/-- A word. -/
abbrev Word := Var .word

/-- Any value, seen as a word. -/
def Var.word {τ : Ty} (x : Var τ) : Word := ⟨x.v⟩

/-- A returned value, written into its return cell: a copy of a
value, a constant, a sum, a product, a heap word; or any action writing the cell, run in order
with the others (`into`: such as `return a * b`, its operands lowered
after the cells before it are written). -/
inductive Ret where
  | v (x : V)
  | c (e : E)
  | add (a b : V)
  | mul (a b : V)
  | load (p : V) (off : Nat)
  | into (w : V → B Unit)
  deriving Inhabited

namespace B

/-! ## Values, statements, the trace -/

/-- A fresh value. -/
def fresh (k : Kind := .cell) : B V := modifyGet fun st =>
  (⟨[], st.tag, 0⟩, { st with tag := st.tag + 1, trace := st.trace.push (.alloc [⟨[], st.tag, 0⟩] k) })

/-- `n` fresh consecutive values. -/
def freshRun (n : Nat) (k : Kind := .cell) : B (List V) := modifyGet fun st =>
  let run := (List.range n).map fun i => (⟨[], st.tag, i⟩ : V)
  (run, { st with tag := st.tag + 1, trace := st.trace.push (.alloc run k) })

/-- Emit a statement: it carries instructions, so a pending hint fires on it. -/
def emit (s : Stmt) : B Unit := modify fun st =>
  { st with out := st.out.push s, pending := false, trace := st.trace.push .emit }

/-- Emit an atom. -/
def atom (a : Atom) : B Unit := emit (.atom a)

/-- Emit a hint, pending until the next instruction. -/
def hint (h : Hint) : B Unit := modify fun st =>
  { st with out := st.out.push (.atom (.hint h)), pending := true, trace := st.trace.push .emit }

/-- Record a trace event. -/
def event (e : Event) : B Unit := modify fun st => { st with trace := st.trace.push e }

/-- The statements from here on come from source line `l` of `file` (none: a program that names
no files). The guest's `do` blocks write these markers themselves (`Dsl/Lines`). -/
def line (l : Nat) (file : String := "") : B Unit :=
  modify fun st => { st with lines := st.lines.push (st.trace.size, { file, line := l }) }

/-- The anchor a hint pending at the end of a block gets. -/
def anchor : B Unit := do
  let o ← fresh
  atom (.const o 0)

/-- `m`, then an anchor if it leaves a hint pending. -/
def closed {α : Type} (m : B α) : B α :=
  m >>= fun a => get >>= fun st => (if st.pending then anchor else pure ()) >>= fun _ => pure a

/-- Run `m` as a block of its own: its statements are returned, not appended, between an `enter`
and a `leave` event, with an anchor for a hint left pending; the scope's padding run, constants,
materialized pointers and last `match` are the enclosing ones again after it. -/
def block {α : Type} (m : B α) : B (α × List Stmt) := do
  let st ← get
  set { st with out := #[], pending := false, lastMatch := none }
  event .enter
  let a ← closed m
  event .leave
  let st' ← get
  set { st' with out := st.out, pending := st.pending, keccakPad := st.keccakPad,
                 consts := st.consts, mats := st.mats, lastMatch := st.lastMatch }
  return (a, st'.out.toList)

/-! ## Arithmetic -/

/-- Record `c` as a constant set in this scope. -/
def poolConst (c : E) : B Unit :=
  modify fun st => if st.consts.contains c then st else { st with consts := c :: st.consts }

/-- A constant. -/
def const (c : E) : B Word := do
  let o ← fresh .pooled
  atom (.const o c)
  poolConst c
  return ⟨o⟩

/-- `d = c` for a cell `d`. -/
def constInto {ρ : Ty} (d : Var ρ) (c : E) : B Unit := atom (.const d.v c)

/-- `d = a + b` for a cell `d`. -/
def addInto {ρ σ τ : Ty} (d : Var ρ) (a : Var σ) (b : Var τ) : B Unit := atom (.add d.v a.v b.v)

/-- `d = s`, a copy. -/
def copy {ρ σ : Ty} (d : Var ρ) (s : Var σ) : B Unit := atom (.copy d.v s.v)

/-- `a / b` into a fresh cell `q`, as `a = q · b`. -/
def fdiv {σ τ : Ty} (a : Var σ) (b : Var τ) : B Word := do
  let q ← fresh
  atom (.mul a.v q b.v)
  return ⟨q⟩

/-- `a + b` (`XOR`) into a fresh value. -/
def add {σ τ : Ty} (a : Var σ) (b : Var τ) : B Word := do
  let o ← fresh .pooled
  atom (.add o a.v b.v)
  return ⟨o⟩

/-- `a · b` into a fresh value. -/
def mul {σ τ : Ty} (a : Var σ) (b : Var τ) : B Word := do
  let o ← fresh .pooled
  atom (.mul o a.v b.v)
  return ⟨o⟩

/-- `d = a · b` for a value `d` already written: the write-once memory makes it an assertion. -/
def mulInto {ρ σ τ : Ty} (d : Var ρ) (a : Var σ) (b : Var τ) : B Unit := atom (.mul d.v a.v b.v)

/-- `assert a == b`. -/
def assertEq {σ τ : Ty} (a : Var σ) (b : Var τ) : B Unit := atom (.assertEq a.v b.v)

/-- `x ** k` by square-and-multiply, `k ≥ 1`. -/
def pow {τ : Ty} (x : Var τ) (k : Nat) : B Word := do
  let mut acc : Word := x.word
  for i in (List.range (Nat.log2 k)).reverse do
    acc ← mul acc acc
    if (k / 2 ^ i) % 2 = 1 then
      acc ← mul acc x
  return acc

/-! ## Memory -/

/-- The word at `p·g^off` (`DEREF`, a heap read), `p` no `addr` pointer. -/
def load {τ : Ty} (p : Var τ) (off : Nat) : B Word := do
  let o ← fresh .pooled
  atom (.load o p.v off)
  return ⟨o⟩

/-- Store `v` at `p·g^off`: the same `DEREF`, the write-once memory making it a write or a check. -/
def store {σ τ : Ty} (p : Var σ) (off : Nat) (v : Var τ) : B Unit := atom (.load v.v p.v off)

/-- The run an `addr` pointer names, if `p` is one. -/
def addrRun? (p : V) : B (Option (List V)) :=
  return ((← get).addrRuns.find? (·.1 == p)).map (·.2)

/-- The word `off` through `p` is `d` (`DEREF`): through an `addr` pointer, the run's
cell `off` itself, copied, which the compiler reads through its frame pointer at the run's offset, else a
load. -/
def deref (d p : V) (off : Nat) : B Unit := do
  match ← addrRun? p with
  | some cells => atom (.copy d (cells.getD off default))
  | none => atom (.load d p off)

/-- `load` through any pointer: through an `addr` pointer, the run's cell `off` itself, else a load. -/
def loadVia {τ : Ty} (p : Var τ) (off : Nat) : B Word := do
  match ← addrRun? p.v with
  | some cells => return ⟨cells.getD off default⟩
  | none => load p off

/-- `store` through any pointer (`deref`). -/
def storeVia {σ τ : Ty} (p : Var σ) (off : Nat) (v : Var τ) : B Unit := deref v.v p.v off

/-- A load into a given cell through any pointer (`deref`). -/
def loadIntoVia {ρ σ : Ty} (d : Var ρ) (p : Var σ) (off : Nat) : B Unit := deref d.v p.v off

/-- A fresh heap buffer of `size` words. -/
def heapBuf (size : Nat) : B Word := do
  let p ← fresh
  hint (.alloc p size)
  return ⟨p⟩

/-- A run of `n` frame cells. -/
def stackBuf (n : Nat) : B (List V) := freshRun n

/-! ## Hints and checks -/

/-- `assert log x < log (g·k)`, `k` holding the bound less one in the exponent: a `DEREF` through
`x`, `k = x·y`, a `DEREF` through `y`. -/
def rangeCheckK {τ ρ : Ty} (x : Var τ) (k : Var ρ) : B Word := do
  let y ← fresh
  let t1 ← fresh
  let t2 ← fresh
  atom (.rangeCheck x.v y t1 t2 k.v)
  return ⟨x.v⟩

/-! ## Control -/

/-- A fused `match` of calls: `fs[j]` runs on `args` at `x = g^j`,
`nrets` fresh return values. -/
def dispatch {τ : Ty} (x : Var τ) (fs : List String) (args : List V) (nrets : Nat) :
    B (List Word) := do
  let rets ← freshRun nrets
  emit (.dispatch x.v (fs.map fnCode) args rets)
  return rets.map Var.mk

/-- A call of `f` on `args`, `nrets` fresh return values. -/
def call (f : String) (args : List V) (nrets : Nat) : B (List Word) := do
  let rets ← (List.range nrets).mapM fun _ => fresh
  emit (.call (fnCode f) args rets)
  return rets.map Var.mk

/-- Write the returned values into the return area, each into its cell. -/
def retInto : List V → List Ret → B Unit
  | r :: rs, .v x :: xs => do atom (.copy r x); retInto rs xs
  | r :: rs, .c e :: xs => do atom (.const r e); retInto rs xs
  | r :: rs, .add a b :: xs => do atom (.add r a b); retInto rs xs
  | r :: rs, .mul a b :: xs => do atom (.mul r a b); retInto rs xs
  | r :: rs, .load p off :: xs => do atom (.load r p off); retInto rs xs
  | r :: rs, .into w :: xs => do w r; retInto rs xs
  | _, _ => pure ()

/-- `return vs` up to its `ret`: the return area, written. -/
def retArea (vs : List Ret) : B (List V) := do
  let rs ← freshRun vs.length .ret
  retInto rs vs
  return rs

/-- `return vs`. -/
def ret (vs : List Ret) : B Unit := do
  let rs ← retArea vs
  emit (.ret rs)

end B

/-! ## Functions -/

/-- The three marking passes an elaborated function goes through. -/
def finish (name : String) (core : Core.Fn) (trace : Array Event) (lines : Array (Nat × SrcLine))
    (rets : Nat) (loop : Bool × Option Nat) : Elab :=
  let (named, l1) := markUnnamedLines core trace lines
  let (pooled, l2) := markPooledLines core named l1
  let (joined, l3) := markJoinedLines core pooled l2
  (⟨core, joined, rets, loop, [], name⟩, l3)

/-- A guest function: its name, its number of argument and return cells, and its body, from the
parameters' values to the returned ones; `faithful` as `St.faithful`. -/
structure GFn where
  name : String
  arity : Nat
  rets : Nat
  body : List V → B (List Ret)
  faithful : Bool := true

/-- The parameters' values. -/
def params (n : Nat) : List V := (List.range n).map V.param

/-- A function's body and its `return`, run from the empty state. -/
def GFn.run (f : GFn) : (List Ret × List V) × St :=
  (do let rs ← f.body (params f.arity); let area ← B.retArea rs; return (rs, area)).run
    { name := f.name, faithful := f.faithful }

/-- A function's core function: what its body and its return area emit, then its `ret`; its index and its
callees' are their names' codes (`fnCode`) until `Program.assemble` numbers them. -/
def GFn.core (f : GFn) : Core.Fn :=
  ⟨fnCode f.name, params f.arity, f.run.2.out.toList ++ [.ret f.run.1.2]⟩

/-- A function elaborated, then the loop helpers it made. -/
def GFn.elab (f : GFn) : List Elab :=
  let st := f.run.2
  finish f.name f.core (st.trace.push .emit) st.lines f.rets (false, none) :: st.helpers.toList

/-! ## Loops -/

namespace B

/-- The value `v` of a loop's body run from the tag `base`, as its helper numbers it: `noValue` for one of the enclosing
function, whose tags are below `base`. -/
def ownValue (base : Nat) (v : V) : V :=
  if v.tag < base then noValue else
    ⟨v.path.map fun | .i f site => .i f (site - base) | s => s, v.tag - base, v.idx⟩

/-- Elaborate a loop helper named `name` over `arity` parameters and record it, with the helpers
its own body made. The body runs from the enclosing function's next tag, which its parameters take, so that a value it
reads without carrying it is told from its own (`ownValue`). -/
def helper (name : String) (arity : Nat) (body : List V → B Unit) (hi : Option Nat) : B Unit := do
  let base := (← get).tag
  let ps := (List.range arity).map fun k => (⟨[], base, k⟩ : V)
  let ((), st) := (do body ps; ret []).run { tag := base + 1, name, faithful := (← get).faithful }
  let core : Core.Fn := ⟨fnCode name, params arity, Stmt.renameList (ownValue base) st.out.toList⟩
  let trace := st.trace.map (Event.rename (ownValue base))
  modify fun s => { s with helpers := (s.helpers.push (finish name core trace st.lines 0 (true, hi))) ++ st.helpers }

/-- The next loop helper's name: `__loop{k}_{f}`, the `k`-th loop lowered
in the function `f` (an inlined function's loops are its caller's; a helper's own loops are the
helper's). The back end recognizes a helper by the prefix `__loop`. -/
def loopName : B String := do
  let st ← get
  set { st with loopCtr := st.loopCtr + 1 }
  return s!"__loop{st.loopCtr}_{st.name}"

/-- The value `x · g` a loop's step passes on: a product with `g`, the second one in a scope reusing the first's base.
-/
def stepOf (x : Word) : B Word := do
  let st ← get
  let mats := ((st.mats.find? (·.1 == x.v)).map (·.2)).getD []
  match mats.find? (·.exp == 1) with
  | some m =>
      let c ← const (gpowE m.dist)
      mul (⟨m.src⟩ : Word) c
  | none =>
      let c ← const (gpowE 1)
      let o ← mul x c
      modify fun st => { st with
        mats := (x.v, mats ++ [⟨1, o.v, x.v, 1⟩]) :: st.mats.filter (·.1 != x.v) }
      return o

/-- A loop of its counter from `g^lo` up to `g^hi`, excluded, at compile-time bounds: the helper takes the counter and
the captures, its exit test and its self-call each make `x · g` (`stepOf`); the caller calls it once, from `noValue` if `hi < lo`. Nothing at `lo = hi`.
The captures are an action, lowered at the call (a capture bound to a constant or a shifted pointer is made
there); `ncaps` counts their cells. -/
def loopConstF (lo hi : Nat) (ncaps : Nat) (caps : B (List V))
    (body : Word → List V → B Unit) : B Unit := do
  let name ← loopName
  if lo = hi then return
  helper name (ncaps + 1) (fun ps => do
    let x : Word := ⟨ps.head!⟩
    body x ps.tail
    let nx ← stepOf x
    let ex ← const (gpowE hi)
    let c ← add nx ex
    let nx2 ← stepOf x
    emit (.callIf c.v (fnCode name) (nx2.v :: ps.tail))) (some hi)
  let x0 : Word ← if hi < lo then pure default else const (gpowE lo)
  let cs ← caps
  emit (.call (fnCode name) (x0.v :: cs) [])

/-- The condition of the runtime loops from `g^0` up to the bound `n`, `1 + n`, made here, which they then test, and a
branch on it with nothing in it: where `main` tests it, the back end writes there the jump tables that only the calls on
this condition lead to (`Compiler.groupSlots`), so a run on which no such loop is entered does not write them. `n` must
be in `K`, as the loops ask. -/
def guardLoops {τ : Ty} (n : Var τ) : B Unit := do
  let c ← add (← const (gpowE 0)) n
  let (_, z) ← block (pure ())
  let (_, nz) ← block (pure ())
  emit (.ite c.v z nz)
  modify fun st => { st with guards := (n.v, c.v) :: st.guards }

/-- A loop of its counter from `g^lo` up to the runtime bound `hi`, excluded: a helper's loop,
the stepped counter made by `stepOf` and the captures an action lowered after the entry test, at the call. -/
def loopRtF {τ : Ty} (lo : Nat) (hi : B (Var τ)) (ncaps : Nat) (caps : B (List V))
    (body : Word → List V → B Unit) : B Unit := do
  let name ← loopName
  helper name (ncaps + 2) (fun ps => do
    let x : Word := ⟨ps.head!⟩
    let bnd : Word := ⟨ps[1]!⟩
    body x (ps.drop 2)
    let nx ← stepOf x
    let c ← add nx bnd
    let nx2 ← stepOf x
    emit (.callIf c.v (fnCode name) (nx2.v :: bnd.v :: ps.drop 2))) none
  let x0 ← const (gpowE lo)
  let h0 ← hi
  let st ← get
  let c ← match if lo = 0 then st.guards.lookup h0.v else none with
    | some c => pure ⟨c⟩
    | none => add x0 h0
  let x1 ← const (gpowE lo)
  let h1 ← hi
  let cs ← caps
  emit (.callIf c.v (fnCode name) (x1.v :: h1.v :: cs))

end B

end
end LeanVM.Dsl
