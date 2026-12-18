/-
  LeanVM.Guest.Expand

  The zkDSL front end in Lean: a source function and its `Const` arguments to the core IR function
  the compiler lowers, by the compiler's own rules (`crates/zkdsl_compiler/src/lower.rs` and
  `lower/*.rs`, leanVM main `40f877dc`).
-/

module

public import LeanVM.Guest.Source
public import LeanVM.Core
public import LeanVM.Core.Word
public import Spec.Verifier.Layout
import Fast.FieldCopy

/-!
# Expansion

`expandFn` lowers one source function to its core function, as `lower_func` lowers it to
bytecode, and `expandProgram` runs the compiler's queue (`lib.rs`, `compile`): `main`, then the
other functions in source order, then every `Const` specialization and `mul_range` helper in the
order lowering asks for them. Every decision the compiler makes on the source is made here the
same way, from the same readings:

* compile-time evaluation (`eval`, `lower/eval.rs`): an expression's integer reading (`u128`,
  checked), its field reading (`+` is `XOR`), and the address `cell·g^k` it denotes; `const(...)`
  reads its operators as integers and rejects a leaf whose two readings differ;
* virtual bindings: a g-power, a shifted pointer and a field constant bind no value, and fold into
  the `DEREF` offset or a `SET` where used (`FOLD_MAX`, the identities `x + 0`, `x · 1`);
* `Const` specialization (`f__L3_G1`), `@inline` expansion in the caller's frame, `unroll` by
  substitution, folded `if` (bindings persist) and its rejection rule, runtime `if` (bindings
  revert), `match` with fused dispatch when every arm calls one function on the same runtime
  arguments, chained `match`es (back to back in an `unroll`, all arms `@inline`, the next
  scrutinee a free frame cell: the entered one sets nothing above its arms; a chain is the
  sequence of its `match`es in the core IR, which only the bytecode's jumps tell apart),
  `mul_range` lifted to a tail-recursive helper `__loopN_f` taking its captured values, a captured
  `StackBuf` as a `StackBuf(n)` parameter, a capture the body binds in its own scope being the
  body's own name (`settle_loop_captures`: the helper is expanded again with it unbound);
* `StackBuf` runs, slices, list literals and `addr`, heap addressing, and the hints;
* the Keccak builtins (`lower/builtins.rs`): `keccak(a, b, out, tail=, len=, state=)` and
  `keccak_cells(cells, out, state=, len=, final=)`, a list
  comprehension expanded once its bounds are compile-time integers, one `KECCAK` atom per block of
  136 bytes (block `k` reading nine cells from cell `17k/2` in the layout of its parity, each block
  after the first added, one `XOR` a cell, to the rate of the thirteen-cell state the block before
  it wrote in a fresh run, and reading that state's capacity cells, the first block the state
  `state=` names or the zero state), the padding XORed into the message cells as constants or one
  `XOR` with a constant cell (`xor_byte`), the lazily `SET` padding run `[0x01, 0, 0, 0, 0]` whose
  windows are the constant `tail` runs, the zero capacity and the zero value slots
  (`keccak_pad_run`, reverting at a
  branch join with the bindings, set above every dispatch of `@inline` arms), the
  copies into a run, and the last block's output cells: the one, two or thirteen cells its
  destination holds (`keccak_out`), a heap destination's through a stack run of its size, copied
  out afterwards; `keccak(..., state=)`, the overwrite duplex step (eight message cells, the state's
  cells `8` to `12` kept); `keccak_row(cells, out, cap=, x0=, x1=, <flags>)`, one `KECCAK` atom
  with every operand and flag named, its value slots runs of two or lists of two words
  (`value_slot`). A `KECCAK` that writes a value it reads fails (`emit_keccak`).

What the compiler shares (pure results, pooled constants, repeated loads) is not shared here: a
second occurrence is a second atom with a fresh name, on the same relation. A value's name is its
position (`Core.Seg`): statement index, `unroll` counter, branch, arm, inline call site.

A loop helper is named by the loops lowered before it in the function it is lowered in, and that
function: `__loopN_f`, as the compiler names it.

Four places do not reproduce the compiler exactly; none changes a relation. An `addr` pointer
names its run and no value: a materialization of it is a value of its own (`Atom.frameAddr`), and
an access at a constant index through it reads its own materialized value when this scope has one,
else the run's cell (`copy`), which the compiler reads through its frame pointer at the run's
offset; either way the compiler's `FOLD_MAX` test on such a pointer counts that offset and this one
does not; a
hint left pending at the end of a branch gets the compiler's anchor (`SET 0`) when no atom
followed it, which may differ where the compiler's sharing emitted nothing; and a block's four
`tail` cells or a value slot's two are used in place (`sponge_run`) only when they are one run of
the expansion (`V.adjacent`), where the compiler also uses cells that its allocator happened to
place one after another: there the expansion copies them into a fresh run, and a certificate places
each copy in the cell it copies. A `keccak_row` message word that is no literal `0` is a value, as
the compiler reads it (`sponge_cells`); a constant tail word is set into the run's cell the first
time its constant goes into a tail run, where the compiler copies its pooled cell there and its copy
pass (`opt.rs`, Retarget) moves the constant into the run's cell, and copied from a constant value
afterwards, where the run pins that cell and the copy stays (`runConsts`).

One decision is not made here: a `HeapBuf` that some run allocates after a call keeps its place in
the expansion, where the compiler moves its allocation hint to just before the function's first
call, or refuses the program when it cannot (`lower/hoist.rs`, `hoist_heap_bufs`).
-/

namespace LeanVM.Guest.Expand

open LeanVM.Core hiding Program
open LeanVM.Parameters LeanVM.Guest.Source
open LeanVM.Core (V Seg Atom Hint Dest)

@[expose] public section

/-! ## The expansion's output: calls by name -/

/-- A statement of the expansion: a core statement (`NStmt`) calling by the callee's name, which `resolve`
turns into its index once the program's order is known. -/
inductive NStmt where
  | atom (a : Atom)
  | ite (c : V) (zero nonzero : List NStmt)
  | match_ (x : V) (arms : List (List NStmt))
  | call (f : String) (args rets : List V)
  | callIf (c : V) (f : String) (args : List V)
  | dispatch (x : V) (fs : List String) (args rets : List V)
  | ret (vs : List V)
  deriving Inhabited, BEq

/-- A function of the expansion: its name, its parameters and its body (`Core.Fn`, by name). -/
structure NFn where
  name : String
  params : List V
  body : List NStmt
  deriving Inhabited, BEq

/-- The β-immediate cap (`FOLD_MAX`, `1 << MIN_LOG_MEM`). -/
def foldMax : Nat := 2 ^ 16

/-- An address the compiler tracks (`GAddr`): `base·g^exp`, the constant `g^exp` without a base;
`run` is the length of the frame run an `addr` pointer names. -/
structure GAddr where
  base : Option V
  exp : Nat
  run : Option Nat
  deriving Inhabited, Repr

/-- The compile-time readings of an expression (`Known`). -/
structure Known where
  int : Option Nat := none
  field : Option E := none
  addr : Option GAddr := none
  deriving Inhabited

/-- What a name is bound to (`Binding`). -/
inductive Binding where
  | scalar (v : V)
  | stack (cells : List V)
  | gaddr (g : GAddr)
  | fconst (c : E)
  deriving Inhabited

/-- A binding and its compile-time integer reading (`Bound`). -/
structure Bound where
  val : Binding
  int : Option Nat
  deriving Inhabited

/-- A materialized shifted pointer (`Scope::mat_cells`): the value `out` holds `base·g^exp`, made
as `src · g^dist` (`src` the base itself or an earlier materialization of it). -/
structure Mat where
  exp : Nat
  out : V
  src : V
  dist : Nat
  deriving Inhabited

/-- A run of consecutive cells (`CellRun`). -/
inductive CellRun where
  | stack (cells : List V)
  | heap (ptr : V) (lo len : Nat)
  deriving Inhabited

/-- The function being lowered, and the program. -/
structure Ctx where
  defs : List Func
  arrays : List (String × List (Nat × Nat × Nat))
  fnName : String
  isMain : Bool
  returnShapes : List Shape
  /-- The parameters' bindings on entry, in order. -/
  params : List (String × Bound)
  deriving Inhabited

/-- The lowering state. -/
structure St where
  ctx : Ctx
  /-- The scope: one entry per name. -/
  names : List (String × Bound)
  /-- The declared size of each `HeapBuf`, by its pointer. -/
  heapSizes : List (V × Nat)
  path : List Seg
  tag : Nat
  /-- A count of the frame cells claimed: the call area, then each `fresh` and `freshRun`, summed.
  It is not the compiler's next cell (`FnLower::next`), which starts a loop helper one cell
  further and reuses a `match`'s cells across its arms. -/
  cells : Nat := 0
  out : Array NStmt
  /-- A hint emitted since the last instruction. -/
  pending : Bool
  inlineCalls : List String
  /-- The run `[0x01, 0, 0, 0, 0]` set for the `keccak`s of this scope (`Scope::keccak_pad`). -/
  keccakPad : Option (List V) := none
  /-- The constants set in this scope, as the compiler pools them (the keys of
  `Scope::const_cells`): which of them are set decides how a shifted pointer is made. -/
  consts : List E := []
  /-- The constants whose pooled cell a `keccak_row` tail run took (`opt.rs`'s Retarget): the
  first copy of a constant into a tail run moves the constant into the run's cell, which a run then
  pins, so a later copy of it stays a copy. -/
  runConsts : List E := []
  /-- The frame cells a store of a literal zero wrote (`sb[k] = 0`, `FnLower::zero_cells`):
  write-once, each holds zero once written, so a `keccak_row` under `val` may name one where its
  row must read zero. -/
  zeroCells : List V := []
  /-- The shifted pointers materialized in this scope, by base (`Scope::mat_cells`). -/
  mats : List (V × List Mat) := []
  /-- The run each `addr` pointer names: the pointer is a name, no value, until materialized. -/
  addrRuns : List (V × List V) := []
  /-- The scrutinee of the `match` the one being lowered enters directly, its arms ending in
  the next one's dispatch (`chain_next`). -/
  chainNext : Option V := none
  /-- Set for a `match` an earlier one's arms dispatch into: its scrutinee (`chain_in`). -/
  chainIn : Option V := none
  /-- Every function queued so far, originals first. -/
  queue : Array Func
  /-- The loops lowered so far in this function. -/
  loopCtr : Nat := 0
  /-- Each source name bound to a value, in order (`rebind`): a value's name for the proofs
  (`guest-core --names`), not read by the lowering. -/
  binds : Array (String × V) := #[]
  /-- The captures a loop helper's body bound in its own scope (`settleLoopCaptures`). -/
  rebound : List String := []
  deriving Inhabited

/-- The lowering monad. -/
abbrev M := StateT St (Except String)

/-! ## State -/

/-- A compile error, naming the function. -/
def fail {α : Type} (msg : String) : M α := do
  throw s!"in {(← get).ctx.fnName}: {msg}"

/-- The context. -/
def ctx : M Ctx := return (← get).ctx

/-- Count `n` more frame cells claimed (`alloc_stack`), refusing a count that reaches `2^32`. -/
def claim (n : Nat) : M Unit := do
  let st ← get
  if u32Bound ≤ st.cells + n then fail "the frame outgrows 2^32 cells"
  set { st with cells := st.cells + n }

/-- A fresh value at the current position. -/
def fresh : M V := do
  claim 1
  let st ← get
  set { st with tag := st.tag + 1 }
  return ⟨st.path, st.tag, 0⟩

/-- `n` fresh consecutive cells (`alloc_stack`). -/
def freshRun (n : Nat) : M (List V) := do
  claim n
  let st ← get
  set { st with tag := st.tag + 1 }
  return (List.range n).map fun k => ⟨st.path, st.tag, k⟩

/-- Emit a statement: it carries instructions, so a pending hint fires on it. -/
def emit (s : NStmt) : M Unit :=
  modify fun st => { st with out := st.out.push s, pending := false }

/-- Emit an atom. -/
def emitAtom (a : Atom) : M Unit := emit (.atom a)

/-- Emit a hint, pending until the next instruction. -/
def emitHint (h : Hint) : M Unit :=
  modify fun st => { st with out := st.out.push (.atom (.hint h)), pending := true }

/-- Emit an `addr`, which is no instruction of its own. -/
def emitFrameAddr (p : V) (run : List V) : M Unit :=
  modify fun st => { st with out := st.out.push (.atom (.frameAddr p run)) }

/-- Run `m` at the position `seg` below the current one. -/
def withSeg {α : Type} (seg : Seg) (m : M α) : M α := do
  let st ← get
  let (p, t) := (st.path, st.tag)
  set { st with path := seg :: p, tag := 0 }
  let r ← m
  modify fun st => { st with path := p, tag := t }
  return r

/-- Run `m` emitting into a fresh block, and return the block and whether it ends with a hint
pending. -/
def capture {α : Type} (m : M α) : M (α × Bool × List NStmt) := do
  let st ← get
  let (o, pd) := (st.out, st.pending)
  set { st with out := #[], pending := false }
  let r ← m
  let st ← get
  set { st with out := o, pending := pd }
  return (r, st.pending, st.out.toList)

/-- Emit captured blocks in order, as if they had run here. -/
def appendBlocks : List (Bool × List NStmt) → M Unit
  | [] => pure ()
  | (pd, b) :: bs => do
      modify fun st => { st with out := st.out ++ b.toArray,
                                 pending := if b.isEmpty then st.pending else pd }
      appendBlocks bs

/-- The binding of a name. -/
def lookup (n : String) : M (Option Bound) := do
  return ((← get).names.find? (·.1 == n)).map (·.2)

/-- The run a name is bound to. -/
def stackOfName (n : String) : M (Option (List V)) := do
  match ← lookup n with
  | some ⟨.stack cells, _⟩ => return some cells
  | _ => return none

/-- The run `e` names, if it is a `StackBuf` name (`stack_of`). -/
def stackOf (e : Expr) : M (Option (List V)) :=
  match e with
  | .var v => stackOfName v
  | _ => return none

/-- `check_bound`: a read of a name nothing binds is reported as that, whatever the use wants
of it. -/
def checkBound (e : Expr) : M Unit := do
  if let .var v := e then
    if (← lookup v).isNone && !((← ctx).arrays.any (·.1 == v)) then
      fail s!"unbound variable `{v}`"

/-- Reject a constant array's name as a binding (`check_not_reserved`). -/
def checkNotReserved (n : String) : M Unit := do
  if ((← ctx).arrays.any (·.1 == n)) then
    fail s!"`{n}` is a top-level constant array, so the name is reserved"

/-- Bind a name, clearing its integer reading (`rebind`). -/
def rebind (n : String) (b : Binding) : M Unit := do
  checkNotReserved n
  let named : List (String × V) := match b with
    | .scalar v => [(n, v)]
    | .stack cells => cells.zipIdx.map fun (c, k) => (s!"{n}[{k}]", c)
    | _ => []
  modify fun st => { st with names := (n, ⟨b, none⟩) :: st.names.filter (·.1 != n),
                             binds := st.binds ++ named.toArray }

/-- Attach an integer reading to a name's binding (`set_int`). -/
def setInt (n : String) (k : Nat) : M Unit :=
  modify fun st => { st with names := st.names.map fun (m, b) =>
    if m == n then (m, { b with int := some k }) else (m, b) }

/-! ## Compile-time arithmetic -/

/-- A checked `u128` result. -/
def chk (n : Nat) : Option Nat := if n < u128Bound then some n else none

/-- `checked_pow` on `u128`. -/
def checkedPow (b e : Nat) : Option Nat :=
  if b ≤ 1 then some (b ^ e) else if 128 ≤ e then none else chk (b ^ e)

/-- `n.is_power_of_two() && n < 2^64`. -/
def isPow2Below64 (n : Nat) : Bool := n != 0 && n < u64Bound && n &&& (n - 1) == 0

/-- The exponent of a power of two. -/
def log2Nat (n : Nat) : Nat := Nat.log2 n

/-- The readings of `g^exp` (`gpow` in `eval`). -/
def gpowKnown (exp : Nat) : Known :=
  { field := some (gpowE exp), addr := some ⟨none, exp, none⟩ }

/-- The readings of an integer (`int` in `eval`). -/
def intKnown (n : Nat) : Known := { int := some n, field := some (litField n) }

/-- Both readings, when they disagree (`diverging_readings`). -/
def Known.diverging (k : Known) : Option (Nat × E) :=
  match k.int, k.field with
  | some n, some f => if f = litField n then none else some (n, f)
  | _, _ => none

/-- `a·b` on addresses (`gmul`). -/
def gmul (a b : GAddr) : Option GAddr :=
  let base := match a.base, b.base with
    | none, x => some x
    | x, none => some x
    | some _, some _ => none
  match base, chk (a.exp + b.exp) with
  | some base, some exp => some ⟨base, exp, a.run.or b.run⟩
  | _, _ => none

/-- A constant array element's word. -/
def arrayWord (c : Nat × Nat × Nat) : E := word c.1 c.2.1 c.2.2

/-! ## Evaluation (`lower/eval.rs`) -/

mutual
/-- Every compile-time reading of `e` (`eval`). -/
def eval : Nat → Expr → M Known
  | 0, _ => fail "expansion fuel exhausted"
  | n + 1, e => do
    match e with
    | .lit k =>
        return { intKnown k with
          addr := if isPow2Below64 k then some ⟨none, log2Nat k, none⟩ else none }
    | .wide c0 c1 c2 => return { field := some (word c0 c1 c2) }
    | .gen => return gpowKnown 1
    | .gpow k => return gpowKnown k
    | .genPow x => do
        match (← eval n x).int with
        | some k => if k < u32Bound then return gpowKnown k else return {}
        | none => return {}
    | .var v => do
        match ← lookup v with
        | none => return {}
        | some b =>
            match b.val with
            | .fconst c => return { int := b.int, field := some c }
            | .gaddr ga =>
                return { int := b.int, field := if ga.base.isNone then some (gpowE ga.exp) else none,
                         addr := some ga }
            | .scalar c => return { int := b.int, addr := some ⟨some c, 0, none⟩ }
            | .stack _ => return { int := b.int }
    | .add a b | .sub a b | .mul a b | .div a b | .mod a b => do
        let x ← eval n a
        let y ← eval n b
        let isDiv := match e with | .div .. | .mod .. => true | _ => false
        if isDiv && y.int == some 0 then
          match e with
          | .div .. => fail "compile-time division by zero"
          | _ => fail "compile-time modulo by zero"
        let int : Option Nat := match x.int, y.int with
          | some p, some q =>
              match e with
              | .add .. => chk (p + q)
              | .sub .. => if q ≤ p then some (p - q) else none
              | .mul .. => chk (p * q)
              | .div .. => some (p / q)
              | _ => some (p % q)
          | _, _ => none
        let field : Option E := match e, x.field, y.field with
          | .add .., some f, some g => some (f + g)
          | .mul .., some f, some g => some (f * g)
          | _, _, _ => none
        let addr : Option GAddr := match e, x.addr, y.addr with
          | .mul .., some p, some q => gmul p q
          | _, _, _ => none
        return { int, field, addr }
    | .pow b x => do
        let base ← eval n b
        let exp := (← eval n x).int.bind fun k => if k < u32Bound then some k else none
        return { int := base.int.bind fun p => exp.bind fun k => checkedPow p k,
                 field := base.field.bind fun f => exp.map fun k => fieldPow f k }
    | .index (.var v) idx => do
        match (← ctx).arrays.find? (·.1 == v) with
        | none => return {}
        | some (_, arr) =>
            match (← eval n idx).int with
            | none => return {}
            | some i =>
                if u32Bound ≤ i then return {} else
                match arr[i]? with
                | none => fail s!"const array `{v}` index {i} out of bounds (len {arr.length})"
                | some c =>
                    return { int := if c.2.2 = 0 then some (c.1 + c.2.1 * u64Bound) else none,
                             field := some (arrayWord c) }
    | .call "const" [a] => do
        checkConstLeaves n a
        match (← eval n a).int with
        | some k => return intKnown k
        | none => return {}
    | .call "len" [.var v] => do
        match (← ctx).arrays.find? (·.1 == v) with
        | some (_, arr) => return intKnown arr.length
        | none => return {}
    | _ => return {}

/-- Reject a `const(...)` leaf whose two readings differ (`check_const_leaves`). -/
def checkConstLeaves : Nat → Expr → M Unit
  | 0, _ => fail "expansion fuel exhausted"
  | n + 1, e => do
    match e with
    | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .pow a b => do
        checkConstLeaves n a
        checkConstLeaves n b
    | .call "const" [a] => checkConstLeaves n a
    | leaf => do
        if let some (k, _) := (← eval n leaf).diverging then
          fail s!"const(...) cannot reinterpret a leaf that is the integer {k} and another value"
end

/-- The fuel of a compile-time evaluation: deeper than any expression. -/
def evalFuel : Nat := 10000

/-- `try_const_int`. -/
def tryConstInt (e : Expr) : M (Option Nat) := return (← eval evalFuel e).int

/-- `try_field_const`. -/
def tryFieldConst (e : Expr) : M (Option E) := return (← eval evalFuel e).field

/-- `gaddr_of`. -/
def gaddrOf (e : Expr) : M (Option GAddr) := return (← eval evalFuel e).addr

/-- `try_const_index`: an integer reading below `2^32`. -/
def tryConstIndex (e : Expr) : M (Option Nat) := do
  match ← tryConstInt e with
  | some k => return if k < u32Bound then some k else none
  | none => return none

/-- `const_index`: a compile-time index, required. -/
def constIndex (e : Expr) : M Nat := do
  match ← tryConstInt e with
  | none => fail "a StackBuf index must be a compile-time integer"
  | some k => if k < u32Bound then return k else fail s!"stack index {k} does not fit in u32"

/-- `gpow_exp`. -/
def gpowExp (e : Expr) : M Nat := do
  match ← tryConstIndex e with
  | some k => return k
  | none => fail "`GEN ** e` needs a compile-time integer exponent"

/-- `add_identity`: the other operand of a sum with a constant zero. -/
def addIdentity (a b : Expr) : M (Option Expr) := do
  if (← tryFieldConst a) == some 0 then return some b
  if (← tryFieldConst b) == some 0 then return some a
  return none

/-- `mul_identity`: the other operand of a product with a constant one. -/
def mulIdentity (a b : Expr) : M (Option Expr) := do
  if (← tryFieldConst a) == some 1 then return some b
  if (← tryFieldConst b) == some 1 then return some a
  return none

/-- `try_lit`: a literal, a literal-bound name, or `GEN ** 0`, below `2^64`. -/
def tryLit (e : Expr) : M (Option Nat) := do
  match e with
  | .lit k => return if k < u64Bound then some k else none
  | .var v => do
      let k := (← lookup v).bind (·.int)
      return k.bind fun k => if k < u64Bound then some k else none
  | .gpow 0 => return some 1
  | _ => return none

/-- `const_gpow`: the exponent of a constant g-power small enough for `β`. -/
def constGpow (e : Expr) : M (Option Nat) := do
  let k ← eval evalFuel e
  if let some ⟨none, exp, _⟩ := k.addr then
    if exp ≤ foldMax then return some exp
  match k.int with
  | none => return none
  | some n =>
      if !isPow2Below64 n then return none
      let j := log2Nat n
      match k.field with
      | none => return none
      | some f => return if j ≤ foldMax && f == gpowE j then some j else none

/-! ## Emission helpers -/

/-- Record `c` as a constant set in this scope (`Scope::const_cells`). -/
def poolConst (c : E) : M Unit :=
  modify fun st => if st.consts.contains c then st else { st with consts := c :: st.consts }

/-- Whether `c` is a constant set in this scope. -/
def hasConst (c : E) : M Bool := return (← get).consts.contains c

/-- A fresh value holding `c` (`const_cell`). -/
def constCell (c : E) : M V := do
  let o ← fresh
  emitAtom (.const o c)
  poolConst c
  return o

/-- A pure `XOR` or `MUL` into a fresh value (`pure`). -/
def pureAdd (a b : V) : M V := do
  let o ← fresh
  emitAtom (.add o a b)
  return o

/-- `pure` for `MUL`. -/
def pureMul (a b : V) : M V := do
  let o ← fresh
  emitAtom (.mul o a b)
  return o

/-- `copy`. -/
def copy (src dst : V) : M Unit := emitAtom (.copy dst src)

/-- The word `off` through `ptr` is `d` (`DEREF`): through an `addr` pointer, the run's cell `off`
itself, which the compiler reads through its frame pointer at the run's offset (`heap_base`), else
a load. -/
def loadVia (d ptr : V) (off : Nat) : M Unit := do
  match (← get).addrRuns.find? (·.1 == ptr) with
  | some (_, cells) =>
      match cells[off]? with
      | some c => copy c d
      | none => fail s!"frame access {off} out of bounds for the StackBuf({cells.length}) named by `addr`"
  | none => emitAtom (.load d ptr off)

/-- An anchor for a pending hint (`anchor`). -/
def anchor : M Unit := do
  let o ← fresh
  emitAtom (.const o 0)

/-- The shifted pointers of a base materialized in this scope. -/
def matsOf (c : V) : M (List Mat) :=
  return (((← get).mats.find? (·.1 == c)).map (·.2)).getD []

/-- A value holding an address (`materialize`): a constant is one `SET`; a base with no shift
is that value; a shifted base `c·g^exp` is a product, from the nearest materialization
`c·g^e` below whose distance `g^(exp-e)` is a constant already set, when `g^exp` is not one, else
from `c` and `g^exp` (`mem.rs`, `materialize`). The compiler hands a second materialization of
the same `c·g^exp` the first's cell; here it is the first's atoms again, on fresh values. -/
def materialize (ga : GAddr) : M V := do
  -- An `addr` pointer, shifted or not: the compiler's base is its own frame pointer and the run's
  -- offset (`stack_addr`), which this expansion does not place, so its materialization is the `addr`
  -- of the run from cell `exp` on, one per scope as the compiler's own cell (`Scope::mat_cells`).
  if let some c := ga.base then
    if let some (_, cells) := (← get).addrRuns.find? (·.1 == c) then
      let mats ← matsOf c
      if let some m := mats.find? (·.exp == ga.exp) then return m.out
      let p ← fresh
      emitFrameAddr p (cells.drop ga.exp)
      modify fun st => { st with mats := (c, mats ++ [⟨ga.exp, p, p, 0⟩]) :: st.mats.filter (·.1 != c) }
      return p
  match ga.base, ga.exp with
  | some c, 0 => return c
  | none, exp => constCell (gpowE exp)
  | some c, exp => do
      let mats ← matsOf c
      if let some m := mats.find? (·.exp == exp) then
        let k ← constCell (gpowE m.dist)
        return ← pureMul m.src k
      let mut best : Option Mat := none
      if !(← hasConst (gpowE exp)) then
        for m in mats do
          if m.exp < exp && (← hasConst (gpowE (exp - m.exp))) then
            if best.all (·.exp < m.exp) then best := some m
      let (src, dist) := match best with
        | some m => (m.out, exp - m.exp)
        | none => (c, exp)
      let k ← constCell (gpowE dist)
      let o ← pureMul src k
      let m : Mat := ⟨exp, o, src, dist⟩
      modify fun st => { st with
        mats := (c, mats ++ [m]) :: st.mats.filter (·.1 != c) }
      return o

/-- The frame cell `arr[idx]` names, if `arr` is a `StackBuf` (`frame_cell`). -/
def frameCell (arr idx : Expr) : M (Option V) := do
  match ← stackOf arr with
  | none => return none
  | some cells => do
      let k ← constIndex idx
      match cells[k]? with
      | some c => return some c
      | none => fail s!"index {k} out of bounds (StackBuf size {cells.length})"

/-- `addr(sb)` (`stack_addr`). -/
def stackAddr (args : List Expr) : M GAddr := do
  let [a] := args | fail "addr(buf) takes one StackBuf"
  checkBound a
  match ← stackOf a with
  | none => fail "addr() names a frame run, so it takes a StackBuf"
  | some cells => do
      let p ← fresh
      modify fun st => { st with addrRuns := (p, cells) :: st.addrRuns }
      return ⟨some p, 0, some cells.length⟩

/-- The compile-time bounds check of a heap or `addr` access (`check_heap_bound`): an index past
`u128` saturates into the check, as the compiler's does, rather than skipping it. -/
def checkHeapBound (arr : Expr) (extra span : Nat) : M Unit := do
  let some ga ← gaddrOf arr | return
  let some base := ga.base | return
  let saturate (k : Nat) : Nat := min k (u128Bound - 1)
  let exp := saturate (ga.exp + extra)
  let fin := saturate (exp + span)
  if let some len := ga.run then
    if len < fin then fail s!"frame access {exp} out of bounds for the StackBuf({len}) named by `addr`"
    return
  match (← get).heapSizes.find? (·.1 == base) with
  | some (_, size) =>
      if size < fin then fail s!"heap index {exp} out of bounds (HeapBuf size {size})"
  | none => return

/-- `ret_targets`: the cell each `match` target names, and the names to bind. -/
def retTargets (targets : List Expr) : M (List V × List (String × V)) := do
  let nVars := (targets.filter Expr.isVar).length
  let run ← freshRun nVars
  let mut cells := #[]
  let mut binds := #[]
  let mut k := 0
  for t in targets do
    match t with
    | .index arr idx => do
        checkBound arr
        match ← frameCell arr idx with
        | some c => cells := cells.push c
        | none => fail "a multi-value target must be a name or a StackBuf element"
    | .var n => do
        let c := run[k]!
        k := k + 1
        cells := cells.push c
        binds := binds.push (n, c)
    | _ => fail "a multi-value target must be a name or a StackBuf element"
  return (cells.toList, binds.toList)

/-- Bind the targets of a `match` (`bind_targets`). -/
def bindTargets (binds : List (String × V)) : M Unit :=
  binds.forM fun (n, c) => rebind n (.scalar c)

/-- What `e` aliases with no instruction (`alias_of`): a `StackBuf` name's run, or a symbolic
g-address (a constant g-power or a shifted pointer). -/
def aliasOf (e : Expr) : M (Option Binding) := do
  match ← stackOf e with
  | some cells => return some (.stack cells)
  | none => return (← gaddrOf e).map .gaddr

/-- The one cell holding a single value bound as `b` (`binding_cell`). -/
def bindingCell (b : Binding) : M V :=
  match b with
  | .scalar o => return o
  | .gaddr ga => materialize ga
  | .fconst c => constCell c
  | .stack [c] => return c
  | .stack _ =>
      fail "a multi-cell StackBuf return needs a `let` binding, not a match join or an expression use"

/-- The definition of a callee: an original, else a queued one (`callee_def`). -/
def calleeDef (c : String) : M (Option Func) := do
  let st ← get
  match st.ctx.defs.find? (·.name == c) with
  | some f => return some f
  | none => return st.queue.toList.find? (·.name == c)

/-- An original definition. -/
def origDef (c : String) : M (Option Func) := return (← ctx).defs.find? (·.name == c)

/-- The literal a `Const` argument substitutes (`const_arg`). -/
def constArg (a : Expr) : M (Option Expr) := do
  match a with
  | .lit k => return some (.lit k)
  | .wide c0 c1 c2 => return some (.wide c0 c1 c2)
  | .gen => return some (.gpow 1)
  | .gpow k => return some (.gpow k)
  | other => return (← tryConstInt other).map .lit

/-- The `Const` substitutions of a call (`const_substs`). -/
def constSubsts (def_ : Func) (args : List Expr) : M (Except String (List (String × Expr))) := do
  if args.length != def_.params.length then
    return .error s!"call to `{def_.name}`: wrong arity"
  let mut substs := #[]
  for (p, a) in def_.params.zip args do
    if p.kind == .const then
      match ← constArg a with
      | some c => substs := substs.push (p.name, c)
      | none => return .error s!"argument for Const parameter `{p.name}` of `{def_.name}` must be a compile-time constant"
  return .ok substs.toList

/-- The name of a specialization (`specialize`): `f_` then `_L{n}` or `_G{k}` per constant. -/
def specName (f : String) (substs : List (String × Expr)) : String :=
  substs.foldl (fun s (_, c) => match c with
    | .lit n => s ++ s!"_L{n}"
    | .wide c0 c1 c2 => s ++ s!"_L{c0 + c1 * u64Bound + c2 * u64Bound ^ 2}"
    | .gpow k => s ++ s!"_G{k}"
    | _ => s) (f ++ "_")

/-- Monomorphize a call to a `Const` template, queueing the specialization once
(`specialize`); the name and the runtime arguments. -/
def specialize (callee : String) (args : List Expr) : M (String × List Expr) := do
  -- `main` runs in the fixed frame `g^0` and halts the machine where another function returns, so a
  -- call to it would end the run (`specialize`).
  if callee == "main" then fail "`main` is the entry point, so it cannot be called"
  let some def_ ← origDef callee | return (callee, args)
  if !def_.hasConstParams then return (callee, args)
  let substs ← match ← constSubsts def_ args with
    | .ok s => pure s
    | .error e => fail e
  let name := specName callee substs
  let runtime := (def_.params.zip args).filter fun (p, _) => p.kind != .const
  if !(← get).queue.any (·.name == name) then
    if 10000 ≤ (← get).queue.size then fail "Const specialization explosion"
    let spec : Func := { name := name, params := runtime.map (·.1), returnShapes := def_.returnShapes,
                         body := substBody def_.body substs, inline := false }
    modify fun st => { st with queue := st.queue.push spec }
  return (name, runtime.map (·.2))

/-- `plus_k`: `k` when `hi` is syntactically `lo + k`. -/
def plusK (lo hi : Expr) : Option Nat :=
  match hi with
  | .add a b =>
      let second := match b with
        | .lit k => if a == lo then some k else none
        | _ => none
      match a with
      | .lit k => if b == lo then some k else second
      | _ => second
  | _ => none

/-- A keyword argument, `__kw_key(value)`. -/
def kwArg : Expr → Option (String × Expr)
  | .call f [v] => if f.startsWith "__kw_" then some (String.ofList (f.toList.drop 5), v) else none
  | _ => none

/-- Whether an argument is a keyword. -/
def isKw : Expr → Bool
  | .call f _ => f.startsWith "__kw_"
  | _ => false

/-- Rejects a call binding other than `callee`'s number of returns (`check_returns`). -/
def checkReturns (callee : String) (n : Nat) : M Unit := do
  if let some d ← origDef callee then
    if d.returnShapes.length != n then
      fail s!"`{callee}` returns {d.returnShapes.length} values, call binds {n}"

/-! ## Keccak (`lower/builtins.rs`)

The lowering's view of a message cell, the padding run, and the absorption of a message into
`KECCAK` atoms, block by block: everything of `keccak` and `keccak_cells` that evaluates no source
expression. -/

/-- One message cell of a `keccak` block, as the lowering knows it (`SpongeCell`): a literal
zero, a constant, or a value. -/
inductive SpongeCell where
  | zero
  | const (c : E)
  | cell (v : V)
  deriving Inhabited

/-- Whether a message cell is a literal zero. -/
def SpongeCell.isZero : SpongeCell → Bool
  | .zero => true
  | _ => false

/-- Where a `keccak` writes (`KeccakOut`): the values of the stack run its last `KECCAK` writes
(one or two of the digest's cells, or a state's thirteen), and the heap run `(ptr, lo)` to copy
them to afterwards. -/
structure KeccakOut where
  state : List V
  heap : Option (V × Nat)

/-- Whether values are one run of consecutive cells of the expansion. -/
def isRun : List V → Bool
  | a :: b :: vs => a.adjacent b && isRun (b :: vs)
  | _ => true

/-- The five values `[0x01, 0, 0, 0, 0]` every `keccak` of this scope shares, set at the first
(`keccak_pad_run`): a zero `tail`, `cap` and value slot are its windows from `1`, a padded
`tail` `[0x01, 0, 0, 0]` and slot `[0x01, 0]` its windows from `0`. -/
def keccakPadRun : M (List V) := do
  if let some o := (← get).keccakPad then return o
  let o ← freshRun 5
  for (v, k) in o.zipIdx do
    emitAtom (.const v (if k = 0 then keccakPadValue else 0))
    poolConst (if k = 0 then keccakPadValue else 0)
  modify fun st => { st with keccakPad := some o }
  return o

/-- The last rate lane of a 64-byte message's one block, the padding's closing `0x80` byte
(`two_to_one_close`). -/
def twoToOneClose : E := word (0x80 * 2 ^ 56) 0 0

/-- A value holding a message cell (`sponge_cell`). -/
def spongeCell : SpongeCell → M V
  | .zero => return (← keccakPadRun).getD 1 default
  | .const c => do
      if c == keccakPadValue then return (← keccakPadRun).getD 0 default
      constCell c
  | .cell o => return o

/-- Consecutive values holding `cells`, a block's four `tail` cells or a value slot's two
(`sponge_run`): where they already lie, a window of the padding run, or a fresh copy. -/
def spongeRun (cells : List SpongeCell) : M (List V) := do
  let vals := cells.filterMap fun | .cell o => some o | _ => none
  if vals.length == cells.length && isRun vals then return vals
  if cells.all (·.isZero) then return ((← keccakPadRun).drop 1).take cells.length
  if let .const c :: rest := cells then
    if c == keccakPadValue && rest.all (·.isZero) then return (← keccakPadRun).take cells.length
  let t ← freshRun cells.length
  for (c, d) in cells.zip t do
    match c with
    | .zero => emitAtom (.const d 0)
    | .const v => emitAtom (.const d v)
    | .cell o => copy o d
  return t

/-- The shared zero run's first two values, a zero value slot (`keccak_pad_run() + 1`). -/
def zeroSlot : M (List V) := return ((← keccakPadRun).drop 1).take 2

/-- XOR the byte `v` into byte `pos` of the message cells (`xor_byte`): into a constant, or by one
`XOR` with a constant cell. -/
def xorByte (cells : List SpongeCell) (pos v : Nat) : M (List SpongeCell) := do
  let i := pos / 16
  let w := byteWord pos v
  let c ← match cells.getD i .zero with
    | .zero => pure (SpongeCell.const w)
    | .const c => pure (.const (c + w))
    | .cell o => do
        let k ← constCell w
        let dst ← fresh
        emitAtom (.add dst o k)
        pure (.cell dst)
  return cells.set i c

/-- The flags `b`, failing unless they are a valid combination (`KeccakFlagBits.valid`). -/
def keccakFlagsOf (b : LeanVM.Semantics.KeccakFlagBits) : M LeanVM.Semantics.KeccakFlags :=
  if h : b.valid = true then pure ⟨b, h⟩
  else fail "keccak flags are not a valid combination (`KeccakFlagBits.valid`)"

/-- A block's nine cells as a `KECCAK`'s operands (`block_operands`): the four `m` values, the
`tail` run of cells `4` to `7`, and `b8`. -/
def blockOperands (block : List SpongeCell) : M (List V × List V × V) := do
  let m ← (List.range 4).mapM fun i => spongeCell (block.getD i .zero)
  let tail ← spongeRun ((List.range' 4 4).map fun i => block.getD i .zero)
  return (m, tail, ← spongeCell (block.getD 8 .zero))

/-- `state + c`, into `dst` if given (`sponge_xor`): a zero `c` is the state cell itself (or a copy
of it into `dst`). -/
def spongeXor (state : V) (c : SpongeCell) (dst : Option V) : M V := do
  if c.isZero then
    match dst with
    | some d => do copy state d; return d
    | none => return state
  let other ← spongeCell c
  let d ← match dst with
    | some d => pure d
    | none => fresh
  emitAtom (.add d state other)
  return d

/-- A block's nine cells added to the rate cells of the state `st` they line up with, as a
`KECCAK`'s operands (`block_operands_into`): a known-zero cell is the state cell itself. -/
def blockOperandsInto (block : List SpongeCell) (st : List V) : M (List V × List V × V) := do
  let m ← (List.range 4).mapM fun i => spongeXor (st.getD i default) (block.getD i .zero) none
  let tail ← if (List.range' 4 4).all fun i => (block.getD i .zero).isZero then
      pure ((st.drop 4).take 4)
    else do
      let t ← freshRun 4
      for j in List.range 4 do
        discard <| spongeXor (st.getD (4 + j) default) (block.getD (4 + j) .zero) (t.getD j default)
      pure t
  return (m, tail, ← spongeXor (st.getD 8 default) (block.getD 8 .zero) none)

/-- A `KECCAK` atom, rejecting one that writes a value it reads (`emit_keccak`): the write would
conflict with the value read. -/
def emitKeccak (ins outs : List V) (flags : LeanVM.Semantics.KeccakFlags) : M Unit := do
  if outs.any ins.contains then
    fail "a keccak writes a cell it reads: its out overlaps its message, state, cap or a value slot"
  emitAtom (.keccak ins outs flags)

/-- The `KECCAK` atoms absorbing `cells`, the first into the thirteen-cell `state` if given (else
the zero state), each later one into the state the block before it wrote, its cells added to the
state's rate cells and its capacity read from the state's cells `9` to `12`; the last writes its
cells of `out` (`emit_keccak_message`). Block `k` is read in the layout of its parity, so each block
but the last writes its state, in a fresh run, in the next one's layout. With `finalLen` the
message is the cells' first `finalLen` bytes, padded, in `finalLen / rate + 1` blocks
(`primitives::hash::permutations`), the last writing the digest; without, the cells
zero-extended to whole blocks. The last block writes the state, in the even layout, into a
thirteen-cell `out`, its first two cells into a two-cell one, or those into a fresh run of two whose
first cell a copy moves into a one-cell `out`. Its value slots are the shared zero run's. -/
def emitKeccakMessage (cells : List SpongeCell) (finalLen : Option Nat) (state : Option (List V))
    (out : KeccakOut) : M Unit := do
  let blocks := match finalLen with
    | some len => len / Protocol.KeccakHash.rate + 1
    | none => (16 * cells.length + Protocol.KeccakHash.rate - 1) / Protocol.KeccakHash.rate
  let read := 17 * (blocks - 1) / 2 + blockCells
  let mut cells := cells ++ List.replicate (read - cells.length) SpongeCell.zero
  if let some len := finalLen then
    let past := (len + 15) / 16
    if let some k := (List.range' past (cells.length - past)).find? fun k =>
        !(cells.getD k .zero).isZero then
      fail s!"keccak len= {len} ends before message cell {k}, which is not a literal 0"
    cells ← xorByte cells len Protocol.KeccakHash.padFirst.toNat
    cells ← xorByte cells (blocks * Protocol.KeccakHash.rate - 1) Protocol.KeccakHash.padLast.toNat
  let mut state := state
  for k in List.range blocks do
    let last := k + 1 == blocks
    let block := (cells.drop (17 * k / 2)).take blockCells
    let (m, tail, b8) ← match state with
      | none => blockOperands block
      | some st => blockOperandsInto block st
    let cap ← match state with
      | none => pure ((← keccakPadRun).drop 1)
      | some st => pure (st.drop blockCells)
    let odd := k % 2 == 1
    let (c, bits) ← if !last then
        pure (← freshRun stateCells, ({ odd := odd, state := true, outOdd := k % 2 == 0 } :
          LeanVM.Semantics.KeccakFlagBits))
      else if out.state.length == stateCells then
        pure (out.state, { odd := odd, state := true })
      else if out.state.length == 2 then pure (out.state, { odd := odd, two := true })
      else pure (← freshRun 2, { odd := odd, two := true })
    let zero ← zeroSlot
    emitKeccak (m ++ tail ++ [b8] ++ cap ++ zero ++ zero) c (← keccakFlagsOf bits)
    if last && c != out.state then copy (c.getD 0 default) (out.state.getD 0 default)
    state := some c

/-- Copy the values `keccakOut` promised to a heap destination (`keccak_finish`). -/
def keccakFinish (out : KeccakOut) : M Unit := do
  if let some (ptr, lo) := out.heap then
    for (s, k) in out.state.zipIdx do loadVia s ptr (lo + k)

/-- The keyword arguments after builtin `f`'s positional ones, checked against `allowed`
(`keccak_kwargs`). -/
def keccakKwargs (args : List Expr) (f : String) (positional allowed : List String) :
    M (List (String × Expr)) := do
  let firstKw := (args.findIdx? isKw).getD args.length
  if firstKw != positional.length then
    fail s!"{f} takes {positional.length} positional arguments: ({", ".intercalate positional})"
  let some kwargs := (args.drop firstKw).mapM kwArg
    | fail "keyword arguments must follow the positional keccak arguments"
  for i in List.range kwargs.length do
    if (kwargs.take i).any (·.1 == (kwargs.getD i ("", .lit 0)).1) then
      fail s!"duplicate keccak keyword `{(kwargs.getD i ("", .lit 0)).1}`"
  if kwargs.any (!allowed.contains ·.1) then
    fail s!"unknown keccak keyword; the keywords are {allowed}"
  return kwargs

/-- A keyword's value. -/
def kwGet (kwargs : List (String × Expr)) (k : String) : Option Expr :=
  (kwargs.find? (·.1 == k)).map (·.2)

/-- The message length `len=` names, at most the `n` cells' bytes and all of them by default
(`keccak_len`). -/
def keccakLen (kwargs : List (String × Expr)) (n : Nat) : M Nat := do
  let some e := kwGet kwargs "len" | return 16 * n
  let some len ← tryConstInt e | fail "keccak `len` must be a compile-time integer"
  if 16 * n < len then fail s!"keccak len= {len} is past the {16 * n} bytes of its {n} cells"
  return len

/-- A compile-time integer keyword of at most `max`, `0` when absent (`keccak_flag`). -/
def keccakFlag (kwargs : List (String × Expr)) (key : String) (max : Nat) : M Nat := do
  let some e := kwGet kwargs key | return 0
  let some v ← tryConstInt e | fail s!"keccak `{key}` must be a compile-time integer"
  if max < v then fail s!"keccak `{key}` is at most {max}, got {v}"
  return v

/-- Whether every arm is an `@inline` call (`all_inline`). -/
def allInline (arms : List Expr) : M Bool :=
  arms.allM fun
    | .call f _ => return (← origDef f).any (·.inline)
    | _ => return false

/-- The frame cell `e` names, if reading it emits nothing and names nothing `targets` rebinds: a
scalar variable, or a `StackBuf` cell at a compile-time index (`free_cell`). -/
def freeCell (e : Expr) (targets : List Expr) : M (Option V) := do
  let names := e.freeVars []
  if names.any (fun n => targets.any (Expr.isVarNamed n)) then return none
  match e with
  | .var n =>
      match ← lookup n with
      | some ⟨.scalar o, _⟩ => return some o
      | _ => return none
  | .index (.var n) i =>
      let some k ← tryConstIndex i | return none
      let some cells ← stackOfName n | return none
      return cells[k]?
  | _ => return none

/-- `small_gpow` from `p = g^k`, `left` powers to try. -/
def smallGpowFrom (c p : E) : Nat → Nat → Option Nat
  | 0, _ => none
  | left + 1, k => if p == c then some k else smallGpowFrom c (p * gpowE 1) left (k + 1)

/-- `small_gpow`: the exponent `k ≤ foldMax` of a constant that is `g^k`. -/
def smallGpow (c : E) : Option Nat := smallGpowFrom c 1 (foldMax + 1) 0

/-- Before a loop helper's self-call, which passes each capture on by name: bind every capture
back to the parameter it arrived in, and note each one the body had bound in the helper's own
scope (`settle_loop_captures`). Such a name is the body's own, and `expandFn` expands the helper
again with it unbound; a binding in a runtime arm has reverted by here, and an `@inline` callee's
names are its own. -/
def settleLoopCaptures (args : List Expr) : M Unit := do
  for ((p, arrived), arg) in (← ctx).params.zip args do
    -- The counter is passed on advanced, not by its name.
    let byName := match arg with
      | .var x => x == p
      | _ => false
    if byName then
      let now ← lookup p
      let kept := match arrived.val, now.map (·.val) with
        | .scalar a, some (.scalar b) => a == b
        | .stack a, some (.stack b) => a == b
        | _, _ => false
      if !kept then
        modify fun st => { st with rebound := st.rebound ++ [p],
                                   names := (p, arrived) :: st.names.filter (·.1 != p) }

/-! ## Lowering -/

mutual
/-- A value holding `e` (`expr`). -/
def expr : Nat → Expr → M V
  | 0, _ => fail "expansion fuel exhausted"
  | n + 1, e => do
    if let some v ← tryFieldConst e then return ← constCell v
    match e with
    | .lit _ | .wide .. | .gen | .gpow _ => fail "internal: a literal folds"
    | .genPow x => do
        let k ← gpowExp x
        constCell (gpowE k)
    | .pow b x => powExpr n b x
    | .var v => do
        match ← lookup v with
        | some ⟨.stack _, _⟩ => fail s!"StackBuf `{v}` used as a scalar"
        | some ⟨.gaddr ga, _⟩ => materialize ga
        | some ⟨.scalar o, _⟩ => return o
        | _ => fail s!"unbound variable `{v}`"
    | .add a b => do
        if let some x ← addIdentity a b then return ← expr n x
        let la ← expr n a
        let lb ← expr n b
        pureAdd la lb
    | .mul a b => do
        if let some x ← mulIdentity a b then return ← expr n x
        if let some ga ← gaddrOf e then
          if ga.base.isSome then return ← materialize ga
        let la ← expr n a
        let lb ← expr n b
        pureMul la lb
    | .fdiv a b => do
        let la ← expr n a
        let lb ← expr n b
        let q ← fresh
        emitAtom (.mul la q lb)
        return q
    | .call "const" _ => fail "const(...) asks for a compile-time integer"
    | .call "addr" args => do
        let ga ← stackAddr args
        materialize ga
    | .call "hint_log2_ceil" args => do
        let [a0, a1, a2] := args | fail "hint_log2_ceil takes three arguments"
        let nbits ← constIndex a1
        if 128 < nbits then fail s!"hint_log2_ceil reads at most 128 bits, got {nbits}"
        let floor ← constIndex a2
        let bits ← bitsDest n a0 nbits
        let dst ← fresh
        emitHint (.log2Ceil bits nbits floor dst)
        return dst
    | .call f args => do
        let some b := (← call n f args 1).head? | fail "internal: no return binding"
        bindingCell b
    | .heapBuf sz => do
        let arr ← fresh
        modify fun st => { st with heapSizes := (arr, sz) :: st.heapSizes }
        emitHint (.alloc arr sz)
        return arr
    | .heapBufDyn x => do
        let size ← expr n x
        let arr ← fresh
        emitHint (.allocDyn arr size)
        return arr
    | .stackBuf _ => fail "StackBuf(n) must be bound to a name"
    | .index arr idx => do
        if let some c ← frameCell arr idx then return c
        let (ptr, o2) ← heapAddr n arr idx
        let dst ← fresh
        loadVia dst ptr o2
        return dst
    | .sub .. | .div .. | .mod .. => fail "`-`, `//`, `%` are compile-time only"
    | .slice .. => fail "a slice is not a scalar"
    | .list _ => fail "a list literal must be bound to a name"
    | .listComp .. => fail "a list comprehension is only a keccak_cells argument"
termination_by structural n => n

/-- `b ** x`, a non-`GEN` base (`pow_expr`). -/
def powExpr : Nat → Expr → Expr → M V
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, b, x => do
    let some k ← tryConstIndex x | fail "`**` exponent must be a compile-time integer"
    if let some bc ← tryFieldConst b then return ← constCell (fieldPow bc k)
    if k = 0 then
      -- The base still runs: a call in it may assert or pop a witness.
      discard <| expr n b
      return ← constCell 1
    let base ← expr n b
    let hi := Nat.log2 k
    let mut acc := base
    for i in (List.range hi).reverse do
      acc ← pureMul acc acc
      if (k / 2 ^ i) % 2 = 1 then
        acc ← pureMul acc base
    return acc
termination_by structural n => n

/-- Evaluate `e` into `dst` (`expr_into`). -/
def exprInto : Nat → Expr → V → M Unit
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, e, dst => do
    if let some v ← tryFieldConst e then return ← emitAtom (.const dst v)
    match e with
    | .index arr idx => do
        match ← frameCell arr idx with
        | some c => copy c dst
        | none => do
            let (ptr, o2) ← heapAddr n arr idx
            loadVia dst ptr o2
    | .pow b x => do
        let v ← powExpr n b x
        copy v dst
    | .add a b => do
        if let some x ← addIdentity a b then return ← exprInto n x dst
        let la ← expr n a
        let lb ← expr n b
        emitAtom (.add dst la lb)
    | .mul a b => do
        if let some x ← mulIdentity a b then return ← exprInto n x dst
        let la ← expr n a
        let lb ← expr n b
        emitAtom (.mul dst la lb)
    | .call f args => do
        if (← origDef f).isSome then return ← callInto n f args [dst]
        let v ← expr n e
        copy v dst
    | _ => do
        let v ← expr n e
        copy v dst
termination_by structural n => n

/-- Address `arr[idx]` as a pointer and a `β` exponent (`heap_addr`). -/
def heapAddr : Nat → Expr → Expr → M (V × Nat)
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, arr, idx => heapAddrSpan n arr idx 1
termination_by structural n => n

/-- `heapAddr` of the first of `span` consecutive cells: an index that folds has the whole run
bounds-checked (`heap_addr_span`). -/
def heapAddrSpan : Nat → Expr → Expr → Nat → M (V × Nat)
  | 0, _, _, _ => fail "expansion fuel exhausted"
  | n + 1, arr, idx, span => do
    -- A buffer nothing binds is the error, whatever its index reads as.
    checkBound arr
    -- An integer index is rejected however it is spelled: the slice `buf[n:n + 1]` reads the same
    -- number as cell `n`. A constant array's element, `NAME[i]` as the whole index, is the field
    -- value it holds, and any other constant that is a g-power names its cell.
    let known ← eval evalFuel idx
    let arrays := (← ctx).arrays
    let element := match idx with
      | .index (.var v) _ => arrays.any (·.1 == v)
      | _ => false
    let plainInt := (match known.int with
      | some k => k != 1
      | none => false) && !element
    if plainInt || known.addr.isNone then
      if let some c := known.field then
        if known.diverging.isNone && !plainInt then
          if let some k := smallGpow c then return ← heapBase n arr k span
        fail "heap index is a plain integer or a constant that is no g-power: write `buf[GEN ** k]`"
    match known.addr with
    | some ⟨none, exp, _⟩ => return ← heapBase n arr exp span
    | some ⟨some ib, exp, _⟩ => do
        if let some ga ← gaddrOf arr then
          if let (some ab, some total) := (ga.base, chk (ga.exp + exp)) then
            if total ≤ foldMax then
              -- an `addr` base is the compiler's frame pointer at the run's offset: the run's `addr`
              let ab ← match (← get).addrRuns.find? (·.1 == ab) with
                | some (_, cells) => do
                    let q ← fresh
                    emitFrameAddr q cells
                    pure q
                | none => pure ab
              let ptr ← pureMul ab ib
              return (ptr, total)
    | none => pure ()
    arrayPtr n arr idx
termination_by structural n => n

/-- Address `arr·g^extra`, the first of `span` cells bounds-checked together (`heap_base`). -/
def heapBase : Nat → Expr → Nat → Nat → M (V × Nat)
  | 0, _, _, _ => fail "expansion fuel exhausted"
  | n + 1, arr, extra, span => do
    checkHeapBound arr extra span
    if let some ga ← gaddrOf arr then
      if let (some base, some exp) := (ga.base, chk (ga.exp + extra)) then
        if exp ≤ foldMax then
          -- an `addr` pointer this scope materialized is read through that value
          if (← get).addrRuns.any (·.1 == base) then
            if let some m := (← matsOf base).find? (·.exp == ga.exp) then return (m.out, extra)
          return (base, exp)
    let a ← expr n arr
    if extra = 0 then return (a, 0)
    let k ← constCell (gpowE extra)
    return (← pureMul a k, 0)
termination_by structural n => n

/-- A runtime heap index, a constant g-power factor folded into `β` (`array_ptr`). -/
def arrayPtr : Nat → Expr → Expr → M (V × Nat)
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, arr, idx => do
    if let .mul a b := idx then
      if let some k ← constGpow a then
        let la ← expr n arr
        let lr ← expr n b
        return (← pureMul la lr, k)
      if let some k ← constGpow b then
        let la ← expr n arr
        let lr ← expr n a
        return (← pureMul la lr, k)
    let la ← expr n arr
    let li ← expr n idx
    return (← pureMul la li, 0)
termination_by structural n => n

/-- The run of cells `e` names (`cell_run`). -/
def cellRun : Nat → Expr → M CellRun
  | 0, _ => fail "expansion fuel exhausted"
  | n + 1, e => do
    match e with
    | .var _ => do
        checkBound e
        match ← stackOf e with
        | some cells => return .stack cells
        | none => fail "only a StackBuf names a run of cells unsliced"
    | .slice arr lo hi => do
        match ← tryConstIndex lo, ← tryConstIndex hi with
        | some l, some h => do
            if h ≤ l then fail s!"empty slice {l}:{h}"
            let len := h - l
            match ← stackOf arr with
            | some cells => do
                if cells.length < h then fail s!"slice {l}:{h} out of bounds (StackBuf size {cells.length})"
                return .stack ((cells.drop l).take len)
            | none => do
                let (ptr, lo') ← heapBase n arr l len
                return .heap ptr lo' len
        | _, _ => do
            if (← stackOf arr).isSome then fail "a StackBuf slice needs compile-time bounds"
            let some k := plusK lo hi | fail "a runtime slice must be `buf[i:i + k]`"
            if u32Bound ≤ k then fail s!"slice length {k} does not fit in u32"
            if k = 0 then fail "a runtime slice of length 0 names no cell"
            let (ptr, lo') ← heapAddrSpan n arr lo k
            return .heap ptr lo' k
    | _ => fail "expected a StackBuf, a StackBuf slice, or a HeapBuf slice"
termination_by structural n => n

/-- A computed-advice bit buffer (`bits_dest`). -/
def bitsDest : Nat → Expr → Nat → M Dest
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, e, nbits => do
    match ← stackOf e with
    | some cells => do
        if cells.length < nbits then fail s!"needs {nbits} cells, its StackBuf destination has {cells.length}"
        return .stack (cells.take nbits)
    | none => do
        checkHeapBound e 0 nbits
        return .heap (← expr n e) 0 nbits
termination_by structural n => n

/-- A call, one binding per returned value (`call`): a real call's return cells are allocated
here, a `StackBuf` return a fresh run; an inlined call binds as `tryInline` decides. -/
def call : Nat → String → List Expr → Nat → M (List Binding)
  | 0, _, _, _ => fail "expansion fuel exhausted"
  | n + 1, callee, args, nRet => do
    if callee == "keccak" || callee == "keccak_cells" then
      fail s!"{callee} is a statement: it returns nothing"
    checkReturns callee nRet
    if let some binds ← tryInline n callee args none then return binds
    let d ← origDef callee
    let mut physical := #[]
    let mut binds := #[]
    for i in List.range nRet do
      match (d.bind (·.returnShapes[i]?)).getD .scalar with
      | .scalar => do
          let dst ← fresh
          physical := physical.push dst
          binds := binds.push (Binding.scalar dst)
      | .stackBuf size => do
          if size = 0 then fail "a returned StackBuf must not be empty"
          let run ← freshRun size
          physical := physical ++ run.toArray
          binds := binds.push (Binding.stack run)
    lowerCall n callee args none physical.toList
    return binds.toList
termination_by structural n => n

/-- Evaluate a call into `dsts` (`call_into`). -/
def callInto : Nat → String → List Expr → List V → M Unit
  | 0, _, _, _ => fail "expansion fuel exhausted"
  | n + 1, callee, args, dsts => do
    if callee == "keccak" || callee == "keccak_cells" then
      fail s!"{callee} is a statement, not a value-returning call"
    checkReturns callee dsts.length
    if (← tryInline n callee args (some dsts)).isNone then
      if let some d ← origDef callee then
        if d.returnShapes.any (· != .scalar) then
          fail "a normal function's multi-cell StackBuf return needs a `let` binding"
      lowerCall n callee args none dsts
termination_by structural n => n

/-- A real call (`lower_call`), conditional on `cond ≠ 0` when given. -/
def lowerCall : Nat → String → List Expr → Option V → List V → M Unit
  | 0, _, _, _, _ => fail "expansion fuel exhausted"
  | n + 1, callee0, args0, cond, dsts => do
    match (← calleeDef callee0).map (·.params.length) with
    | some want => if want != args0.length then fail s!"`{callee0}` takes {want} arguments, got {args0.length}"
    | none => fail s!"no function named `{callee0}`"
    let (callee, args) ← specialize callee0 args0
    let shapes : List Shape := match ← calleeDef callee with
      | some f => f.params.map Param.shape
      | none => args.map fun _ => Shape.scalar
    let mut cells := #[]
    for (i, a) in (List.range args.length).zip args do
      match shapes[i]?.getD Shape.scalar with
      | Shape.stackBuf k => do
          checkBound a
          let some run ← stackOf a | fail s!"`{callee}` parameter {i} is a StackBuf({k}); pass one"
          if run.length != k then fail s!"`{callee}` parameter {i} is a StackBuf({k}), got a StackBuf({run.length})"
          cells := cells ++ run.toArray
      | Shape.scalar => cells := cells.push (← expr n a)
    match cond with
    | some x => emit (.callIf x callee cells.toList)
    | none => emit (.call callee cells.toList dsts)
termination_by structural n => n

/-- Expand an `@inline` call in this frame (`try_inline`), one binding per returned value: with
`into`, each value lands in its cell and binds as it; without, each binds as a `let` would,
taking a cell only if it needs one. `none` for another callee. -/
def tryInline : Nat → String → List Expr → Option (List V) → M (Option (List Binding))
  | 0, _, _, _ => fail "expansion fuel exhausted"
  | n + 1, callee, args, into => do
    let some def_ := (← origDef callee).filter (·.inline) | return none
    let substs ← match ← constSubsts def_ args with
      | .ok s => pure s
      | .error _ => fail s!"`@inline {callee}`: bad arity or unresolved Const argument"
    let some (body, ret) := splitTailReturn (substBody def_.body substs)
      | fail s!"`@inline {callee}` requires one tail `return`, with no nested returns or mul_range loops"
    if (← get).inlineCalls.contains callee then
      fail s!"recursive @inline expansion is not supported: {callee}"
    let mut binds := #[]
    for ((p, a), i) in (def_.params.zip args).zipIdx do
      if p.kind == .const then continue
      -- A declared run is checked as a real call checks it (`lowerCall`).
      if let .runtime (.stackBuf k) := p.kind then
        checkBound a
        match ← stackOf a with
        | some run =>
            if run.length != k then
              fail s!"`{callee}` parameter {i} is a StackBuf({k}), got a StackBuf({run.length})"
        | none => fail s!"`{callee}` parameter {i} is a StackBuf({k}); pass one"
      match ← aliasOf a with
      | some b => binds := binds.push (p.name, b)
      | none =>
          match ← tryFieldConst a with
          | some c => binds := binds.push (p.name, Binding.fconst c)
          | none => binds := binds.push (p.name, Binding.scalar (← expr n a))
    let saved := (← get).names
    modify fun st => { st with names := [] }
    for (p, b) in binds do
      checkNotReserved p
      modify fun st => { st with names := (p, ⟨b, none⟩) :: st.names.filter (·.1 != p) }
    modify fun st => { st with inlineCalls := callee :: st.inlineCalls }
    let site ← fresh
    let bound ← withSeg (.i callee site.tag) do
      stmts n body
      -- The tail return, at its statement's position, binds the values in the caller and falls
      -- through.
      withSeg (.s body.length) do
        match into with
        | none => ret.mapM fun e => do letBinding n e (← eval evalFuel e)
        | some dsts => do
            returnInto n ret dsts
            return dsts.map .scalar
    modify fun st => { st with names := saved, inlineCalls := st.inlineCalls.drop 1 }
    return some bound
termination_by structural n => n

/-- An inlined `return` into the cells `dsts` (`return_into`): a computed value is lowered into
its cell, a run or pointer is copied in after the rest. -/
def returnInto : Nat → List Expr → List V → M Unit
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, es, dsts => do
    let mut aliased := #[]
    for (e, d) in es.zip dsts do
      match ← aliasOf e with
      | some b => aliased := aliased.push (b, d)
      | none => exprInto n e d
    for (b, d) in aliased do
      let c ← bindingCell b
      if c != d then copy c d
termination_by structural n => n

/-- What `name = e` binds `name` to, `known` being `e`'s reading (`let_binding`): an alias or a
constant takes no instruction, a user call binds as its returns do, and anything else is the cell
`e` lowers into. -/
def letBinding : Nat → Expr → Known → M Binding
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, e, known => do
    if let some b ← aliasOf e then return b
    if let some c := known.field then return .fconst c
    if let some k := known.int then return .fconst (litField k)
    if let .call f args := e then
      if (← origDef f).isSome then
        let some b := (← call n f args 1).head? | fail "internal: no return binding"
        return b
    return .scalar (← expr n e)
termination_by structural n => n

/-- `return` (`lower_return`). -/
def lowerReturn : Nat → List Expr → M Unit
  | 0, _ => fail "expansion fuel exhausted"
  | n + 1, es => do
    let c ← ctx
    if c.isMain then return
    if es.length != c.returnShapes.length then
      fail s!"function returns {es.length} values here, but its ABI declares {c.returnShapes.length}"
    let rets ← freshRun (c.returnShapes.map Shape.cells).sum
    let mut pos := 0
    for (e, shape) in es.zip c.returnShapes do
      match shape with
      | .scalar => exprInto n e rets[pos]!
      | .stackBuf size => do
          let some cells ← stackOf e | fail s!"expected a StackBuf({size}) return"
          if cells.length != size then fail s!"returned StackBuf has size {cells.length}, expected {size}"
          for k in List.range size do
            copy cells[k]! rets[pos + k]!
      pos := pos + shape.cells
    emit (.ret rets)
termination_by structural n => n

/-- A branch body, its bindings and its padding run local (`branch`, `scoped`). -/
def branch : Nat → Seg → List Source.Stmt → M (List NStmt)
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, seg, body => do
    let saved := (← get).names
    let pad := (← get).keccakPad
    let (consts, mats) := ((← get).consts, (← get).mats)
    let ((), _, blk) ← capture <| withSeg seg do
      stmts n body
      if (← get).pending then anchor
    modify fun st => { st with names := saved, keccakPad := pad, consts, mats }
    return blk
termination_by structural n => n

/-- `if` (`lower_if`). -/
def lowerIf : Nat → Bool → Expr → Expr → List Source.Stmt → List Source.Stmt → Bool → M Unit
  | 0, _, _, _, _, _, _ => fail "expansion fuel exhausted"
  | n + 1, eq, lhs, rhs, thn, els, forceConst => do
    let a ← eval evalFuel lhs
    let b ← eval evalFuel rhs
    if let (some ai, some bi) := (a.int, b.int) then
      if !forceConst then
        for k in [a, b] do
          if let some (i, _) := k.diverging then
            fail s!"a side reads as the integer {i} where a condition folds and as another field element where a value is wanted: write `if const(...)`"
      let taken := (ai == bi) == eq
      return ← withSeg (if taken then .t else .e) (stmts n (if taken then thn else els))
    if forceConst then
      if let (some fa, some fb) := (a.field, b.field) then
        let taken := (fa == fb) == eq
        return ← withSeg (if taken then .t else .e) (stmts n (if taken then thn else els))
      fail "`if const(...)` asks for a compile-time decision, but this condition is not one"
    let x ← if (← tryLit rhs) == some 0 then expr n lhs
      else if (← tryLit lhs) == some 0 then expr n rhs
      else do
        let la ← expr n lhs
        let lb ← expr n rhs
        pureAdd la lb
    let (zSeg, zBlk, nSeg, nBlk) := if eq then (Seg.t, thn, Seg.e, els) else (Seg.e, els, Seg.t, thn)
    let z ← branch n zSeg zBlk
    let nz ← if nBlk.isEmpty then pure [] else branch n nSeg nBlk
    emit (.ite x z nz)
termination_by structural n => n

/-- `assert a != b` (`lower_assert_ne`). -/
def lowerAssertNe : Nat → Expr → Expr → M Unit
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, a, b => do
    if let (.lit x, .lit y) := (a, b) then
      if x == y then fail s!"assert a != b: sides are the compile-time-equal literal {x}"
      return
    let la ← expr n a
    let lb ← expr n b
    let x ← pureAdd la lb
    let inv ← fresh
    emitHint (.inverse x inv)
    let p ← fresh
    emitAtom (.assertNe x inv p)
termination_by structural n => n

/-- `assert log e < bound` (`lower_assert_lt`). -/
def lowerAssertLt : Nat → Expr → LtBound → M Unit
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, e, bound => do
    let kcell ← match bound with
      | .const k => do
          if k < 1 then fail "range-check bound GEN ** 0 names the empty set"
          if 2 ^ maxLogMem < k then
            fail s!"range-check bound GEN ** {k} exceeds 2^{maxLogMem} (the largest memory size)"
          constCell (gpowE (k - 1))
      | .runtime b => do
          if (← tryFieldConst b).isSome then
            fail "a compile-time range-check bound must be written as `log GEN ** k` or an integer"
          match ← gaddrOf b with
          | some ⟨some c, j + 1, none⟩ => materialize ⟨some c, j, none⟩
          | _ => do
              let bcell ← expr n b
              let inv ← constCell (ofK gInv)
              let c ← fresh
              emitAtom (.mul c bcell inv)
              pure c
    let x ← expr n e
    let y ← fresh
    let t1 ← fresh
    let t2 ← fresh
    emitAtom (.rangeCheck x y t1 t2 kcell)
termination_by structural n => n

/-- `match` (`lower_match`). -/
def lowerMatch : Nat → List Expr → Expr → List Expr → M Unit
  | 0, _, _, _ => fail "expansion fuel exhausted"
  | n + 1, targets, x, arms => do
    for arm in arms do
      if let .call f _ := arm then
        if let some d ← origDef f then
          if !d.inline && d.returnShapes.any (· != .scalar) then
            fail "a normal function's StackBuf return cannot cross a match join; bind it with `let`"
    let isInlineArm : Expr → M Bool := fun
      | .call f _ => return (← origDef f).any (·.inline)
      | _ => return false
    -- A fused dispatch needs an entry for every arm: a call of a source function that is not
    -- `@inline`, a builtin arm having none (`lower_match`).
    let allCalls ← arms.allM fun a => do
      match a with
      | .call f _ => return (← origDef f).any (!·.inline)
      | _ => return false
    if allCalls && !arms.isEmpty then
      let specialized ← arms.mapM fun a => do
        match a with
        | .call f cargs => specialize f cargs
        | _ => fail "internal: a call arm"
      let rt0 := specialized.head!.2
      if specialized.all (·.2 == rt0) then
        return ← lowerDispatchedCall n targets x (specialized.map (·.1)) rt0
    -- A chained `match` is entered from the previous one's arms: its scrutinee is the free
    -- cell the chain named, and nothing is set above its arms (`lower_match`).
    let (chainNext, chainIn) := ((← get).chainNext, (← get).chainIn)
    modify fun st => { st with chainNext := none, chainIn := none }
    let xo ← match chainIn with
      | some c => pure c
      | none => expr n x
    let (rcells, binds) ← retTargets targets
    -- Arms that are all `@inline` calls: the padding run and a two-to-one hash's closing lane are
    -- set once above the dispatch (`lower_match`), unless the match is entered.
    if chainIn.isNone && (← arms.allM isInlineArm) then
      discard keccakPadRun
      discard <| constCell twoToOneClose
    let mut blocks := #[]
    for (j, arm) in (List.range arms.length).zip arms do
      let saved := (← get).names
      let pad := (← get).keccakPad
      let (consts, mats) := ((← get).consts, (← get).mats)
      let ((), _, blk) ← capture do
        withSeg (.a j) do
          match rcells with
          | [rc] => exprInto n arm rc
          | _ => do
              let .call f cargs := arm | fail "a multi-target match arm must be a function call"
              callInto n f cargs rcells
          if (← get).pending then anchor
      modify fun st => { st with names := saved, keccakPad := pad, consts, mats }
      blocks := blocks.push blk
    emit (.match_ xo blocks.toList)
    -- Chained: every arm ends in the next match's dispatch (`lower_match_dispatch`).
    modify fun st => { st with chainIn := chainNext }
    bindTargets binds
termination_by structural n => n

/-- A fused `match` of calls (`lower_dispatched_call`). -/
def lowerDispatchedCall : Nat → List Expr → Expr → List String → List Expr → M Unit
  | 0, _, _, _, _ => fail "expansion fuel exhausted"
  | n + 1, targets, x, callees, rtArgs => do
    let defs ← callees.filterMapM calleeDef
    if let some shared := defs.head? then
      for d in defs do
        if d.params.map (·.shape) != shared.params.map (·.shape) then
          fail s!"`{d.name}` does not take the same parameter shapes as the other arms of this dispatch"
      if shared.params.any (·.shape != .scalar) then
        fail "a `match` arm cannot pass a `StackBuf` parameter"
    for d in defs do
      if d.params.length != rtArgs.length then
        fail s!"`{d.name}` takes {d.params.length} arguments, dispatched call passes {rtArgs.length}"
      if d.returnShapes.length != targets.length then
        fail s!"`{d.name}` returns {d.returnShapes.length} values, dispatched call binds {targets.length}"
      if d.returnShapes.any (· != .scalar) then
        fail s!"`{d.name}`: a multi-cell StackBuf return cannot cross a dispatched join"
    let (rcells, binds) ← retTargets targets
    -- The selector runs first, as in an unfused `match`.
    let xo ← expr n x
    let argCells ← rtArgs.mapM (expr n)
    emit (.dispatch xo callees argCells rcells)
    bindTargets binds
termination_by structural n => n

/-- `for var in mul_range(GEN ** lo, hi)`, lifted to `__loopN_f` (`lower_for`). -/
def lowerFor : Nat → Nat → String → Nat → ForBound → List Source.Stmt → M Unit
  | 0, _, _, _, _, _ => fail "expansion fuel exhausted"
  | n + 1, line, var, lo, hi, body => do
    let id := (← get).loopCtr
    modify fun st => { st with loopCtr := st.loopCtr + 1 }
    let loopName := s!"__loop{id}_{(← get).ctx.fnName}"
    let boundVar := s!"{loopName}__bound"
    let (exit, entryBound) := match hi with
      | .const h => (Expr.gpow h, Expr.gpow h)
      | .runtime e => (Expr.var boundVar, e)
    let (refs, bound) := Source.Stmt.freeVarsList false body ([], [var])
    -- The same, leaving out the blocks literals say never run: a binding in one hides nothing, so
    -- a name the body reads where it runs, and binds only where it does not, is the enclosing one.
    let (liveRefs, liveBound) := Source.Stmt.freeVarsList true body ([], [var])
    let readsOuter : String → Bool := fun r => liveRefs.contains r && !liveBound.contains r
    let shadowed := Source.Stmt.bindsList false body
    let own := Source.Stmt.bindsList true body
    -- A captured `StackBuf` becomes a `StackBuf(n)` parameter, which each iteration's
    -- self-call copies on, cell by cell.
    let mut captures : Array (String × Shape) := #[]
    for r in refs do
      if bound.contains r && !readsOuter r then continue
      if let some cells ← stackOfName r then
        if !shadowed.contains r || (readsOuter r && !own.contains r) then
          if !captures.any (·.1 == r) then captures := captures.push (r, .stackBuf cells.length)
          continue
      match ← lookup r with
      | some ⟨.scalar _, _⟩ | some ⟨.gaddr _, _⟩ | some ⟨.fconst _, _⟩ =>
          if !captures.any (·.1 == r) then captures := captures.push (r, .scalar)
      | _ => pure ()
    let runtime := match hi with | .runtime _ => true | .const _ => false
    let params := [(var, Shape.scalar)] ++ (if runtime then [(boundVar, Shape.scalar)] else []) ++
      captures.toList
    let capArgs : Expr → Expr → List Expr := fun first b =>
      [first] ++ (if runtime then [b] else []) ++ captures.toList.map (.var ·.1)
    let nextVar := s!"{loopName}__next"
    let loopBody := body ++ [
      .mk line (.let_ nextVar (.mul (.var var) .gen)),
      .mk line (.callIfNe (.var nextVar) exit loopName (capArgs (.var nextVar) (.var boundVar))),
      .mk line (.ret [])]
    let helper : Func := { name := loopName, params := params.map fun q => ⟨q.1, .runtime q.2⟩,
                           returnShapes := [], body := loopBody, inline := false }
    modify fun st => { st with queue := st.queue.push helper }
    match hi with
    | .const h =>
        if lo != h then
          discard <| call n loopName (capArgs (.gpow lo) (.gpow h)) 0
    | .runtime _ =>
        stmtKind n line (.callIfNe (.gpow lo) entryBound loopName (capArgs (.gpow lo) entryBound))
termination_by structural n => n

/-- The most bits an exponent hint (`hint_decompose_bits_exponent`,
`hint_decompose_digits_exponent`) takes, which bounds the prover's search (`MAX_EXPONENT_BITS`,
`lower/builtins.rs`). -/
def maxExponentBits : Nat := 40

/-- The Keccak builtins, `assert_in_k` and the hints (`lower_builtin`); `false` for another
callee. -/
def lowerBuiltin : Nat → String → List Expr → M Bool
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, f, args => do
    match f with
    | "hint_decompose_bits" | "hint_decompose_bits_exponent" => do
        let plain := f == "hint_decompose_bits"
        if args.length != 3 then
          fail s!"{f} takes `(bits, value, nbits)`, got {args.length} arguments"
        let nbits ← constIndex args[2]!
        if !plain && maxExponentBits < nbits then
          fail s!"{f} writes at most {maxExponentBits} bits, got {nbits}"
        let bits ← bitsDest n args[0]! nbits
        let value ← expr n args[1]!
        if plain then
          if 192 < nbits then fail s!"{f} reads {nbits} bits of a 192-bit word"
          emitHint (.bits value 0 nbits bits)
        else
          emitHint (.bitsExp value nbits bits)
        return true
    | "hint_windows_exponent" => do
        if !(args.length == 5 || args.length == 6) then
          fail s!"{f} takes `(dest, value, start, width, count[, at])`, got {args.length} arguments"
        let start ← constIndex args[2]!
        let width ← constIndex args[3]!
        let count ← constIndex args[4]!
        if !(1 ≤ width && width ≤ 16) || 192 < start + width * count then
          fail s!"{f}: windows of 1..=16 bits inside a 192-bit word"
        let skip ← match args[5]? with
          | some a => constIndex a
          | none => pure 0
        let dest ← bitsDest n args[0]! (skip + count)
        let value ← expr n args[1]!
        let dest : Dest := match dest with
          | .stack cells => .stack (cells.drop skip)
          | .heap p off len => .heap p (off + skip) (len - skip)
        emitHint (.windowsExp value start width count dest)
        return true
    | "hint_decompose_digits_exponent" => do
        let [a0, a1, a2, a3, a4, a5] := args
          | fail s!"{f} takes `(dest, value, nbits, ndigits, digit_bits, start)`, got {args.length} arguments"
        let nbits ← constIndex a2
        let ndigits ← constIndex a3
        let digitBits ← constIndex a4
        if maxExponentBits < nbits || !(1 ≤ digitBits && digitBits ≤ 16) then
          fail s!"{f}: nbits <= {maxExponentBits} and 1 <= digit_bits <= 16"
        let dst ← bitsDest n a0 ndigits
        let value ← expr n a1
        -- An integer start is a bit offset, refused past `u32` (`constIndex`); only a start with no
        -- integer reading is a runtime g-power.
        let (start, startCell) ← match ← tryConstInt a5 with
          | some _ => pure (← constIndex a5, none)
          | none => do pure (0, some (← expr n a5))
        emitHint (.digitsExp value nbits ndigits digitBits start startCell dst)
        return true
    | "assert_gpow" => do
        -- One `DEREF` through `x` into a fresh touch cell: `x = g^e` with `e < 2^h`.
        let [a0] := args | fail "assert_gpow(x) takes one scalar cell"
        let x ← expr n a0
        let t ← fresh
        emitAtom (.touch t x)
        return true
    | "keccak" => do
        lowerKeccak n args
        return true
    | "keccak_cells" => do
        lowerKeccakCells n args
        return true
    | "keccak_row" => do
        lowerKeccakRow n args
        return true
    | "assert_in_k" => do
        let [a0, a1] := args | fail "assert_in_k(a, b) takes two scalar cells"
        let a ← expr n a0
        let b ← expr n a1
        emitAtom (.assertInK a b)
        return true
    | "hint_limbs" => do
        let [d, v] := args | fail "hint_limbs takes two arguments, `(dest, value)`"
        checkBound d
        let some cells ← stackOf d | fail "hint_limbs writes frame cells: its destination must be a StackBuf"
        if !(1 ≤ cells.length && cells.length ≤ 3) then
          fail "hint_limbs destination must have 1..=3 cells"
        let value ← expr n v
        emitHint (.limbs value cells)
        return true
    | _ => return false
termination_by structural n => n

/-- `N` message cells of a `keccak` operand (`keccak_words`): a list literal of `N` words (a
literal `0` a known zero), or a run of `N` cells, a heap run bridged through fresh values, one
`DEREF` each. -/
def keccakWords : Nat → Nat → Expr → M (List SpongeCell)
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, N, e => do
    if let .list ws := e then
      if ws.length != N then
        fail s!"a keccak operand written as a list needs exactly {N} words, got {ws.length}"
      return ← ws.mapM fun w => do
        if (← tryConstInt w) == some 0 then return SpongeCell.zero
        return .cell (← expr n w)
    match ← cellRun n e with
    | .stack cells =>
        if cells.length == N then return cells.map .cell
        fail s!"this keccak operand spans exactly {N} cells"
    | .heap ptr lo len => do
        if len != N then fail s!"this keccak operand spans exactly {N} cells"
        let t ← freshRun N
        for (d, k) in t.zipIdx do loadVia d ptr (lo + k)
        return t.map .cell
termination_by structural n => n

/-- Where a `keccak` writes (`keccak_out`): a stack run in place, else fresh values for a heap run,
copied there afterwards; the run is a state's thirteen cells (`state`), or one or two of the
digest's. -/
def keccakOut : Nat → Expr → Bool → M KeccakOut
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, e, state => do
    let want := fun (len : Nat) => if state then len == stateCells else len == 1 || len == 2
    let out ← match ← cellRun n e with
      | .stack cells =>
          if want cells.length then pure (some (KeccakOut.mk cells none)) else pure none
      | .heap ptr lo len =>
          if want len then pure (some ⟨← freshRun len, some (ptr, lo)⟩) else pure none
    let some out := out
      | if state then
          fail s!"a keccak state is written to a {stateCells}-cell run"
        else fail "a keccak destination is a 2-cell run (the digest) or a 1-cell run (its first cell)"
    return out
termination_by structural n => n

/-- The values holding cells `from` to `12` of the state `e` (`state_run`): a thirteen-cell stack
run's in place, a thirteen-cell heap run's, or those of the thirteen-cell heap run a scalar points
to, through fresh values, one `DEREF` a cell. -/
def stateRun : Nat → Expr → Nat → M (List V)
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, e, from_ => do
    let msg := s!"a keccak state is a {stateCells}-cell run, or a pointer to one"
    let run ← match e with
      | .slice .. => cellRun n e
      | .list _ | .listComp .. => fail msg
      | .var _ => do
          if (← stackOf e).isSome then cellRun n e
          else cellRun n (.slice e (.lit 0) (.lit stateCells))
      | pointer => cellRun n (.slice pointer (.lit 0) (.lit stateCells))
    match run with
    | .stack cs => if cs.length == stateCells then return cs.drop from_ else fail msg
    | .heap ptr lo len =>
        if len == stateCells then do
          let t ← freshRun (stateCells - from_)
          for (d, k) in t.zipIdx do loadVia d ptr (lo + from_ + k)
          return t
        else fail msg
termination_by structural n => n

/-- `keccak(a, b, out, tail=, len=, state=)` (`lower_keccak`): the Keccak-256 of the first `len`
bytes of `a ‖ b ‖ tail`; with `state=`, the overwrite duplex step: the eight message cells are
lanes `0` to `15`, lanes `16` to `24` the state's (its cells `8` to `12`), and the thirteen-cell
`out` takes the new state, its rate in the even layout. -/
def lowerKeccak : Nat → List Expr → M Unit
  | 0, _ => fail "expansion fuel exhausted"
  | n + 1, args => do
    let kwargs ← keccakKwargs args "keccak" ["a", "b", "out"]
      ["tail", "len", "state"]
    let a ← keccakWords n 2 (args.getD 0 default)
    let b ← keccakWords n 2 (args.getD 1 default)
    let mut cells := a ++ b
    if let some tail := kwGet kwargs "tail" then
      cells := cells ++ (← keccakWords n 4 tail)
    if let some st := kwGet kwargs "state" then
      if (kwGet kwargs "len").isSome then
        fail "keccak state= is a duplex step: it takes no len="
      -- The state's cells 8 to 12: `b8`, then the capacity.
      let kept ← stateRun n st (blockCells - 1)
      cells := cells ++ List.replicate (blockCells - 1 - cells.length) SpongeCell.zero ++
        [.cell (kept.getD 0 default)]
      let out ← keccakOut n (args.getD 2 default) true
      let (m, tail, b8) ← blockOperands cells
      let zero ← zeroSlot
      emitKeccak (m ++ tail ++ [b8] ++ kept.drop 1 ++ zero ++ zero) out.state
        (← keccakFlagsOf { state := true })
      keccakFinish out
      return
    let len ← keccakLen kwargs cells.length
    let out ← keccakOut n (args.getD 2 default) false
    emitKeccakMessage cells (some len) none out
    keccakFinish out
termination_by structural n => n

/-- `keccak_cells(cells, out, state=, len=, final=)` (`lower_keccak_cells`): the
Keccak-256 of the first `len` bytes the cells hold, 136 bytes a `KECCAK`, each block after the
first added to the state the block before it wrote; `state=`, a thirteen-cell run whose rate is in
the even layout or a pointer to one, continues a hash at a block boundary; `final=0` absorbs the
cells zero-extended to whole blocks, unpadded, and writes the state into the thirteen-cell `out`,
its rate in the even layout. -/
def lowerKeccakCells : Nat → List Expr → M Unit
  | 0, _ => fail "expansion fuel exhausted"
  | n + 1, args => do
    let kwargs ← keccakKwargs args "keccak_cells" ["cells", "out"]
      ["state", "len", "final"]
    let list ← match args.getD 0 default with
      | .listComp body var lo hi => do
          let some l ← tryConstInt lo
            | fail "a list comprehension's bounds must be compile-time integers"
          let some h ← tryConstInt hi
            | fail "a list comprehension's bounds must be compile-time integers"
          if h - l > 2 ^ 20 then fail "a list comprehension expands to at most 2^20 words"
          pure (Expr.list ((List.range' l (h - l)).map fun i => body.subst var (.lit i)))
      | e => pure e
    let cells : List SpongeCell ← match list with
      | .list ws => ws.mapM fun w => do
          if (← tryConstInt w) == some 0 then return SpongeCell.zero
          return .cell (← expr n w)
      | e => do
          match ← cellRun n e with
          | .stack cs => pure (cs.map .cell)
          | .heap ptr lo len => do
              let t ← freshRun len
              for (d, k) in t.zipIdx do loadVia d ptr (lo + k)
              pure (t.map .cell)
    if cells.isEmpty then fail "keccak_cells hashes at least one cell"
    let isFinal ← match kwGet kwargs "final" with
      | some e => do
          let some k ← tryConstInt e | fail "keccak `final` must be a compile-time integer"
          pure (k != 0)
      | none => pure true
    let finalLen ← if isFinal then some <$> keccakLen kwargs cells.length else do
      if (kwGet kwargs "len").isSome then
        fail "keccak_cells final=0 absorbs whole cells: it takes no len="
      pure none
    let state ← match kwGet kwargs "state" with
      | none => pure none
      | some st => some <$> stateRun n st 0
    let out ← keccakOut n (args.getD 1 default) (!isFinal)
    emitKeccakMessage cells finalLen state out
    keccakFinish out
termination_by structural n => n

/-- A `keccak_row` value slot's two consecutive values (`value_slot`): a run of two in place (a heap
run through fresh values, one `DEREF` each), a list of two words as `spongeRun` gathers them (`[0, 0]`
the shared zero run, `[1, 0]` the padding run), and the shared zero run when omitted. -/
def valueSlot : Nat → Option Expr → M (List V)
  | 0, _ => fail "expansion fuel exhausted"
  | _ + 1, none => zeroSlot
  | n + 1, some e => do
    if let .list ws := e then
      if ws.length != 2 then
        fail s!"a keccak_row value slot is 2 cells, got {ws.length} words"
      let cells ← ws.mapM fun w => do
        match ← tryFieldConst w with
        | some v => return if v == 0 then SpongeCell.zero else .const v
        | none => return .cell (← expr n w)
      return ← spongeRun cells
    match ← cellRun n e with
    | .stack cs =>
        if cs.length == 2 then return cs
        fail "a keccak_row value slot is a run of 2 cells or a list of 2 words"
    | .heap ptr lo len => do
        if len != 2 then fail "a keccak_row value slot is a run of 2 cells or a list of 2 words"
        let t ← freshRun 2
        for (d, k) in t.zipIdx do loadVia d ptr (lo + k)
        return t
termination_by structural n => n

/-- The message cells that hold only value bytes under `val` (`VALUE_CELLS`), an even row's cell `c`
being input bytes `16c` to `16c + 16`. -/
def valueCells : List Nat :=
  let lo := (LeanVM.Protocol.Verifier.valueAt 0 + 15) / 16
  (List.range ((LeanVM.Protocol.Verifier.valueAt 1 + LeanVM.Semantics.keccakValueBytes) / 16)).drop lo

/-- `keccak_row(cells, out, cap=, x0=, x1=, <flags>)` (`lower_keccak_row`): one `KECCAK` atom with
every operand named and no padding: the nine message cells (a list, a literal `0` the shared zero
cell, or a run), the stack run `out` its flags write (`keccakOutCount`: thirteen, two or three
cells), `cap=` the four capacity cells, a run (the shared zero run by default, a heap run through
fresh values), `x0=` and `x1=` the value slots (`valueSlot`), and the flags: `odd`, `out_odd`,
`val`, `state`, `two` (`0` or `1`) and `place=o`, a placed write at the even byte `o < 16`. The
value slots are given only under `val`; under it the message cells `3` and `4` (`valueCells`),
wholly value bytes, are each a literal `0` or a frame cell a literal `0` was stored into. -/
def lowerKeccakRow : Nat → List Expr → M Unit
  | 0, _ => fail "expansion fuel exhausted"
  | n + 1, args => do
    let bitKeys := ["odd", "out_odd", "val", "state", "two"]
    let kwargs ← keccakKwargs args "keccak_row" ["cells", "out"] (["cap", "x0", "x1", "place"] ++ bitKeys)
    let bit (key : String) : M Bool := return (← keccakFlag kwargs key 1) == 1
    let place : Option (Fin 8) ← match kwGet kwargs "place" with
      | none => pure none
      | some _ => do
          let o ← keccakFlag kwargs "place" 255
          if o % 2 != 0 || 16 ≤ o then
            fail "keccak flags are not a valid combination (`KeccakFlagBits.valid`)"
          pure (some ⟨o / 2 % 8, Nat.mod_lt _ (by decide)⟩)
    let bits : LeanVM.Semantics.KeccakFlagBits := {
      odd := ← bit "odd", outOdd := ← bit "out_odd", val := ← bit "val",
      state := ← bit "state", two := ← bit "two", place := place }
    let flags ← keccakFlagsOf bits
    let cells : List SpongeCell ← match args.getD 0 default with
      | .list ws => ws.zipIdx.mapM fun (w, i) => do
          if (← tryConstInt w) == some 0 then return SpongeCell.zero
          -- a constant tail word: the compiler copies its pooled cell into the run, and its copy pass
          -- (`opt.rs`, Retarget) moves the constant into the run's cell at its first such copy
          if 4 ≤ i && i < 8 then
            if let some c ← tryFieldConst w then
              if !(← get).runConsts.contains c then
                modify fun st => { st with runConsts := c :: st.runConsts }
                return SpongeCell.const c
          return .cell (← expr n w)
      | e => do
          match ← cellRun n e with
          | .stack cs => pure (cs.map .cell)
          | .heap ptr lo len => do
              let t ← freshRun len
              for (d, k) in t.zipIdx do loadVia d ptr (lo + k)
              pure (t.map .cell)
    if cells.length != blockCells then
      fail s!"keccak_row reads {blockCells} message cells, got {cells.length}"
    -- under `val` the message cells wholly of value bytes must read zero; without it the value
    -- slots must (`lower_keccak_row`)
    if bits.val then
      for c in valueCells do
        let pinned ← match cells.getD c .zero with
          | .zero => pure true
          | .const _ => pure false
          | .cell v => pure ((← get).zeroCells.contains v)
        if !pinned then
          fail (s!"keccak_row val=1 reads message cell {c} as value bytes, so it must hold " ++
            "zero: a literal 0 or a frame cell a literal 0 was stored into")
    else if let some key := ["x0", "x1"].find? fun k => (kwGet kwargs k).isSome then
      fail s!"keccak_row {key}= is read only under val=1: without it both value slots must hold zero"
    let (m, tail, b8) ← blockOperands cells
    let cap ← match kwGet kwargs "cap" with
      | some e => do
          match ← cellRun n e with
          | .stack cs =>
              if cs.length == capCells then pure cs
              else fail s!"keccak_row cap= is a run of {capCells} cells"
          | .heap ptr lo len => do
              if len != capCells then fail s!"keccak_row cap= is a run of {capCells} cells"
              let t ← freshRun capCells
              for (d, k) in t.zipIdx do loadVia d ptr (lo + k)
              pure t
      | none => pure ((← keccakPadRun).drop 1)
    let x0 ← valueSlot n (kwGet kwargs "x0")
    let x1 ← valueSlot n (kwGet kwargs "x1")
    let written := Core.keccakOutCount flags
    let outs ← match ← cellRun n (args.getD 1 default) with
      | .stack cs =>
          if cs.length == written then pure cs
          else fail s!"keccak_row's flags write a {written}-cell out, got {cs.length} cells"
      | .heap .. => fail "keccak_row writes a stack run"
    emitKeccak (m ++ tail ++ [b8] ++ cap ++ x0 ++ x1) outs flags
termination_by structural n => n

/-- `hint_witness(dest, "stream")` (`lower_hint_witness`). -/
def lowerHintWitness : Nat → Expr → String → M Unit
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, dest, name => do
    match ← cellRun n dest with
    | .stack cells => emitHint (.witness name (.stack cells))
    | .heap ptr lo len => do
        -- the compiler writes through its frame pointer at the run's offset, which no value names
        if (← get).addrRuns.any (·.1 == ptr) then
          fail "a witness slice through an `addr` pointer this scope has not materialized"
        emitHint (.witness name (.heap ptr lo len))
termination_by structural n => n

/-- A statement (`stmt`). -/
def stmtKind : Nat → Nat → StmtKind → M Unit
  | 0, _, _ => fail "expansion fuel exhausted"
  | n + 1, line, k => do
    match k with
    | .let_ name e => do
        match e with
        | .stackBuf sz => rebind name (.stack (← freshRun sz))
        | .list es => do
            let cells ← freshRun es.length
            for (c, el) in cells.zip es do
              exprInto n el c
            rebind name (.stack cells)
        | .call "addr" cargs => rebind name (.gaddr (← stackAddr cargs))
        | _ => do
            -- `name`'s old binding stays visible while the right side is lowered; its integer
            -- reading rides alongside the value binding, attached after the rebind clears it.
            let known ← eval evalFuel e
            rebind name (← letBinding n e known)
            if let some k := known.int then setInt name k
    | .letTuple names f args => do
        for (nm, b) in names.zip (← call n f args names.length) do
          rebind nm b
    | .assertEq a b => do
        let la ← expr n a
        let lb ← expr n b
        emitAtom (.assertEq la lb)
    | .assertNe a b => lowerAssertNe n a b
    | .assertLt e bound => lowerAssertLt n e bound
    | .hintWitness dest name => lowerHintWitness n dest name
    | .letHintWitness name stream => do
        let dst ← fresh
        emitHint (.witness stream (.stack [dst]))
        rebind name (.scalar dst)
    | .print _ value => do
        discard <| expr n value
        anchor
    | .ite eq lhs rhs thn els fc => lowerIf n eq lhs rhs thn els fc
    | .match_ targets x arms => lowerMatch n targets x arms
    | .call f args => do
        if !(← lowerBuiltin n f args) then
          -- The callee's returns go into cells nothing reads.
          let nRet := ((← origDef f).map (·.returnShapes.length)).getD 0
          discard <| call n f args nRet
    | .store arr idx val => do
        match ← frameCell arr idx with
        | some c => do
            if (← tryFieldConst val) == some 0 then
              modify fun st => { st with zeroCells := c :: st.zeroCells }
            exprInto n val c
        | none => do
            let v ← expr n val
            let (ptr, o2) ← heapAddr n arr idx
            loadVia v ptr o2
    | .ret es => lowerReturn n es
    | .callIfNe lhs rhs callee args => do
        if callee == (← ctx).fnName then settleLoopCaptures args
        let la ← expr n lhs
        let lb ← expr n rhs
        let x ← pureAdd la lb
        lowerCall n callee args (some x) []
    | .for_ var lo hi body => lowerFor n line var lo hi body
    | .unroll var lo hi body => do
        let some l ← tryConstIndex lo | fail "unroll bounds must be compile-time integers"
        let some h ← tryConstIndex hi | fail "unroll bounds must be compile-time integers"
        if h < l then fail s!"unroll(a, b) needs a <= b, got ({l}, {h})"
        if h - l > 2 ^ 20 then fail s!"unroll expands to at most 2^20 copies, got {h - l}"
        -- Back-to-back dispatches chain: each arm of one enters the next (`unroll`).
        let iters := (List.range' l (h - l)).map fun j => (j, Source.Stmt.substList var (.lit j) body)
        let flat := iters.flatMap fun (j, ss) => ((List.range ss.length).zip ss).map fun (i, s) => (j, i, s)
        let nexts := (flat.drop 1).map (some ·.2.2) ++ [none]
        let mut blocks := #[]
        let mut k := 0
        for (j, ss) in iters do
          let here := (flat.zip nexts).drop k |>.take ss.length
          k := k + ss.length
          let blk ← capture <| withSeg (.u j) do
            for ((_, i, s), nx) in here do
              if let .match_ targets _ arms := s.kind then
                if let some nxs := nx then
                  if let .match_ _ nxx narms := nxs.kind then
                    if (← allInline arms) && (← allInline narms) then
                      if let some c ← freeCell nxx targets then
                        modify fun st => { st with chainNext := some c }
              withSeg (.s i) (stmtKind n s.line s.kind)
          blocks := blocks.push blk
        appendBlocks (blocks.toList.map fun ((), pd, b) => (pd, b))
termination_by structural n => n

/-- A block, statement `i` at position `Seg.s i`. -/
def stmts : Nat → List Source.Stmt → M Unit
  | 0, _ => fail "expansion fuel exhausted"
  | n + 1, ss =>
      ((List.range ss.length).zip ss).forM fun (i, s) => withSeg (.s i) (stmtKind n s.line s.kind)
termination_by structural n => n
end

/-! ## Functions and the program -/

/-- The fuel of an expansion: deeper than any nesting of the guest. -/
def fuel : Nat := 100000

/-- The parameters' bindings and cells (`lower_func`). -/
def paramBindings (f : Func) : List (String × Bound) × List V := Id.run do
  let mut names := []
  let mut pos := 0
  for p in f.params do
    match Param.shape p with
    | Shape.stackBuf k =>
        names := (p.name, ⟨.stack ((List.range k).map fun i => V.param (pos + i)), none⟩) :: names
        pos := pos + k
    | Shape.scalar =>
        names := (p.name, ⟨.scalar (V.param pos), none⟩) :: names
        pos := pos + 1
  return (names, (List.range pos).map V.param)

/-- The call area: the `pc` and `fp` slots, the arguments and the returns (`Abi::end`). -/
def callArea (f : Func) : Nat :=
  2 + (f.params.map (·.shape.cells)).sum + (f.returnShapes.map Shape.cells).sum

/-- The state lowering `f` starts in, the parameters `own` unbound: the captures of a loop helper
that are its body's own names. The count of frame cells claimed starts at the call area. -/
def initState (p : Program) (f : Func) (queue : Array Func) (own : List String := []) : St :=
  { ctx := { defs := p.funcs, arrays := p.constArrays, fnName := f.name, isMain := f.name == "main",
             returnShapes := f.returnShapes, params := (paramBindings f).1.reverse },
    names := (paramBindings f).1.filter fun q => !own.contains q.1,
    heapSizes := [], path := [], tag := 0, cells := callArea f, out := #[],
    pending := false, inlineCalls := [],
    keccakPad := none, queue }

/-- Lower a function's body (`lower_func`). -/
def lowerFunc (f : Func) : M Unit := do
  if (← ctx).isMain then
    -- `main` halts at its end, so a `return` anywhere else would read as an early exit that does
    -- not happen (`lower_func`).
    for (s, i) in f.body.zipIdx do
      let trailing := i + 1 == f.body.length && match s with | .mk _ (.ret _) => true | _ => false
      if !trailing && s.hasReturn then
        fail s!"line {s.line}: `return` in `main` is allowed only as its last statement"
      -- `main` has no caller, so its `return` evaluates nothing (`lower_return`): a value would be
      -- dropped, with the assertions in it.
      if let .mk _ (.ret (_ :: _)) := s then
        fail s!"line {s.line}: `return` in `main` takes no value: `main` has no caller, so the value would never be computed. Bind it first, or call it as a statement"
  stmts fuel f.body
  if (← ctx).isMain then
    emit (.ret [])
  else
    match f.body.getLast? with
    | some (.mk _ (.ret _)) => pure ()
    | _ =>
        let line := (f.body.getLast?.map (·.line)).getD 0
        withSeg (.s f.body.length) (stmtKind fuel line (.ret []))

/-- `lower_func`'s passes: lower `f` with the parameters `own` unbound, and again with one more
for each capture its body turned out to bind in its own scope, from the same queue, so nothing of
an abandoned pass remains; the state the last pass ends in. Its cell is still passed along, never
read. -/
def lowerFnOwn (p : Program) (f : Func) (queue : Array Func) : Nat → List String → Except String St
  | 0, _ => throw s!"in {f.name}: internal: the loop's captures do not settle"
  | passes + 1, own => do
      let ((), st) ← (lowerFunc f).run (initState p f queue own)
      let new := st.rebound.filter fun x => !own.contains x
      if new.isEmpty then return st
      lowerFnOwn p f queue passes (own ++ new)

/-- `f`'s signature, checked before its body is lowered: no parameter named as a top-level
constant array, and a call area addressed in `u32` (`Abi::fit`). -/
def checkSignature (p : Program) (f : Func) : Except String Unit := do
  if let some q := f.params.find? (fun q => p.constArrays.any (·.1 == q.name)) then
    throw s!"`{f.name}`: parameter `{q.name}` collides with a top-level constant array"
  if u32Bound - 1 ≤ callArea f then
    throw s!"in {f.name}: a call's arguments and returns outgrow 2^32 frame cells"

/-- The core function of `f` and the queue after it: `queue` is every function queued before (it
decides which specializations are new). -/
def expandFn (p : Program) (f : Func) (queue : Array Func := #[]) :
    Except String (NFn × Array Func) := do
  checkSignature p f
  let st ← lowerFnOwn p f queue (f.params.length + 1) []
  return (⟨f.name, (paramBindings f).2, st.out.toList⟩, st.queue)

/-- The compiler's queue (`compile`), at most `fuel` functions. -/
def expandQueue (p : Program) : Nat → Nat → Array Func → Array NFn →
    Except String (Array NFn)
  | 0, _, _, _ => throw "too many functions"
  | budget + 1, i, queue, out =>
      match queue[i]? with
      | none => return out
      | some f =>
          if f.hasConstParams || f.inline then expandQueue p budget (i + 1) queue out
          else do
            let (fn, queue) ← expandFn p f queue
            expandQueue p budget (i + 1) queue (out.push fn)

/-- Each lowered function's source names, as `expandQueue` lowers them: its parameters', then
each `rebind`'s, in order (`guest-core --names`). -/
def expandBinds (p : Program) : Nat → Nat → Array Func → Array (String × Array (String × V)) →
    Except String (Array (String × Array (String × V)))
  | 0, _, _, _ => throw "too many functions"
  | budget + 1, i, queue, out =>
      match queue[i]? with
      | none => return out
      | some f =>
          if f.hasConstParams || f.inline then expandBinds p budget (i + 1) queue out
          else do
            checkSignature p f
            let st ← lowerFnOwn p f queue (f.params.length + 1) []
            let params := (paramBindings f).1.reverse.flatMap fun (n, b) => match b.val with
              | .scalar v => [(n, v)]
              | .stack cells => cells.zipIdx.map fun (c, k) => (s!"{n}[{k}]", c)
              | _ => []
            expandBinds p budget (i + 1) st.queue (out.push (f.name, params.toArray ++ st.binds))

/-- The source names of every function the compiler lowers, in its order (`expandBinds`). -/
def expandProgramBinds (p : Program) : Except String (Array (String × Array (String × V))) := do
  let some main := p.funcs.find? (·.name == "main") | throw "program needs a `main`"
  let queue := #[main] ++ (p.funcs.filter (·.name != "main")).toArray
  expandBinds p 1000000 0 queue #[]

/-- Every function the compiler lowers, in its order, by name: `main` first. -/
def expandProgramN (p : Program) : Except String (List NFn) := do
  let some main := p.funcs.find? (·.name == "main") | throw "program needs a `main`"
  if !main.params.isEmpty then throw "`main` takes no parameters: it has no caller, so nothing writes them"
  if main.inline then throw "main cannot be `@inline`"
  let queue := #[main] ++ (p.funcs.filter (·.name != "main")).toArray
  return (← expandQueue p 1000000 0 queue #[]).toList

/-- The index of the function of name `f` among `ns` (`FnId`: one past its position). -/
def idOf (ns : List String) (f : String) : Except String FnId :=
  match ns.idxOf? f with
  | some i => return i + 1
  | none => throw s!"no function `{f}`"

mutual
/-- A statement with its callees by index (`idOf`). -/
def NStmt.resolve (ns : List String) : NStmt → Except String Core.Stmt
  | .atom a => return .atom a
  | .ite c z n => return .ite c (← NStmt.resolveL ns z) (← NStmt.resolveL ns n)
  | .match_ x arms => return .match_ x (← NStmt.resolveA ns arms)
  | .call f args rets => return .call (← idOf ns f) args rets
  | .callIf c f args => return .callIf c (← idOf ns f) args
  | .dispatch x fs args rets => return .dispatch x (← fs.mapM (idOf ns)) args rets
  | .ret vs => return .ret vs

/-- A block with its callees by index. -/
def NStmt.resolveL (ns : List String) : List NStmt → Except String (List Core.Stmt)
  | [] => return []
  | s :: ss => return (← NStmt.resolve ns s) :: (← NStmt.resolveL ns ss)

/-- Arms with their callees by index. -/
def NStmt.resolveA (ns : List String) : List (List NStmt) → Except String (List (List Core.Stmt))
  | [] => return []
  | a :: as => return (← NStmt.resolveL ns a) :: (← NStmt.resolveA ns as)
end

/-- The program with its calls by index: function `i` (from `0`) has the index `i + 1` (`FnId`). -/
def resolve (P : List NFn) : Except String Core.Program :=
  let ns := P.map (·.name)
  P.zipIdx.mapM fun (f, i) => return ⟨i + 1, f.params, ← NStmt.resolveL ns f.body⟩

/-- Every function the compiler lowers, in its order, its calls by index (`resolve`): `main` first. -/
def expandProgram (p : Program) : Except String Core.Program := do
  resolve (← expandProgramN p)

end
end LeanVM.Guest.Expand
