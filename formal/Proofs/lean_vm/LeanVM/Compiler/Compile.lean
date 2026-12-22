/-
  LeanVM.Compiler.Compile

  The compiler's back end in Lean: a program's traced core functions to its assembled bytecode and hints.
-/

module

public import LeanVM.Compiler.Trace
public import LeanVM.Compiler.Consts
public import LeanVM.Compiler.Assemble
public import LeanVM.Compiler.Hoist

/-!
# The compiler

`compileTraced` is the back end, from the traced core functions a program elaborates to (`Dsl.Program.traced`, its
allocation trace with it) to the assembled program:

    List TracedFn ─withConstTable→ List TracedFn ─placeProgram→ List PFn
      ─emitFn→ List Lowered, jump table slots ─hoistFn→ List Lowered ─assemble→ Assembled

`lowerPlaced` checks the loop helpers' constant parameters (`ConstsOk`) before it places the program.
`cli/GuestBackend.lean` runs the whole, compiled, on the elaborated guest and compares the result with `Spec/Data/`,
instruction for instruction. `hoistFn` moves hints only (`hoistFns_ops`). The witness streams' names are checked last
(`checkStreams`), then every frame offset of the assembled code is checked below `2^28`, the executor's decoding bound
(`checkCode`).
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

/-- The jump tables hold what was written: every slot an arm filled names that arm, and every
slot of a shared table its callee. A slot written twice fails here. -/
def slotsHold (slots : Array KVal) (fills : List Fill) (shared : List (List FnId × Nat)) :
    Bool :=
  (fills.all fun x => decide (slots[x.1]? = some x.2)) &&
    shared.all fun p => p.1.zipIdx.all fun x => decide (slots[p.2 + x.2]? = some (.entry x.1))

/-- The jump table slots the placed functions fill, in order. -/
def fillsOf (fns : List Placed) : List Fill := fns.flatMap fun pf => (emitFn pf.fn).2.toList

/-- A program's placed functions, in order, and the jump tables' slots, its loop helpers' constant
parameters right of it. -/
def lowerPlaced (p : List TracedFn) : Except String (List Placed × Array KVal) :=
  if !ConstsOk (constsOf (loopTable p)) (p.map (·.core)) then
    .error "a constant parameter that a call does not pass as its word"
  else
  match placeProgram p with
  | .error e => .error e
  | .ok (fns, tables) =>
      let slots := tableSlots tables.len (fillsOf fns).toArray tables.entries
      if !slotsHold slots (fillsOf fns) tables.shared then .error "a jump table slot written twice"
      else .ok (fns, slots)

/-- `lowerPlaced`, each function emitted to its labelled code. -/
def lowerProgram (p : List TracedFn) : Except String (List Lowered × Array KVal) :=
  (lowerPlaced p).map fun r => (r.1.map fun pf => (emitFn pf.fn).1, r.2)

/-- Every frame offset of an instruction is below `2^28`, the bound within which the executor
decodes an operand (`Prover/Execute.lean`), a `KECCAK`'s `tail + 3`, `cap + 3`, `x0 + 1` and `x1 + 1` included. -/
def offsetsOkB : Core.OffsetInstruction → Bool
  | .xor a b c => decide (a < 2 ^ 28 ∧ b < 2 ^ 28 ∧ c < 2 ^ 28)
  | .mul a b c => decide (a < 2 ^ 28 ∧ b < 2 ^ 28 ∧ c < 2 ^ 28)
  | .set o _ _ _ => decide (o < 2 ^ 28)
  | .deref a b c _ => decide (a < 2 ^ 28 ∧ b < 2 ^ 28 ∧ c < 2 ^ 28)
  | .jump a b c => decide (a < 2 ^ 28 ∧ b < 2 ^ 28 ∧ c < 2 ^ 28)
  | .keccak m0 m1 m2 m3 tail b8 cap out x0 x1 _ =>
      decide (m0 < 2 ^ 28 ∧ m1 < 2 ^ 28 ∧ m2 < 2 ^ 28 ∧ m3 < 2 ^ 28 ∧ tail + 3 < 2 ^ 28 ∧
        b8 < 2 ^ 28 ∧ cap + 3 < 2 ^ 28 ∧ out < 2 ^ 28 ∧ x0 + 1 < 2 ^ 28 ∧ x1 + 1 < 2 ^ 28)

/-- The assembled program, if every frame offset of its code is below `2^28` (`offsetsOkB`). -/
def checkCode (a : Assembled) : Except String Assembled :=
  if a.code.all offsetsOkB then .ok a else .error "an instruction's frame offset of 2^28 or more"

/-- The back end: the core functions of a program, each with its source and its trace, to the
assembled program, its loop helpers' constant parameters found (`withConstTable`), its `HeapBuf`
reservations hoisted (`hoistFns`), its witness streams' names checked and its frame offsets
checked (`checkCode`). -/
def compileTraced (p : List TracedFn) : Except String Assembled :=
  match lowerPlaced (withConstTable p) with
  | .error e => .error e
  | .ok r =>
      match hoistFns (sigTable (withConstTable p)) (r.1.map (·.fn)) with
      | .error e => .error e
      | .ok fns =>
          match checkStreams fns with
          | .error e => .error e
          | .ok () => checkCode (assemble fns r.2)

end
end LeanVM.Compiler
