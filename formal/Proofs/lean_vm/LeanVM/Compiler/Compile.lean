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

`compileTraced` is the back end of the Rust compiler's `compile` (`crates/zkdsl_compiler/src/lib.rs` at leanVM `6363526c0`) as four functions, from the traced core functions a program elaborates to (`Dsl.Program.traced`, its allocation trace with it):

    List TracedFn ─withConstTable→ List TracedFn ─placeProgram→ List PFn ─emitFn→ List Lowered, jump table slots ─hoistFn→ List Lowered ─assemble→ Assembled

`lowerProgram` checks the loop helpers' constant parameters (`ConstsOk`) before it places the program. `cli/GuestBackend.lean` runs it compiled on the elaborated guest and compares the result with `Statement/Data/`, instruction for instruction. `hoistFn` moves hints only (`Compiler.Hoist`): the code `lowerProgram` gives, the one the soundness and completeness theorems are about, is the code assembled (`compileTraced_code`), with the hints in the order of the core memory model. The witness streams' names are checked last (`checkStreams`), then every frame offset of the assembled code is checked below `2^28`, the executor's decoding bound (`checkCode`).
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

/-- The labelled code of a program's functions, in order, and the jump tables' slots, its loop
helpers' constant parameters right of it. -/
def lowerProgram (p : List TracedFn) : Except String (List Lowered × Array KVal) :=
  if !ConstsOk (constsOf (loopTable p)) (p.map (·.core)) then
    .error "a constant parameter that a call does not pass as its word"
  else
  match placeProgram p with
  | .error e => .error e
  | .ok (fns, tables) =>
      let slots := tableSlots tables.len (fillsOf fns).toArray tables.entries
      if !slotsHold slots (fillsOf fns) tables.shared then .error "a jump table slot written twice"
      else .ok (fns.map fun pf => (emitFn pf.fn).1, slots)

/-- `lowerProgram` with the placed functions, not yet emitted. -/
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

theorem lowerProgram_eq (p : List TracedFn) :
    lowerProgram p = (lowerPlaced p).map fun r => (r.1.map fun pf => (emitFn pf.fn).1, r.2) := by
  unfold lowerProgram lowerPlaced
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split <;> rfl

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

theorem checkCode_ok {a a' : Assembled} (h : checkCode a = .ok a') :
    a' = a ∧ a.code.all offsetsOkB = true := by
  unfold checkCode at h
  split at h
  · next hc => cases h; exact ⟨rfl, hc⟩
  · cases h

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

/-- **The code `compileTraced` assembles is `lowerProgram`'s**, its hints aside. -/
theorem compileTraced_code {p : List TracedFn} {a : Assembled} (h : compileTraced p = .ok a) :
    ∃ fns slots fns', lowerProgram (withConstTable p) = .ok (fns, slots) ∧
      fns'.map opsKey = fns.map opsKey ∧ a = assemble fns' slots := by
  unfold compileTraced at h
  split at h
  · cases h
  · next r hl =>
    split at h
    · cases h
    · next fns hf =>
      split at h
      · cases h
      · obtain ⟨rfl, -⟩ := checkCode_ok h
        refine ⟨_, r.2, fns, by rw [lowerProgram_eq, hl]; rfl, ?_, rfl⟩
        rw [hoistFns_ops hf, List.map_map, List.map_map]
        rfl

/-- **The code `compileTraced` assembles has every frame offset below `2^28`.** -/
theorem compileTraced_offsets {p : List TracedFn} {a : Assembled} (h : compileTraced p = .ok a) :
    a.code.all offsetsOkB = true := by
  unfold compileTraced at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨rfl, hc⟩ := checkCode_ok h
        exact hc

end
end LeanVM.Compiler
