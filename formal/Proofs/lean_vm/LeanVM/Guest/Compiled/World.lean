/-
  LeanVM.Guest.Compiled.World

  The soundness of the guest's code for `coreProgram`, given that its placed functions are compiled
  (`World.Compiled`) and assemble to the statement's bytecode.
-/

module

public import LeanVM.Guest.Compiled.Program
public import LeanVM.Compiler.Sound.Consts
public import Spec.Guest.Node
import LeanVM.Guest.Bytecode

/-!
# The guest's world

The back end's input for the guest, `guestTraced` (`Guest/Program.lean`), is `coreProgram`'s
function `j` with entry `j` of `GuestData.guestInfo`: the allocation trace of its elaboration, every
value renamed as `coreProgram` names it, its return cells and its loop entry (`TracedFn.loop`). So the core program
of the guest's world is `coreProgram` by construction (`guestWorld_core`), and no theorem about
renumbering is needed. The trace is advice (`Compiler/Trace.lean`).

`GuestCompiles placed slots` is what is asked of the guest's placed functions and jump table slots: they are compiled
(`World.Compiled`, facts of the lists and of each function) and assemble to the functions of `Spec/Data/`
(`Data.functions`), padded to `2^19` slots. `Cpl/Placed.lean` proves it of the generated ones.

`guest_program_sound`: given it and every function's obligations, on a memory where a run of the
statement's `guestProgram` from `(g^0, 1)` halts, `main`'s core body, `coreProgram`'s first
function (index `1`), holds at frame `1` under the valuation by places, its calls located.
-/

namespace LeanVM.Guest.Compiled

open LeanVM.Compiler LeanVM.Parameters LeanVM.Semantics LeanVM.Core GuestData

@[expose] public section

/-- **The guest as a compiled program on a memory**: the back end's input `guestTraced`, its
placed functions `placed` and `slots`, padded to `2^19` slots, a memory `L` and the preconditions `U` its
callers are asked for. -/
noncomputable def guestWorld {κ : ℕ} (placed : List Placed) (slots : Slots) (L : MemoryImage κ)
    (U : FnId → List E → Prop) : World κ :=
  ⟨guestTraced, placed, slots, 19, by decide, L, U⟩

/-- The labelled code of the placed functions `placed`. -/
abbrev emitted (placed : List Placed) : List Lowered := placed.map fun pf => (emitFn pf.fn).1

/-- **The placed functions `placed` and the slots `slots` are the guest compiled to the statement's
bytecode**: they satisfy what the proofs take of them (`World.Compiled`, which
reads no memory), and their assembled functions are the statement's. -/
structure GuestCompiles (placed : List Placed) (slots : Slots) : Prop where
  compiled : (guestWorld placed slots (fun _ : Fin (2 ^ 0) => 0) fun _ _ => True).Compiled
  functions : (Compiler.assemble (emitted placed) slots).toFunctions =
    Data.functions

variable {κ : ℕ} {placed : List Placed} {slots : Slots} {L : MemoryImage κ}
  {U : FnId → List E → Prop}

theorem guestWorld_p : (guestWorld placed slots L U).p = guestTraced := rfl

/-- **The guest's world has `coreProgram` as its core program.** -/
theorem guestWorld_core : (guestWorld placed slots L U).core = coreProgram := guestTraced_core

theorem guestWorld_compiled (h : GuestCompiles placed slots) :
    (guestWorld placed slots L U).Compiled :=
  have hc := h.compiled
  ⟨hc.main, hc.noTables, hc.nodup, hc.mainNoLoop, hc.names, hc.fills, hc.keys, hc.slotsLt, hc.consts, hc.size, hc.fn⟩

theorem guestWorld_prog (h : GuestCompiles placed slots) :
    (guestWorld placed slots L U).prog = guestProgram := by
  simp only [World.prog, World.fns, Assembled.program, guestWorld, h.functions]
  exact guestProgram_eq.symm

/-- **At the guest**: given `GuestCompiles` and every function's obligations, a halting run of the
statement's `guestProgram` from `(g^0, 1)` makes `main`'s core body hold at frame `1`. -/
theorem guest_program_sound (h : GuestCompiles placed slots) (hκ : κ < 64)
    (hobl : ∀ tf ∈ guestTraced, (guestWorld placed slots L U).Obligations tf)
    (hU : ∀ tf ∈ guestTraced, tf.core.id = 1 → U 1 (frameWords L 1 argBase (sigOf tf).1))
    {k : ℕ} (hs : Safe guestProgram L k ⟨addressOfIndex 0, 1⟩) :
    (guestWorld placed slots L U).MainHolds :=
  program_sound (W := guestWorld placed slots L U) (guestWorld_compiled h) hκ hobl hU
    (guestWorld_prog h ▸ hs)

end
end LeanVM.Guest.Compiled
