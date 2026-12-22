/-
  LeanVM.Compiler.Complete.ProgramChecked
  Whole-program completeness of a checked program from a core run, with any hints the modedness check accepts.
-/

module

public import LeanVM.Compiler.Complete.ProgramCoreDone
public import LeanVM.Compiler.Complete.Checked

/-!
# Whole-program completeness of a checked program

`ProgramCompleteCheckedStmt` is `ProgramCompleteCoreStmt` with `W.Compiled` and the per-function
conditions `FnConds` in one hypothesis, `World.Checked`. Its other
hypotheses are the core run's, unchanged: validity, `BufsOk`, the size bound and the equations in
the memory, the public input, and the two placement conditions `Tree.Placed` and `Tree.LoadsIn`
from `main`'s frame at word `0` and its cursor after its block, which no per-function check
replaces. `program_complete_checked` is `program_complete_core`.

`ProgramCompleteTracedStmt` is the same for the assembled program `a` the provers run, the world's
with hints (`World.Hoists`), so the same program (`World.Hoists.program`: the statement's
program reads no hint). `program_complete_traced`.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- **Whole-program completeness of a checked program from a core run.** -/
def ProgramCompleteCheckedStmt : Prop :=
  ∀ {κ₀ : ℕ} (W : World κ₀), W.Checked →
    ∀ (keyed : FnId → Bool) (hdr : E × E) (T : Tree)
      (M : MemoryImage (logMem (T.total W.fsB))), T.name = 1 →
      T.Valid W.core M.read [] [] → T.BufsOk W.core →
      T.Placed W.core W.fsB W.cellB (0, T.block W.fsB W.core.loop) →
      T.LoadsIn W.core W.fsB W.cellB (fun i => i < 2) (0, T.block W.fsB W.core.loop) →
      M.read (addressOfIndex 0) = some hdr.1 → M.read (addressOfIndex 1) = some hdr.2 →
      T.total W.fsB ≤ 2 ^ 30 →
      (∀ q ∈ T.eqns W.core, ∃ i : Fin (2 ^ logMem (T.total W.fsB)), q.1 = addressOfIndex i) →
      ∃ ν : ℕ → FnId → Val → V → E, ∃ c : Opcode → ℕ,
        Core.RunC W.prog (W.honestB hdr (T.retemp W.core W.fsB ν (0, T.block W.fsB W.core.loop)))
          ⟨addressOfIndex (W.ent 1), 1⟩ (Registers.final W.prog) c ∧
        ∀ op, c op ≤ W.progCost keyed (T.retemp W.core W.fsB ν (0, T.block W.fsB W.core.loop)) op

/-- **Whole-program completeness of a checked program from a core run.** -/
theorem program_complete_checked : ProgramCompleteCheckedStmt := by
  intro κ₀ W hW
  exact program_complete_core W hW.compiled hW.conds

/-! ## The program with hints -/

/-- **Whole-program completeness of the program with hints** from a core run: the assembled program
the provers run, the hints of a checked program moved. -/
def ProgramCompleteTracedStmt : Prop :=
  ∀ (a : Assembled) {κ₀ : ℕ} (W : World κ₀), W.Hoists a → W.Checked →
    ∀ (keyed : FnId → Bool) (hdr : E × E) (T : Tree)
      (M : MemoryImage (logMem (T.total W.fsB))), T.name = 1 →
      T.Valid W.core M.read [] [] → T.BufsOk W.core →
      T.Placed W.core W.fsB W.cellB (0, T.block W.fsB W.core.loop) →
      T.LoadsIn W.core W.fsB W.cellB (fun i => i < 2) (0, T.block W.fsB W.core.loop) →
      M.read (addressOfIndex 0) = some hdr.1 → M.read (addressOfIndex 1) = some hdr.2 →
      T.total W.fsB ≤ 2 ^ 30 →
      (∀ q ∈ T.eqns W.core, ∃ i : Fin (2 ^ logMem (T.total W.fsB)), q.1 = addressOfIndex i) →
      ∃ ν : ℕ → FnId → Val → V → E, ∃ c : Opcode → ℕ,
        Core.RunC (a.program W.logSize W.hl)
          (W.honestB hdr (T.retemp W.core W.fsB ν (0, T.block W.fsB W.core.loop)))
          ⟨addressOfIndex (W.ent 1), 1⟩ (Registers.final (a.program W.logSize W.hl)) c ∧
        ∀ op, c op ≤ W.progCost keyed (T.retemp W.core W.fsB ν (0, T.block W.fsB W.core.loop)) op

/-- **Whole-program completeness of the program with hints**. -/
theorem program_complete_traced : ProgramCompleteTracedStmt := by
  intro a κ₀ W h hW
  have hP : a.program W.logSize W.hl = W.prog := h.program.2 W.logSize W.hl
  rw [hP]
  exact program_complete_checked W hW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.program_complete_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.program_complete_checked

/-- info: 'LeanVM.Compiler.Complete.program_complete_traced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.program_complete_traced
