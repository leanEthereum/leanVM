/-
  Guest.BytecodeLevel.CompleteDeployed

  The bytecode level's completeness at the deployed instance, and the guest's completeness within any budget from
  `main`'s completeness within it.
-/

module

public import Guest.BytecodeLevel.CplSpec
public import Guest.BytecodeLevel.Complete
import Guest.BytecodeLevel.CplAll
import Guest.BytecodeLevel.FrameAll
import Guest.BytecodeLevel.KFacts
import Guest.BytecodeLevel.Chained
import Guest.BytecodeLevel.Chain
public import Guest.Data.NameStrings
public import Guest.EndComplete
import Guest.BytecodeLevel.KRetemp
import Guest.Memory.GuestFresh
import Guest.SoundFacts
import Guest.BytecodeLevel.Table

/-!
# The bytecode level's completeness at the deployed instance

The instance is the certificates' (`BytecodeLevel.fs`, `BytecodeLevel.H`, `BytecodeLevel.C`, `BytecodeLevel.cert`) with the counts
`BytecodeLevel.cnt` (each instance's path count at each opcode, plus the jump table's `SET`s, `jtSets`).
Every compiled function runs by the kernel's completeness checks (`cplRun_all`, `cplOk_all`),
and every running instance's frame holds what its check reads (`frameHolds_cover`; the chained
`match`es' targets by `Chained.chainOk_all`, `chainApart_of`), so the honest
memory runs from `main`'s entry to the end (`bytecodeDeployed`) within the counts (`bytecodeDeployedCount`).
-/

namespace LeanVM.Guest.BytecodeLevel

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.End (mainEntry)

@[expose] public section

/-- **Every compiled function runs** (`BytecodeHyps.run`), from the kernel's completeness checks. -/
theorem cplRun_all : ∀ j, 1 ≤ j → j < nFns → CplRun j := cplRun_of_ok cplOk_all

/-- **The bytecode level's hypotheses**: every function runs, and every running instance's frame holds what the
check reads (the call sites of a path apart, by the completeness checks). -/
theorem bytecodeHyps : BytecodeHyps := ⟨cplRun_all, frameHolds_cover (fun j σ es vs h1 h2 hw ↦ (cplOk_all j h1 h2).sites σ es vs hw)
  fun j h1 h2 ↦ chainApart_of (cplOk_all j h1 h2).last (End.staticOk_of h1 h2) (Chained.chainOk_all j h1 h2)⟩

/-- **The bytecode level**: the honest memory runs from `main`'s entry to the end. -/
theorem bytecodeDeployed : ∀ hdr (rd : Reader) (T : Tree), T.name = fn_idx% «main» →
    HonestAt coreProgram fs H C hdr T cert rd [] [] →
      Reach guestProgram (honest coreProgram fs H C hdr T) ⟨addressOfIndex mainEntry, 1⟩ (Registers.final guestProgram) :=
  bytecode_complete bytecodeHyps

/-- **The bytecode level, counted**: a run of the honest memory to the end is within the counts. -/
theorem bytecodeDeployedCount : ∀ hdr (rd : Reader) (T : Tree), T.name = fn_idx% «main» →
    HonestAt coreProgram fs H C hdr T cert rd [] [] → ∀ n,
      run guestProgram (honest coreProgram fs H C hdr T) n Registers.initial = some (Registers.final guestProgram) →
        ∀ op, (⟨_, honest coreProgram fs H C hdr T, n⟩ : Execution guestProgram).opcodeCount op ≤ cnt T op :=
  bytecode_count bytecodeHyps

end
end LeanVM.Guest.BytecodeLevel
