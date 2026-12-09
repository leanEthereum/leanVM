/-
  LeanVM.Guest.B2C.B2Final

  B2 at the deployed instance: the honest memory runs from `main`'s entry to the end, within the counts.
-/

module

public import LeanVM.Guest.B2C.CplSpec
public import LeanVM.Guest.B2C.B2
import LeanVM.Guest.B2C.CplAll
import LeanVM.Guest.B2C.FrameAll
import LeanVM.Guest.B2C.KFacts
import LeanVM.Guest.B2C.Chained
import LeanVM.Guest.B2C.Chain
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.EndComplete
import LeanVM.Guest.B2C.KRetemp
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.SoundFacts
import LeanVM.Guest.B2C.Table

/-!
# B2 at the deployed instance

The instance is the certificates' (`B2C.fs`, `B2C.H`, `B2C.C`, `B2C.cert`) with the counts
`B2C.cnt` (each instance's path count at each opcode, plus the jump table's `SET`s, `jtSets`).
Every compiled function runs by the kernel's completeness checks (`cplRun_all`, `cplOk_all`),
and every running instance's frame holds what its check reads (`frameHolds_cover`; the chained
`match`es' targets by `Chained.chainOk_all`, `chainApart_of`), so the honest
memory runs from `main`'s entry to the end (`b2cB2`) within the counts (`b2cCount`).
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.End (mainEntry)

@[expose] public section

/-- **Every compiled function runs** (`B2Hyps.run`), from the kernel's completeness checks. -/
theorem cplRun_all : ∀ j, 1 ≤ j → j < nFns → CplRun j := cplRun_of_ok cplOk_all

/-- **B2's hypotheses**: every function runs, and every running instance's frame holds what the
check reads (the call sites of a path apart, by the completeness checks). -/
theorem b2Hyps : B2Hyps := ⟨fun j h1 h2 ↦ (cplOk_all j h1 h2).runT,
  frameHolds_cover (fun j σ es vs h1 h2 hw ↦ (cplOk_all j h1 h2).sites σ es vs hw)
  fun j h1 h2 ↦ chainApart_of (cplOk_all j h1 h2).last (End.staticOk_of h1 h2) (Chained.chainOk_all j h1 h2)⟩

/-- **B2**: the honest memory runs from `main`'s entry to the end. -/
theorem b2cB2 : ∀ hdr (rd : Reader) (T : Tree), T.name = fn_idx% «main» →
    HonestAt coreProgram fs H C hdr T cert rd [] [] →
      Reach guestProgram (honest coreProgram fs H C hdr T) ⟨addressOfIndex mainEntry, 1⟩ (Registers.final guestProgram) :=
  b2_complete b2Hyps

/-- **B2, counted**: a run of the honest memory to the end is within the counts. -/
theorem b2cCount : ∀ hdr (rd : Reader) (T : Tree), T.name = fn_idx% «main» →
    HonestAt coreProgram fs H C hdr T cert rd [] [] → ∀ n {rows : List (Registers K × Vector UInt8 18)},
      run guestProgram (honest coreProgram fs H C hdr T) n Registers.initial = some (Registers.final guestProgram) →
        ∀ op, (⟨_, honest coreProgram fs H C hdr T, n, rows⟩ : Execution guestProgram).opcodeCount op ≤ cnt T op :=
  b2_count b2Hyps

end
end LeanVM.Guest.B2C
