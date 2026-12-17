/-
  LeanVM.Guest.B2C.B2Final

  B2's completeness at the deployed instance, and the guest's completeness within any budget from
  `main`'s completeness within it.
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
# B2's completeness at the deployed instance

The instance is the certificates' (`B2C.fs`, `B2C.H`, `B2C.C`, `B2C.cert`) with the counts
`B2C.cnt` (each instance's path count at each opcode, plus the jump table's `SET`s, `jtSets`).
Every compiled function runs by the kernel's completeness checks (`cplRun_all`, `cplOk_all`),
and every running instance's frame holds what its check reads (`frameHolds_cover`; the chained
`match`es' targets by `Chained.chainOk_all`, `chainApart_of`), so B2's
hypotheses hold (`b2Hyps`).
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.End (mainEntry)

@[expose] public section

/-- **Every compiled function runs** (`B2Hyps.run`), from the kernel's completeness checks. -/
theorem cplRun_all : ∀ j, 1 ≤ j → j < nFns → CplRun j := cplRun_of_ok cplOk_all

/-- **B2's hypotheses**: every function runs, and every running instance's frame holds what the
check reads (the call sites of a path apart, by the completeness checks). -/
theorem b2Hyps : B2Hyps := ⟨cplRun_all, frameHolds_cover (fun j σ es vs h1 h2 hw ↦ (cplOk_all j h1 h2).sites σ es vs hw)
  fun j h1 h2 ↦ chainApart_of (cplOk_all j h1 h2).last (End.staticOk_of h1 h2) (Chained.chainOk_all j h1 h2)⟩

end
end LeanVM.Guest.B2C
