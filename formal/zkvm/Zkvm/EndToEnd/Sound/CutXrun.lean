module

public import Zkvm.EndToEnd.Sound.Assemble
public import Pcs.Whir.Sound.CutShape
public import Zkvm.EndToEnd.Sound.Extractor
public import Snark.FiatShamir.Compile.Rom.Replay
public import Zkvm.Verifier.Deferred
import Zkvm.Verifier.Cost
public import Snark.FiatShamir.Compile.Cost
import Zkvm.EndToEnd.Sound.Runs

-- LeanVM/Protocol/EndToEnd/Sound/CutRun.lean
section

/-!
# The verifier, cut at the final polynomial

`leanVmProgramCut` is `leanVmProgramG` with the opening cut at the final polynomial
(`Whir.Sound.verifyStackedOpeningCut`): the extractor replays the cut (`extractAS`), leanVM's cut
of the generic Fiat-Shamir theorem (`Zkvm/EndToEnd/Instance.lean`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier Pcs.Verifier
  Pcs.Whir.Sound

@[expose] public section

/-- `veBodyG` cut at the final polynomial. -/
def veBodyCut (ev : List K → List E → E → VerifierProgram Unit) (publicInput : Digest256)
    (layout : Verifier.Layout) (ρ : ℕ) : VerifierProgram WhirTrace := do
  commitStack layout.stackLog ρ
  let ood ← readOod layout.stackLog
  let (claims, keccakPoint, keccakSlices) ← frontProg ev layout publicInput
  let (ringTarget, ringWeight) ← ringSwitch keccakPoint keccakSlices
  verifyStackedOpeningCut layout.stackLog ρ
    (ringSwitchClaim layout ringTarget ringWeight :: claims.map (·.stackClaim layout) ++ [ood])

/-- `verifyExecutionClaimsG` cut at the final polynomial. -/
def verifyExecutionClaimsCut (ev : List K → List E → E → VerifierProgram Unit) (bytecode : List K)
    (pd : Digest256) : VerifierProgram ((Verifier.Layout × ℕ) × WhirTrace) :=
  (readAnnouncedSizes bytecode).bind fun a ↦ (veBodyCut ev pd a.1 a.2).bind fun tr ↦
    VerifierProgram.ret (a, tr)

/-- **The leanVM verifier cut at the final polynomial**, returning the verdict and the data. -/
def leanVmProgramCut (bytecode : List K) (pd : Digest256) :
    VerifierProgram (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) :=
  (verifyExecutionClaimsCut computedBytecodeValue bytecode pd).bind fun d ↦
    VerifierProgram.ret (true, d)

end
end LeanVM.Protocol.EndToEnd.Sound

end
