module

public import X86Bridge.EndGuestPinned
public import X86.Pilot.EndGateAssume

/-!
# The gate against a vacuous `fvEndStatementP`

`fvEndStatementP_gate` instantiates the hypotheses of `EndSpec.fvEndStatementP`, and of the end statement it proves,
that are meant to hold outright: the node's stack (`hKn`, `hKf` at `Kn = 1800`), the room for the signers the node
model reads (`Wit.nodeDeployedB`, discharged inside `fvEndStatementP`), and the end statement's assumptions with its
arguments (`End.Args`) at every input of at most `End.maxInputBytes` bytes, so the deployed limit excludes no input
within it. A hypothesis that is false of every instance, as `NodeDeployedB.bound` was, fails here.

Not instantiated, each a claim about the binary or the protocol rather than a closed fact: `hx` (`leanvm_fv_prove`'s
contract), `hbatch`, `hwitC` (two callee models), `PO` (the prover's phases), `CV` (`ChildrenVerified`, false for
today's child task), `hnz` (`NoZeroDa`, which no proof can supply: see its doc).
-/

@[expose] public section

namespace X86Bridge.EndSpec

open X86 X86.End X86.Pilot

/-- **The gate**: the hypotheses of `fvEndStatementP` meant to hold outright, held. -/
theorem fvEndStatementP_gate :
    (1800 ≤ 1800 ∧ FvPDefs.frame + 8 + 1800 ≤ kEnd) ∧
    Wit.NodeDeployedB (hHost := X86.NonVacuity.codeXHost) (GuestProgram.cvOf Decode.guestW) ∧
    ∀ input : List UInt8, input.length ≤ maxInputBytes →
      ∃ (_ : XHost) (_ : AllocModel), Host.prog = X86.Code.prog ∧ Assumptions ∧ ∃ m : MachineData,
        Args (fvTarget []) stackBytes m ∧ End.inputOf m = input := by
  refine ⟨⟨le_refl _, by decide⟩, Wit.nodeDeployedB _, fun input hi => ?_⟩
  obtain ⟨hX, hA, hp, ha, m, hm, hin, -⟩ := EndGateAssume.assumptions_args (fvTarget []) rfl rfl
    (by show ([] : List UInt8).length ≤ _; simp) input hi 0 (by simp)
  exact ⟨hX, hA, hp, ha, m, hm, hin⟩

end X86Bridge.EndSpec

end
