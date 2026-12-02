module

public import X86Bridge.EndGuestPinned
public import X86.Pilot.EndGateAssume

/-!
# The gate against a vacuous `fvEndStatementP`

`fvEndStatementP_gate` instantiates the hypotheses of `EndSpec.fvEndStatementP`, and of the end statement it proves,
that are meant to hold outright: the node's stack (`hKn`, `hKf` at `Kn = 1800`), the room for the signers the node
model reads (`Wit.nodeDeployedB`, discharged inside `fvEndStatementP`), and the end statement's assumptions with its
arguments (`End.Args`) at every input of at most `End.maxInputBytes` bytes, so the deployed limit excludes no input
within it. A hypothesis that is false of every instance, as `NodeDeployedB.bound` was, fails here. It also checks
the premise the child task's pieces add (`Wit.SibsW`, 32-byte siblings) against both sides: every proof a machine
holds meets it (`Pin.sibsW_proofOf`, so `ChildRoom` asks for no machine that cannot exist), and every child the
decoder reads meets it (`Decode.decodeW_lens`' `childP`, so `WitCPin.ret` is applied to every decoded child).

Not instantiated, each a claim about the binary or the protocol rather than a closed fact: `hx` (`leanvm_fv_prove`'s
contract, with the child task's x86 congruence `Node.ChCongr` inside it), `hP` (`Pin.ProveOpen`: the prover's open
phases, which need P1, P4, P8 to P14, O1 and O3). The child task's pins (C0 to C13) are proved
(`Pin.childRoom_guest`, `childRet_guest`, `childAcc_guest`).
-/

@[expose] public section

namespace X86Bridge.EndSpec

open X86 X86.End X86.Pilot

/-- **The gate**: the hypotheses of `fvEndStatementP` meant to hold outright, held. -/
theorem fvEndStatementP_gate :
    (1800 ≤ 1800 ∧ FvPDefs.frame + 8 + 1800 ≤ kEnd) ∧
    Wit.NodeDeployedB (hHost := X86.NonVacuity.codeXHost) (GuestProgram.cvOf Decode.guestW) ∧
    (∀ input : List UInt8, input.length ≤ maxInputBytes →
      ∃ (_ : XHost) (_ : AllocModel), Host.prog = X86.Code.prog ∧ Assumptions ∧ ∃ m : MachineData,
        Args (fvTarget []) stackBytes m ∧ End.inputOf m = input) ∧
    (∀ (d : DataMem) (o : BitVec 64), Wit.SibsW (NodeAggCallees.proofOf d o)) ∧
    ∀ (vars : Nat) (input : List UInt8) (i : X86Bridge.Decode.InputW),
      X86Bridge.Decode.decodeW vars input = some i → ∀ c ∈ i.children, X86Bridge.Decode.ProofSibs c.2 := by
  refine ⟨⟨le_refl _, by decide⟩, Wit.nodeDeployedB _, fun input hi => ?_, Pin.sibsW_proofOf,
    fun _ _ _ h => (X86Bridge.Decode.decodeW_lens h).childP⟩
  obtain ⟨hX, hA, hp, ha, m, hm, hin, -⟩ := EndGateAssume.assumptions_args (fvTarget []) rfl rfl
    (by show ([] : List UInt8).length ≤ _; simp) input hi 0 (by simp)
  exact ⟨hX, hA, hp, ha, m, hm, hin⟩

end X86Bridge.EndSpec

end
