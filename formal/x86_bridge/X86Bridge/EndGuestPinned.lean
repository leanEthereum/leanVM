module

public import X86Bridge.WitPinned
public import X86Bridge.WitDeployedTop
public import X86Bridge.WitRoom

/-!
# The end statement with the model's pins as its definition and the deployed limits as one length bound

`fvEndStatementP` is `EndSpec.fvEndStatementN` for the node model `pinned codeXHost H` (`WitPinned`): `count`, `plan`,
`sums`, `value`, `dcells`, `daDigest`, `digest`, `witX` and `witS` are `formal/`'s functions, so `CountOk`, `PlanOk`,
`WitPin`, `DcellsPin`, `DaPin`, the digest equation and `SumsPin` are no hypotheses. The deployed limits are no
hypothesis either: the input's length is the end statement's precondition (`X86.End.Args.inputMax`, at most
`X86.End.maxInputBytes`), which `NodeRel` is restricted to, and the room in a loaded image for each signer's element is
proved (`Wit.nodeDeployedB`). `EndPinnedGate` instantiates the hypotheses meant to hold outright.
-/

@[expose] public section

namespace X86Bridge.EndSpec

open X86 X86.Alloc X86.AllocModel X86.End X86.Pilot X86.Pilot.FvPModel
open LeanVM LeanVM.Guest LeanVM.Node
open X86Bridge.EndModel (NodeRel vars0)
open X86Bridge.GuestProgram (cvOf compiledOf_guest)
open X86Bridge.Wit

/-- **`FvEndStatement` for the canonical guest's bytes**, over the node model `pinned codeXHost H` whose other fields
`H` are the batching (`batch`), the child task (`witC`) and the prover (`prove`). Assumed: `hKn`, `hKf` (the node's
stack within the frame, numeric), `hx` (`leanvm_fv_prove`'s whole contract over that model), `hbatch` and `hwitC`
(those two callees' models are `formal/`'s on their shapes), `hnz` (`NoZeroDa`: `formal/`'s `daPick` is the binary's
`da_pick`; not a computational assumption, see its doc), `PO` (the prover's phases), `CV` (`ChildrenVerified`: where
the model returns, `formal/`'s `childOf` accepts every child; false for today's child task, see its doc). -/
theorem fvEndStatementP {Kn : Nat} (hKn : 1800 ≤ Kn) (hKf : FvPDefs.frame + 8 + Kn ≤ kEnd) (H : NodeAggModel.Fns)
    (hx : ∀ (hX : XHost) (hAl : AllocModel), Host.prog = X86.Code.prog → Assumptions →
      @X86Open hX hAl ⟨pinned X86.NonVacuity.codeXHost H⟩ kEnd Kn)
    (hbatch : BatchPin H)
    (hwitC : WitCPin H gTable.toList gTable (deployedSeed guestProgram)
      (progOf (cvOf Decode.guestW)).nTable (progOf (cvOf Decode.guestW)).iv
      (NodeAggModel.tz (progOf (cvOf Decode.guestW)).nOps))
    (hnz : NoZeroDa (cvOf Decode.guestW)) (PO : ProveObl H (guestOfC (cvOf Decode.guestW)))
    (CV : ChildrenVerified (pinned X86.NonVacuity.codeXHost H) (cvOf Decode.guestW)) :
    FvEndStatement Decode.guestBytes :=
  fvEndStatementN (M := ⟨pinned X86.NonVacuity.codeXHost H⟩) hKn hKf hx
    (countOk_pinned _ _) (planOk_pinned _ _) (witPin_pinned _ _) (dcellsPin_pinned _ _) (daPin_pinned _ _)
    (digest_pinned _ _) (sumsPin_pinned _ _ _) hbatch hwitC (nodeDeployed_of (nodeDeployedB _)) hnz
    ⟨PO.exec, PO.defined, PO.stream, PO.openings, PO.shape⟩ CV

end X86Bridge.EndSpec

end
