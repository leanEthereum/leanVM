module

public import X86Bridge.WitPinned
public import X86Bridge.WitDeployedTop
public import X86Bridge.WitRoom
public import X86Bridge.PinPhases
public import X86Bridge.PinChild

/-!
# The end statement with the model's pins as its definition and the deployed limits as one length bound

`fvEndStatementP` is `EndSpec.fvEndStatementN` for the node model `pinned codeXHost D` (`WitPinned`): `count`,
`plan`, `sums`, `value`, `dcells`, `daDigest`, `digest`, `witX` and `witS` are `formal/`'s functions, `batch`, `prove`
and `witC` the Rust models (`prove` over its phase callees `D`, `witC` the child arm `Node.childTask`), so `CountOk`,
`PlanOk`, `WitPin`, `DcellsPin`, `DaPin`, the digest equation, `SumsPin` and `BatchPin` are no hypotheses; `WitCPin` is
its three pieces over holding machines (`Pin.witCPin_model`), and `ProveObl` the prover's open obligations
(`Pin.ProveOpen`, the proved phases plugged in by `Pin.proveObl_open`). The deployed limits are no hypothesis either:
the input's length is the end statement's precondition (`X86.End.Args.inputMax`, at most `X86.End.maxInputBytes`),
which `NodeRel` is restricted to, and the room in a loaded image for each signer's element is proved
(`Wit.nodeDeployedB`). `EndPinnedGate` instantiates the hypotheses meant to hold outright.
-/

@[expose] public section

namespace X86Bridge.EndSpec

open X86 X86.Alloc X86.AllocModel X86.End X86.Pilot X86.Pilot.FvPModel
open LeanVM LeanVM.Guest LeanVM.Node
open X86Bridge.EndModel (NodeRel vars0)
open X86Bridge.GuestProgram (cvOf compiledOf_guest)
open X86Bridge.Wit

/-- **`FvEndStatement` for the canonical guest's bytes**, over the node model `pinned codeXHost D`, whose child task
is `Node.childTask` (`witC_pinned`) and whose prover is `LeanVmCore.Prover.prove D`. Assumed:
- `hKn`, `hKf`: the node's stack within the frame (numeric).
- `hx`: `leanvm_fv_prove`'s whole contract over that model, for every host `hX`. Inside it, besides the binary's
  functions meeting their contracts: the binary computes the three Rust models (`batch`, `prove` over `D`, `witC`);
  for `witC`, the x86 congruence `Node.ChCongr` (`chRes` agrees on machines holding the same values, used by
  `NodeChildCongr.resW_child`) and the transfer of `childTask`, fixed at `codeXHost`, to the host `hX` the contract is
  stated at.
- `hroom`, `hret`, `hacc` (`Pin.ChildRoom`, `ChildRet`, `ChildAcc`, C0 to C13): the child task's model is `formal/`'s
  `childOf` (the unchecked replay and `gen_verify`'s caps) on proofs whose siblings are 32 bytes, through machines
  holding a child's values (`Pin.witCPin_model`).
- `hP` (`Pin.ProveOpen`): the prover model's open phases (P1 executor, P4 stack, P8 to P14, O1, O3).
-/
theorem fvEndStatementP {Kn : Nat} (hKn : 1800 ≤ Kn) (hKf : FvPDefs.frame + 8 + Kn ≤ kEnd)
    (D : X86.Model.LeanVmCore.Prover.Deps)
    (hx : ∀ (hX : XHost) (hAl : AllocModel), Host.prog = X86.Code.prog → Assumptions →
      @X86Open hX hAl ⟨pinned X86.NonVacuity.codeXHost D⟩ kEnd Kn)
    (hroom : Pin.ChildRoom X86.NonVacuity.codeXHost gTable.toList gTable (deployedSeed guestProgram)
      (progOf (cvOf Decode.guestW)).nTable (progOf (cvOf Decode.guestW)).iv
      (NodeAggModel.tz (progOf (cvOf Decode.guestW)).nOps))
    (hret : Pin.ChildRet X86.NonVacuity.codeXHost gTable.toList gTable (deployedSeed guestProgram)
      (progOf (cvOf Decode.guestW)).nTable (progOf (cvOf Decode.guestW)).iv
      (NodeAggModel.tz (progOf (cvOf Decode.guestW)).nOps))
    (hacc : Pin.ChildAcc X86.NonVacuity.codeXHost gTable.toList gTable (deployedSeed guestProgram)
      (progOf (cvOf Decode.guestW)).nTable (progOf (cvOf Decode.guestW)).iv
      (NodeAggModel.tz (progOf (cvOf Decode.guestW)).nOps))
    (hP : Nonempty (Pin.ProveOpen D)) :
    FvEndStatement Decode.guestBytes :=
  fvEndStatementN (M := ⟨pinned X86.NonVacuity.codeXHost D⟩) hKn hKf hx
    (countOk_pinned _ _) (planOk_pinned _ _) (witPin_pinned _ _) (dcellsPin_pinned _ _)
    (daPin_pinned _ _) (digest_pinned _ _) (sumsPin_pinned _ _ _) (batchPin_pinned _ _)
    (Pin.witCPin_model (witC_pinned _ D) hroom hret hacc)
    (nodeDeployed_of (nodeDeployedB _))
    (Pin.proveObl_open hP (F := pinned X86.NonVacuity.codeXHost D) rfl)

end X86Bridge.EndSpec

end
