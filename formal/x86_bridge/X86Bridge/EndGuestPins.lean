module

public import X86Bridge.EndGuest
public import X86Bridge.WitRelNode
public import X86.Pilot.NonVacuity

/-!
# The end statement with the node's obligation from the model's pins

`fvEndStatementN` is `EndSpec.fvEndStatementG` with `hN : NodeRel M.F (cvOf Decode.guestW)` replaced by what
`Wit.nodeRel_of` derives it from: a choice of each callee model of `M.F` (`hplan` to `hwitC`, each tied to its callee's
contract), the input's deployed limits (`NodeDeployed`), `hnz` (`NoZeroDa`, where `formal/`'s `daPick` is the binary's
`da_pick`), and the prover's obligations (`ProveObl`, `ChildrenVerified`). The guest's values (`GFacts`) are discharged
from `GuestTable.progOf_guest`.
-/

@[expose] public section

namespace X86Bridge.EndSpec

open X86 X86.Alloc X86.AllocModel X86.End X86.Pilot X86.Pilot.FvPModel
open LeanVM LeanVM.Guest LeanVM.Node
open X86Bridge.EndModel (NodeRel vars0)
open X86Bridge.GuestProgram (cvOf compiledOf_guest)
open X86Bridge.Wit

/-- **The deployed guest's values**: its IV is the seed's, its table the stacked bytecode, which is not empty. -/
theorem gFacts_guest : GFacts (cvOf Decode.guestW) gTable (deployedSeed guestProgram) := by
  have h := GuestTable.progOf_guest
  have ht : (progOf (cvOf Decode.guestW)).table.length = (bytecodeWords guestProgram).length := by
    simp only [h, List.length_map]
  have e : (progOf (cvOf Decode.guestW)).table.length = (progOf (cvOf Decode.guestW)).nTable := by
    simp [progOf, stackedM]
  have hn : (progOf (cvOf Decode.guestW)).nTable = gTable.size := by
    rw [← e, ht]
    exact List.size_toArray.symm
  refine ⟨?_, ?_, hn, ?_⟩
  · rw [h]
  · rw [h, gTable_toList]
  · rw [← hn, h]
    show 0 < 16 * 2 ^ 19
    norm_num

/-- **`FvEndStatement` for the canonical guest's bytes** with the node's obligation derived from the model's pins.
Assumed (beyond `fvEndStatementG`'s `hx`, `hC`, `hKn`, `hKf`): each callee model of `M.F` on its shape (`hplan` the
plan, `hwit` the signer tasks, `hdc` the claim's cells, `hda` `da::digest`, `hdig` `statement_digest`, `hsums`
`bytecode_sums` and `from_sums`, `hbatch` the batching, `hwitC` the child task); `hlim` the input's deployed limits;
`hnz` that the published child root's DA digest is not zeros (`NoZeroDa`); `PO` the prover's phases; `CV` that where
the model returns `formal/`'s `childOf` accepts every child (`ChildrenVerified`). -/
theorem fvEndStatementN {M : Ms} {Kn : Nat} (hKn : 1800 ≤ Kn) (hKf : FvPDefs.frame + 8 + Kn ≤ kEnd)
    (hx : ∀ (hX : XHost) (hAl : AllocModel), Host.prog = X86.Code.prog → Assumptions → @X86Open hX hAl M kEnd Kn)
    (hC : CountOk M.F)
    (hplan : X86Bridge.Plan.PlanOk M.F) (hwit : WitPin X86.NonVacuity.codeXHost M.F)
    (hdc : DcellsPin M.F) (hda : X86Bridge.Digest.DaPin M.F)
    (hdig : M.F.digest = X86Bridge.Digest.sdV M.F.daDigest) (hsums : SumsPin M.F gTable)
    (hbatch : BatchPin M.F)
    (hwitC : WitCPin M.F gTable.toList gTable (deployedSeed guestProgram)
      (progOf (cvOf Decode.guestW)).nTable (progOf (cvOf Decode.guestW)).iv
      (NodeAggModel.tz (progOf (cvOf Decode.guestW)).nOps))
    (hlim : NodeDeployed (hHost := X86.NonVacuity.codeXHost) (cvOf Decode.guestW))
    (hnz : NoZeroDa (cvOf Decode.guestW)) (PO : ProveObl M.F (guestOfC (cvOf Decode.guestW)))
    (CV : ChildrenVerified M.F (cvOf Decode.guestW)) : FvEndStatement Decode.guestBytes :=
  fvEndStatementG hKn hKf hx hC
    (nodeRel_of gFacts_guest ⟨countLt_of hC, hplan, hwit, hdc, hda, hdig, hsums, hbatch, hwitC⟩ hlim hnz PO CV)

end X86Bridge.EndSpec

end
