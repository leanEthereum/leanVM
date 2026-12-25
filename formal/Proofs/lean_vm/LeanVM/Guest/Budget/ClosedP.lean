/-
  LeanVM.Guest.Budget.ClosedP

  `main` within the deployed budget with its tree's pops, every family's pops instantiated: each child's claim
  lists' digests popping their slots' pushes. The deployed instance's trees and pops are in `ClosedDefs.lean`.
-/

module

public import LeanVM.Guest.B1.Main.MainGoalsHClTBP
import LeanVM.Guest.B1.Digest.ChildDigestPlaced
public import LeanVM.Guest.Count.Words
public import LeanVM.Facts.Guest
import LeanVM.Guest.Count.Instances
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.Budget.ClosedDefs
import LeanVM.Guest.B1.VerifySub.CSig
import LeanVM.Guest.B1.Bits.QueryWindowsAt
import LeanVM.Guest.Start

/-!
# `main` within the deployed budget, with its pops

* `completeAtDTBR_lin_mono`: a callee's bounded completeness reading fewer words holds reading more;
* `ChildListPopsHyp`, `childListPopsHyp`: each child's three claim lists' digests popping their slots' pushes.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (DeployedLimits ChildrenOk)
open LeanVM.Guest.B1 (CompleteAtDTBR Returns RunsConsec)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vsTsAny vkBound vsExpLin vsArgs VsWordsOs)
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.Budget (deployedVsT)

@[expose] public section

/-- A callee's bounded completeness reading fewer words holds reading more. -/
theorem completeAtDTBR_lin_mono {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId}
    {Lin Lin' : Layout} {args : List E} {Out : List E → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (hm : ∀ rd, MemL rd Lin' → MemL rd Lin) (hr : ∀ i, RegionL Lin i → RegionL Lin' i)
    (h : CompleteAtDTBR fs cert κ f Lin args Out T B) : CompleteAtDTBR fs cert κ f Lin' args Out T B :=
  h.linMono hm hr

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.B1.Main (VerifySubGoalsTBR ChildListGoalsTBR hKid hMonoX hMonoS hMonoP xPlan sPlan pPlan MainPops pvH)
open LeanVM.Guest.B1.Digest (listFns5 listFns3)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **Each child's three claim lists' digests within `ccBM`, by trees of honest shape popping their slots' pushes**,
each at its entry size, at the deployed frame sizes, the values at the cells `cert`. -/
def ChildListPopsHyp (cert : FnId → V → ℕ) : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w →
    ChildListGoalsTBR Deployed.fs cert 0 iv s w
      (fun rd c t => B1.Main.ccHonest listFns5 (hKid s w c).ex (hMonoX s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
      (fun rd c t => B1.Main.ccHonest listFns5 (hKid s w c).es (hMonoS s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((sPlan s w).childSlots.getD c []))
      (fun rd c t => B1.Main.ccHonest listFns3 (hKid s w c).ep (hMonoP s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((pPlan s w).childSlots.getD c []))
      (fun c => B1.Digest.ccBM listFns5 Deployed.fs Count.wSB (hMonoX s w c) (hKid s w c).ex)
      (fun c => B1.Digest.ccBM listFns5 Deployed.fs Count.wSB (hMonoS s w c) (hKid s w c).es)
      (fun c => B1.Digest.ccBM listFns3 Deployed.fs Count.wSB (hMonoP s w c) (hKid s w c).ep)

/-- **`ChildListPopsHyp` holds** (`childListGoalsTBR_honest`). -/
theorem childListPopsHyp (cert : FnId → V → ℕ) : ChildListPopsHyp cert := fun _ _ _ _ hl =>
  B1.Main.childListGoalsTBR_honest cert (fun _ hW => B1.Digest.childDigestAny_ok hW _ _)
    (fun _ hW => B1.Digest.childDigestMono_ok hW _ _) hl Count.mainStatics.cl.ls

end
end LeanVM.Guest.Budget
