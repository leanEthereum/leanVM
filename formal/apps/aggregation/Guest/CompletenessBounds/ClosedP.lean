/-
  Guest.CompletenessBounds.ClosedP

  `main` within the deployed budget with its tree's pops (`MainCompleteP`), every family's pops instantiated:
  each child's claim lists' digests popping their slots' pushes. The deployed instance's trees and pops are in
  `ClosedDefs.lean`.
-/

module

public import Guest.Functions.Main.MainGoalsHClTBP
import Guest.Functions.Digest.ChildDigestPlaced
public import Guest.Count.Words
public import Guest.Facts.Guest
import Guest.Count.Instances
import Guest.CompletenessBounds.BoundedR
import Guest.CompletenessBounds.ClosedDefs
import Guest.Functions.VerifySub.CSig
import Guest.Functions.Bits.QueryWindowsAt
import Guest.Start

/-!
# `main` within the deployed budget, with its pops

* `completeAtDTBR_lin_mono`: a callee's bounded completeness reading fewer words holds reading more;
* `ChildListPopsHyp`, `childListPopsHyp`: each child's claim lists'
  digests popping their slots' pushes.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (DeployedLimits ChildrenOk)
open LeanVM.Guest.Functions (CompleteAtDTBR Returns RunsConsec)
open LeanVM.Guest.Functions.VerifySub (vsBoundAt vsTsAny vkBound vsExpLin vsArgs VsWordsOs VkCompleteAtBK)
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
end LeanVM.Guest.Functions.Main

namespace LeanVM.Guest.Budget

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.Functions.Main (VerifySubGoalsTBR ChildListGoalsTBR hKid hMonoX hMonoS xPlan sPlan MainPops pvH)
open LeanVM.Guest.Functions.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **Each child's claim lists' digests within `ccBM`, by trees of honest shape popping their slots' pushes**, at
the deployed frame sizes. -/
def ChildListPopsHyp : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w →
    ChildListGoalsTBR BytecodeLevel.fs BytecodeLevel.cert 0 iv s w
      (fun rd c t => Functions.Main.ccHonest (hKid s w c).ex (hMonoX s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
      (fun rd c t => Functions.Main.ccHonest (hKid s w c).es (hMonoS s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((sPlan s w).childSlots.getD c []))
      (fun c => Functions.Digest.ccBM BytecodeLevel.fs Count.wSB (hMonoX s w c) (hKid s w c).ex)
      (fun c => Functions.Digest.ccBM BytecodeLevel.fs Count.wSB (hMonoS s w c) (hKid s w c).es)

/-- **`ChildListPopsHyp` holds** (`childListGoalsTBR_honest`). -/
theorem childListPopsHyp : ChildListPopsHyp := fun _ _ _ _ hl =>
  Functions.Main.childListGoalsTBR_honest BytecodeLevel.cert (Functions.Digest.childDigestAny_ok _ _) (Functions.Digest.childDigestMono_ok _ _) hl
    Count.mainStatics.cl.ls

end
end LeanVM.Guest.Budget
