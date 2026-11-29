/-
  Aggregation.Guest.Budget.ClosedP

  `main` within the deployed budget with its tree's pops (`MainCompleteP`), every family's pops instantiated:
  each child's claim lists' digests popping their slots' pushes. The deployed instance's trees and pops are in
  `ClosedDefs.lean`.
-/

module

public import Aggregation.Guest.Budget.ClosedDefs
public import Aggregation.Guest.Budget.DeployedBudget
public import Aggregation.Guest.Count.VsWordsOs
public import Aggregation.Guest.B1.Main.VerifySubGoals
public import Aggregation.Guest.B2C.RunsConsec
public import Aggregation.Guest.B1.Whir.CRecHos
public import Aggregation.Guest.B1.Place.ArmPops
public import Aggregation.Guest.B1.Place.OsFinal
public import Aggregation.Guest.B1.Main.L5RPops
public import Aggregation.Guest.B1.Main.MainPopsSR
public import Aggregation.Guest.B1.Main.MainGoalsClR
public import Aggregation.Guest.B1.Main.MainGoalsHClTBP

/-!
# `main` within the deployed budget, with its pops

* `completeAtDTBR_lin_mono`: a callee's bounded completeness reading fewer words holds reading more;
* `ChildListPopsHyp`, `childListPopsHyp`: each child's claim lists'
  digests popping their slots' pushes.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (DeployedLimits ChildrenOk)
open LeanVM.Guest.B1 (CompleteAtDTBR Returns RunsConsec)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vsTsAny vkBound vsExpLin vsArgs VsWordsOs VkCompleteAtBK)
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.Budget (deployedVsT)

@[expose] public section

/-- A callee's bounded completeness reading fewer words holds reading more. -/
theorem completeAtDTBR_lin_mono {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId}
    {Lin Lin' : Layout} {args : List E} {Out : List E → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (hm : ∀ rd, MemL rd Lin' → MemL rd Lin) (hr : ∀ i, RegionL Lin i → RegionL Lin' i)
    (h : CompleteAtDTBR fs cert κ f Lin args Out T B) : CompleteAtDTBR fs cert κ f Lin' args Out T B := by
  intro fp
  obtain ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hR⟩ := h fp
  refine ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hM => ?_⟩
  obtain ⟨t, ⟨hn', hv, hb, hp, ht, hlo, hdd⟩, hT⟩ := hR rd hl (by
    rw [memL_append] at hM ⊢; exact ⟨hM.1, hm rd hM.2⟩)
  exact ⟨t, ⟨hn', hv, hb, hp, ht, loadsIn_mono t _ hr hlo, hdd⟩, hT⟩

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.B1.Main (VerifySubGoalsTBR ChildListGoalsTBR hKid hMonoX hMonoS xPlan sPlan MainPops pvH)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **Each child's claim lists' digests within `ccBM`, by trees of honest shape popping their slots' pushes**, at
the deployed frame sizes. -/
def ChildListPopsHyp : Prop :=
  ∀ seed s w, NodeRelation bytecode seed s w → GuestLimits s w →
    ChildListGoalsTBR B2C.fs B2C.cert 0 seed s w
      (fun rd c t => B1.Main.ccHonest (hKid s w c).ex (hMonoX s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
      (fun rd c t => B1.Main.ccHonest (hKid s w c).es (hMonoS s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((sPlan s w).childSlots.getD c []))
      (fun c => B1.Digest.ccBM B2C.fs Count.wSB (hMonoX s w c) (hKid s w c).ex)
      (fun c => B1.Digest.ccBM B2C.fs Count.wSB (hMonoS s w c) (hKid s w c).es)

/-- **`ChildListPopsHyp` holds** (`childListGoalsTBR_honest`). -/
theorem childListPopsHyp : ChildListPopsHyp := fun _ _ _ _ hl =>
  B1.Main.childListGoalsTBR_honest B2C.cert hl Count.mainStatics.ls

end
end LeanVM.Guest.Budget
