/-
  Guest.CompletenessBounds.ClosedDefs

  The deployed instance's trees, pops and exactness hypothesis (`deployedVsT`, `mainPopsD`, `MainExactHyp`), apart
  from `ClosedP` and `ClosedPE`'s proofs: the executor's tracks read them before `main`'s budget is closed.
-/

module

public import Guest.Count.VsWordsOs
public import Guest.Count.Words
public import Guest.Functions.VerifySub.BoundsB
public import Guest.Functions.KeccakGkr.VkCW
public import Guest.Functions.Whir.Split
public import Guest.Functions.Main.Plan
public import Guest.Functions.Main.L5RPops
public import Guest.Functions.Main.MainPopsSR
public import Guest.Functions.Main.MainWords
public import Guest.Functions.Main.MainHonestBudgetBR
public import Guest.Functions.Main.MainHonestE

namespace LeanVM.Guest.Budget

open LeanVM.Guest LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Guest.End (bytecode)
open LeanVM.Guest.Functions.VerifySub (vsTsAny vkBound)

@[expose] public section

/-- **Child `c`'s `verify_sub` tree at the deployed instance**: its stack log among
`open_stacked`'s arms, `20` to `30`, its callees calls of their names within their bounds at the
child's announced stack log and rate (`vsTsAny`). -/
def deployedVsT (w : NodeWitness) (c : ℕ) (t : Tree) : Prop :=
  ∀ hc : c < w.children.length,
    (childShape bytecode w.children[c]).1 - Functions.Whir.minOpenLog < Functions.Whir.openArms ∧
      (20 ≤ (childShape bytecode w.children[c]).1 ∧ (childShape bytecode w.children[c]).1 ≤ 30 ∧
        vsTsAny BytecodeLevel.fs Count.vsWordsOs vkBound (childShape bytecode w.children[c]).1
          (childShape bytecode w.children[c]).2 t)

end
end LeanVM.Guest.Budget

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node Common

@[expose] public section

/-- `verify_sub`'s honest entries for child `c`: its hints. -/
def pvH (bc : List K) (iv : Digest256) (w : NodeWitness) (c : ℕ) : List Pop :=
  (w.children[c]?.map fun ch => Hints.childHints bc iv ch).getD []

end
end LeanVM.Guest.Functions.Main

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash Common
open LeanVM.Guest.End (bytecode)
open LeanVM.Guest.Functions.Main (xPlan sPlan MainPops pvH)
open LeanVM.Guest.Functions.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **`main`'s callees' honest entries**: the claim lists', the duplicates', the raw signatures', the DA check's,
the children's (their claim lists' slots' pushes, `verify_sub`'s hints), the batching's. -/
noncomputable def mainPopsD (iv : Digest256) (s : NodeStatement) (w : NodeWitness) : MainPops :=
  Functions.Main.mainPopsH
    (fun _ => Hints.listPushes "claims" (s.claims.xmss.map fun c ↦ Hints.claimCells c.1.root c.1.parameter c.2))
    (fun _ => Hints.listPushes "claims"
      (s.claims.sphincs.map fun c ↦ Hints.claimCells c.1.publicSeed c.1.root c.2))
    (fun _ => Functions.Main.l5PopsH (fun c => Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
      (fun c => Hints.childSlotPushes ((sPlan s w).childSlots.getD c [])) (pvH bytecode iv w) s w) s w

/-- **The families still open, every node exact**: at the deployed instance, `main_loop2`, `main_loop3` and the children's loop
complete by trees of their predicates whose every node is exact on the memory. -/
def MainExactHyp : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    Functions.Main.MainGoalsRE BytecodeLevel.fs BytecodeLevel.cert 0 iv s w Count.wSK
      (Functions.Main.mainPredsHP BytecodeLevel.fs Count.wSB Count.wSK (Functions.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)
        (deployedVsT w) s w (mainPopsD iv s w))
      (Functions.Main.mainBsH BytecodeLevel.fs Count.wSB Count.wSK (Functions.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) s w)

end
end LeanVM.Guest.Budget
