/-
  LeanVM.Guest.Budget.ClosedDefs

  The deployed instance's trees, pops and exactness hypothesis (`deployedVsT`, `mainPopsD`, `MainExactHyp`), apart
  from `ClosedP` and `ClosedPE`'s proofs: the executor's tracks read them before `main`'s budget is closed.
-/

module

public import LeanVM.Guest.Count.VsWordsOs
public import LeanVM.Guest.Count.Words
public import LeanVM.Guest.B1.VerifySub.BoundsB
public import LeanVM.Guest.B1.KeccakGkr.VkCW
public import LeanVM.Guest.B1.Whir.Split
public import LeanVM.Guest.B1.Main.Plan
public import LeanVM.Guest.B1.Main.L5RPops
public import LeanVM.Guest.B1.Main.MainPopsSR
public import LeanVM.Guest.B1.Main.MainWords
public import LeanVM.Guest.B1.Main.MainHonestBudgetBR
public import LeanVM.Guest.B1.Main.MainHonestE

open EthLib.Cryptography.Hash.Keccak (Lanes4)

namespace LeanVM.Guest.Budget

open LeanVM.Guest LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Guest.End (bytecode)
open LeanVM.Guest.B1.VerifySub (vsTsAny vkBound)

@[expose] public section

/-- **Child `c`'s `verify_sub` tree at the deployed instance**: its stack log among
`open_stacked`'s arms, `20` to `30`, its callees calls of their names within their bounds at the
child's announced stack log and rate (`vsTsAny`). -/
def deployedVsT (w : NodeWitness) (c : ℕ) (t : Tree) : Prop :=
  ∀ hc : c < w.children.length,
    (childShape bytecode w.children[c]).1 - B1.Whir.minOpenLog < B1.Whir.openArms ∧
      (20 ≤ (childShape bytecode w.children[c]).1 ∧ (childShape bytecode w.children[c]).1 ≤ 30 ∧
        vsTsAny B2C.fs Count.vsWordsOs vkBound (childShape bytecode w.children[c]).1
          (childShape bytecode w.children[c]).2 t)

end
end LeanVM.Guest.Budget

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node

@[expose] public section

/-- `verify_sub`'s honest entries for child `c`: its hints. -/
def pvH (bc : List K) (seed : Lanes4) (w : NodeWitness) (c : ℕ) : List Pop :=
  (w.children[c]?.map fun ch => Hints.childHints bc seed ch).getD []

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (bytecode)
open LeanVM.Guest.B1.Main (xPlan sPlan MainPops pvH)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **`main`'s callees' honest entries**: the claim lists', the duplicates', the raw signatures', the DA check's,
the children's (their claim lists' slots' pushes, `verify_sub`'s hints), the batching's. -/
noncomputable def mainPopsD (seed : Lanes4) (s : NodeStatement) (w : NodeWitness) : MainPops :=
  B1.Main.mainPopsH
    (fun _ => Hints.listPushes "claims" (s.claims.xmss.map fun c ↦ Hints.claimCells (xmssRoot c)
        (xmssParam c) c.2))
    (fun _ => Hints.listPushes "claims"
      (s.claims.sphincs.map fun c ↦ Hints.claimCells (sphincsSeed c) (sphincsRoot c) c.2))
    (fun _ => B1.Main.l5PopsH (fun c => Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
      (fun c => Hints.childSlotPushes ((sPlan s w).childSlots.getD c [])) (pvH bytecode seed w) s w) s w

/-- **The families still open, every node exact**: at the deployed instance, `main_loop2`, `main_loop3` and the children's loop
complete by trees of their predicates whose every node is exact on the memory. -/
def MainExactHyp : Prop :=
  ∀ seed s w, NodeRelation bytecode seed s w → GuestLimits s w → ChildrenOk bytecode seed w →
    B1.Main.MainGoalsRE B2C.fs B2C.cert 0 seed s w Count.wSK
      (B1.Main.mainPredsHP B2C.fs Count.wSB Count.wSK (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)
        (deployedVsT w) s w (mainPopsD seed s w))
      (B1.Main.mainBsH B2C.fs Count.wSB Count.wSK (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) s w)

end
end LeanVM.Guest.Budget
