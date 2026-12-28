/-
  LeanVM.Guest.Budget.ClosedDefs

  The deployed instance's trees, words, pops and exactness hypothesis (`deployedVsT`, `deployedLeanPcsT`, `deployedLeanPcsB`,
  `mainPopsD`, `MainExactHyp`), apart from `ClosedP` and `ClosedPE`'s proofs: the executor's tracks read them before
  `main`'s budget is closed.
-/

module

public import LeanVM.Guest.B1.LeanPcs.MergePlaced
public import LeanVM.Guest.B1.Main.MergeGoals
public import LeanVM.Guest.Count.VsWordsOs
public import LeanVM.Guest.Count.Words
public import LeanVM.Guest.B1.VerifySub.BoundsB
public import LeanVM.Guest.B1.KeccakGkr.VkCW
public import LeanVM.Guest.B1.Whir.Split
public import LeanVM.Guest.B1.Main.Plan
public import LeanVM.Guest.B1.Main.KidLoopsRPops
public import LeanVM.Guest.B1.Main.MainPopsSR
public import LeanVM.Guest.B1.Main.MainWords
public import LeanVM.Guest.B1.Main.MainHonestBudgetBR
public import LeanVM.Guest.B1.Main.MainHonestE
public import LeanVM.Guest.B1.LeanPcs.Placed

namespace LeanVM.Guest.Budget

open LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Node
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
        vsTsAny Deployed.fs Count.vsWordsOs vkBound (childShape bytecode w.children[c]).1
          (childShape bytecode w.children[c]).2 t)

/-- **Raw leanPCS statement `j`'s `verify_lean_pcs_statement` tree at the deployed instance**: of the shape of a
statement at its claims' sizes (`LeanPcs.leanPcsT`). -/
def deployedLeanPcsT (s : NodeStatement) (w : NodeWitness) : ℕ → Tree → Prop :=
  fun j => B1.LeanPcs.leanPcsT (B1.Main.hWj s w j)

/-- **Raw leanPCS statement `j`'s `verify_lean_pcs_statement` words at the deployed instance**: its shape's
(`LeanPcs.leanPcsB`). -/
noncomputable def deployedLeanPcsB (s : NodeStatement) (w : NodeWitness) : ℕ → ℕ :=
  fun j => B1.LeanPcs.leanPcsB (B1.Main.hWj s w j)

end
end LeanVM.Guest.Budget

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node

@[expose] public section

/-- `verify_sub`'s honest entries for child `c`: its hints. -/
def pvH (bc : List K) (iv : Digest256) (w : NodeWitness) (c : ℕ) : List Pop :=
  (w.children[c]?.map fun ch => Hints.childHints bc iv ch).getD []

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (bytecode)
open LeanVM.Guest.B1.Main (xPlan sPlan pPlan MainPops pvH)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **The merge's `merge_lean_pcs_statements` tree at the deployed instance**: of the shape of a merge of its two
statements' claim hashes. -/
def deployedMergeT (s : NodeStatement) (w : NodeWitness) : ℕ → Tree → Prop :=
  fun _ => (B1.LeanPcs.mergeShp stmtHashShp (B1.Main.hMergeH s w).1.length (B1.Main.hMergeH s w).2.length).Holds
    coreProgram

/-- **The merge's `merge_lean_pcs_statements` words at the deployed instance**: its shape's
(`LeanPcs.mergeStmtsB`). -/
noncomputable def deployedMergeB (s : NodeStatement) (w : NodeWitness) : ℕ → ℕ :=
  fun _ => B1.LeanPcs.mergeStmtsB stmtHashShp (B1.Main.hMergeH s w).1.length (B1.Main.hMergeH s w).2.length

/-- **`main`'s callees' honest entries**: the three claim lists', the duplicates', the raw signatures', the raw
leanPCS statements', the DA check's, the children's (their claim lists' slots' pushes, `verify_sub`'s hints), the
merge's, the batching's. -/
noncomputable def mainPopsD (iv : Digest256) (s : NodeStatement) (w : NodeWitness) : MainPops :=
  B1.Main.mainPopsH
    (fun _ => Hints.listPushes "claims" (s.claims.xmss.map B1.Main.xCells))
    (fun _ => Hints.listPushes "claims" (s.claims.sphincs.map B1.Main.sCells))
    (fun _ => Hints.listPushes "claims" (s.claims.leanPcs.map B1.Main.pCells))
    (fun _ => B1.Main.kidStPopsH (fun c => Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
      (fun c => Hints.childSlotPushes ((sPlan s w).childSlots.getD c []))
      (fun c => Hints.childSlotPushes ((pPlan s w).childSlots.getD c [])) s w)
    (fun _ => B1.Main.kidPfPopsH (pvH bytecode iv w) w) s w

/-- **The families still open, every node exact**: at the deployed instance, `main_loop3`, `main_loop4`, the raw
leanPCS statements' loop, the children's loops and the merge's loop complete by trees of their predicates whose every node is exact on
the memory, the values at the cells `cert`. -/
def MainExactHyp (cert : FnId → V → ℕ) : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    B1.Main.MainGoalsRE Deployed.fs cert 0 iv s w Count.wSK
      (B1.Main.mainPredsHP Deployed.fs Count.wSB Count.wSK (deployedLeanPcsB s w)
        (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) (deployedMergeB s w) (deployedLeanPcsT s w)
        (deployedVsT w) (deployedMergeT s w) iv s w (mainPopsD iv s w))
      (B1.Main.mainBsH Deployed.fs Count.wSB Count.wSK (deployedLeanPcsB s w)
        (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) (deployedMergeB s w) s w)

end
end LeanVM.Guest.Budget
