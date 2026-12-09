/-
  LeanVM.Guest.Budget.ClosedPEKL5

  `main`'s children loop at the deployed instance, every node exact and its tree `KO`: `MainKHyp`'s children loop
  field, given each child's `verify_sub` call's trees `KO` and the loop's words below `2^64 - 1`.
-/

module

public import LeanVM.Guest.Budget.ClosedPEK
public import LeanVM.Guest.B1.Main.L5KO
public import LeanVM.Guest.B1.Main.MainGoalsHClTBP
import LeanVM.Guest.B1.Digest.CcOwn
import LeanVM.Guest.B1.Digest.StatementKO
import LeanVM.Guest.B1.Digest.MonoOwnK
import LeanVM.Guest.Count.Instances
import LeanVM.Guest.Budget.BoundedE
import LeanVM.Guest.Start
import LeanVM.Guest.B1.Main.MainWords
import LeanVM.Guest.Complete
import Mathlib.Tactic.NormNum

/-!
# The children loop, `KO`, at the deployed instance

* `sd_ko`: a valid `statement_digest` tree returning the digest of its cells is `KO`.
* `VsKHyp`: `VsExactHyp`, each tree also `KO`.
* `L5WordsHyp`: the children loop's words bound below `2^64 - 1`; `l5Words_of_size`: it holds within the deployed
  budget's size.
* `childDigestAnyX_ko`, `childDigestMonoX_ko`: a child's claim list's digest by a tree also `KO`, on either walk.
* `mainKHyp_l5`: `MainKHyp`'s children loop field from them; `mainKHyp_l5S`: the same within the deployed budget's
  size, from `VsKHyp` alone.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.End (bytecode bytecode_length work words_le_of_size)
open LeanVM.Guest.B1.Main (VerifySubGoalsTBR KO pvH)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **A valid `statement_digest` tree returning the digest of its cells is `KO`.** -/
theorem sd_ko (rd : Reader) (t : Memory.Tree) (args rets : List E) (hn : t.name = fn_idx% «statement_digest»)
    (hv : t.Valid coreProgram rd args rets) (hO : B1.Digest.StatementDigestOut rd args rets) : KO t :=
  let h := B1.Digest.statement_digest_kspec hn hv hO
  ⟨h.1.toOn, h.2⟩

/-- **Each child's `verify_sub` call at the deployed instance, every node exact, its tree `KO`.** -/
def VsKHyp : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → ChildrenOk bytecode iv w →
    VerifySubGoalsTBR B2C.fs B2C.cert 0 iv s w
      (fun rd c t ↦ ((deployedVsT w c t ∧ SameStreams (t.pops coreProgram rd) (pvH bytecode iv w c)) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KO t)
      (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)

/-- **The children loop's words bound below `2^64 - 1`** at the deployed instance, when there are children. -/
def L5WordsHyp : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    (B1.Main.hm B2C.fs 0 iv s w).nc ≠ 0 →
    (B1.Main.mainBsH B2C.fs Count.wSB Count.wSK (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) s w).B5 ≤
      2 ^ 64 - 1

/-- **The children loop's words bound is below `2^64 - 1`** within the deployed budget's size. -/
theorem l5Words_of_size {iv : Digest256} {s : NodeStatement} {w : NodeWitness} (hr : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) (hs : (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30)
    (h0 : (B1.Main.hm B2C.fs 0 iv s w).nc ≠ 0) :
    (B1.Main.mainBsH B2C.fs Count.wSB Count.wSK (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) s w).B5 ≤
      2 ^ 64 - 1 := by
  have h1 := B1.Main.Bmain_le B2C.fs Count.wSB Count.wSK (vsBoundAt Count.vsWordsOs vkBound)
    Count.mainStatics.dv.tk hr hl
  have h2 := words_le_of_size hs
  have h3 : (B1.Main.mainBsH B2C.fs Count.wSB Count.wSK (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)
      s w).B5 ≤ B1.Main.Bmain B2C.fs Count.wSB Count.wSK (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) 0
        iv s w := B1.Main.b5_le_mainBH h0
  exact h3.trans (h1.trans (le_trans h2 (by norm_num)))

/-- **A child's claim list's digest on the walk by hinted indices, by a tree also `KO`.** -/
theorem childDigestAnyX_ko (fs : FnId → ℕ) (cert : FnId → V → ℕ) : B1.Main.ChildDigestAnyX fs cert KO :=
  fun hκ hn hl hL hmem hR2 hR3 hLS d0 d1 hd =>
    (B1.Digest.childDigestAny_okKO fs cert hκ hn hl hL hmem hR2 hR3 hLS d0 d1 hd).mono le_rfl
      fun _ _ h => ⟨h.1.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **A child's claim list's digest on the gap walk, by a tree also `KO`.** -/
theorem childDigestMonoX_ko (fs : FnId → ℕ) (cert : FnId → V → ℕ) : B1.Main.ChildDigestMonoX fs cert KO :=
  fun hκ hn hl hL hinc hend hmem hR2 hR3 hLS d0 d1 hd =>
    (B1.Digest.childDigestMono_okKO fs cert hκ hn hl hL hinc hend hmem hR2 hR3 hLS d0 d1 hd).mono le_rfl
      fun _ _ h => ⟨h.1.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **`MainKHyp`'s children loop field**: the loop at the deployed instance with its pops, every node exact, its
tree `KO`. -/
def MainKHypL5 : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    (B1.Main.hm B2C.fs 0 iv s w).nc ≠ 0 →
    B1.CompleteAtDTBR B2C.fs B2C.cert 23 fn_idx% «main_loop4» (B1.Main.hLmain B2C.fs 0 iv s w)
      ((B1.Main.hm B2C.fs 0 iv s w).l5Args 1) (B1.Returns [])
      (B1.Main.mainPredsHP B2C.fs Count.wSB Count.wSK (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)
        (deployedVsT w) iv s w (mainPopsD iv s w)).withExact.withKO.P5
      (B1.Main.mainBsH B2C.fs Count.wSB Count.wSK (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) s w).B5

/-- **`MainKHyp`'s children loop field**, given `verify_sub`'s trees `KO` and the loop's words below
`2^64 - 1`. -/
theorem mainKHyp_l5 (hV : VsKHyp) (hB : L5WordsHyp) : MainKHypL5 := fun iv s w hr hl hok =>
  B1.Main.mainGoalsRR_l5EK bytecode_length hr hl Count.mainStatics sd_ko (hV iv s w hr hok)
    (B1.Main.childListGoalsTBR_honestX B2C.cert (childDigestAnyX_ko _ _) (childDigestMonoX_ko _ _) hl
      Count.mainStatics.cl.ls) (fun _ => rfl) (hB iv s w hr hl hok)

/-- **`MainKHypL5` within the deployed budget's size.** -/
def MainKHypL5S : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30 →
    (B1.Main.hm B2C.fs 0 iv s w).nc ≠ 0 →
    B1.CompleteAtDTBR B2C.fs B2C.cert 23 fn_idx% «main_loop4» (B1.Main.hLmain B2C.fs 0 iv s w)
      ((B1.Main.hm B2C.fs 0 iv s w).l5Args 1) (B1.Returns [])
      (B1.Main.mainPredsHP B2C.fs Count.wSB Count.wSK (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)
        (deployedVsT w) iv s w (mainPopsD iv s w)).withExact.withKO.P5
      (B1.Main.mainBsH B2C.fs Count.wSB Count.wSK (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) s w).B5

/-- **`MainKHyp`'s children loop field within the deployed budget's size**, given `verify_sub`'s trees `KO`. -/
theorem mainKHyp_l5S (hV : VsKHyp) : MainKHypL5S := fun iv s w hr hl hok hs =>
  B1.Main.mainGoalsRR_l5EK bytecode_length hr hl Count.mainStatics sd_ko (hV iv s w hr hok)
    (B1.Main.childListGoalsTBR_honestX B2C.cert (childDigestAnyX_ko _ _) (childDigestMonoX_ko _ _) hl
      Count.mainStatics.cl.ls) (fun _ => rfl) (l5Words_of_size hr hl hs)

end
end LeanVM.Guest.Budget
