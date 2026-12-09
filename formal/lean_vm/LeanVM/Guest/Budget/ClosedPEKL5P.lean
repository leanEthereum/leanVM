/-
  LeanVM.Guest.Budget.ClosedPEKL5P

  `main`'s children loop at the deployed instance with its tree reading in `main`'s words or off its token cells,
  given each child's `verify_sub` call's trees so; each child's claim lists' trees read so.
-/

module

public import LeanVM.Guest.Budget.ClosedPEKL5
public import LeanVM.Guest.B1.Main.PlainKids
import LeanVM.Guest.B1.Main.L5Plain
import LeanVM.Guest.B1.Main.ChildPlain
import LeanVM.Guest.CoreMode.Fam.RefPlain
import LeanVM.Guest.Count.Instances
import LeanVM.Guest.Start
import LeanVM.Guest.B2C.RunsFit

/-!
# The children loop's plain reads at the deployed instance

* `VsKPHyp`: `VsKHyp`, each `verify_sub` call's tree also reading in `main`'s words or off its token cells.
* `ChildPlainHyp`, `childPlainHyp`: each child's two claim lists' trees of honest shape, popping their slots'
  pushes, read in `main`'s words or off their token cells (`PlainOn`).
* `mainKHyp_l5SP`: `mainKHyp_l5S`'s children loop, its tree also reading so.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.End (bytecode bytecode_length work)
open LeanVM.Guest.EndExec (guestTk)
open LeanVM.Guest.B1.Main (VerifySubGoalsTBR KO pvH PlainOn RegionL hLmain hm hKid hMonoX hMonoS ccHonest)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **Each child's `verify_sub` call at the deployed instance**, every node exact, its tree `KO` and reading in
`main`'s words or off its token cells. -/
def VsKPHyp : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → ChildrenOk bytecode iv w →
    VerifySubGoalsTBR B2C.fs B2C.cert 0 iv s w
      (fun rd c t ↦ (((deployedVsT w c t ∧ SameStreams (t.pops coreProgram rd) (pvH bytecode iv w c)) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KO t) ∧
        t.PlainIn coreProgram guestTk (RegionL (hLmain B2C.fs 0 iv s w)))
      (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)

theorem VsKPHyp.toK (h : VsKPHyp) : VsKHyp := fun iv s w hr hok c hc =>
  (h iv s w hr hok c hc).mono le_rfl fun _ _ h => h.1

/-- **Each child's claim lists' trees of honest shape, popping their slots' pushes, read in `main`'s words or off
their token cells.** -/
def ChildPlainHyp : Prop :=
  ∀ iv s w, GuestLimits s w → ∀ c, c < w.children.length →
    PlainOn B2C.fs B2C.cert fn_idx% «child_claim_list_digest» (hLmain B2C.fs 0 iv s w)
      [(hm B2C.fs 0 iv s w).a77, (hm B2C.fs 0 iv s w).a117, (hKid s w c).base,
        gen ^ ((hm B2C.fs 0 iv s w).nlx + (hm B2C.fs 0 iv s w).nxd), gen ^ (hKid s w c).ex]
      (fun rd t => ccHonest (hKid s w c).ex (hMonoX s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((B1.Main.xPlan s w).childSlots.getD c [])) ∧
    PlainOn B2C.fs B2C.cert fn_idx% «child_claim_list_digest» (hLmain B2C.fs 0 iv s w)
      [(hm B2C.fs 0 iv s w).a80,
        (hm B2C.fs 0 iv s w).a117 * gen ^ ((hm B2C.fs 0 iv s w).nlx + (hm B2C.fs 0 iv s w).nxd),
        (hKid s w c).base * gen ^ (hKid s w c).ex,
        gen ^ ((hm B2C.fs 0 iv s w).nls + (hm B2C.fs 0 iv s w).nsd), gen ^ (hKid s w c).es]
      (fun rd t => ccHonest (hKid s w c).es (hMonoS s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((B1.Main.sPlan s w).childSlots.getD c []))

theorem childPlainHyp : ChildPlainHyp := fun _ _ _ hl _ hc => ⟨B1.Main.childPlainX hl hc, B1.Main.childPlainS hl hc⟩

/-- `PlainOn` for a stronger predicate. -/
theorem plainOn_mono {fs : FnId → ℕ} {cert : FnId → V → ℕ} {f : FnId} {Lin : B1.Main.Layout} {args : List E}
    {T T' : Reader → Memory.Tree → Prop} (h : PlainOn fs cert f Lin args T) (hT : ∀ rd t, T' rd t → T rd t) :
    PlainOn fs cert f Lin args T' :=
  fun rd t rets fp hn hv hb hp hl hT' => h rd t rets fp hn hv hb hp hl (hT rd t hT')

/-- **`MainKHypL5S` with the loop's tree reading in `main`'s words or off its token cells**, given `verify_sub`'s
trees so. -/
theorem mainKHyp_l5SP (hV : VsKPHyp) :
    ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30 →
      (hm B2C.fs 0 iv s w).nc ≠ 0 →
      B1.CompleteAtDTBR B2C.fs B2C.cert 23 fn_idx% «main_loop4» (hLmain B2C.fs 0 iv s w)
        ((hm B2C.fs 0 iv s w).l5Args 1) (B1.Returns [])
        (fun rd t => (B1.Main.mainPredsHP B2C.fs Count.wSB Count.wSK
          (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) (deployedVsT w) iv s w
            (mainPopsD iv s w)).withExact.withKO.P5 rd t ∧
          t.PlainIn coreProgram guestTk (RegionL (hLmain B2C.fs 0 iv s w)))
        (B1.Main.mainBsH B2C.fs Count.wSB Count.wSK (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) s w).B5 :=
  fun iv s w hr hl hok hs =>
    have hX := B1.Main.childListGoalsTBR_honestX (fp := 0) (iv := iv) B2C.cert (childDigestAnyX_ko _ _)
      (childDigestMonoX_ko _ _) hl Count.mainStatics.cl.ls
    B1.Main.mainGoalsRR_l5EKP (every_runsFitAt B2C.runsFit) bytecode_length hr hl Count.mainStatics sd_ko
      (hV iv s w hr hok)
      (fun c hc => ⟨(hX c hc).1.andPlainOn (plainOn_mono (childPlainHyp iv s w hl c hc).1 fun _ _ h => h.1),
        (hX c hc).2.andPlainOn (plainOn_mono (childPlainHyp iv s w hl c hc).2 fun _ _ h => h.1)⟩)
      (fun _ => rfl) (l5Words_of_size hr hl hs)

end
end LeanVM.Guest.Budget
