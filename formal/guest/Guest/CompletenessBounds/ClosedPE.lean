/-
  Guest.CompletenessBounds.ClosedPE

  `main` within the deployed budget with its tree's pops and every node exact (`MainCompletePE`), given the E forms
  of the families still open.
-/

module

public import Guest.CompletenessBounds.ClosedP
public import Guest.CompletenessBounds.FinalPE
public import Guest.Functions.Main.MainLoop3E
public import Guest.Exact.MainLoop2
public import Guest.Functions.Main.L5E
public import Guest.Functions.Main.VsDeployedE
public import Guest.Data.NameStrings

/-!
# `main` within the deployed budget, every node exact

`MainExactHyp` (`ClosedDefs.lean`): at the deployed instance, `main_loop2`, `main_loop3` and the children's loop complete by
trees of their predicates whose every node is exact (`MainGoalsRE`).
`mainCompletePE_deployed`: `MainCompletePE` within the deployed budget, from it; `aggregate_claims` by `mainGoalsRR_agE`, the other callees exact for free, the children's
loop's route R form its E form's.

`MainExactHypL5`: `MainExactHyp`'s children's loop alone. `mainExactHyp_of_l5`: `main_loop2` is exact for free
(`main_loop2_exactFree`, checked by chunks) and `main_loop3` by `mainGoalsRE_l4`, so `MainExactHyp` follows.

`VsExactHyp`: each child's `verify_sub` call at the deployed instance by a tree also exact; `mainExactHypL5_of_vs`:
`MainExactHypL5` from it (`mainGoalsRR_l5E`); `vsExactHyp_of`: `VsExactHyp` from `verify_sub`'s callees with computed
hints exact (`VsKidsExact`, `verifySubGoalsTBR_deployedE`). `mainExactHypL5_of_vk`: `MainExactHypL5` from
`verify_keccak`'s trees exact alone (`vs_kids_exact_of_vk`).
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.Functions.Main (VerifySubGoalsTBR ChildListGoalsTBR hKid hMonoX hMonoS xPlan sPlan MainPops pvH
  verifySubGoalsTBR_deployedE)
open LeanVM.Guest.Functions.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **`main` is complete within the deployed budget with its pops, every node exact**, given the E forms of
`main_loop2`, `main_loop3` and the children's loop (`MainExactHyp`). -/
theorem mainCompletePE_deployed (hE : MainExactHyp) :
    MainCompletePE BytecodeLevel.fs BytecodeLevel.cert BytecodeLevel.cnt (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)) :=
  mainComplete_budgetPE BytecodeLevel.fs BytecodeLevel.cert BytecodeLevel.cnt (Pvs := deployedVsT) (Q := mainPopsD)
    (BytecodeLevel.ωArm BytecodeLevel.xmssArmC) BytecodeLevel.jtSets Count.mainCounts (BytecodeLevel.two_le_fs _)
    Functions.Sig.verify_lean_xmss_complete_holds Functions.Sig.sphincs_complete Count.mainStatics
    (fun _ _ _ _ hl _ => ⟨Functions.Main.mainPopsS_l1 hl fun _ => rfl, Functions.Main.mainPopsS_l2 hl fun _ => rfl⟩)
    (fun _ _ _ hr hl hok =>
      { clx := Functions.Main.mainGoalClXR hl Count.mainStatics fun _ => rfl
        cls := Functions.Main.mainGoalClSR hl Count.mainStatics fun _ => rfl
        l3 := Functions.Main.mainGoalsRR_l3 hr hl Count.mainStatics.main fun _ => rfl
        l4 := Functions.Main.mainGoalsRR_l4 hr hl Count.mainStatics.main fun _ => rfl
        dv := Functions.Main.mainGoalsRR_dv BytecodeLevel.fs BytecodeLevel.cert 0 hr BytecodeLevel.runsFit Count.mainStatics fun _ => rfl
        l5 := fun h0 => ((hE _ _ _ hr hl hok).l5 h0).mono le_rfl fun _ _ h => h.1
        ag := Functions.Main.mainGoalsRR_ag BytecodeLevel.fs BytecodeLevel.cert 0 bytecode_length hr hl Count.mainStatics fun _ => rfl })
    hE (fun _ _ _ hr hl => Functions.Main.mainGoalsRR_agE BytecodeLevel.fs BytecodeLevel.cert 0 bytecode_length hr hl Count.mainStatics fun _ => rfl)
    (fun _ _ _ hr hl rd =>
      ⟨Functions.Main.mainSegs_cx (fun _ => rfl) rd, Functions.Main.mainSegs_cs (fun _ => rfl) rd,
        Functions.Main.mainSegs_d0 (fun _ => rfl) rd, Functions.Main.mainSegs_d1 (fun _ => rfl) rd,
        Functions.Main.mainSegs_r2 hr hl (fun _ => rfl) rd, Functions.Main.mainSegs_r3 hr hl (fun _ => rfl) rd,
        Functions.Main.mainSegs_da hr (fun _ => rfl) rd, Functions.Main.mainSegs_kids hl (fun _ => rfl) rd,
        Functions.Main.mainSegs_agg (fun _ => rfl) rd⟩)
    (BytecodeLevel.cnt_le_weight_arm BytecodeLevel.xmssArmC BytecodeLevel.xmssArmC_spec) l5C ccS vsCnt
    fun _ _ _ _ hl op _ _ _ _ _ hv hb hT =>
      l5_honest_weight_le op hl (fun _ hc _ _ _ _ hP hv hb => by
        obtain ⟨-, h20, h30, d, hd, hF⟩ := hP hc
        exact vs_weight_le_deployed op h20 h30 hd hF hv hb) hv hb hT

/-- **The children's loop, every node exact**: `MainExactHyp`'s field still open, at the deployed instance. -/
def MainExactHypL5 : Prop :=
  ∀ seed s w, NodeRelation bytecode seed s w → GuestLimits s w → ChildrenOk bytecode seed w →
    (Functions.Main.hm BytecodeLevel.fs 0 seed s w).nc ≠ 0 →
    Functions.CompleteAtDTBR BytecodeLevel.fs BytecodeLevel.cert 23 fn_idx% «main_loop4» (Functions.Main.hLmain BytecodeLevel.fs 0 seed s w)
      [1, gen ^ (Functions.Main.hm BytecodeLevel.fs 0 seed s w).nc, (Functions.Main.hm BytecodeLevel.fs 0 seed s w).a409,
        (Functions.Main.hm BytecodeLevel.fs 0 seed s w).a77, (Functions.Main.hm BytecodeLevel.fs 0 seed s w).a117,
        gen ^ ((Functions.Main.hm BytecodeLevel.fs 0 seed s w).nlx + (Functions.Main.hm BytecodeLevel.fs 0 seed s w).nxd),
        (Functions.Main.hm BytecodeLevel.fs 0 seed s w).a80,
        (Functions.Main.hm BytecodeLevel.fs 0 seed s w).a117 *
          gen ^ ((Functions.Main.hm BytecodeLevel.fs 0 seed s w).nlx + (Functions.Main.hm BytecodeLevel.fs 0 seed s w).nxd),
        gen ^ ((Functions.Main.hm BytecodeLevel.fs 0 seed s w).nls + (Functions.Main.hm BytecodeLevel.fs 0 seed s w).nsd),
        (Functions.Main.hm BytecodeLevel.fs 0 seed s w).a406, (Functions.Main.hm BytecodeLevel.fs 0 seed s w).aDa,
        (digestHalves (Functions.Main.hm BytecodeLevel.fs 0 seed s w).seed).1, (digestHalves (Functions.Main.hm BytecodeLevel.fs 0 seed s w).seed).2,
        (Functions.Main.hm BytecodeLevel.fs 0 seed s w).a394, (Functions.Main.hm BytecodeLevel.fs 0 seed s w).et,
        (Functions.Main.hm BytecodeLevel.fs 0 seed s w).a400] (Functions.Returns [])
      (Functions.Main.mainPredsHP BytecodeLevel.fs Count.wSB Count.wSK (Functions.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)
        (deployedVsT w) s w (mainPopsD seed s w)).withExact.P5
      (Functions.Main.mainBsH BytecodeLevel.fs Count.wSB Count.wSK (Functions.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) s w).B5

/-- **`MainExactHyp` from the children's loop alone**: `main_loop2` exact for free, `main_loop3` by
`mainGoalsRE_l4`. -/
theorem mainExactHyp_of_l5 (h : MainExactHypL5) : MainExactHyp := fun seed s w hr hl hok =>
  { l3 := fun h0 => (Functions.Main.mainGoalsRR_l3 hr hl Count.mainStatics.main (fun _ => rfl) h0).andEvery
      (Functions.everyOn_exact main_loop2_exactFree)
    l4 := Functions.Main.mainGoalsRE_l4 hr hl Count.mainStatics.main fun _ => rfl
    l5 := h seed s w hr hl hok }

/-- **Each child's `verify_sub` call at the deployed instance, every node exact**: `verifySubGoalsTBR_deployedE`'s trees
also exact on the memory. -/
def VsExactHyp : Prop :=
  ∀ seed s w, NodeRelation bytecode seed s w → ChildrenOk bytecode seed w →
    VerifySubGoalsTBR BytecodeLevel.fs BytecodeLevel.cert 0 seed s w
      (fun rd c t ↦ (deployedVsT w c t ∧ SameStreams (t.pops coreProgram rd) (pvH bytecode seed w c)) ∧
        t.Every (ExactAt coreProgram rd))
      (Functions.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)

/-- **The children's loop, every node exact**, given each child's `verify_sub` call's trees exact. -/
theorem mainExactHypL5_of_vs (h : VsExactHyp) : MainExactHypL5 := fun seed s w hr hl hok =>
  Functions.Main.mainGoalsRR_l5E bytecode_length hr hl Count.mainStatics (h seed s w hr hok)
    (childListPopsHyp _ _ _ hr hl) fun _ => rfl

/-- **`VsExactHyp` from `verify_sub`'s callees with computed hints exact** at `BytecodeLevel.fs`. -/
theorem vsExactHyp_of
    (hK : Functions.VerifySub.VsKidsExact BytecodeLevel.fs BytecodeLevel.cert 16 Count.vsWordsOs vkBound) : VsExactHyp :=
  fun _ _ _ hr hok => Functions.Main.verifySubGoalsTBR_deployedE hK hr hok

/-- **The children's loop, every node exact**, given `verify_sub`'s callees with computed hints exact. -/
theorem mainExactHypL5_of_kids
    (hK : Functions.VerifySub.VsKidsExact BytecodeLevel.fs BytecodeLevel.cert 16 Count.vsWordsOs vkBound) : MainExactHypL5 :=
  mainExactHypL5_of_vs (vsExactHyp_of hK)

/-- **The children's loop, every node exact**, given `verify_keccak`'s trees exact: `verify_sub`'s other callees by
`vs_kids_exact_of_vk`. -/
theorem mainExactHypL5_of_vk (hvk : Functions.VerifySub.VkCompleteAtBKE BytecodeLevel.fs BytecodeLevel.cert 16 vkBound) : MainExactHypL5 :=
  mainExactHypL5_of_kids (Functions.VerifySub.vs_kids_exact_of_vk hvk)

end
end LeanVM.Guest.Budget
