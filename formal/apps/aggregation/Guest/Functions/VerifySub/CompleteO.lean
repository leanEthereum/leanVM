/-
  Guest.Functions.VerifySub.CompleteO

  `verify_sub` complete on an honest child on its oracle's valuation, by a node exact at every node.
-/

module

public import Guest.Functions.VerifySub.CompleteBTE
public import Guest.Functions.VerifySub.Completeness.OblHon

/-!
# `verify_sub` on its oracle's valuation

`verify_sub_completeO`: `verify_sub_completeE` with its lift obligations and its valuation's property discharged on
the oracle's valuation (`vsQnV`, `vsObl_of`, `vsBodyOk_hon`): what is left are the facts of the child's run
(`VsRunFacts`, `VsSigFacts`), the own buffers' shape, the callees' reads (`hkm`) and regions (`hkr`), the slots'
`KidOk`, and on every frame pointer and callees' results the permutation runs, the bus challenges' first and the
batching's target, the loads' regions and what the slots return and, on the frames' and the slots' values, the slots'
frames (`h`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common.KeccakHash
open Common Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`verify_sub` is complete on an honest child on its oracle's valuation, exact at every node**: within its frame,
`vsSizes` and `vsBsE`, by a node of flat shape on `vsPsE P` with the buffers `vsSizes`, whose valuation is the
oracle's (`vsQnV`). -/
theorem verify_sub_completeO {bytecode : List K} {iv : Digest256} {c : Child} {S : ChildSegs bytecode iv c}
    (H : VsRunFacts S) (F : VsSigFacts S) (hfit : Lift.RunsFit fs cert) (hap : VsRunsApart cert)
    (hinj : RunsInj cert) {κ : ℕ}
    (hκ : 14 ≤ κ) (sqE : ℕ) (Q : ℕ → VsKidSlots) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) vsSizes)
    (hOw : ∀ fp, VsOwnShape S (own fp)) (hol : ∀ fp, (own fp).length = 18) (Lin : Main.Layout)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (args : List E) (hl : args.length = 6)
    (h0 : args.getD 0 0 = (digestHalves (Node.statementDigest iv c.statement)).1)
    (h1 : args.getD 1 0 = (digestHalves (Node.statementDigest iv c.statement)).2)
    (ha4 : args.getD 4 0 = ptr sqE)
    {Krho Bg B14 : ℕ} (W : Tables.VbgWords fs)
    (hg : TotalLe coreProgram fs fn_idx% «g_power_of_word» fun _ ↦ Bg)
    (hl14 : TotalLeOn coreProgram fs fn_idx% «ring_switch_target_loop0» (fun a => a.getD 0 0 = 1) fun _ => B14)
    (hT : TotalLeOn coreProgram fs fn_idx% «verify_sub_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * Krho + fs fn_idx% «verify_sub_loop0»)
    (htk : fs (tailKey fn_idx% «verify_sub_loop0») ≤ fs fn_idx% «verify_sub_loop0»)
    (hτ : S.τ ≤ S.kPt.length) (hτ64 : S.τ < 2 ^ 64 - 1) (b : ℕ → ℕ) (P : ℕ → Reader → Tree → Prop)
    {ncp nvt nos nterm : FnId}
    (hQ : ∀ fp pv, ((Q fp).cp pv).f = ncp ∧ ((Q fp).vt pv).f = nvt ∧ ((Q fp).os pv).f = nos ∧
      ((Q fp).term pv).f = nterm)
    (hk : ∀ fp, ∀ j ∈ vsSlotKids, KidOk fs cert κ ((vsKidsAt S fs cert sqE Q fp).getD j noKid) (b j) (P j))
    (hPE : ∀ j ∈ vsSlotKids, ∀ rd t, P j rd t → ExE rd t)
    (hkr : ∀ fp outs, OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs →
      RegionsOk (fun i => RegionL Lin i ∨
          RegionL (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) i)
        (fun _ => False) (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs)
    (hkm : ∀ fp outs, OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs → ∀ rd, LowDef κ rd →
      MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) → MemL rd Lin →
      MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs) →
      MemL rd (Kid.lins (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs)))
    (h : ∀ fp (outs : List (List E × Main.Layout)), outs.length = 16 →
      OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs → ∀ rd, LowDef κ rd →
      MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) → MemL rd Lin →
      MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs) →
      (VsChain S (vsσAt fs cert args rd fp S.kw outs) ∧ vsσAt fs cert args rd fp S.kw outs (.n 589) = S.wb.2 ∧
        vsσAt fs cert args rd fp S.kw outs (.n 2042) = S.target) ∧
      VsReadsIn (vsWo S.kw (vsBases fs fp) (vsRunsAt cert fp) outs) args (S.hs.map Hints.count)
        (fun i ↦ RegionL Lin i ∨ RegionL (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) i ∨
          outRegion (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs i) ∧
      VsSlotsHon S (vsBases fs fp) outs rd args (own fp) ∧
      (VsFrameVals S (vsBases fs fp) sqE (vsRunsAt cert fp) outs (vsσAt fs cert args rd fp S.kw outs) →
        VsSlotVals S (vsBases fs fp) sqE (vsσAt fs cert args rd fp S.kw outs) → ∀ j ∈ [3, 9, 14, 15], FrameOk (vsσAt fs cert args rd fp S.kw outs) (vsFrame (vsσAt fs cert args rd fp S.kw outs) j)
          (kidAt (vsKidsAt S fs cert sqE Q fp) [] outs j) (outs.getD j ([], [])))) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin args (Returns [])
      (fun rd t => (Budget.FlatShape coreProgram fn_idx% «verify_sub»
          (namedP fs (vsNamesA S.μs S.d ncp nvt nos nterm) (vsBsE fs S.μs S.d S.τ Krho Bg B14 W b)
            ((vsPsE P).map (· rd))) t ∧
        ∃ σ ks, t = .node fn_idx% «verify_sub» σ vsSizes ks ∧ vsQnV S fs cert sqE Q own args rd σ) ∧ ExE rd t)
      (fs fn_idx% «verify_sub» + vsSizes.sum + (vsBsE fs S.μs S.d S.τ Krho Bg B14 W b).sum) :=
  verify_sub_completeE H hfit hap hinj (by omega) sqE Q own hown Lin args _ W hg hl14 hT htk hτ hτ64 b P hQ hk hPE
    (vsObl_of S hl hkr hkm (vsBodyOk_hon S H F hl h0 h1 ha4 hκ hOw hol hexp h))
    (fun _ _ hq ↦ vsQnV_disp hq) (fun _ _ hq ↦ vsQnV_grindExact hq)

end
end LeanVM.Guest.Functions.VerifySub
