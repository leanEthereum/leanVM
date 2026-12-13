/-
  Guest.Functions.VerifySub.CompleteHon

  `verify_sub` complete on an honest child at its honest slots and own buffers, by a node exact at every node.
-/

module

public import Guest.Functions.VerifySub.CompleteO
public import Guest.Functions.VerifySub.Completeness.SlotsHon
public import Guest.Functions.VerifySub.Honest.Facts
public import Guest.Functions.VerifySub.Completeness.ReadsHon
public import Guest.Functions.VerifySub.Completeness.SpongeHon

/-!
# `verify_sub` at its honest slots

`verify_sub_completeHon`: `verify_sub_completeO` at the slots `honQ` and the own buffers `ownW`, the run's facts
(`vsRunFacts`, `vsSigFacts`), the own buffers' shape (`vsOwnShape`), the sponge chain (`vs_chain` on
`vs_spongeIn`, the child's bus challenges ending at `busEnd`), the loads' regions (`vs_readsInHon`), the first two
slots' returns (`vs_slotRets`) and the slots' frames (`vs_slotFrames`) discharged.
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

/-- The slots on an honest child at frame pointer `fp`. -/
noncomputable abbrev ChildSegs.honQAt {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) (sqE fp : ℕ) : VsKidSlots :=
  S.honQ (vsBases fs fp) sqE (vsRunsAt cert fp)

set_option maxRecDepth 100000 in
/-- **`verify_sub` is complete on an honest child at its honest slots and own buffers, exact at every node**:
within its frame, `vsSizes` and `vsBsE`, by a node of flat shape on `vsPsE P` with the buffers `vsSizes`, whose
valuation is the oracle's. -/
theorem verify_sub_completeHon {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    {S : ChildSegs bytecode iv c} (hs3 : S.s3.state = S.busEnd) (hfit : Lift.RunsFit fs cert) (hap : VsRunsApart cert)
    (hinj : RunsInj cert) {κ : ℕ} (hκ : 14 ≤ κ) (sqE : ℕ)
    (hown : List.Forall₂ (fun c s => c.length ≤ s) S.ownW vsSizes)
    (hwl : S.H.words.length = S.xsT.length) (hcew : S.H.cewAt + Tables.nColEvals = S.xsT.length)
    (Lin : Main.Layout) (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (args : List E) (hl : args.length = 6)
    (hpi : (args.getD 0 0, args.getD 1 0) = digestHalves (Node.statementDigest iv c.statement))
    (hiv : (args.getD 2 0, args.getD 3 0) = digestHalves iv) (ha4 : args.getD 4 0 = ptr sqE)
    (hout : ∃ x ws, args.getD 5 0 = ptr x ∧ (x, ws) ∈ Lin ∧ 24 ≤ ws.length)
    {Krho Bg B14 : ℕ} (W : Tables.VbgWords fs)
    (hg : TotalLe coreProgram fs fn_idx% «g_power_of_word» fun _ ↦ Bg)
    (hl14 : TotalLeOn coreProgram fs fn_idx% «ring_switch_target_loop0» (fun a => a.getD 0 0 = 1) fun _ => B14)
    (hT : TotalLeOn coreProgram fs fn_idx% «verify_sub_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * Krho + fs fn_idx% «verify_sub_loop0»)
    (htk : fs (tailKey fn_idx% «verify_sub_loop0») ≤ fs fn_idx% «verify_sub_loop0»)
    (hτ : S.τ ≤ S.kPt.length) (hτ64 : S.τ < 2 ^ 64 - 1) (b : ℕ → ℕ) (P : ℕ → Reader → Tree → Prop)
    (hk : ∀ fp, ∀ j ∈ vsSlotKids,
      KidOk fs cert κ ((vsKidsAt S fs cert sqE (S.honQAt fs cert sqE) fp).getD j noKid) (b j) (P j))
    (hPE : ∀ j ∈ vsSlotKids, ∀ rd t, P j rd t → ExE rd t)
    (hkr : ∀ fp outs, OutsOk (kidsAt (vsKidsAt S fs cert sqE (S.honQAt fs cert sqE) fp) [] outs) outs →
      RegionsOk (fun i => RegionL Lin i ∨
          RegionL (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes S.ownW) i)
        (fun _ => False) (kidsAt (vsKidsAt S fs cert sqE (S.honQAt fs cert sqE) fp) [] outs) outs)
    (hkm : ∀ fp outs, OutsOk (kidsAt (vsKidsAt S fs cert sqE (S.honQAt fs cert sqE) fp) [] outs) outs →
      ∀ rd, LowDef κ rd →
      MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes S.ownW) → MemL rd Lin →
      MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE (S.honQAt fs cert sqE) fp) [] outs) outs) →
      MemL rd (Kid.lins (kidsAt (vsKidsAt S fs cert sqE (S.honQAt fs cert sqE) fp) [] outs)))
    (h : ∀ fp (outs : List (List E × Main.Layout)), outs.length = 16 →
      OutsOk (kidsAt (vsKidsAt S fs cert sqE (S.honQAt fs cert sqE) fp) [] outs) outs → ∀ rd, LowDef κ rd →
      MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes S.ownW) → MemL rd Lin →
      MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE (S.honQAt fs cert sqE) fp) [] outs) outs) →
      vsσAt fs cert args rd fp S.kw outs (.n 2042) = S.target ∧
      ReadsAt rd (args.getD 5 0) (S.rG.2.1.take 19 ++ S.H.slots ++ [(outs.getD 9 ([], [])).1.getD 3 0])) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin args (Returns [])
      (fun rd t => (Budget.FlatShape coreProgram fn_idx% «verify_sub»
          (namedP fs (vsNamesA S.μs S.d fn_idx% «certify_placement» fn_idx% «verify_tables» (Whir.openName S.μs)
            fn_idx% «check_opening_terminal») (vsBsE fs S.μs S.d S.τ Krho Bg B14 W b)
            ((vsPsE P).map (· rd))) t ∧
        ∃ σ ks, t = .node fn_idx% «verify_sub» σ vsSizes ks ∧
          vsQnV S fs cert sqE (S.honQAt fs cert sqE) (fun _ ↦ S.ownW) args rd σ) ∧ ExE rd t)
      (fs fn_idx% «verify_sub» + vsSizes.sum + (vsBsE fs S.μs S.d S.τ Krho Bg B14 W b).sum) := by
  have hd := (S.vsRunFacts hbl).hd.1
  refine verify_sub_completeO (S.vsRunFacts hbl) (S.vsSigFacts hbl) hfit hap hinj hκ sqE (S.honQAt fs cert sqE)
    (fun _ ↦ S.ownW) (fun _ ↦ hown) (fun _ ↦ S.vsOwnShape hbl) (fun _ ↦ rfl) Lin hexp args hl
    (congrArg Prod.fst hpi) (congrArg Prod.snd hpi) ha4 W hg hl14 hT htk hτ hτ64 b P (fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩)
    hk hPE hkr hkm fun fp outs hlen ho rd hlow hB hLin hLo ↦ ?_
  obtain ⟨htg, hdef⟩ := h fp outs hlen ho rd hlow hB hLin hLo
  obtain ⟨r3, r90, r91, r95⟩ := vs_slotRets S ho hlen hwl hcew
  have hS : ReadsAt rd (ptr ((vsBases fs fp).getD 1 0)) (S.ownW.getD 1 []) :=
    (Main.memL_append.mp hB).2 _ (vs_own_memV rfl (i := 1) (by norm_num))
  have Ch : VsChain S (vsσAt fs cert args rd fp S.kw outs) := vs_chain (vs_spongeIn hbl S ho hlen hLo hS hl hpi hiv hs3)
  have hβ : vsσAt fs cert args rd fp S.kw outs (.n 589) = S.wb.2 := by
    rw [S.wb_beta hd hs3]
    have := congrArg (·.getD 0 0) Ch.bus
    simpa [cellsList, cellsOfState_zero] using this
  exact ⟨⟨Ch, hβ, htg⟩, vs_readsInHon hbl S ho hlen hexp hl ha4 hout r95, ⟨r3, r90, r91, r95, hdef⟩,
    fun V W ↦ vs_slotFrames S V ho hlen hbl W⟩
end
end LeanVM.Guest.Functions.VerifySub
