/-
  LeanVM.Guest.B1.Tables.VtC.ABody

  `verify_tables`' body on its honest valuation: what `completeAt_flatDem` asks of it at every frame
  pointer, callees' frame pointers, results and memory.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AObl
import LeanVM.Guest.LitRef
import LeanVM.Guest.B1.Tables.VtC.ABodyB
import LeanVM.Guest.B1.Tables.VtC.AHList
import LeanVM.Guest.B1.Tables.VtC.AHTail
import LeanVM.Guest.B1.Tables.VtC.ATExact
import LeanVM.Guest.B1.Tables.VtC.APreLoads
import LeanVM.Guest.B1.Tables.FlatLift
import LeanVM.Guest.B1.Tables.FlatLiftT
import LeanVM.Guest.B1.Fwd.FlatIte
import LeanVM.Core.Lemmas
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»
import LeanVM.Guest.Data.ValNames.«verify_tables_loop0»

/-!
# The body, honestly

`vt_hσ`: at the oracle's valuation (`VtHonest.vtQ`), the returns are `vtOut`'s, the callees' words and
regions are the caller's, and the body holds with its allocations, `frameAddr`s, frames and loads: the
callees split at the prefix's `vtNPre` (`atAllD_append`), the prefix's calls of its valuation reading `linP`
(`pure_outs`, `pure_calls`), the two last read the stream, the frame runs and the own buffers (`AHTail`), and
the body holds on such a memory (`vt_bodyHon`).
-/

namespace LeanVM.Guest.B1.Tables

set_option guest.valFn "verify_tables"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopOut)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

set_option maxRecDepth 100000 in
/-- **`verify_tables`' body on its honest valuation.** -/
theorem vt_hσ {κ : ℕ} (hκ : 14 ≤ κ) (_hfit : Lift.RunsFit fs cert) {H : VtHonest} (h : H.Ok) (hs : VtShape H)
    (hμ : H.μ < 33) (hn : H.n < 31) (B : VtBases) {S₀ : KeccakState} (hS₀ : capOf S₀ = capOf H.S) :
    ∀ fp (fps : List ℕ) (outs : List (List E × Main.Layout)) (dems : List Main.Layout),
    fps.length = ((H.vtD B cert fs κ S₀).kids fs cert fp).length → dems.length =
        ((H.vtD B cert fs κ S₀).kids fs cert fp).length →
    (∀ p ∈ fps, fp + fs fn_idx% «verify_tables» + H.sizes.sum ≤ p) →
    OutsOk (atAllD [] ((H.vtD B cert fs κ S₀).kids fs cert fp) fps dems) outs →
    (H.vtOut B (H.retsF B cert fp) (vtLret cert H.S' fp) ∧ ([] : Main.Layout) = []) ∧
    ∀ rd, LowDef κ rd → MemL rd (vtLret cert H.S' fp ++ vtLfr cert
        (zcRec (H.vtD B cert fs κ S₀).S0 (H.vtD B cert fs κ S₀).cl0 (H.vtD B cert fs κ S₀).xs 0).1 fp) →
    MemL rd (bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps)) → MemL rd (H.linLAt B S₀) →
    MemL rd ([] : Main.Layout) → MemL rd (takenOuts (atAllD [] ((H.vtD B cert fs κ S₀).kids fs cert fp) fps dems)
        outs) →
    MemL rd (Kid.lins (atAllD [] ((H.vtD B cert fs κ S₀).kids fs cert fp) fps dems)) ∧
    RegionsOk (fun i => RegionL (H.linLAt B S₀) i ∨ RegionL ([] : Main.Layout) i ∨
        RegionL (vtLret cert H.S' fp ++ vtLfr cert (zcRec (H.vtD B cert fs κ S₀).S0 (H.vtD B cert fs κ S₀).cl0
            (H.vtD B cert fs κ S₀).xs 0).1 fp) i ∨
        RegionL (bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps)) i)
      (fun _ => False) (atAllD [] ((H.vtD B cert fs κ S₀).kids fs cert fp) fps dems) outs ∧
    ∃ σ : Val, ((List.range 16).map V.n).map σ = H.args B ∧ (∀ s ∈ vtPre, DispOk σ s) ∧
      Stmt.HoldsList (fun _ _ _ => True) rd σ (vtPre ⧺ [.ret vtRets]) False
        (fun r => r = H.retsF B cert fp) ∧
      (vtPre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = H.sizes ∧
      ((vtPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases (fp + fs fn_idx% «verify_tables») H.sizes).map (fun b => ofK (addressOfIndex b)) ∧
      (∀ q ∈ vtPre.filterMap Main.Stmt.addrS,
        σ q.1 = ofK (addressOfIndex (fp + cert fn_idx% «verify_tables» q.2))) ∧
      CallsMatch σ (flatCalls vtPre σ) (atAllD [] ((H.vtD B cert fs κ S₀).kids fs cert fp) fps dems) outs ∧
      (∀ q ∈ vtPre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL (H.linLAt B S₀) i ∨ RegionL ([] : Main.Layout) i ∨
          RegionL (vtLret cert H.S' fp ++ vtLfr cert (zcRec (H.vtD B cert fs κ S₀).S0 (H.vtD B cert fs κ S₀).cl0
              (H.vtD B cert fs κ S₀).xs 0).1 fp) i ∨
          RegionL (bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps)) i ∨
          outRegion (atAllD [] ((H.vtD B cert fs κ S₀).kids fs cert fp) fps dems) outs i)) ∧
      H.vtQ B cert fs S₀ fp fps rd σ := by
  intro fp fps outs dems hfl hdl hge ho
  have hA : (flatCalls vtPreA ((H.vtD B cert fs κ S₀).σS fp)).length = lit% vtNPre := by
    rw [flatCalls_length]; exact vtPreA_calls.1
  have hkl : ((H.vtD B cert fs κ S₀).kids fs cert fp).length = lit% vtNPre + 2 := by
    simp only [VtKidsIn.kids, List.length_append, List.length_map, hA, List.length_cons, List.length_nil]
  have hol : outs.length = lit% vtNPre + 2 := by rw [ho.length, length_atAllD _ _ _ _ hfl hdl, hkl]
  obtain ⟨fA, p3, p4, rfl, hfA⟩ := split2 fps lit% vtNPre (hfl.trans hkl)
  obtain ⟨dA, d3, d4, rfl, hdA⟩ := split2 dems lit% vtNPre (hdl.trans hkl)
  obtain ⟨oA, ⟨r3, L3⟩, ⟨r4, L4⟩, rfl, hoA⟩ := split2 outs lit% vtNPre hol
  have hfA' : fA.length = ((flatCalls vtPreA ((H.vtD B cert fs κ S₀).σS fp)).map
      (pureKidD ((H.vtD B cert fs κ S₀).σS fp) ((H.vtD B cert fs κ S₀).LinP fp))).length := by
    rw [List.length_map, hA, hfA]
  have hdA' : dA.length = ((flatCalls vtPreA ((H.vtD B cert fs κ S₀).σS fp)).map
      (pureKidD ((H.vtD B cert fs κ S₀).σS fp) ((H.vtD B cert fs κ S₀).LinP fp))).length := by
    rw [List.length_map, hA, hdA]
  have hK : atAllD [] ((H.vtD B cert fs κ S₀).kids fs cert fp) (fA ++ [p3, p4]) (dA ++ [d3, d4]) =
      atAllD [] ((flatCalls vtPreA ((H.vtD B cert fs κ S₀).σS fp)).map
        (pureKidD ((H.vtD B cert fs κ S₀).σS fp) ((H.vtD B cert fs κ S₀).LinP fp))) fA dA ++
      [((H.vtD B cert fs κ S₀).loopK fs cert fp).at fA p3 d3,
        ((H.vtD B cert fs κ S₀).epcK fp).at (fA ++ [p3]) p4 d4] := by
    rw [VtKidsIn.kids, atAllD_append [] _ _ fA _ dA _ hfA' hdA']
    rfl
  have hlA : oA.length = (atAllD [] ((flatCalls vtPreA ((H.vtD B cert fs κ S₀).σS fp)).map
      (pureKidD ((H.vtD B cert fs κ S₀).σS fp) ((H.vtD B cert fs κ S₀).LinP fp))) fA dA).length := by
    rw [length_atAllD _ _ _ _ hfA' hdA', List.length_map, hA, hoA]
  rw [hK] at ho ⊢
  obtain ⟨hoA1, hoT⟩ := (outsOk_append _ _ _ _ hlA).mp ho
  obtain ⟨eoA, hlinA⟩ := pure_outs _ [] fA dA oA (by rw [hfA, hA]) (by rw [hdA, hA])
    (flatCalls_taken vtPreA_calls.2) hoA1
  obtain ⟨h3, h4, -⟩ := hoT
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4 rfl
  have hc3 : cond (decide (0 < (H.vtD B cert fs κ S₀).n)) d3 [] = [] := by
    by_cases hn0 : 0 < H.n
    · rw [(h3 (decide_eq_true hn0)).2]; cases decide (0 < (H.vtD B cert fs κ S₀).n) <;> rfl
    · simp only [show (H.vtD B cert fs κ S₀).n = H.n from rfl, hn0, decide_false, Bool.cond_false]
  have hL3 : 0 < H.n → r3 = [] ∧ L3 = loopOut fs cert fn_idx% «verify_tables_loop0» (val% «verify_tables_loop0» "run")
      (fun k ↦ (zcRec H.Sz H.target H.xsR k).1) H.n 0 p3 := fun hn0 ↦ by
    obtain ⟨⟨e1, e2⟩, -⟩ := h3 (decide_eq_true hn0)
    rw [getLastD_snoc] at e2
    exact ⟨e1, e2⟩
  set KA := atAllD [] ((flatCalls vtPreA ((H.vtD B cert fs κ S₀).σS fp)).map
      (pureKidD ((H.vtD B cert fs κ S₀).σS fp) ((H.vtD B cert fs κ S₀).LinP fp))) fA dA with hKAd
  set KT : List Kid := [((H.vtD B cert fs κ S₀).loopK fs cert fp).at fA p3 d3,
        ((H.vtD B cert fs κ S₀).epcK fp).at (fA ++ [p3]) p4 []] with hKTd
  have g123 : (fA ++ [p3, p4]).getD lit% vtNPre 0 = p3 := by
    rw [List.getD_append_right fA _ 0 lit% vtNPre (by omega), hfA, Nat.sub_self]; rfl
  have htake : (fA ++ [p3, p4]).take lit% vtNPre = fA := by
    rw [← hfA]; exact List.take_left
  have hoA2 : ∀ o ∈ oA, o.2 = [] := by
    intro o ho'
    rw [eoA] at ho'
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp ho'
    rfl
  have hTO : takenOuts (KA ++ KT) (oA ++ [(r3, L3), ([], [])]) =
      (if decide (0 < H.n) = true then L3 else []) ++ ([] ++ []) := by
    rw [takenOuts_append _ _ _ _ hlA, takenOuts_nil2 _ _ hoA2]
    rfl
  have houtsMem : ∀ q ∈ H.outsL fs cert (fA ++ [p3, p4]),
      q ∈ takenOuts (KA ++ KT) (oA ++ [(r3, L3), ([], [])]) := by
    intro q hq
    rw [hTO]
    simp only [VtHonest.outsL, g123] at hq
    by_cases hn0 : 0 < H.n
    · simp [hn0, (hL3 hn0).2, hq]
    · simp [loopOut, show H.n = 0 by omega] at hq
  refine ⟨⟨⟨vtRunAt cert vtLastOut fp, rfl, rfl⟩, rfl⟩, ?_⟩
  intro rd hlow hfr hown hlin _ hto
  have hfr' : MemL rd (vtLret cert H.S' fp ++ vtLfr cert H.Sz fp) := hfr
  have hl16 : (H.args B).length = 16 := rfl
  have hlinP : MemL rd (H.linP B fs S₀ fp) := fun q hq ↦
    (H.linP_sub B (cert := cert) (fps := fA ++ [p3, p4]) hq).elim (hlin q) (hown q)
  have M : VtMem H B cert fs S₀ fp (fA ++ [p3, p4]) rd :=
    ⟨hlow.mono hκ, hlin, hfr', hown, fun q hq ↦ hto q (houtsMem q hq)⟩
  obtain ⟨hV, hDisp, hR, hS, hL, hT⟩ := vt_bodyHon h hs hμ hn B cert fs hS₀ fp _ M
  set σ := vtσ rd (vtWb H cert fs fp) (H.args B) with hσd
  have hQ : H.vtQ B cert fs S₀ fp (fA ++ [p3, p4]) rd σ :=
    ⟨rfl, hlow.mono hκ, hlin, hfr', hown, hDisp⟩
  have hld := vt_prefix_loads H B cert fs hκ h hs S₀ fp hlow hlinP fun _ _ ↦ rfl
  have hagree : ∀ v : V,
      v.idx < v% "x@6" → vtAux v.idx = false → σ v = (H.vtD B cert fs κ S₀).σS fp v :=
    fun v hv ha ↦ vt_σS_agree H B cert fs S₀ fp hlow hlinP (fun _ _ ↦ rfl) hld hv ha
  have hvals : ∀ s ∈ vtPreA, callB s = true → ∀ v ∈ s.vals,
      v.idx < v% "x@6" ∧ vtAux v.idx = false := by
    intro s hs hc v hv
    have := List.all_eq_true.mp vtA_callVals s hs
    simp [hc] at this
    exact this v hv
  have hcongr : flatCalls vtPreA σ = flatCalls vtPreA ((H.vtD B cert fs κ S₀).σS fp) :=
    flatCalls_congr fun s hs hc v hv ↦ hagree v (hvals s hs hc v hv).1 (hvals s hs hc v hv).2
  have hcs : ∀ c ∈ flatCalls vtPreA ((H.vtD B cert fs κ S₀).σS fp),
      c.args.map σ = c.args.map ((H.vtD B cert fs κ S₀).σS fp) ∧
        c.rets.map σ = c.rets.map ((H.vtD B cert fs κ S₀).σS fp) := by
    intro c hc
    obtain ⟨s, hs, hcb, hv⟩ := flatCalls_vals hc
    exact ⟨List.map_congr_left fun v hv' ↦
        hagree v (hvals s hs hcb v (hv v (List.mem_append_left _ hv'))).1
          (hvals s hs hcb v (hv v (List.mem_append_left _ hv'))).2,
      List.map_congr_left fun v hv' ↦
        hagree v (hvals s hs hcb v (hv v (List.mem_append_right _ hv'))).1
          (hvals s hs hcb v (hv v (List.mem_append_right _ hv'))).2⟩
  refine ⟨?_, ?_, σ, ?_, hDisp, ?_, hS, ?_, ?_, ?_, ?_, hQ⟩
  -- the callees' words
  · rw [kid_lins_append]
    refine Main.memL_append.mpr ⟨memL_lins fun k hk ↦ ?_, memL_lins fun k hk ↦ ?_⟩
    · rw [(hlinA k hk).1]; exact hlinP
    · rw [hKTd] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · simp only [KidDem.at, hc3, VtKidsIn.loopK, getLastD_snoc, List.append_nil]
        exact H.vt_loopLin B h hn g123 hlin hfr' hown
      · intro q hq
        simp only [KidDem.at, Bool.cond_true, VtKidsIn.epcK, List.append_nil] at hq
        exact (H.epcL_sub B hq).elim (hlin q) (hown q)
  -- where they read
  · refine regionsOk_append hlA (regionsOk_of fun k hk _ i hi ↦ ?_) ?_
    · rw [(hlinA k hk).1] at hi
      obtain ⟨q, hq, hi1, hi2⟩ := hi
      rcases H.linP_sub B (cert := cert) (fps := fA ++ [p3, p4]) hq with hq | hq
      · exact Or.inl (Or.inl ⟨q, hq, hi1, hi2⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨q, hq, hi1, hi2⟩)))
    · rw [hKTd]
      refine ⟨fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, trivial⟩
      · simp only [KidDem.at, hc3, VtKidsIn.loopK, getLastD_snoc, List.append_nil] at hi
        rcases H.vt_loopLin_region B (S₀ := S₀) (fps := fA ++ [p3, p4]) h hn hi with hi | hi | hi
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr (Or.inr (Or.inl hi)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr hi)))
      · obtain ⟨q, hq, hi1, hi2⟩ := hi
        simp only [KidDem.at, Bool.cond_true, VtKidsIn.epcK, List.append_nil] at hq
        rcases H.epcL_sub B (S₀ := S₀) (cert := cert) (fps := fA ++ [p3, p4]) hq with hq | hq
        · exact Or.inl (Or.inl ⟨q, hq, hi1, hi2⟩)
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨q, hq, hi1, hi2⟩)))
  -- the parameters
  · apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, hl16])
    intro i hi1 _
    simp only [List.length_map, List.length_range] at hi1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, vtQ_param hQ hi1,
      List.getD_eq_getElem _ _ (by rw [hl16]; exact hi1)]
  -- the body holds
  · rw [holdsList_append]
    exact holdsList_of_vsh vtPre vt_iteOk (fun s hs ↦ vsh_mono (fun _ _ _ _ ↦ trivial) (hV s hs)) hR
  -- the allocations
  · have e : (vtPre.filterMap Main.Stmt.allocSz).map Prod.fst = vtAllocVars.map V.n := vt_allocs
    rw [e]
    apply List.ext_getElem (by simp [vtAllocVars_length, length_bases, H.sizes_length])
    intro j hj1 _
    simp only [List.length_map, vtAllocVars_length] at hj1
    rw [List.getElem_map, List.getElem_map, List.getElem_map,
      ← List.getD_eq_getElem vtAllocVars 0 (by rw [vtAllocVars_length]; exact hj1), vtQ_alloc hQ hj1,
      VtHonest.ownJ, VtHonest.ownAt, List.getD_eq_getElem _ _ (by rw [length_bases, H.sizes_length]; exact hj1)]
  -- the frame runs
  · have a2 : σ (.n v% "s47.i0:fs_store.s1#0") =
        vtWb H cert fs fp v% "s47.i0:fs_store.s1#0" :=
      vt_goodAt hl16 (pos% «verify_tables» "s47.i0:fs_store.s1#0") (.atom (.frameAddr (.n
      v% "s47.i0:fs_store.s1#0") (.n v% "nxt[0]@2" ::
      (List.range 11).map fun i ↦ .n (v% "nxt[1]@2" + i))))
        (by decide +kernel)
    have a3 : σ (.n vtPtr) = vtWb H cert fs fp vtPtr :=
      vt_goodAt hl16 vtPtrAt (.atom (.frameAddr (.n vtPtr) (.n vtLastOut :: (List.range 11).map fun i ↦ .n
      (v% "nxt[1]@53" + i))))
        (by decide +kernel)
    exact vt_addrs_of ⟨a2.trans (vtWb_frames H cert fs fp).1, a3.trans (vtWb_frames H cert fs fp).2⟩
  -- the frames
  · rw [vt_calls_split, vtPreB_calls]
    refine callsMatch_append ?_ ?_
    · rw [hcongr, eoA]
      exact pure_calls _ [] fA dA (by rw [hfA, hA]) (by rw [hdA, hA]) hcs
    · rw [hKTd]
      refine ⟨rfl, ?_, fun ht ↦ ⟨?_, ?_⟩, rfl, rfl, fun _ ↦ ⟨?_, rfl⟩, trivial⟩
      · rw [hT.1]
        exact decide_eq_decide.mpr (vt_one_add_gen_pow_ne_zero hn)
      · have t := hT.2.1
        rw [htake] at t
        exact t
      · exact (hL3 (of_decide_eq_true ht)).1.symm
      · exact hT.2.2
  -- the loads
  · intro q hq
    obtain ⟨i, e, hi⟩ := hL q hq
    refine ⟨i, e, ?_⟩
    rcases hi with hi | hi | hi | hi
    · exact Or.inl hi
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
    · obtain ⟨q', hq', hi1, hi2⟩ := hi
      exact Or.inr (Or.inr (Or.inr (Or.inr (outRegion_of_takenOuts _ _ i ⟨q', houtsMem q' hq', hi1, hi2⟩))))

end
end LeanVM.Guest.B1.Tables
