/-
  Guest.Functions.Place.ArmLift

  An arm of `open_stacked` at the merged template is complete placed, within a words bound,
  from the body's completeness at honest values and its callees' placed statements.
-/

module

public import Guest.Functions.Place.ArmSpec
public import Guest.Functions.Place.OsPlaceD
public import Guest.Functions.Place.ArmPtrs
public import Guest.Functions.Opening.QueriesPlacedD1
import Guest.Functions.Place.ArmShape
import Guest.Functions.Place.ArmKidsDem
import Guest.Functions.Place.ArmKidsShape
import Guest.Functions.Place.ArmKidsCV
import Guest.Functions.Place.ArmKidsMem
import Guest.Functions.Place.ArmLay
import Guest.Functions.Place.OsPlace
import Guest.Functions.Whir.Flat
import Guest.Functions.Whir.Flatness
import Guest.Functions.Whir.FinishSplit
import Guest.Functions.Whir.CVal
import Guest.StmtsAppend
import Mathlib.Data.List.GetD

/-!
# An arm, placed

**`arm_completeAtO`**: a function whose body is `osBody (osCfgR m ri)`, called on arguments whose
first is the rate's selector `g^ri` and whose second is the pointer `fs0` naming the sponge `S0` on every
memory holding the caller's words, with the body's honest data (`OsHonestA`) and the caller's words holding
the cursor's words, the window table and the split tables (`SplitAt`), is `CompleteAtOT` returning the claim,
the point buffers' pointers, the glued weight and the residual's value, the buffers `pt`, `pt1`, within
`osBos` words at the bound `Bk`: from the named leaf callees' placed statements (by trees satisfying `armXT`,
`hnamedT`, and their bounds `hnamedB`), the Fiat-Shamir callees' pointer-form ones
(`Fs/SqueezePointC`, `Fs/TailRoundC`) and the helpers' (`LpAtOE`, `LqAtOP`, `LrAtOq`, `LsAtO`). Its tree is its
node (`FlatNodeT`) at a valuation on the rate's selector with the body's window hints exact (`WinEx`), passing every
callee the arguments `osArgsOk` asks, its frame addresses where it is placed, the callees' trees satisfying
`armTsR`.

The proof places the callees at the positions their fixed sizes give, then takes the sponge's pointers (`OsPtrs`:
the body's frame runs at `fp + cert`, the Fiat-Shamir callees' and `level_positions`' returned runs) and the body's
valuation at them (`OsHonestA.body`).
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-- A taken callees' returned layout lies in their returned region. -/
theorem regionL_takenOuts_out : ∀ {ks : List Kid} {outs : List (List E × Layout)} {i : ℕ},
    RegionL (takenOuts ks outs) i → outRegion ks outs i
  | k :: ks, o :: os, i, ⟨q, hq, h1, h2⟩ => by
    simp only [takenOuts, List.mem_append] at hq
    rcases hq with hq | hq
    · split at hq
      · rename_i ht
        exact Or.inl ⟨ht, q, hq, h1, h2⟩
      · simp at hq
    · exact Or.inr (regionL_takenOuts_out ⟨q, hq, h1, h2⟩)
  | [], _, _, ⟨_, hq, _⟩ => by simp [takenOuts] at hq
  | _ :: _, [], _, ⟨_, hq, _⟩ => by simp [takenOuts] at hq

/-- **An arm at a configuration and rate is complete placed** within `osBos` words at the bound `Bk`, by its node,
its frame runs fitting their frames and apart (`RunsFit`, `RunsInj`), from its callees with demands: `kids` complete within `Bs`
by trees of `Ts` (`hkc`), within the bound (`hBd`), implying `armTsR` (`hTs`); the sponge's returned pointers `Pk`
read off their frame pointers and results, their runs held where their returned layouts are (`hruns`); the queries'
cells `ownQ` the honest data's but the windows' pointers; the callees' words held and read in the caller's
(`hlins`); the body's frames at honest values matching them (`hcm`). -/
theorem arm_completeAt_of {Bk : FnId → ℕ} {m ri : ℕ} (hm : m < 11) (hri : ri < 4) (hκ : 11 ≤ κ)
    (hrf : Lift.RunsFit fs cert) (hinj : RunsInj cert) {name : FnId} {fn : Fn} (hfind : coreProgram.find? name = some fn)
    (hp : fn.params = osParams 9) (hb : fn.body = osBody (osCfgR m ri))
    {args : List E} (hargs : args.length = 9) (hsel0 : args.getD 0 0 = ofK (addressOfIndex ri))
    {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1) {Lin : Layout}
    (hLin : ∀ rd, LowDef κ rd → MemL rd Lin →
      ReadsAt rd cur xs ∧ WinTabs rd tabs ∧ PtrAt rd H.Sp.fs0 H.Sp.S0)
    (kids : ℕ → List KidDem) (Ts : ℕ → List (Reader → Tree → Prop)) (Bs : ℕ → List ℕ)
    (hkc : ∀ fp, KidsDemT fs cert κ (kids fp) (Ts fp) (Bs fp))
    (hBd : ∀ fp, fs name + (osSizesL (osCfgR m ri)).sum + kidsDBound fs (kids fp) (Bs fp) ≤
      osBos fs Bk name (osCfgR m ri))
    (hTs : ∀ fp σ rd, List.Forall₂ (fun T T' : Tree → Prop ↦ ∀ t, T t → T' t) ((Ts fp).map (· rd))
      (armTsR (fs := fs) (some Bk) H σ rd))
    (Pk : ℕ → List ℕ → List (List E × Layout) → List Layout → OsKidPtrs)
    (ownQ : ℕ → List ℕ → List (List E × Layout) → List Layout → List E)
    (hQlen : ∀ fp fps outs dems, (ownQ fp fps outs dems).length = (H.own.getD osIxQposA []).length)
    (hQtake : ∀ fp fps outs dems, (ownQ fp fps outs dems).take qWins = (H.own.getD osIxQposA []).take qWins)
    (hQdrop : ∀ fp fps outs dems, (ownQ fp fps outs dems).drop qMark = (H.own.getD osIxQposA []).drop qMark)
    (hruns : ∀ fp fps outs dems, fps.length = (kids fp).length → dems.length = (kids fp).length →
      OutsOk (atAllD [] (kids fp) fps dems) outs → ∀ rd,
      MemL rd (osFrL cert (osCfgR m ri) name H.Sp fp) → MemL rd (takenOuts (atAllD [] (kids fp) fps dems) outs) →
      OsKidRunsA rd (osCfgR m ri) (H.Sp.withP (osPtrsOf cert (osCfgR m ri) name fp (Pk fp fps outs dems))))
    (hlins : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout),
      fps.length = (kids fp).length → dems.length = (kids fp).length →
      (∀ p ∈ fps, fp + fs name + (osSizesL (osCfgR m ri)).sum ≤ p) →
      OutsOk (atAllD [] (kids fp) fps dems) outs → ∀ rd, LowDef κ rd →
      MemL rd (osFrL cert (osCfgR m ri) name H.Sp fp) →
      MemL rd (bufL (fp + fs name) (osSizesL (osCfgR m ri)) (H.own.set osIxQposA (ownQ fp fps outs dems))) →
      MemL rd Lin → MemL rd (takenOuts (atAllD [] (kids fp) fps dems) outs) →
      MemL rd (Kid.lins (atAllD [] (kids fp) fps dems)) ∧
      RegionsOk (fun i ↦ RegionL Lin i ∨ RegionL (osFrL cert (osCfgR m ri) name H.Sp fp) i ∨
          RegionL (bufL (fp + fs name) (osSizesL (osCfgR m ri)) (H.own.set osIxQposA (ownQ fp fps outs dems))) i)
        (fun _ ↦ False) (atAllD [] (kids fp) fps dems) outs)
    (hcm : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout),
      fps.length = (kids fp).length → dems.length = (kids fp).length →
      OutsOk (atAllD [] (kids fp) fps dems) outs → ∀ σ : Val, (osParams 9).map σ = args →
      σ (.n osRate) = ofK (addressOfIndex ri) → (∀ s ∈ osBodyA (osCfgR m ri), DispOk σ s) →
      OsOutA (osCfgR m ri) (fp + fs name) tabs tgt inn res H.own
        (osLvDA (osCfgR m ri) (H.Sp.withP (osPtrsOf cert (osCfgR m ri) name fp (Pk fp fps outs dems))))
        H.z H.e1 H.e2 σ →
      ((osBodyA (osCfgR m ri)).filterMap Stmt.callVarsS).map (·.map σ) =
        osCVA (osCfgR m ri) args (fp + fs name) cur tabs H.own H.z H.e1 H.e2
          (H.Sp.withP (osPtrsOf cert (osCfgR m ri) name fp (Pk fp fps outs dems))) H.tcl res →
      OsNamedA (osCfgR m ri) (fp + fs name) H.own cur xs
        (H.Sp.withP (osPtrsOf cert (osCfgR m ri) name fp (Pk fp fps outs dems))) σ →
      OsAddrA (osCfgR m ri) (H.Sp.withP (osPtrsOf cert (osCfgR m ri) name fp (Pk fp fps outs dems))) σ →
      CallsMatch σ (((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
        (atAllD [] (kids fp) fps dems) outs) :
    CompleteAtOT fs cert κ name Lin args
      (fun rets Lout ↦ ∃ b b1 : ℕ,
        rets = [tgt, ofK (addressOfIndex b), ofK (addressOfIndex b1), inn, res] ∧
          Lout = [(b, pt), (b1, pt1)])
      (some (osBos fs Bk name (osCfgR m ri)))
      (fun rd t ↦ ∃ fp, OsNodeAt fs cert name fn
        (fun rets Lout ↦ ∃ b b1 : ℕ,
          rets = [tgt, ofK (addressOfIndex b), ofK (addressOfIndex b1), inn, res] ∧
            Lout = [(b, pt), (b1, pt1)])
        (osSizesL (osCfgR m ri)) [osIxPtA (osCfgR m ri), osIxPt1A (osCfgR m ri)] fp t ∧
        FlatNodeT name fn (osBodyA (osCfgR m ri))
          (fun σ ↦ σ (.n osRate) = ofK (addressOfIndex ri) ∧ WinEx (osBodyA (osCfgR m ri)) σ ∧
            (∀ c' ∈ ((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).map (Main.mkCall σ),
              osArgsOk m c'.f (c'.args.map σ)) ∧
            ∀ q ∈ (osBodyA (osCfgR m ri)).filterMap Main.Stmt.addrS,
              σ q.1 = ofK (addressOfIndex (fp + cert name q.2)))
          (armTsR (fs := fs) (some Bk) H) rd t) := by
  revert H
  set c := osCfgR m ri with hc
  intro H hLin hTs hQlen hQtake hQdrop hruns hlins hcm
  obtain ⟨hBall, -, -, hok, hyr⟩ := armBody_ok ri hm
  have hfw := osFrL_within hrf hfind hb hok H.Sp
  have hfd := osFrL_disj hinj hfind hb hok H.Sp
  have hfr := osFrL_runs (cert := cert) (f := name) hok H.Sp
  have hl : H.own.length = (osSizesL c).length := H.own_len.length_eq
  have hSL := osSizesL_length (c := c) hyr.le
  have h10 : osIxQposA < (osSizesL c).length := by simp only [osIxQposA]; omega
  have hbA : fn.body = osBodyA c ⧺ [.ret (osBodyRet c)] := hb.trans (osBody_eq c)
  have hloop : coreProgram.loop name = false := by
    obtain ⟨a, l, he⟩ : ∃ a l, osBodyRet c = a :: l := ⟨_, _, rfl⟩
    rw [Program.loop_of_find? hfind, Fn.loop, hbA, he]
    simp [List.reverse_append]
  have hjs : [osIxPtA c, osIxPt1A c].Nodup := by simp [osIxPtA, osIxPt1A]
  have hjl : ∀ j ∈ [osIxPtA c, osIxPt1A c], j < (osSizesL c).length := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> simp only [osIxPtA, osIxPt1A] <;> omega
  have hselB := selOk_body (c := c) hri hBall
  -- the buffers: the honest data's, the queries' cells `ownQ`
  set own : ℕ → List ℕ → List (List E × Layout) → List Layout → List (List E) :=
    fun fp fps outs dems ↦ H.own.set osIxQposA (ownQ fp fps outs dems) with hown
  have hfit : ∀ fp fps outs dems, List.Forall₂ (fun w s ↦ w.length ≤ s) (own fp fps outs dems) (osSizesL c) :=
    fun fp fps outs dems ↦ forall₂_set (H.own_len.imp fun _ _ h ↦ le_of_eq h)
      (by rw [hQlen, forall₂_getD_len H.own_len h10])
  have hgetD : ∀ fp fps outs dems j, j ≠ osIxQposA → (own fp fps outs dems).getD j [] = H.own.getD j [] :=
    fun fp fps outs dems j hj ↦ by
      simp only [hown, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
  have hpt : H.own.getD (osIxPtA c) [] = pt := H.own_pt
  have hpt1 : H.own.getD (osIxPt1A c) [] = pt1 := H.own_pt1
  -- the valuation's facts: the rate, the parameters, the dispatches
  have hR : ∀ kEnd (f : ℕ → E), fill (Val.ofArgs args) 9 kEnd f (.n osRate) = ofK (addressOfIndex ri) :=
    fun kEnd f ↦ by rw [fill_lt (by decide), ofArgs_n]; exact hsel0
  have hpar : ∀ kEnd (f : ℕ → E), (osParams 9).map (fill (Val.ofArgs args) 9 kEnd f) = args := by
    intro kEnd f
    refine List.ext_getElem (by simp [osParams, hargs]) fun j h1 h2 ↦ ?_
    have hj : j < 9 := by simpa [osParams] using h1
    simp only [osParams, List.getElem_map, List.getElem_range]
    rw [fill_lt hj, ofArgs_n, List.getD_eq_getElem _ _ h2]
  have hdo : ∀ σ : Val, σ (.n osRate) = ofK (addressOfIndex ri) → ∀ s ∈ osBodyA c, DispOk σ s := by
    intro σ hRσ s hs
    match s, hs with
    | .dispatch x fs' a r, hs =>
      have hb' : bodyOkS (.dispatch x fs' a r) = true := by
        simpa [isLrCall] using List.all_eq_true.mp hBall _ hs
      obtain ⟨hx, hl4⟩ := bodyOkS_dispatch hb'
      subst hx
      exact ⟨ri, by omega, by omega, hRσ⟩
    | .atom _, _ => trivial
    | .call .., _ => trivial
    | .callIf .., _ => trivial
    | .ite .., _ => trivial
    | .match_ .., _ => trivial
    | .ret _, _ => trivial
  have hmain := os_completeAt_placeD (C := fun _ _ _ ↦ True) hfind hloop κ Lin args
    (fun rets Lout ↦ ∃ b b1 : ℕ,
      rets = [tgt, ofK (addressOfIndex b), ofK (addressOfIndex b1), inn, res] ∧ Lout = [(b, pt), (b1, pt1)])
    (some (osBos fs Bk name c)) hbA osRate ri 4 hri (by norm_num) hselB (osSizesL c)
    [osIxPtA c, osIxPt1A c] hjs hjl (osFrL cert c name H.Sp) hfw hfd hfr kids Ts Bs hkc
    (fun B hB fp ↦ by cases hB; exact hBd fp) own hfit
    (fun fp _ _ _ ↦ [tgt, osPtrA c (fp + fs name) (osIxPtA c), osPtrA c (fp + fs name) (osIxPt1A c), inn, res])
    (fun fp σ ↦ σ (.n osRate) = ofK (addressOfIndex ri) ∧ WinEx (osBodyA c) σ ∧
      (∀ c' ∈ ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ), osArgsOk m c'.f (c'.args.map σ)) ∧
      ∀ q ∈ (osBodyA c).filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert name q.2)))
    (fun fp fps outs dems hlen hdlen hge ho ↦ by
      set b0 := fp + fs name with hb0
      set P := osPtrsOf cert c name fp (Pk fp fps outs dems) with hP
      refine ⟨⟨b0 + ((osSizesL c).take (osIxPtA c)).sum, b0 + ((osSizesL c).take (osIxPt1A c)).sum, ?_, ?_⟩,
        fun rd hlow hF hB hLin' hto ↦ ?_⟩
      · rw [osPtrA_eq, osPtrA_eq, baseA_eq c b0 (hjl _ (by simp)), baseA_eq c b0 (hjl _ (by simp))]
      · simp only [osLoutJ, List.map_cons, List.map_nil]
        rw [hgetD _ _ _ _ _ (by simp only [osIxPtA, osIxQposA]; omega),
          hgetD _ _ _ _ _ (by simp only [osIxPt1A, osIxQposA]; omega), hpt, hpt1]
      -- the caller's memory facts, on every memory holding the layouts
      have hMQ : ∀ rd', LowDef κ rd' → MemL rd' (osFrL cert c name H.Sp fp) →
          MemL rd' (bufL b0 (osSizesL c) (own fp fps outs dems)) → MemL rd' Lin →
          MemL rd' (takenOuts (atAllD [] (kids fp) fps dems) outs) →
          OsMemQ c b0 H.own cur tabs xs (H.Sp.withP P) rd' := by
        intro rd' hl' hF' hB' hL' ht'
        obtain ⟨g1, g2, g3⟩ := hLin rd' hl' hL'
        have hk : MemL rd' (osLkA c b0 H.own Lin) :=
          memL_osLkA hl h10 (hQtake fp fps outs dems) (hQdrop fp fps outs dems) hB' hL'
        exact ⟨g1, g2, osMemA_of_lk hl hk, osSpMemA_of g3 hF' (hruns fp fps outs dems hlen hdlen ho rd' hF' ht')⟩
      obtain ⟨hlinsM, hreg⟩ := hlins fp fps outs dems hlen hdlen hge ho rd hlow hF hB hLin' hto
      obtain ⟨kEnd, f, hf⟩ := H.body b0 P rd (hlow.mono hκ)
      set σ := fill (Val.ofArgs args) 9 kEnd f with hσd
      obtain ⟨hA, hO, hCV, hLd, hWx, hNm, hAd⟩ := hf (fun _ _ _ ↦ True) rd
        ⟨hMQ rd hlow hF hB hLin' hto, fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩ (fun _ _ ↦ rfl) σ
        (agree_fill _ _ _ _) (range_fill _ _ _ _)
      have hRσ : σ (.n osRate) = ofK (addressOfIndex ri) := hR kEnd f
      have hdoσ := hdo σ hRσ
      have hadσ := osAddr_of hok hAd
      refine ⟨hlinsM, hreg, σ, hRσ, ⟨hRσ, hWx, arm_argsOk hm hri hRσ hO.2.2.2.1, hadσ⟩,
        by rw [hp]; exact hpar kEnd f, hdoσ,
        hcm fp fps outs dems hlen hdlen ho σ (hpar kEnd f) hRσ hdoσ hO hCV hNm hAd,
        by rw [hbA, holdsList_flat_ret _ (osBodyA_flat c)]; exact ⟨hA, hO.1⟩,
        hO.2.1, hO.2.2.1, hadσ, fun q hq ↦ ?_⟩
      -- a load: in the caller's words, the frame runs, the buffers or the callees' returned layouts
      obtain ⟨v, hv⟩ := hLd q hq
      set M := osFrL cert c name H.Sp fp ++ (bufL b0 (osSizesL c) (own fp fps outs dems) ++
        (Lin ++ takenOuts (atAllD [] (kids fp) fps dems) outs)) with hMd
      have hall : ∀ rd', LowDef κ rd' → MemL rd' M → rd' ((σ q.1).limb 0 * addressOfIndex q.2) = some v := by
        intro rd' hl' hm'
        obtain ⟨h1, h2⟩ := Main.memL_append.mp hm'
        obtain ⟨h3, h4⟩ := Main.memL_append.mp h2
        obtain ⟨h5, h6⟩ := Main.memL_append.mp h4
        exact (hv rd' (hMQ rd' hl' h1 h3 h5 h6)).2
      obtain ⟨i, hi, ⟨x, hx, h1, h2⟩⟩ := os_addr_in_regionL hall hlow
        (Main.memL_append.mpr ⟨hF, Main.memL_append.mpr ⟨hB, Main.memL_append.mpr ⟨hLin', hto⟩⟩⟩)
      refine ⟨i, hi, ?_⟩
      simp only [hMd, List.mem_append] at hx
      rcases hx with hx | hx | hx | hx
      · exact Or.inr (Or.inl ⟨x, hx, h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨x, hx, h1, h2⟩))
      · exact Or.inl ⟨x, hx, h1, h2⟩
      · exact Or.inr (Or.inr (Or.inr (regionL_takenOuts_out ⟨x, hx, h1, h2⟩))))
  intro fp
  obtain ⟨n, Lown, rets, Lout, ho, hw, hd, hB, hrel⟩ := hmain fp
  refine ⟨n, Lown, rets, Lout, ho, hw, hd, hB, fun rd hlow hm ↦ ?_⟩
  obtain ⟨t, ht, fp', hN, σ, bufs, ks, es, vs, rfl, hwk, hcs, hQ, hK⟩ := hrel rd hlow hm
  exact ⟨_, ht, fp', hN, σ, bufs, ks, es, vs, rfl, hwk, hcs, hQ, kidsT_mono (hTs fp' σ rd) hK⟩

/-- **An arm at a configuration and rate is complete placed** within `osBos` words at the bound `Bk`, by its node,
its levels' `level_queries` popping their honest entries: `arm_completeAt_of` on its callees with demands
(`osKidDs`, ArmKids). -/
theorem arm_completeAtO {Bk : FnId → ℕ} {m ri : ℕ} (hm : m < 11) (hri : ri < 4) (hκ : 11 ≤ κ)
    (hrf : Lift.RunsFit fs cert) (hinj : RunsInj cert)
    (htl : ∀ f, fs (tailKey f) ≤ fs f)
    {name : FnId} {fn : Fn} (hfind : coreProgram.find? name = some fn)
    (hp : fn.params = osParams 9) (hb : fn.body = osBody (osCfgR m ri))
    (hasg : fn_idx% «assert_small_g_power» ∈ osCalleeNames (osCfgR m ri) →
      TotalLe coreProgram fs fn_idx% «assert_small_g_power» (fun _ ↦ Bk fn_idx% «assert_small_g_power»))
    (hnamedT : ∀ f ∈ osCalleeNames (osCfgR m ri), ∀ K, osKindOf f = some K → K.leaf = true →
      ∀ (args rets : List E) (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtDTBR fs cert κ f L' args (Returns rets) armXT (Bk f))
    (hnamedB : ∀ f ∈ osCalleeNames (osCfgR m ri), (osKindOf f).isSome = true →
      TotalLe coreProgram fs f (fun _ ↦ Bk f))
    (hlp : ∀ l < (osCfgR m ri).levels.length, osPositionsName (osLvA (osCfgR m ri) l) ∈ osCalleeNames (osCfgR m ri) →
      LpAtOE fs cert κ (osPositionsName (osLvA (osCfgR m ri) l))
      (lpLoopA (osCfgR m ri) l) (osLvA (osCfgR m ri) l).squeezes (osLvA (osCfgR m ri) l).depth
      (osLvA (osCfgR m ri) l).capDepth (some (Bk (osPositionsName (osLvA (osCfgR m ri) l)))))
    (hlq : ∀ e ∈ lqTable, e.1 ∈ osCalleeNames (osCfgR m ri) →
      LqAtOP fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1
      e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2.2.2.2 (some (Bk e.1)))
    (hlr : ∀ j < (osCfgR m ri).yrLevel, osResidualName (osLvA (osCfgR m ri) j) ∈ osCalleeNames (osCfgR m ri) →
      LrAtOq fs cert κ (osResidualName (osLvA (osCfgR m ri) j))
      (osLvA (osCfgR m ri) j).logCols (osLvA (osCfgR m ri) j).folds (osLvA (osCfgR m ri) j).highBits
      (osLvA (osCfgR m ri) j).queries (some (Bk (osResidualName (osLvA (osCfgR m ri) j)))))
    (hls : ∀ j < (osCfgR m ri).yrLevel,
      osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j) ∈ osCalleeNames (osCfgR m ri) →
      LsAtO fs cert κ (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j)) (osLvA (osCfgR m ri) j).queries
        (osLvA (osCfgR m ri) j).prefixLen (osCfgR m ri).yrLog (osLvA (osCfgR m ri) j).vanish
        (some (Bk (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j)))))
    {args : List E} (hargs : args.length = 9) (hsel0 : args.getD 0 0 = ofK (addressOfIndex ri))
    {sqE : ℕ} (hsq : args.getD 8 0 = ofK (addressOfIndex sqE))
    {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1) {Lin : Layout}
    (hLin : ∀ rd, LowDef κ rd → MemL rd Lin →
      ReadsAt rd cur xs ∧ WinTabs rd tabs ∧ PtrAt rd H.Sp.fs0 H.Sp.S0)
    (hfs0 : ∀ o, 8 ≤ o → o < 13 → ∃ i, H.Sp.fs0.limb 0 * addressOfIndex o = addressOfIndex i ∧ RegionL Lin i)
    {etabs : ℕ} (hTabs : SplitAt κ Lin tabs etabs)
    (hLsq : ∀ rd, MemL rd Lin → MemL rd (log2Lin sqE))
    (hRsq : ∀ i, RegionL (log2Lin sqE) i → RegionL Lin i) :
    CompleteAtOT fs cert κ name Lin args
      (fun rets Lout ↦ ∃ b b1 : ℕ,
        rets = [tgt, ofK (addressOfIndex b), ofK (addressOfIndex b1), inn, res] ∧
          Lout = [(b, pt), (b1, pt1)])
      (some (osBos fs Bk name (osCfgR m ri)))
      (fun rd t ↦ ∃ fp, OsNodeAt fs cert name fn
        (fun rets Lout ↦ ∃ b b1 : ℕ,
          rets = [tgt, ofK (addressOfIndex b), ofK (addressOfIndex b1), inn, res] ∧
            Lout = [(b, pt), (b1, pt1)])
        (osSizesL (osCfgR m ri)) [osIxPtA (osCfgR m ri), osIxPt1A (osCfgR m ri)] fp t ∧
        FlatNodeT name fn (osBodyA (osCfgR m ri))
          (fun σ ↦ σ (.n osRate) = ofK (addressOfIndex ri) ∧ WinEx (osBodyA (osCfgR m ri)) σ ∧
            (∀ c' ∈ ((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).map (Main.mkCall σ),
              osArgsOk m c'.f (c'.args.map σ)) ∧
            ∀ q ∈ (osBodyA (osCfgR m ri)).filterMap Main.Stmt.addrS,
              σ q.1 = ofK (addressOfIndex (fp + cert name q.2)))
          (armTsR (fs := fs) (some Bk) H) rd t) := by
  have _h0 := hfs0
  have A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs :=
    ⟨hm, hri, hκ, hrf, htl, hasg, hnamedT, hnamedB, hlp, hlq, hlr, hls, hsq, hLin, hTabs, hLsq, hRsq⟩
  exact arm_completeAt_of hm hri hκ hrf hinj hfind hp hb hargs hsel0 H hLin
    (fun fp ↦ osKidDs fs cert H name Lin fp) (fun _ ↦ osKidTs fs Bk H) (fun _ ↦ osKidBs fs (osCfgR m ri) Bk)
    (arm_kidsDemT A name) (arm_kidsBound hm hri H Lin) (fun _ ↦ arm_kidsTs H)
    (fun fp fps _ _ ↦ osPkOf fs cert (osCfgR m ri) name fp fps) (fun _ fps _ _ ↦ osOwnQ fs cert (osCfgR m ri) H.own fps)
    (fun _ fps _ _ ↦ osOwnQ_length hm hri H.own_len fps) (fun _ fps _ _ ↦ osOwnQ_take hm hri H.own_len fps)
    (fun _ fps _ _ ↦ osOwnQ_drop hm hri H.own_len fps)
    (fun fp fps outs dems hfl hdl ho rd hfr ht ↦ arm_kidRuns hm hri H Lin fp fps outs dems hfl hdl ho rd hfr ht)
    (fun fp fps outs dems hfl hdl hge ho rd hl hfr hbf hL ht ↦
      arm_kidLins hm hri hκ H hLin fp fps outs dems hfl hdl hge ho rd hl hfr hbf hL ht)
    (fun fp fps outs dems hfl hdl ho σ _ hR hdo _ hcv _ _ ↦
      arm_kidsMatch hm hri H Lin fp fps outs dems hfl hdl ho σ hR hdo hcv)

end
end LeanVM.Guest.Functions.Arm
