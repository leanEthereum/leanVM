/-
  LeanVM.Guest.B1.VsC.Os.CHonLvCF

  The final level's FinC and the closing rounds' TailC at the honest data, from `OsHA`.
-/

module

public import LeanVM.Guest.B1.VsC.Os.CHonLvCM

/-!
# `FinC` and `TailC` from `OsHA`

`finC_of`: on every call relation and memory satisfying `OsHA` at the honest buffers, the final
level's calls and memory at the honest data (`LvAt.finWD` with the level's root's cells), from
its end (`LvAt.FinStep`) and the run facts named as hypotheses. `tailC_from`: the closing rounds'
calls and challenges (`TailC`), as `body_of` takes them; `tail_zero`: `tail_challenges`' unused
entries.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **The final level's calls and memory**, honestly. -/
theorem finC_of {h : OsHD} {b : ℕ} {cur tabs : E} {xs : List E} {lane : ℕ} {w : WhirEnd}
    (hS : HonStatic h.c) (hNm : HonNames h.c) {σ : Val}
    (hp : ∀ i < 9, σ (.n (12 + 2 * i)) = osPtrA h.c b i) (ht : σ (.n osTabs) = tabs) (batched : E)
    (hF : LvAt.FinStep h.logN lane h.c.yrLevel h.Lf w)
    (hfold : h.Lf.level.fold = ((h.c.levels.getD h.c.yrLevel default)).folds)
    (hdep : ((h.c.levels.getD h.c.yrLevel default)).depth = h.Lf.dp h.logN)
    (hq : h.Lf.level.queries = ((h.c.levels.getD h.c.yrLevel default)).queries)
    (hsq : ((h.c.levels.getD h.c.yrLevel default)).squeezes =
      sqCount (128 / ((h.c.levels.getD h.c.yrLevel default)).depth) ((h.c.levels.getD h.c.yrLevel default)).queries)
    (hcap5 : h.Lf.cap.length = 5) (hsuf : h.Lf.xs <:+ xs)
    (hlane : h.Lf.fw.fold.length = h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds)
    (hG : ∀ j < ((h.c.levels.getD h.c.yrLevel default)).folds, h.G.getD (((h.c.levels.getD h.c.yrLevel default)).foldsOff + j) 0 =
      (roundsSpec ((h.c.levels.getD h.c.yrLevel default)).folds h.Lf.s h.Lf.cap h.Lf.rw).1.alphas.getD
        (h.Lf.s.alphas.length + j) 0)
    (hL : h.Ls.length = h.c.levels.length)
    (hrl : ∀ i < h.c.levels.length, (h.L i).rounds.length = ((h.c.levels.getD i default)).folds) :
    ∀ C rd, OsHA C rd h.c b h.own cur tabs xs →
      FinC C rd σ h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) (h.capAt h.c.yrLevel) (h.claimAt h.c.yrLevel)
        (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))
        (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2 batched
          (osPtrA h.c b (12 + h.c.yrLevel))) := by
  intro C rd hH
  have hyr := hS.yr
  have hln : h.c.yrLevel < h.c.levels.length := by omega
  have hrdx : ReadsAt rd cur xs := hH.1
  have hwt : WinTabs rd tabs := hH.2.1
  have hm : OsMemA rd h.c b h.own := hH.2.2.1
  obtain ⟨rw, W', hd, hrl7, hrok, hxsL, -, hfin, -⟩ := id hF
  have hLrw : h.Lf.rw = rw := by simp only [LvAt.rw, hd]
  have hLfw : h.Lf.fw = W' := by simp only [LvAt.fw, hd]
  have hxa : h.xsAt h.c.yrLevel = h.Lf.xs := by simp only [OsHD.xsAt, le_refl, ↓reduceIte]
  have hca : h.capAt h.c.yrLevel = h.Lf.cap := by simp only [OsHD.capAt, le_refl, ↓reduceIte]
  rw [hxa, hca]
  have hE := finEqs hF hfold hdep hq hsq (digestHalves (h.root h.c.yrLevel)).1
    (digestHalves (h.root h.c.yrLevel)).2 batched (osPtrA h.c b (12 + h.c.yrLevel)) (h.claimAt h.c.yrLevel)
  have hW := lvAt_words h.Lf h.logN hdep hq hsq
  have p2 : σ (.n osFmsg) = osPtrA h.c b 0 := hp 0 (by norm_num)
  have p3 : σ (.n osRoots) = osPtrA h.c b 1 := hp 1 (by norm_num)
  have p4 : σ (.n osFch) = osPtrA h.c b 2 := hp 2 (by norm_num)
  have p5 : σ (.n osCoefs) = osPtrA h.c b 3 := hp 3 (by norm_num)
  -- the level's words
  have hrwl : rw.length = 5 * ((h.c.levels.getD h.c.yrLevel default)).folds := by rw [hrl7, hfold]
  have hfl : W'.fold.length = h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds := by rw [← hLfw]; exact hlane
  have hxs' : h.Lf.xs = rw ++ (W'.fold ++ ([W'.nn] ++ tailWords W'.pairs)) := by
    rw [hxsL]; simp [FinW.words]
  have hlen : h.Lf.xs.length = 5 * ((h.c.levels.getD h.c.yrLevel default)).folds +
      (h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds) + 1 + (tailWords W'.pairs).length := by
    rw [hxs']; simp [hrwl, hfl]; omega
  have e0 : ((h.Lf.xs.drop 0).take rw.length) = rw := by
    rw [hxs', List.drop_zero, List.take_left' rfl]
  have e1 : ((h.Lf.xs.drop (5 * ((h.c.levels.getD h.c.yrLevel default)).folds)).take W'.fold.length) = W'.fold := by
    rw [hxs']; exact seg_eq hrwl.symm
  have e2 : ((h.Lf.xs.drop (5 * ((h.c.levels.getD h.c.yrLevel default)).folds + W'.fold.length)).take 1) = [W'.nn] := by
    rw [hxs', ← List.append_assoc]
    exact seg_eq (B := [W'.nn]) (by simp [hrwl])
  have r0 := segR hrdx hsuf (k := 0) (m := rw.length) (by omega)
  rw [e0, Nat.add_zero] at r0
  have r1 := segR hrdx hsuf (k := 5 * ((h.c.levels.getD h.c.yrLevel default)).folds) (m := W'.fold.length) (by omega)
  rw [e1] at r1
  have r2 := segR hrdx hsuf (k := 5 * ((h.c.levels.getD h.c.yrLevel default)).folds + W'.fold.length) (m := 1) (by omega)
  rw [e2] at r2
  have hqS : h.Lf.qS h.logN = W'.qS (rsF h.Lf.level h.Lf.cap rw) := by
    simp only [LvAt.qS, hd, LvAt.F, hLrw]
  have hqs : h.Lf.qs h.logN = W'.qs (rsF h.Lf.level h.Lf.cap rw)
      (h.logN - (rsSt h.Lf.level h.Lf.s h.Lf.cap rw).alphas.length + h.Lf.level.logInvRate)
      h.Lf.level.queries := by
    simp only [LvAt.qs, hd, LvAt.F, LvAt.mu, LvAt.dp, LvAt.s1, hLrw]
  have hph : h.Lf.phase = W'.phase := by simp only [LvAt.phase, hd]
  have hfe := h.foldsEnd_le hS hln
  have h2 : (osSizesL h.c).getD 0 0 = h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds := by
    rw [hS.head (j := 0) (by omega)]; rfl
  have h4 : (osSizesL h.c).getD 2 0 = h.c.nFolds := by rw [hS.head (j := 2) (by omega)]; rfl
  have h5 : (osSizesL h.c).getD 3 0 = 2 * h.c.nFolds := by rw [hS.head (j := 3) (by omega)]; rfl
  refine ⟨?f_rounds, ?f_om, by rw [ht]; exact hwt, ?f_g17, ?f_lp, ?f_hs, ?f_q, ?f_roots⟩
  case f_rounds =>
    rw [p4, p5, ht]
    change RoundsH rd (osPtrA h.c b 2) (osPtrA h.c b 3) tabs _ _ _ _ _ h.Lf.rw
    rw [hLrw]
    refine roundsH_of hwt ((h.c.levels.getD h.c.yrLevel default)).folds
      ((h.c.levels.getD h.c.yrLevel default)).foldsOff h.Lf.cap (h.claimAt h.c.yrLevel) _ rw hrwl r0 ?_
    · rw [← hfold]
      refine roundsMem_of _ _ h.Lf.s h.Lf.cap (h.claimAt h.c.yrLevel) rw hrok (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · rw [hfold] at hj ⊢
        have := h.fch_load hS hm (i := ((h.c.levels.getD h.c.yrLevel default)).foldsOff + j) (by omega)
        rw [hG j hj, hLrw] at this
        exact this
      · rw [hfold] at hj ⊢
        obtain ⟨a0, a1⟩ := h.coefs_load hS hm (i := ((h.c.levels.getD h.c.yrLevel default)).foldsOff + j) (by omega)
        rw [h.allRounds_getD hS hL hrl hln hj] at a0 a1
        simp only [LvAt.rounds, rsRounds, hLrw, hfold] at a0 a1
        exact ⟨a0, a1⟩
  case f_om =>
    have hk := hNm.2.2.1
    have hc5 : (FinWD.cap1 ((h.c.levels.getD h.c.yrLevel default)) h.Lf.cap (h.claimAt h.c.yrLevel)
        (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2 batched
          (osPtrA h.c b (12 + h.c.yrLevel)))).length = 5 :=
      roundsTr_length _ _ _ _ hcap5
    have hrd := h.reads hm (hS.headLt (j := 0) (by omega)) (by unfold osIxQbpA; omega)
      (by rw [h.ownW_fmsg, h2, OsHD.fmsgC, hLfw, hfl])
    rw [h.ownW_fmsg, OsHD.fmsgC] at hrd
    rw [p2]
    refine osH_named hH hk ?_ ?_
    · refine omN_pre hc5 ?_ ?_ ?_ hrd
      · simp only [LvAt.finWD]; exact hlane
      · simp only [LvAt.finWD, hLfw, MidW.cur1, mul_gen_pow_add]; exact r1
      · simp only [LvAt.finWD, hLfw, MidW.cur1, mul_gen_pow_add]
        have := r2 0 (by simp)
        simp only [List.getElem_cons_zero] at this
        rw [← Nat.add_assoc, ← mul_gen_pow_add, loadHolds_mul_gen_pow, Nat.add_zero] at this
        rw [← hfl]
        exact this
    · intro q hq
      simp only [OsKind.spec, msgSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · dsimp only
        rw [(getD_five2 hc5 _ _).1]
        simp only [MidW.cur1, mul_gen_pow_add]
        exact segF hsuf (by rw [hlen]; omega)
      · dsimp only
        rw [(getD_five2 hc5 _ _).2]
        exact h.fixedAt_own0 (hS.headLt (j := 0) (by omega)) (by unfold osIxQbpA; omega) (by rw [h2])
  case f_g17 =>
    rw [hE.S2, hqS]
    exact grind_lane (by decide) hfin.ok1
  case f_lp => exact osH_special hH (hNm.2.2.2.2 h.c.yrLevel hln).1 _ _
  case f_roots =>
    rw [p3]
    exact h.mid_roots hS hm hln
  case f_hs =>
    intro j hj
    rw [p2]
    have := h.fin_hs hS hm hj
    simp only [LvAt.finWD]
    exact this
  case f_q => exact osH_special hH (hNm.2.2.2.2 h.c.yrLevel hln).2 _ _

/-! ## The closing rounds -/

theorem tailWords_seg : ∀ (pairs : List (E × E × E)) (j : ℕ), j < pairs.length →
    ((tailWords pairs).drop (3 * j)).take 3 =
      [(pairs.getD j (0, 0, 0)).1, (pairs.getD j (0, 0, 0)).2.1, (pairs.getD j (0, 0, 0)).2.2]
  | [], _, h => absurd h (by simp)
  | (a, b, n) :: rest, 0, _ => by simp [tailWords]
  | (a, b, n) :: rest, j + 1, h => by
    have := tailWords_seg rest j (by simp at h; omega)
    simp only [tailWords, List.flatMap_cons, List.getD_cons_succ] at this ⊢
    rw [show 3 * (j + 1) = 3 + 3 * j by ring, ← List.drop_drop, List.drop_left' (by simp)]
    exact this

theorem tailWords_lengthO (pairs : List (E × E × E)) : (tailWords pairs).length = 3 * pairs.length :=
  tailWords_length pairs

theorem tailRun_cap_length : ∀ (pairs : List (E × E × E)) (cap : List E) (cl : E), cap.length = 5 →
    (tailRun pairs cap cl).2.2.length = 5
  | [], _, _, h => h
  | (c0, c2, n) :: rest, cap, cl, _ => by
    rw [tailRun_cons]
    exact tailRun_cap_length rest _ _ (by simp [tailG_eq, capOf])

/-- **Each closing round's grind passes** at the capacity `tailRun` reaches before it, whatever the
claim. -/
theorem tailGrinds_at : ∀ (pairs : List (E × E × E)) (cap : List E) (cl : E), TailGrinds pairs cap →
    ∀ j < pairs.length, ((⟨(tailRun (pairs.take j) cap cl).2.2, []⟩ : Fs).absorbAll
      [(pairs.getD j (0, 0, 0)).1, (pairs.getD j (0, 0, 0)).2.1] dsObserve).GrindOk tailGrind
        (pairs.getD j (0, 0, 0)).2.2
  | [], _, _, _, _, h => absurd h (by simp)
  | (c0, c2, n) :: rest, cap, cl, ⟨hg, hr⟩, j, hj => by
    rcases j with _ | j
    · simpa [tailRun] using hg
    · have := tailGrinds_at rest _ (c0 + (tailG cap c0 c2 n).1 * (cl + (1 + (tailG cap c0 c2 n).1) * c2)) hr j
        (by simp at hj; omega)
      simpa [List.take_succ_cons, tailRun_cons] using this

/-- **The window tables are fixed** on the node's memories. -/
theorem fixedAt_tabs {c : OsCfg} {b : ℕ} {own : List (List E)} {cur tabs : E} {xs : List E} :
    FixedAt c b own cur tabs xs tabs (2 ^ winTabBits) :=
  ⟨(List.range (2 ^ winTabBits)).map eOfNat, by simp, fun _ _ ht _ i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    simpa using ht i hi⟩

/-- **The closing rounds' calls and challenges**, as `body_of` takes them. -/
theorem tailC_from {h : OsHD} {b : ℕ} {cur tabs : E} {xs : List E} (hS : HonStatic h.c) (hNm : HonNames h.c)
    (hsuf : tailWords h.Lf.fw.pairs <:+ xs) (hpl : h.Lf.fw.pairs.length = h.c.yrLog)
    (hcap5 : (h.Lf.F3 h.logN).cap.length = 5) (hgr : TailGrinds h.Lf.fw.pairs (h.Lf.F3 h.logN).cap) :
    ∀ C rd, OsHA C rd h.c b h.own cur tabs xs →
      TailC C rd (osPtrA h.c b (13 + h.c.yrLevel)) tabs 0 h.Lf.fw.pairs
        (h.capAt h.c.levels.length) (h.claimAt h.c.levels.length)
        (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) := by
  intro C rd hH
  have hyr := hS.yr
  have hn : ¬ h.c.levels.length ≤ h.c.yrLevel := by omega
  have hxa : h.xsAt h.c.levels.length = tailWords h.Lf.fw.pairs := by simp only [OsHD.xsAt, hn, ↓reduceIte]
  have hca : h.capAt h.c.levels.length = (h.Lf.F3 h.logN).cap := by simp only [OsHD.capAt, hn, ↓reduceIte]
  have hcl : h.claimAt h.c.levels.length = h.cl1F := by simp only [OsHD.claimAt, hn, ↓reduceIte]
  rw [hxa, hca, hcl]
  have hTl : h.T.length = h.c.yrLog := by rw [OsHD.T, OsHD.tr, tailRun_length, hpl]
  have hrT := h.tail_reads hS hH.2.2.1 (by rw [hTl]; exact hS.ylog)
  refine tailC_of _ 0 _ _ _ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have hc5 := tailRun_cap_length (h.Lf.fw.pairs.take j) _ h.cl1F hcap5
    refine osH_named hH hNm.1 (tail_pre hc5 ?_ (tailGrinds_at _ _ h.cl1F hgr j hj) hH.2.1) ?_
    · have := segR hH.1 hsuf (k := 3 * j) (m := 3) (by rw [tailWords_lengthO]; omega)
      rw [tailWords_seg _ _ hj] at this
      rw [mul_gen_pow_add]
      exact this
    · intro q hq
      simp only [OsKind.spec, tailSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
      obtain ⟨f0, f1, f2, f3, f4, he⟩ := five_of hc5
      rcases hq with rfl | rfl
      · dsimp only
        rw [he]
        show FixedAt _ _ _ _ _ _ (cur * gen ^ (xs.length - (tailWords h.Lf.fw.pairs).length) * gen ^ (3 * j)) 3
        rw [mul_gen_pow_add]
        exact segF hsuf (by rw [tailWords_lengthO]; omega)
      · dsimp only
        rw [he]
        exact fixedAt_tabs
  · have := hrT j (by rw [hTl, ← hpl]; exact hj)
    rw [Nat.zero_add]
    rw [← List.getD_eq_getElem _ 0] at this
    exact this

/-- **`tail_challenges`' unused entries are zero.** -/
theorem tail_zero {h : OsHD} {b : ℕ} {rd : Reader} (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own)
    (hpl : h.Lf.fw.pairs.length = h.c.yrLog) :
    ∀ i < yrLogCap - h.c.yrLog, LoadHolds rd (osPtrA h.c b (13 + h.c.yrLevel)) (h.c.yrLog + i) 0 := by
  intro i hi
  have hTl : h.T.length = h.c.yrLog := by rw [OsHD.T, OsHD.tr, tailRun_length, hpl]
  have hsz := hS.fin (k := 0) (by omega)
  have a := h.load hm (hS.finLt (k := 0) (by omega)) (by unfold osIxQbpA; omega) (e := h.c.yrLog + i)
    (by rw [Nat.add_zero] at hsz ⊢; rw [hsz]; simp; omega)
  rw [h.ownW_fin (by omega), Nat.add_zero] at a
  simpa [List.getD_eq_getElem?_getD, hTl] using a

end
end LeanVM.Guest.B1.Whir
