/-
  LeanVM.Guest.B1.Whir.CHonBodyRun

  open_stacked's body at the honest data, from the honest data's facts.
-/

module

public import LeanVM.Guest.B1.Whir.CHonLvCM
public import LeanVM.Guest.B1.Whir.CHonStep
public import LeanVM.Guest.B1.Whir.CHonLvP
public import LeanVM.Guest.B1.Whir.Facts
public import LeanVM.Guest.B1.Whir.CHonLvs
public import LeanVM.Guest.B1.Whir.CHonComp
public import LeanVM.Guest.B1.Whir.CHonFin
public import LeanVM.Guest.B1.Whir.CHonRes

/-!
## The final level's FinC and the closing rounds' TailC at the honest data, from `OsHA`.
-/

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
    (hp : ∀ i < 9, σ (.n (osB h.c + 12 + 2 * i)) = osPtrA h.c b i) (ht : σ (.n osTabs) = tabs)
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
        (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
          (osPtrA h.c b (11 + h.c.yrLevel))) := by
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
    (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel)) (h.claimAt h.c.yrLevel)
  have hW := lvAt_words h.Lf h.logN hdep hq hsq
  have p2 : σ (.n (osFmsg h.c)) = osPtrA h.c b 0 := hp 0 (by norm_num)
  have p3 : σ (.n (osRoots h.c)) = osPtrA h.c b 1 := hp 1 (by norm_num)
  have p4 : σ (.n (osFch h.c)) = osPtrA h.c b 2 := hp 2 (by norm_num)
  have p5 : σ (.n (osCoefs h.c)) = osPtrA h.c b 3 := hp 3 (by norm_num)
  -- the level's words
  have hrwl : rw.length = 5 * ((h.c.levels.getD h.c.yrLevel default)).folds := by rw [hrl7, hfold]
  have hfl : W'.fold.length = h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds := by rw [← hLfw]; exact hlane
  have hxs' : h.Lf.xs = rw ++ (W'.fold ++ ([W'.nn] ++
      challengeOf (W'.qS (rsF h.Lf.level h.Lf.cap rw)) :: tailWords W'.pairs)) := by
    rw [hxsL]; simp [FinW.words]
  have hlen : h.Lf.xs.length = 5 * ((h.c.levels.getD h.c.yrLevel default)).folds +
      (h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds) + 1 +
      (1 + (tailWords W'.pairs).length) := by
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
        (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
          (osPtrA h.c b (11 + h.c.yrLevel)))).length = 5 :=
      roundsTr_length _ _ _ _ hcap5
    have hrd := h.reads hm (hS.headLt (j := 0) (by omega)) (by unfold osIxQposA; omega)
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
        exact h.fixedAt_own0 (hS.headLt (j := 0) (by omega)) (by unfold osIxQposA; omega) (by rw [h2])
  case f_g17 =>
    rw [hE.S2, hqS]
    exact grind_lane (by decide) hfin.ok1
  case f_lp => exact osH_special hH (hNm.2.2.2.2.1 h.c.yrLevel hln).1 _ _
  case f_roots =>
    rw [p3]
    exact h.mid_roots hS hm hln
  case f_hs =>
    intro j hj
    rw [p2]
    have := h.fin_hs hS hm hj
    simp only [LvAt.finWD]
    exact this
  case f_q => exact osH_special hH (hNm.2.2.2.2.1 h.c.yrLevel hln).2 _ _

/-! ## The closing rounds -/

theorem tailWords_seg : ∀ (pairs : List (E × E)) (j : ℕ), j < pairs.length →
    ((tailWords pairs).drop (2 * j)).take 2 = [(pairs.getD j (0, 0)).1, (pairs.getD j (0, 0)).2]
  | [], _, h => absurd h (by simp)
  | (a, b) :: rest, 0, _ => by simp [tailWords]
  | (a, b) :: rest, j + 1, h => by
    have := tailWords_seg rest j (by simp at h; omega)
    simp only [tailWords, List.flatMap_cons, List.getD_cons_succ] at this ⊢
    rw [show 2 * (j + 1) = 2 + 2 * j by ring, ← List.drop_drop, List.drop_left' (by simp)]
    exact this

theorem tailRun_cap_length : ∀ (pairs : List (E × E)) (cap : List E) (cl : E), cap.length = 5 →
    (tailRun pairs cap cl).2.2.length = 5
  | [], _, _, h => h
  | (c0, c2) :: rest, cap, cl, _ => by
    rw [tailRun_cons]
    exact tailRun_cap_length rest _ _ (by simp [Fs.squeeze, capOf])

/-- **The closing rounds' calls and challenges**, the first after the echo, as `body_of` takes
them. -/
theorem tailC_from {h : OsHD} {b : ℕ} {cur tabs : E} {xs : List E} (hS : HonStatic h.c) (hNm : HonNames h.c)
    (hsuf : h.w0F :: tailWords h.Lf.fw.pairs <:+ xs) (hpl : h.Lf.fw.pairs.length = h.c.yrLog)
    (hy : 1 ≤ h.c.yrLog) (hcap5 : (h.Lf.F3 h.logN).cap.length = 5) :
    ∀ C rd, OsHA C rd h.c b h.own cur tabs xs →
      TailCE C rd (osPtrA h.c b (12 + h.c.yrLevel)) tabs h.w0F h.Lf.fw.pairs
        (h.capAt h.c.levels.length) (h.claimAt h.c.levels.length)
        (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) := by
  intro C rd hH
  have hyr := hS.yr
  have hn : ¬ h.c.levels.length ≤ h.c.yrLevel := by omega
  have hxa : h.xsAt h.c.levels.length = h.w0F :: tailWords h.Lf.fw.pairs := by
    simp only [OsHD.xsAt, hn, ↓reduceIte]
  have hca : h.capAt h.c.levels.length = (h.Lf.F3 h.logN).cap := by simp only [OsHD.capAt, hn, ↓reduceIte]
  have hcl : h.claimAt h.c.levels.length = h.cl1F := by simp only [OsHD.claimAt, hn, ↓reduceIte]
  rw [hxa, hca, hcl]
  have hTl : h.T.length = h.c.yrLog := by rw [OsHD.T, OsHD.tr, tailRunE_length, hpl]
  have hrT := h.tail_reads hS hH.2.2.1 (by rw [hTl]; exact hS.ylog)
  obtain ⟨⟨c0, c2⟩, rest, hpr⟩ : ∃ p rest, h.Lf.fw.pairs = p :: rest :=
    List.exists_cons_of_ne_nil fun h0 ↦ by
      rw [h0] at hpl; simp at hpl; omega
  rw [hpr] at hsuf hpl ⊢
  set ys := h.w0F :: tailWords ((c0, c2) :: rest) with hys
  have hysl : ys.length = 3 + 2 * rest.length := by
    simp [hys, tailWords_length]; omega
  have hc5e : ((echoRets (h.Lf.F3 h.logN).cap (cur * gen ^ (xs.length - ys.length)) h.cl1F h.w0F
      (c0, c2)).take 5).length = 5 := by
    rw [echoRets_take]; simp [Fs.squeeze, capOf]
  refine tailCE_of c0 c2 rest _ _ _ ?_ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · refine osH_named hH hNm.2.2.2.2.2.1 (echo_pre hcap5 ?_) ?_
    · have := segR hH.1 hsuf (k := 0) (m := 3) (by rw [hysl]; omega)
      rw [Nat.add_zero] at this
      exact this
    · intro q hq
      simp only [OsKind.spec, echoSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      obtain ⟨f0, f1, f2, f3, f4, he⟩ := five_of hcap5
      dsimp only
      rw [he]
      have := segF (c := h.c) (b := b) (own := h.own) (cur := cur) (tabs := tabs) hsuf (k := 0) (m := 3)
        (by rw [hysl]; omega)
      rw [Nat.add_zero] at this
      exact this
  · have hc5 := tailRun_cap_length (rest.take j) _
      ((echoRets (h.Lf.F3 h.logN).cap (cur * gen ^ (xs.length - ys.length)) h.cl1F h.w0F (c0, c2)).getD 6 0)
      hc5e
    refine osH_named hH hNm.1 (tail_pre hc5 ?_) ?_
    · have := segR hH.1 hsuf (k := 3 + 2 * j) (m := 2) (by rw [hysl]; omega)
      have e : (ys.drop (3 + 2 * j)).take 2 = [(rest.getD j (0, 0)).1, (rest.getD j (0, 0)).2] := by
        rw [show ys = [h.w0F, c0, c2] ++ tailWords rest from rfl, List.drop_append,
          List.drop_eq_nil_of_le (by simp), List.nil_append]
        simpa using tailWords_seg rest j hj
      rw [e, ← Nat.add_assoc, ← mul_gen_pow_add, ← mul_gen_pow_add] at this
      exact this
    · intro q hq
      simp only [OsKind.spec, tailSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      obtain ⟨f0, f1, f2, f3, f4, he⟩ := five_of hc5
      dsimp only
      rw [he]
      show FixedAt _ _ _ _ _ _ (cur * gen ^ (xs.length - ys.length) * gen ^ 3 * gen ^ (2 * j)) 2
      rw [mul_gen_pow_add, mul_gen_pow_add]
      exact segF hsuf (by rw [hysl]; omega)
  · have := hrT j (by rw [hTl, ← hpl]; simpa using hj)
    rw [← List.getD_eq_getElem _ 0, OsHD.T, OsHD.tr, hpr] at this
    exact this

/-- **`tail_challenges`' unused entries are zero.** -/
theorem tail_zero {h : OsHD} {b : ℕ} {rd : Reader} (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own)
    (hpl : h.Lf.fw.pairs.length = h.c.yrLog) :
    ∀ i < yrLogCap - h.c.yrLog, LoadHolds rd (osPtrA h.c b (12 + h.c.yrLevel)) (h.c.yrLog + i) 0 := by
  intro i hi
  have hTl : h.T.length = h.c.yrLog := by rw [OsHD.T, OsHD.tr, tailRunE_length, hpl]
  have hsz := hS.fin (k := 0) (by omega)
  have a := h.load hm (hS.finLt (k := 0) (by omega)) (by unfold osIxQposA; omega) (e := h.c.yrLog + i)
    (by rw [Nat.add_zero] at hsz ⊢; rw [hsz]; simp; omega)
  rw [h.ownW_fin (by omega), Nat.add_zero] at a
  simpa [List.getD_eq_getElem?_getD, hTl] using a

end
end LeanVM.Guest.B1.Whir

/-!
## The final level's step of open_stacked's body at an accepting run's honest data.
-/

/-!
# The final level's step on a run

`lvFin_gen`: the final level's step from its calls and memory (`FinC`) at the honest data, every
other hypothesis of `lvFin_step` discharged from the final level's run facts (`FinStep`, `FinOkF`,
the challenges before it).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop}

/-- **The final level's step**, from the run's facts at the level. -/
theorem lvFin_gen {h : OsHD} {xs : List E} {b : ℕ} {tabs cur : E} {lane : ℕ} {w : WhirEnd}
    (hS : BodyStatic h.c)
    (hF : LvAt.FinStep h.logN lane h.c.yrLevel (h.Ls.getD h.c.yrLevel default) w)
    (hfo : FinOkF h.c h.logN h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) (h.Ls.getD h.c.yrLevel default).level)
    (hg : (h.Ls.getD h.c.yrLevel default).s.alphas.length = ((h.c.levels.getD h.c.yrLevel default)).foldsOff)
    (hsuf : ∃ p, xs = p ++ (h.Ls.getD h.c.yrLevel default).xs)
    {st : OsSt} {σ : Val} (hq : QAt h b tabs cur xs h.c.yrLevel st σ) (rd0 : Reader) (hl0 : LowDef 11 rd0)
    (hFC : ∀ C rd, HM M H C rd → FinC C rd σ h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) (h.capAt h.c.yrLevel)
      (h.claimAt h.c.yrLevel) (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))
      ((h.Ls.getD h.c.yrLevel default).finWD (digestHalves (h.root h.c.yrLevel)).1
        (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel))))
    (hag0 : ∀ C rd, H C rd → LowAgree rd rd0) :
    BlkA M H σ st.k (osLevel h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) st).2.k
      (osLevel h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) st).1 (fun σ' ↦
      st.k ≤ (osLevel h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) st).2.k ∧
      QAt h b tabs cur xs (h.c.yrLevel + 1) (osLevel h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) st).2 σ' ∧
      RAt h b tabs h.c.yrLevel σ' ∧
      cvOf (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).1 σ' =
        cvFin h.c (h.c.levels.getD h.c.yrLevel default) (h.capAt h.c.yrLevel) (h.claimAt h.c.yrLevel)
          (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))
          ((h.Ls.getD h.c.yrLevel default).finWD (digestHalves (h.root h.c.yrLevel)).1
            (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel))) (σ' (.n osRate))
          (osPtrA h.c b 0) (osPtrA h.c b 3) (osPtrA h.c b osIxQposA) tabs (gen ^ h.z)) := by
  obtain ⟨-, hfold, hlog, hylen, hdepth, hqueries, -, hqu, -, hsq, -, hpo, -, -, hS5, hr3, hf5, hh8, -⟩ := hfo
  set L := h.Ls.getD h.c.yrLevel default with hL
  have hmu : L.mu h.logN = h.c.yrLog := by
    show h.logN - L.s1.alphas.length = _
    rw [LvAt.s1, roundsSpec_alphas_length, hg, hfold]; exact hlog
  have hdep : ((h.c.levels.getD h.c.yrLevel default)).depth = L.dp h.logN := by
    rw [hdepth]; show _ = L.mu h.logN + _; rw [hmu]
  have E := finEqs hF hfold hdep hqueries hsq (digestHalves (h.root h.c.yrLevel)).1
    (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel)) (h.claimAt h.c.yrLevel)
  have i0 : h.c.yrLevel ≤ h.c.yrLevel := le_rfl
  have i1 : ¬ h.c.yrLevel + 1 ≤ h.c.yrLevel := by omega
  have hcap0 : h.capAt h.c.yrLevel = L.cap := by unfold OsHD.capAt; simp only [i0, ↓reduceIte]; rfl
  have hcap1 : h.capAt (h.c.yrLevel + 1) = (L.F3 h.logN).cap := by
    unfold OsHD.capAt; simp only [i1, ↓reduceIte]; rfl
  have hcl1 : h.claimAt (h.c.yrLevel + 1) = h.cl1F := by unfold OsHD.claimAt; simp only [i1, ↓reduceIte]
  have hcl0 : h.claimAt h.c.yrLevel = h.gclAt h.c.yrLevel := by
    unfold OsHD.claimAt; simp only [i0, ↓reduceIte]
  have hx0 : h.xsAt h.c.yrLevel = L.xs := by unfold OsHD.xsAt; simp only [i0, ↓reduceIte]; rfl
  have hx1 : h.xsAt (h.c.yrLevel + 1) = h.w0F :: tailWords L.fw.pairs := by
    unfold OsHD.xsAt; simp only [i1, ↓reduceIte]; rfl
  have hrwl : ((h.Ls.getD h.c.yrLevel default).finWD (digestHalves (h.root h.c.yrLevel)).1
      (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel))).rw.length =
      5 * (h.c.levels.getD h.c.yrLevel default).folds := by
    obtain ⟨rw, W, hd, hrl, -⟩ := hF
    show L.rw.length = _
    unfold LvAt.rw; rw [hd, hrl, hfold]
  refine lvFin_step (M := M) (H := H) (h := h) hS hq _ rd0 hl0 hrwl rfl hf5 hpo (by omega) hqu (by omega) hh8 hFC hag0
    ?_ ?_ ?_ ?_
    (by rw [hcap0, E.S2]; rfl) rfl rfl
  · rw [hcap1, ← E.cap3, hcap0]
  · rw [hcl1, hcap0, hcl0]
    rfl
  · rw [hx0, hx1]
    obtain ⟨rw, W, hd, hrl, -, hxs, -, hok, -⟩ := hF
    have hrw : L.rw = rw := by unfold LvAt.rw; rw [hd]
    have hfw : L.fw = W := by unfold LvAt.fw; rw [hd]
    have hfl := hok.flen
    rw [← hrw] at hfl
    have e0 : W.fold.length = h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds := by
      rw [hfl, show h.logN - L.s1.alphas.length = h.c.yrLog from hmu, hylen, hfold]
    obtain ⟨p, hp⟩ := hsuf
    have e1 := congrArg List.length hxs
    have e2 := congrArg List.length hp
    rw [hfw]
    simp only [List.length_append, FinW.words, List.length_cons, List.length_nil] at e1 e2 ⊢
    rw [hrl, hfold, e0] at e1
    omega
  · rw [hcap0, E.S2]
    exact ((lvAt_words _ h.logN hdep hqueries hsq).1).symm

end
end LeanVM.Guest.B1.Whir

/-!
## open_stacked's levels in sequence at an accepting run's honest data.
-/

/-!
# The levels, honestly

`LvFacts h xs lane w`: what the levels' completeness takes of the honest data: the
configuration's facts (`BodyStatic`, `HonStatic`, `HonNames`), each level's step of the run and
checked facts, the challenges and words before it, the carried capacities' lengths, the next
roots, the rounds' counts and the out-of-domain points' lengths.

`LvFacts.lv`: a level's step from `QAt l` to `QAt (l + 1)` and `RAt l` under `OsHA` (`lvMid_gen`
with `midC_of`, `lvFin_gen` with `finC_of`). `LvFacts.levels`: the levels in sequence
(`osLevels_complete`), every level's `RAt` and calls' values at the honest data (`RCvAt`,
`OsHD.cvLv`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

/-- **What the levels' completeness takes of the honest data.** -/
structure LvFacts (h : OsHD) (xs : List E) (lane : ℕ) (w : WhirEnd) : Prop where
  bs : BodyStatic h.c
  hs : HonStatic h.c
  nm : HonNames h.c
  len : h.Ls.length = h.c.levels.length
  step : ∀ l < h.c.yrLevel, LvAt.NextStep h.logN l (h.L l) (h.L (l + 1))
  ix : ∀ l < h.c.yrLevel, (h.L l).ix = l
  mid : ∀ l < h.c.yrLevel, MidOk h.c h.logN l (h.c.levels.getD l default) (h.L l).level (h.L (l + 1)).level
    (h.c.levels.getD (l + 1) default)
  last : LvAt.FinStep h.logN lane h.c.yrLevel h.Lf w
  fin : FinOkF h.c h.logN h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) h.Lf.level
  gam : ∀ l < h.c.levels.length, (h.L l).s.alphas.length = (h.c.levels.getD l default).foldsOff
  recF : ∀ l < h.c.levels.length, ∀ q ∈ lvsRecs h.logN h.Ls l, q.F ≤ (h.L l).s.alphas.length
  suf : ∀ l < h.c.levels.length, ∃ p, xs = p ++ (h.L l).xs
  cap5 : ∀ l < h.c.levels.length, (h.L l).cap.length = 5
  rootN : ∀ l < h.c.yrLevel, digestHalves (h.root (l + 1)) = ((h.L l).nw.x0, (h.L l).nw.x1)
  G : ∀ l < h.c.levels.length, ∀ j < (h.c.levels.getD l default).folds,
    h.G.getD ((h.c.levels.getD l default).foldsOff + j) 0 =
      (roundsSpec (h.c.levels.getD l default).folds (h.L l).s (h.L l).cap (h.L l).rw).1.alphas.getD
        ((h.L l).s.alphas.length + j) 0
  rl : ∀ i < h.c.levels.length, (h.L i).rounds.length = (h.c.levels.getD i default).folds
  z0 : ∀ l < h.c.yrLevel, ((h.L l).osRec h.logN).z0.length = (h.c.levels.getD l default).logCols
  lane : h.Lf.fw.fold.length = h.c.yrLen + (h.c.levels.getD h.c.yrLevel default).folds

/-- **Level `l`'s calls' values** at the honest data, the rate's selector `x` (`cvMid`, `cvFin`). -/
noncomputable def OsHD.cvLv (h : OsHD) (b : ℕ) (tabs cur : E) (xs : List E) (l : ℕ) (x : E) : List (List E) :=
  if l = h.c.yrLevel then
    cvFin h.c (h.c.levels.getD l default) (h.capAt l) (h.claimAt l) (cur * gen ^ (xs.length - (h.xsAt l).length))
      ((h.Ls.getD l default).finWD (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
        (osPtrA h.c b (11 + l))) x (osPtrA h.c b 0) (osPtrA h.c b 3) (osPtrA h.c b osIxQposA)
      tabs (gen ^ h.z)
  else
    cvMid l (h.c.levels.getD l default) (h.capAt l) (h.claimAt l) (cur * gen ^ (xs.length - (h.xsAt l).length))
      ((h.Ls.getD l default).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
        (osPtrA h.c b (11 + l))) x (osPtrA h.c b 7) (osPtrA h.c b 3) (osPtrA h.c b 6) (osPtrA h.c b osIxQposA)
      tabs (gen ^ h.z)

/-- Level `l`'s allocation, dispatches and calls' values. -/
def RCvAt (h : OsHD) (b : ℕ) (tabs cur : E) (xs : List E) (l : ℕ) (σ' : Val) : Prop :=
  RAt h b tabs l σ' ∧
    cvOf (osLevel h.c l (h.c.levels.getD l default) (osStAt h.c l)).1 σ' = h.cvLv b tabs cur xs l (σ' (.n osRate))

namespace LvFacts

variable {h : OsHD} {xs : List E} {lane : ℕ} {w : WhirEnd} (F : LvFacts h xs lane w)
include F

theorem yrE : h.c.yrLevel + 1 = h.c.levels.length := F.hs.yr

/-- **A level's step**, from its calls and memory by `midC_of` and `finC_of`. -/
theorem lv {b : ℕ} {cur tabs : E} (rd0 : Reader) (hl0 : LowDef 11 rd0) :
    ∀ l < h.c.levels.length, ∀ st σ, QAt h b tabs cur xs l st σ →
      BlkA (OsM h.c b h.own cur tabs xs) (fun C rd ↦ OsHA C rd h.c b h.own cur tabs xs ∧ LowAgree rd rd0) σ
        st.k
        (osLevel h.c l (h.c.levels.getD l default) st).2.k (osLevel h.c l (h.c.levels.getD l default) st).1
        (fun σ' ↦ st.k ≤ (osLevel h.c l (h.c.levels.getD l default) st).2.k ∧
          QAt h b tabs cur xs (l + 1) (osLevel h.c l (h.c.levels.getD l default) st).2 σ' ∧
          RCvAt h b tabs cur xs l σ') := by
  intro l hl st σ hq
  have hst := hq.eq
  have hy := F.yrE
  have hsfx : (h.L l).xs <:+ xs := by obtain ⟨p, hp⟩ := F.suf l hl; exact ⟨p, hp.symm⟩
  by_cases hfin : l = h.c.yrLevel
  · subst hfin
    obtain ⟨-, hfold, hlog, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.fin
    have hdep : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN := by
      rw [hdepth]
      show _ = h.logN - h.Lf.s1.alphas.length + _
      rw [LvAt.s1, roundsSpec_alphas_length, F.gam _ hl, hfold, hlog]
    refine (lvFin_gen F.bs F.last F.fin (F.gam _ hl) (F.suf _ hl) hq rd0 hl0 (fun C rd hH ↦
      finC_of F.hs F.nm hq.ptr hq.tabs F.last hfold hdep hqueries hsq (F.cap5 _ hl)
        hsfx F.lane (F.G _ hl) F.len F.rl C rd (osHA_of_hm (fun _ _ h ↦ h.1) hH)) fun _ _ h ↦ h.2).mono
      fun σ' ⟨a1, a2, a3, a4⟩ ↦ ⟨a1, a2, a3, ?_⟩
    rw [← hst, a4, OsHD.cvLv]; simp only [↓reduceIte]
  · have hl' : l < h.c.yrLevel := by omega
    obtain ⟨-, hfold, hcols, hcols1, hdepth, hqueries, -, -, -, hsq, -⟩ := F.mid l hl'
    have hmu : (h.L l).mu h.logN = (h.c.levels.getD l default).logCols := by
      show h.logN - (h.L l).s1.alphas.length = _
      rw [LvAt.s1, roundsSpec_alphas_length, F.gam l hl, hfold]; exact hcols
    have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
      rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
    refine (lvMid_gen F.bs hl' hy (by rw [F.len]; omega) (F.step l hl') (F.ix l hl') (F.mid l hl') (F.gam l hl)
      (F.recF l hl) (F.suf l hl) hq (osHA_izHM fun _ _ h ↦ h.1) rd0 hl0 (fun C rd hH ↦
      midC_of F.hs F.nm hl' hq.ptr hq.tabs (F.step l hl') hfold hmu hdep hqueries hsq hcols1
        (F.cap5 l hl) hsfx (F.rootN l hl') (F.G l hl) F.len F.rl (F.z0 l hl') C rd
        (osHA_of_hm (fun _ _ h ↦ h.1) hH)) fun _ _ h ↦ h.2).mono
      fun σ' ⟨a1, a2, a3, a4⟩ ↦ ⟨a1, a2, a3, ?_⟩
    rw [← hst, a4, OsHD.cvLv]; simp only [hfin, ↓reduceIte]

/-- **The levels in sequence**, every level's allocation and dispatches. -/
theorem levels {b : ℕ} {cur tabs : E} (rd0 : Reader) (hl0 : LowDef 11 rd0) (st : OsSt) (σ : Val) (hq : QAt h b tabs cur xs 0 st σ) :
    BlkA (OsM h.c b h.own cur tabs xs) (fun C rd ↦ OsHA C rd h.c b h.own cur tabs xs ∧ LowAgree rd rd0) σ st.k
      (osLevels h.c 0 h.c.levels st).2.k
      (osLevels h.c 0 h.c.levels st).1 (fun σ' ↦ st.k ≤ (osLevels h.c 0 h.c.levels st).2.k ∧
        QAt h b tabs cur xs h.c.levels.length (osLevels h.c 0 h.c.levels st).2 σ' ∧
        ∀ i < h.c.levels.length, RCvAt h b tabs cur xs i σ') := by
  have key := osLevels_complete (M := OsM h.c b h.own cur tabs xs)
    (H := fun C rd ↦ OsHA C rd h.c b h.own cur tabs xs ∧ LowAgree rd rd0) h.c
    (fun l st σ ↦ QAt h b tabs cur xs l st σ) (fun l σ' ↦ RCvAt h b tabs cur xs l σ')
    (fun _ _ _ _ hq ha ↦ hq.agree ha) h.c.levels 0 (fun i hi st σ hq ↦ by
      rw [Nat.zero_add] at hq ⊢
      rw [show h.c.levels[i] = h.c.levels.getD i default from (List.getD_eq_getElem _ _ hi).symm]
      exact F.lv rd0 hl0 i hi st σ hq) st σ hq
  refine key.mono fun σ' ⟨k1, k2, k3⟩ ↦ ⟨k1, by rwa [Nat.zero_add] at k2, fun i hi ↦ ?_⟩
  have := k3 i hi
  rwa [Nat.zero_add] at this

end LvFacts

end
end LeanVM.Guest.B1.Whir

/-!
# The body at the honest data

`BodyFacts h args xs lane w`: what the body's completeness takes of the honest data `h`: the
levels' facts (`LvFacts`), the closing rounds' and the finish's, the residual chains equal to
`level_residual`'s over the buffers (`OsHD.finRes_eq`), the arguments' values and the rate's
selector. `OsHD.D`: the helpers' data. `body_gen`: the body before its return holds under `OsHA`
and gives `OsOutA` (`body_of`, the levels by `LvFacts.levels`, the closing rounds by `tailC_from`,
`tail_zero`, the finish by `fin_of`), its calls' values `OsHD.cvBody`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

/-- **What the body's completeness takes of the honest data.** -/
structure BodyFacts (h : OsHD) (args xs : List E) (lane : ℕ) (w : WhirEnd) : Prop where
  lv : LvFacts h xs lane w
  tsuf : h.w0F :: tailWords h.Lf.fw.pairs <:+ xs
  pl : h.Lf.fw.pairs.length = h.c.yrLog
  yl : 1 ≤ h.c.yrLog
  w0 : (osLvsEnd h.c).word0 < (osLvsEnd h.c).k
  w0e : (osLpCallOf h.c h.c.yrLevel).1.head? = some (.n (osLvsEnd h.c).word0)
  f3 : (h.Lf.F3 h.logN).cap.length = 5
  finS : FinStatic h.c h.G h.T h.recs
  rrun : ∀ i < h.c.yrLevel, RecRun h i
  ylen : 2 ^ h.c.yrLog = h.c.yrLen
  fold : h.c.yrLen ≤ h.Lf.fw.fold.length
  ffm : osKindOf (foldFinalMsgName h.c.yrLog) = some (.ffm h.c.yrLog)
  res : ∀ l < h.c.yrLevel, finRes h.c h.G h.T h.recs h.li l = osLrRetA h.c h.own l (h.li l)
  slow : ∀ l < h.c.yrLevel, h.lamAt l = (h.recs.getD l default).lam ∧
    finZ h.c h.G h.T h.recs l = osZA h.c h.own l ∧
    finSlow h.c h.G h.T h.recs l = osSlowRetA h.c h.own l (h.lamAt l) (osZA h.c h.own l)
  a0 : [args.getD 1 0, args.getD 2 0, args.getD 3 0, args.getD 4 0, args.getD 5 0] = h.capAt 0
  a6 : args.getD 6 0 = h.claimAt 0
  x0 : (h.xsAt 0).length = xs.length
  r0 : (args.getD 7 0, args.getD 8 0) = digestHalves (h.root 0)
  rate : ∀ l < h.c.levels.length, LvRate (Val.ofArgs args) h.c l (h.c.levels.getD l default)
  sel : ∃ ri < ligNRates, args.getD 0 0 = gen ^ ri ∧ h.c.posTotal.getD ri 0 = osPosTotal h.c

namespace OsHD

variable (h : OsHD)

/-- **The helpers' data**: the first word and capacity of the positions, `λ` and `μ`. -/
noncomputable def D (l : ℕ) : OsLvData := ⟨h.word l 0, h.capL l, h.lamAt l, h.li l⟩

theorem D_eq (l : ℕ) : (h.D l).w0 = h.word l 0 ∧ (h.D l).capL = h.capL l ∧
    (l ≠ h.c.yrLevel → (h.D l).lam = h.lamAt l) := by
  simp only [OsHD.D, implies_true, and_self]

/-- **`pos_totals`' words** in memory. -/
theorem posTot_load (hHS : HonStatic h.c) {rd : Reader} {b : ℕ} (hm : OsMemA rd h.c b h.own) {r : ℕ}
    (hr : r < ligNRates) : LoadHolds rd (osPtrA h.c b 9) r (gw (h.c.posTotal.getD r 0)) := by
  have h9 := hHS.head (j := 9) (by omega)
  simp only [headSizes, List.getD_cons_succ, List.getD_cons_zero] at h9
  have a := h.load hm (hHS.headLt (j := 9) (by omega)) (by unfold osIxQposA; omega) (e := r) (by rw [h9]; exact hr)
  rwa [ownW_posTot, posTotC, getD_mapRange _ hr] at a

/-- **A level's root** in `level_roots`. -/
theorem rootA (hHS : HonStatic h.c) {l : ℕ} (hl : l < h.c.levels.length) :
    osRootA h.own l = digestHalves (h.root l) := by
  have h1 := hHS.head (j := 1) (by omega)
  have hlt0 : 2 * l < (osSizesL h.c).getD 1 0 := by rw [h1]; show 2 * l < 2 * h.c.levels.length; omega
  have hlt1 : 2 * l + 1 < (osSizesL h.c).getD 1 0 := by rw [h1]; show _ < 2 * h.c.levels.length; omega
  unfold osRootA
  rw [h.own_word (hHS.headLt (j := 1) (by omega)) hlt0, h.own_word (hHS.headLt (j := 1) (by omega)) hlt1,
    ownW_roots, rootsC, getD_mapRange _ (by omega), getD_mapRange _ (by omega)]
  simp only [show 2 * l % 2 = 0 by omega, show (2 * l + 1) % 2 = 1 by omega, show 2 * l / 2 = l by omega,
    show (2 * l + 1) / 2 = l by omega, ↓reduceIte, one_ne_zero]

/-- **The body's calls' values** at the honest data: the lane count's two bounds' (the small
exponents `e`, `e'`), the levels' (`cvLv`), the closing rounds' (`tailCVE`) and the finish's
(`finCV`), the levels' at the arguments' rate selector. -/
noncomputable def cvBody (b : ℕ) (tabs cur : E) (xs args : List E) (e e' : ℕ) : List (List E) :=
  [[gen ^ e, args.getD 12 0], [gen ^ e', args.getD 12 0]] ++
    (List.range h.c.levels.length).flatMap (fun i ↦ h.cvLv b tabs cur xs i (Val.ofArgs args (.n osRate))) ++
    tailCVE tabs h.w0F h.Lf.fw.pairs (h.capAt h.c.levels.length) (h.claimAt h.c.levels.length)
      (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) ++
    finCV h.c h.G h.T h.recs h.li (osPtrA h.c b 0) (osPtrA h.c b (12 + h.c.yrLevel)) (osPtrA h.c b 10) (osPtrA h.c b 6) (osPtrA h.c b 2) (multilinearEval (h.Lf.fw.fold.take h.c.yrLen) h.T)
      (osPtrA h.c b (15 + h.c.yrLevel))

end OsHD

/-- **The body at the honest data**, from its facts. -/
theorem body_gen {h : OsHD} {args xs : List E} {lane : ℕ} {w : WhirEnd} {cur tabs : E}
    (F : BodyFacts h args xs lane w) {placed n e e' : ℕ} (hg : args.getD 9 0 = gen ^ placed)
    (hLn : LanesH h.c placed n e e') (hzn : h.z = lanes0 - n)
    (ha9 : args.getD 10 0 = cur) (ha10 : args.getD 11 0 = tabs) (b : ℕ)
    (rd0 : Reader) (hl0 : LowDef 11 rd0) :
    ∃ (kEnd : ℕ) (f : ℕ → E), ∀ (C : CallRel) (rd : Reader), OsHA C rd h.c b h.own cur tabs xs →
      LowAgree rd rd0 →
      BlkF C rd (Val.ofArgs args) 13 kEnd f (osBodyA h.c)
        (fun σ' ↦ OsOutA h.c b tabs (h.tr.2.1 + h.T.prod * recsDeficit h.recs h.G)
          ((h.recs.flatMap recGlued).foldl (fun w g ↦ w + g.scalar * g.weightAt ((h.G ++ h.T).drop g.foldStart)) 0)
          (multilinearEval (h.Lf.fw.fold.take h.c.yrLen) h.T) h.own h.D h.z e e' σ' ∧
          cvOf (osBodyA h.c) σ' = h.cvBody b tabs cur xs args e e' ∧
          LoadsIn (OsM h.c b h.own cur tabs xs) (osBodyA h.c) σ' ∧ WinEx (osBodyA h.c) σ') := by
  have hy := F.lv.yrE
  obtain ⟨ri, hri, hsel, hpt⟩ := F.sel
  obtain ⟨kEnd, f, hf⟩ := body_of (H := fun C rd ↦ OsHA C rd h.c b h.own cur tabs xs ∧ LowAgree rd rd0)
    (h := h) (b := b) (args := args) (cur := cur) (tabs := tabs) (xs := xs) (own := h.own) (D := h.D)
    (CVL := h.cvLv b tabs cur xs) (CVF := finCV h.c h.G h.T h.recs h.li (osPtrA h.c b 0)
      (osPtrA h.c b (12 + h.c.yrLevel)) (osPtrA h.c b 10) (osPtrA h.c b 6) (osPtrA h.c b 2)
      (multilinearEval (h.Lf.fw.fold.take h.c.yrLen) h.T) (osPtrA h.c b (15 + h.c.yrLevel))) F.lv.bs
    hsel hri hpt F.a0 F.a6 hg ha9 ha10 hLn hzn rd0 hl0 (fun _ _ h ↦ h.2) F.w0 F.w0e F.x0 F.rate
    (fun C rd hH ↦ by
      replace hH := osHA_of_hm (fun _ _ h ↦ h.1) hH
      obtain ⟨r0, r1⟩ := h.mid_roots F.lv.hs hH.2.2.1 (l := 0) (by omega)
      have e1 : args.getD 7 0 = (digestHalves (h.root 0)).1 := congrArg Prod.fst F.r0
      have e2 : args.getD 8 0 = (digestHalves (h.root 0)).2 := congrArg Prod.snd F.r0
      rw [e1, e2]
      exact ⟨r0, r1, fun r hr ↦ h.posTot_load F.lv.hs hH.2.2.1 hr,
        osH_special hH F.lv.nm.2.2.2.2.2.2 _ _, osH_special hH F.lv.nm.2.2.2.2.2.2 _ _⟩)
    (fun st σ hq ↦ F.lv.levels rd0 hl0 st σ hq) (fun l _ ↦ h.D_eq l)
    (fun l hl ↦ h.rootA F.lv.hs hl) F.pl F.yl
    (fun C rd hH ↦ tailC_from F.lv.hs F.lv.nm F.tsuf F.pl F.yl F.f3 C rd (osHA_of_hm (fun _ _ h ↦ h.1) hH))
    (fun C rd hH ↦ tail_zero F.lv.hs (osHA_of_hm (fun _ _ h ↦ h.1) hH).2.2.1 F.pl)
    (fun σ hsf hok hrv hp hqp ht htc hcl ↦ (fin_of F.lv.hs F.lv.nm F.finS F.lv.len F.rrun F.ylen F.fold
      F.ffm (b := b) (cur := cur) (tabs := tabs) (xs := xs) (D := h.D) (fun l hl ↦ ⟨rfl, F.res l hl⟩) F.slow σ hsf hok
      hrv hp hqp ht htc hcl).weaken fun C rd hH ↦ hH.1)
  exact ⟨kEnd, f, fun C rd hH hag ↦ (hf C rd ⟨hH, hag⟩).mono fun σ' ⟨l, o, cv⟩ ↦ ⟨o, cv, l⟩⟩

end
end LeanVM.Guest.B1.Whir
