/-
  Guest.Functions.Whir.LevelLast

  The final level of `open_stacked` and its closing rounds run the Spec's: its fold rounds, then
  `levelLast`.
-/

module

import Guest.Functions.Whir.LevelMid
public import Guest.Functions.Whir.FfSound
import Guest.Functions.Whir.LastRun
public import Guest.Functions.Opening.NovelEval
public import Guest.Functions.Whir.DataSpec
public import Guest.Data.NameStrings
public import Guest.Functions.Whir.TailRun
public import Guest.Functions.Whir.Level
public import Guest.Functions.FiatShamir.TailRoundP
public import Guest.Functions.Whir.Interface
import Guest.Functions.Whir.Run
import Guest.Functions.FiatShamir.Templates
import Mathlib.Data.List.GetD

/-!
# The final level and the closing rounds, soundly

* `osLevelLast_sound`: from `LvIn`, the final level's template and the closing rounds run
  `foldRounds` then `levelLast`: the lane read into `final_msg`, its normalized copy checked by
  `final_folds` against every query (`ffVal_eq_novelEval`), the closing claim the guest's
  plus the deficit times the closing challenges (`tailRun_add`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Guest.Functions LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest
  LeanVM.Guest.Functions Common Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile Common
  Common.KeccakHash Common.Transcript
open LeanVM.Protocol.Verifier Iop Pcs.Verifier Common.Parameters

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-! ## The final level -/

/-- The final level's facts: its row against the Spec's level, its `opening_queries` shape, the
normalizers of its lane. -/
structure FinFacts (c : OsCfg) (logN lvl : ℕ) (lv : OsLv) (level : Whir.Level) : Prop where
  fin : lvl = c.yrLevel
  fold : level.fold = lv.folds
  cols : logN - (lv.foldsOff + lv.folds) = c.yrLog
  ylen : 2 ^ c.yrLog = c.yrLen
  depth : lv.depth = c.yrLog + level.logInvRate
  queries : level.queries = lv.queries
  q0 : 0 < lv.queries
  qu : lv.queries < u128Bound
  P1 : 1 ≤ 128 / lv.depth
  sq : lv.squeezes = sqCount (128 / lv.depth) lv.queries
  pw : digitsVal (osPowDigits (128 / lv.depth)) 1 = 128 / lv.depth
  posOff : lv.posOff < u128Bound
  sq1 : 1 ≤ lv.squeezes
  sqo : lv.squeezes < ordG
  sq5 : lv.squeezes * 5 < u128Bound
  r3 : 2 * (lv.foldsOff + lv.folds) < u128Bound
  f5 : 5 * lv.folds + 2 < u128Bound
  hs8 : lvl * hsStride < u128Bound
  pwQ : digitsVal (osPowDigits lv.queries) 1 = lv.queries
  qsh : ∃ loop first sh, QShapeOk lvl lv loop first sh
  q11 : lv.queries ≤ 2 ^ 11
  it : lv.queries / (1 + lvBase lvl) < 128
  d64 : lv.depth ≤ 64
  lc : lv.logCols = c.yrLog
  van : ∀ i < c.yrLog,
    (osVals (lrVo c.yrLog) c.yrLog).getD i 0 = ofK ((subspaceRoots c.yrLog).getD i 0)
  mu64 : c.yrLog < 64
  nhs : c.yrLen + lv.folds ≤ 2 ^ (c.yrLog + 1)
  hsn : ∀ i < c.yrLen + lv.folds,
    K.ofBits (hsScale lv.vanish (c.yrLog + 1) i 1) = hsNorm c.yrLog (c.yrLog + 1) i

/-- The final level's callees and the closing rounds', by their meanings. -/
structure FinCalls (rd : Reader) (C : CallRel) (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) :
    Prop where
  gc : GcOk C rd σ
  fmsg : ∀ a r, C (omName (c.yrLen + lv.folds, 1)) a r →
    MeaningOpeningMessage (c.yrLen + lv.folds) 1 rd a r
  rate : LvRate σ c lvl lv
  lp : ∀ a r, WinTabs rd (a.getD 3 0) → a.getD 4 0 = gen ^ lv.squeezes → C (osPositionsName lv) a r →
    MeaningLevelPositions lv.squeezes lv.depth lv.capDepth rd a r
  lq : FnIs (osQueriesName c lvl lv) (osParams 6) (osLqBody c lvl lv)
  q : QCalls rd C lvl lv
  ff : ∀ a r, C (finalFoldsName lv.logCols (c.yrLen + lv.folds) (c.yrLog + 1)) a r →
    MeaningFinalFolds lv.logCols (c.yrLen + lv.folds) (c.yrLog + 1) rd a r
  tail : ∀ a r, C fn_idx% «opening_tail_round» a r → MeaningOpeningTailRound rd a r

/-- **The final level and the closing rounds, soundly**, from the Spec's sponge `S` the carried
pointer names. -/
theorem osLevelLast_sound {V : FrameMap}
    (hU : UnfoldsV rd C V)
    (hwt : WinTabs rd (σ (.n osTabs))) (hst : SplitTabs rd (σ (.n osTabs)))
    {c : OsCfg} {logN lvl : ℕ} {lv : OsLv} {level : Whir.Level}
    (hF : FinFacts c logN lvl lv level) (hcal : FinCalls rd C σ c lvl lv)
    {st : OsSt} {ws : WhirState} {recs : List OsRec} {R : List (Digest256 × ℕ × ℕ × ℕ)} {root : Digest256}
    {row : ℕ} (hin : LvIn rd σ c lvl lv st ws recs R root row) {S : KeccakState}
    (ht : SpOf rd σ st S)
    (hok : AllOk C rd σ (osLevel c lvl lv st).1)
    (hokT : AllOk C rd σ (osTail c (osLevel c lvl lv st).2).1) (lane : ℕ) :
    ∃ (xs gs fold T : List E) (S' : KeccakState),
      xs.length = lvWords c lvl lv + 2 * c.yrLog ∧ ReadsAt rd (st.cur σ) xs ∧
      gs.length = lv.folds ∧ fold.length = c.yrLen + lv.folds ∧ T.length = c.yrLog ∧
      RunsWith ((foldRounds level.fold ws).bind fun p ↦ levelLast logN lane lvl level p.1 p.2)
        ⟨S, []⟩ xs
        [osLevelW rd V c lvl lv ((osQCallOf c lvl lv (osPreQ c lvl lv st)).1.map σ)
          ((osQCallOf c lvl lv (osPreQ c lvl lv st)).2.map σ)] R
        ⟨((ws.alphas ++ gs) ++ T).drop lane ++ ((ws.alphas ++ gs) ++ T).take lane,
          ws.glued.foldl (fun w g ↦ w + g.scalar * g.weightAt (((ws.alphas ++ gs) ++ T).drop g.foldStart)) 0,
          multilinearEval (fold.take c.yrLen) T,
          σ (.n (osTail c (osLevel c lvl lv st).2).2.1.claim) +
            T.prod * (gs.prod * recsDeficit recs ws.alphas)⟩
        ⟨S', []⟩ R ∧
      SpOf rd σ (osTail c (osLevel c lvl lv st).2).2.1 S' ∧
      ReadsAt rd (σ (.n (osFmsg c))) fold ∧
      ReadsAt rd (σ (.n (osTail c (osLevel c lvl lv st).2).2.2)) T ∧
      (∀ j < lv.folds, LoadHolds rd (σ (.n (osFch c))) (lv.foldsOff + j) gs[j]!) ∧
      MatsOk σ (osTail c (osLevel c lvl lv st).2).2.1.mats ∧
      PhaseAgrees keccak256 (osLevelW rd V c lvl lv
        ((osQCallOf c lvl lv (osPreQ c lvl lv st)).1.map σ)
        ((osQCallOf c lvl lv (osPreQ c lvl lv st)).2.map σ)) ∧
      ∃ e, (osTail c (osLevel c lvl lv st).2).2.1.rts = st.rts ++ [e] ∧ RtOk σ e lv := by
  obtain ⟨loop, first, sh, hsh⟩ := hF.qsh
  obtain ⟨-, -, -, -, -, -, hcd8, -⟩ := id hsh
  have hfin := hF.fin
  have hpre : osPreQ c lvl lv st = (osHsFinal c lv (osPositions c lvl (osQGrind
      (osFinalMsg c lv (osRounds c lv.foldsOff lv.folds (osRates c lvl st).2).2).2).2).2).2 := by
    simp only [osPreQ, hfin, ↓reduceIte]
  have hlev : osLevel c lvl lv st =
      let rt := osRates c lvl st
      let f := osRounds c lv.foldsOff lv.folds rt.2
      let m := osFinalMsg c lv f.2
      let gr := osQGrind m.2
      let sq := osPositions c lvl gr.2
      let h := osHsFinal c lv sq.2
      let q := osQueries c lvl lv h.2
      (rt.1 ++ f.1 ++ m.1 ++ gr.1 ++ sq.1 ++ h.1 ++ q.1, q.2) := by
    simp only [osLevel, hfin, ↓reduceIte, List.append_nil, List.nil_append, List.append_assoc]
  rw [hpre]
  rw [hlev] at hok hokT ⊢
  simp only at hok hokT ⊢
  set rt := osRates c lvl st with hrt
  set f := osRounds c lv.foldsOff lv.folds rt.2 with hf
  set m := osFinalMsg c lv f.2 with hm
  set gr := osQGrind m.2 with hgr
  set sq := osPositions c lvl gr.2 with hsq
  set h := osHsFinal c lv sq.2 with hh
  set q := osQueries c lvl lv h.2 with hq
  simp only [allOk_append] at hok
  obtain ⟨⟨⟨⟨⟨⟨hoR, hoF⟩, hoM⟩, hoG⟩, hoS⟩, hoH⟩, hoQ⟩ := hok
  set D := recsDeficit recs ws.alphas with hD
  -- the rates
  obtain ⟨hrv, hlpv, hrpd⟩ := osRates_sound hcal.rate hoR
  have hpo : lv.posOff < u128Bound := hF.posOff
  obtain ⟨_, _, _, _, _, _, hfe⟩ := osRounds_snd (c := c) lv.foldsOff lv.folds rt.2
  have hflp : f.2.lp = rt.2.lp := by rw [hfe]
  have hfrts : f.2.rts = rt.2.rts := by rw [hfe]
  -- the folds
  obtain ⟨xs0, gs, rounds, S0, hx0, hgl, hrl, hrd0, hrun0, ht0, -, hcur0, hm0, hco0, -, lg, lc⟩ :=
    osRounds_sound hcal.gc hwt lv.folds lv.foldsOff rt.2 ws D S
      (osPad_some hin.pad hrpd) ht hin.claim hoF
  replace hcur0 : f.2.cur σ = st.cur σ * gen ^ (5 * lv.folds) := hcur0
  replace hrd0 : ReadsAt rd (st.cur σ) xs0 := hrd0
  have hmF : MatsOk σ f.2.mats := by rw [hm0]; exact hin.mats
  have hcoF : f.2.co < u128Bound := by
    rw [hco0]
    have := hin.co; have := hF.f5
    show st.co + 5 * lv.folds < u128Bound
    omega
  -- the final lane
  obtain ⟨fold, nn, hM⟩ := osFinalMsg_sound ht0 hcal.fmsg hmF hcoF hoM
  set F0 : Fs := ⟨S0, []⟩ with hF0
  set G := F0.absorbAll fold dsObserve with hG
  set S' := G.nonceState nn with hS'
  have hgq := hcal.gc queryGrind m.2.k (.n m.2.pow0) (.n osTabs) (by decide) hwt hoG
  obtain ⟨gok, -, -⟩ := grindSqueeze_cells (s := G) (bits := queryGrind) (by decide) nn _ _
    hM.word0 hM.pow0 hgq
  have hpow1 : powOk queryGrind (Keccak.lane S' 2) = true :=
    gok.resolve_left (by decide)
  -- the positions, the normalized lane
  have hsq5 := hF.sq5
  have hsqv : σ (.n ((gr.2.rts.getLast?.getD []).getD 1 0)) = gen ^ lv.squeezes := by
    have e : gr.2.rts = st.rts ++ [[osRatesK st + 2 * 0 + 1, osRatesK st + 2 * 1 + 1,
        osRatesK st + 2 * 2 + 1, osRatesK st + 2 * 3 + 1]] := hfrts.trans (osRates_rts c lvl st)
    rw [e, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have := hrv 1 (by decide)
    simp only [Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
    rw [this]
    exact gw_eq (by simp [osRateVals]; unfold u128Bound at *; omega)
  have hSq := osPositions_sound hcal.lp hcal.rate hwt
    (st := gr.2) (by rw [show gr.2.lp = rt.2.lp from hflp, hlpv, gw_eq hpo]) hsqv
    (S := S') (show SpOf rd σ m.2 S' from hM.sp) (w0 := challengeOf S')
    (show σ (.n m.2.word0) = challengeOf S' from hM.word0) hoS
  obtain ⟨hhs, hhse⟩ := osHsFinal_sound hoH
  have hmh : MatsOk σ h.2.mats := by rw [hhse, hSq.mats]; exact hM.mats
  have hf3 : 2 * lv.foldsOff < u128Bound := lt_of_le_of_lt (by omega) hF.r3
  obtain ⟨hargs, hcapC, hcpl, hflg, hlast, hdist, -, hoqC, hall, hrepC, hffC, -, lr0, lr1, hmq,
    hqe⟩ := osLq_sound hU hcal.rate hcal.lq hF.qu hcd8 hF.pwQ hmh hf3 hF.hs8
      (by rw [show h.2.lp = rt.2.lp from hflp, hlpv, gw_eq hpo]) hoQ
  set A := osQArgs σ c lvl lv h.2 with hA
  set Vq := V (osQueriesName c lvl lv) A ((osQCallOf c lvl lv h.2).2.map σ) with hVq
  have eq_q : q.2.sp = sq.2.sp ∧ q.2.cb = sq.2.cb ∧ q.2.co = sq.2.co ∧ q.2.claim = f.2.claim := by
    rw [hqe, hhse]
    exact ⟨rfl, rfl, rfl, by rw [hSq.claim]; rfl⟩
  obtain ⟨eqtok, eqcb, eqco, eqcl⟩ := eq_q
  have hqcur : q.2.cur σ = sq.2.cur σ := by simp only [OsSt.cur, eqcb, eqco]
  have hqrts : q.2.rts = f.2.rts := by rw [hqe, hhse]; rfl
  -- the root
  have hroot : (Vq (.n (lqRoot (lvBase lvl))), Vq (.n (lqRoot (lvBase lvl) + 1))) =
      digestHalves root := by
    rw [loadHolds_unique lr0 hin.r0, loadHolds_unique lr1 hin.r1]
  -- the positions
  set P := 128 / lv.depth with hP
  set qs := sqPositions lv.depth (sqSample (challengeOf S') S') lv.queries with hqs
  have hqsl : qs.length = lv.queries := by simp [qs, sqPositions]
  have hpos := sq_positions (rd := rd) (d := lv.depth) (cd := lv.capDepth) (po := lv.posOff)
    (S := lv.squeezes) (Q := lv.queries) (w := sqSample (challengeOf S') S')
    (queries := σ (.n (osQpos c))) (tabs := σ (.n osTabs)) hF.P1 hF.sq hSq.dec
  -- the queries' openings
  set os := osLevelW rd V c lvl lv A ((osQCallOf c lvl lv h.2).2.map σ) with hos
  have hW : osLevelW rd V c lvl lv ((osQCallOf c lvl lv h.2).1.map σ)
      ((osQCallOf c lvl lv h.2).2.map σ) = os := by rw [hargs]
  obtain ⟨rounds', hrl', hRA, hidx, hopen, hag, hfoldc, hzq⟩ :=
    osLvQueries_open hU hsh hF.q0 hF.q11 hF.it hF.d64 hcal.q (A := A)
      (R := (osQCallOf c lvl lv h.2).2.map σ) hcapC hcpl hflg hlast hdist hoqC hall hrepC hroot
      (show SplitTabs rd (A.getD 5 0) from hst) qs hqsl
      (fun k hk ↦ (hpos k hk : _))
  have hosl : os.length = qs.length := by rw [← hidx, List.length_map]
  have hrr : rounds' = rounds := rounds_eq (n := lv.folds) hrl hrl'
    (show RoundsAt rd (σ (.n (osCoefs c)) * gen ^ (2 * lv.foldsOff)) rounds' from hRA)
    (fun j hj ↦ by
      obtain ⟨a, b⟩ := lc j hj
      refine ⟨?_, ?_⟩
      · rw [loadHolds_mul_gen_pow, show 2 * lv.foldsOff + 2 * j = 2 * (lv.foldsOff + j) by ring]
        exact a
      · rw [loadHolds_mul_gen_pow, show 2 * lv.foldsOff + (2 * j + 1) = 2 * (lv.foldsOff + j) + 1 by ring]
        exact b)
  subst hrr
  -- the normalized lane, at `hs`
  have hfl : fold.length = c.yrLen + lv.folds := hM.len
  set hsv : List E := (List.range fold.length).map fun i ↦
    fold.getD i 0 * ofK (hsNorm c.yrLog (c.yrLog + 1) i) with hhsvd
  have hhsv : ∀ i < fold.length, hsv.getD i 0 =
      fold.getD i 0 * ofK (hsNorm c.yrLog (c.yrLog + 1) i) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa [hsv] using hi)]
    simp [hsv]
  have hhsl : ∀ i < c.yrLen + lv.folds, LoadHolds rd (σ (.n h.2.hs)) i (hsv.getD i 0) :=
    fun i hi ↦ by
      obtain ⟨v, hv1, hv2⟩ := hhs i hi
      have hi' : i < fold.length := by rw [hfl]; exact hi
      have ev : v = fold.getD i 0 := by
        rw [List.getD_eq_getElem _ _ hi']; exact loadHolds_unique hv1 (hM.fmsg i hi')
      have e : v * word (hsScale lv.vanish (c.yrLog + 1) i 1) 0 = hsv.getD i 0 := by
        rw [hhsv i hi', ev, word_eOfNat, eOfNat, hF.hsn i hi]
      rw [← e]
      exact hv2
  -- the final level's checks: each query's fold is the lane at its position
  have hA2 : A.getD 2 0 = σ (.n h.2.hs) := by simp [A, osQArgs, hfin]
  have hffv : ∀ s < lv.queries, ∃ x,
      LoadHolds rd (σ (.n (osQpos c)) * gen ^ lv.posOff) s x ∧
      LoadHolds rd (σ (.n (osQpos c)) * gen ^ lv.posOff) (qFold + s)
        (ffVal lv.logCols (c.yrLen + lv.folds) (c.yrLog + 1) hsv x) :=
    hcal.ff _ _ (hffC hfin) lv.queries hF.q0 (lt_of_le_of_lt hF.q11 (by decide)) rfl hsv
      (by simp [hsv, hfl]) (fun i hi ↦ by
        show LoadHolds rd (A.getD 2 0) i _
        rw [hA2]
        exact hhsl i hi)
  have hfoldc' : ∀ s < lv.queries, LoadHolds rd (σ (.n (osQpos c)) * gen ^ lv.posOff) (qFold + s)
      (foldRow (specLanes lvl ((os.map (·.leaf)).getD s [])) (K.ofBits (qs.getD s 0)) rounds') :=
    hfoldc
  have hreq : ∀ k (hk : k < qs.length) (ho : k < os.length),
      foldRow (specLanes lvl os[k].leaf) (K.ofBits qs[k]) rounds' =
        novelEval fold (subspaceAt c.yrLog (K.ofBits qs[k])) := by
    intro k hk ho
    have hkq : k < lv.queries := by rw [← hqsl]; exact hk
    obtain ⟨x, hx1, hx2⟩ := hffv k hkq
    have ex : x = ofK (K.ofBits qs[k]) := by
      rw [← List.getD_eq_getElem _ 0 hk]
      exact loadHolds_unique hx1 (hpos k hkq).1
    have e1 := loadHolds_unique (hfoldc' k hkq) hx2
    have el : (os.map (·.leaf)).getD k [] = os[k].leaf := by
      rw [List.getD_eq_getElem _ _ (by simpa using ho), List.getElem_map]
    rw [el, List.getD_eq_getElem _ _ hk] at e1
    rw [e1, ex, hF.lc, ← hfl]
    exact ffVal_eq_novelEval hF.mu64 _ fold hsv hF.van (by rw [hfl]; exact hF.nhs)
      (by simp [hsv]) hhsv
  -- the closing rounds
  set F3 : Fs := ((⟨S', []⟩ : Fs).squeezeN (sqCount P lv.queries - 1)).2 with hF3
  have htq : SpOf rd σ q.2 F3.state := by
    have := hSq.sp; rw [hF.sq] at this
    have er : q.2.run = sq.2.run := by rw [hqe, hhse]
    unfold SpOf; rw [eqtok, er]; exact this
  have hcoq : q.2.co < u128Bound := by
    rw [eqco, hSq.co, show gr.2.co = m.2.co from rfl, hM.co]; unfold u128Bound; positivity
  obtain ⟨pairs, hpl, hrdT, htT, hclT, hT, hTl⟩ :=
    osTail_sound (c := c) hcal.tail htq hcoq hokT
  -- the Spec's level
  have hlead : ∀ o ∈ os, o.leaf.take (lvWidth lvl lv - row) =
      List.replicate (lvWidth lvl lv - row) 0 :=
    hin.leaves (os := os) hzq
  set ws1 : WhirState :=
    { ws with claim := σ (.n f.2.claim) + gs.prod * D, alphas := ws.alphas ++ gs } with hws1
  have hg1 : ws1.alphas.length = lv.foldsOff + lv.folds := by simp [ws1, hin.glen, hgl]
  have hmu : logN - ws1.alphas.length = c.yrLog := by rw [hg1]; exact hF.cols
  have hqcl : σ (.n q.2.claim) = σ (.n f.2.claim) := by rw [eqcl]
  rw [hqcl] at htT hclT hT hTl
  obtain ⟨tadd1, tadd2, tadd3⟩ := tailRun_add pairs F3.state (σ (.n f.2.claim)) (gs.prod * D)
  set T := (tailRun pairs F3.state (σ (.n f.2.claim))).1 with hTd
  have hrun1 := levelLast_run logN lane lvl level ws1 rounds' F0 R hin.R fold
    (by rw [hmu, hF.ylen, hfl, hF.fold]) nn (by decide)
    (by rw [hmu, ← hF.depth]; exact hF.P1) (by rw [hF.queries]; exact hF.q0)
    hpow1 qs (by rw [hmu, ← hF.depth, hF.queries]) F3 (by rw [hmu, ← hF.depth, hF.queries])
    os hosl hin.rowLe hlead
    (open_at hidx (P := fun q o ↦ Id.run (Snark.openOneWithHash (m := Id) keccak256 root
      lv.depth (lvWidth lvl lv) q o) = true) hopen) hidx
    (fun k hk ho ↦ by rw [hmu]; exact hreq k hk ho) pairs (by rw [hmu, hpl])
  rw [hmu] at hrun1
  have hws1c : ws1.claim = σ (.n f.2.claim) + gs.prod * D := rfl
  rw [hws1c, tadd1, tadd2, tadd3] at hrun1
  have hrts' : (osTail c q.2).2.1.rts = st.rts ++ [[osRatesK st + 2 * 0 + 1, osRatesK st + 2 * 1 + 1,
      osRatesK st + 2 * 2 + 1, osRatesK st + 2 * 3 + 1]] :=
    ((osTail_rts c q.2).trans (hqrts.trans hfrts)).trans (osRates_rts c lvl st)
  refine ⟨xs0 ++ (fold ++ [nn] ++ tailWords pairs), gs, fold, T,
    (tailRun pairs F3.state (σ (.n f.2.claim))).2.2, ?_, ?_, hgl, hfl, ?_,
    ?_, htT, hM.fmsg,
    ?_, ?_, ?_, by rw [hW]; exact hag, _, hrts', rtOk_of hrv⟩
  · simp [lvWords, hfin, hx0, hfl, tailWords_length, hpl]; ring
  · refine readsAt_append hrd0 (readsAt_append ?_ ?_)
    · rw [hx0, ← hcur0]; exact hM.reads
    · rw [hx0, ← hcur0, show (fold ++ [nn]).length = c.yrLen + lv.folds + 1 by simp [hfl],
        ← hM.cur, show m.2.cur σ = gr.2.cur σ from rfl, ← hSq.cur, ← hqcur]
      exact hrdT
  · rw [hTd, hTl]
  · have h0 := RunsTo.withRoots hrun0 R
    rw [hF.fold]
    refine RunsWith.of_eq (RunsWith.bind' h0 hrun1) rfl (by simp) (by rw [hW]; rfl) rfl ?_ rfl rfl
    simp only [ws1, hF.ylen, hclT]
  · exact hT
  · intro j hj; exact lg j hj
  · rw [osTail_mats]; exact hmq

end
end LeanVM.Guest.Functions.Whir
