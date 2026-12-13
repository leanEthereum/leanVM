/-
  LeanVM.Guest.B1.Whir.LevelLast

  The final level of `open_stacked` and its closing rounds run the Spec's: its fold rounds, then
  `levelLast`.
-/

module

public import LeanVM.Guest.B1.Whir.LevelMid
public import LeanVM.Guest.B1.Whir.FfSound
import LeanVM.Guest.B1.Whir.LastRun
public import LeanVM.Guest.B1.Opening.NovelEval
public import LeanVM.Guest.B1.Whir.DataSpec
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Whir.TailRun
public import LeanVM.Guest.B1.Whir.Level
public import LeanVM.Guest.B1.Fs.PlainRoundP
public import LeanVM.Guest.B1.Whir.Interface
import LeanVM.Guest.B1.Whir.Run
import Mathlib.Data.List.GetD

/-!
# The final level and the closing rounds, soundly

* `osLevelLast_sound`: from `LvIn`, the final level's template and the closing rounds run
  `levelFolds` then `levelLast`: the final polynomial read into `final_msg`, its normalized copy
  checked by `final_folds` against every query (`ffVal_eq_novelEval`), the closing claim the
  guest's plus the deficit times the closing challenges (`tailRun_add`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-! ## The final level -/

/-- The final level's facts: its row against the Spec's level, its `opening_queries` shape, the
normalizers of its polynomial. -/
structure FinFacts (c : OsCfg) (logN lvl : ℕ) (lv : OsLv) (level : Whir.Level) : Prop where
  fin : lvl = c.yrLevel
  fold : level.fold = lv.folds
  cols : logN - (lv.foldsOff + lv.folds) = c.yrLog
  ylen : 2 ^ c.yrLog = c.yrLen
  depth : lv.depth = c.yrLog + level.logInvRate
  queries : level.queries = lv.queries
  q0 : 0 < lv.queries
  qu : lv.queries < u128Bound
  P1 : 1 ≤ 192 / lv.depth
  sq : lv.squeezes = sqCount (192 / lv.depth) lv.queries
  pw : digitsVal (osPowDigits (192 / lv.depth)) 1 = 192 / lv.depth
  posOff : lv.posOff < u128Bound
  sq1 : 1 ≤ lv.squeezes
  sqo : lv.squeezes < ordG
  sq5 : lv.squeezes * 5 < u128Bound
  r3 : 2 * (lv.foldsOff + lv.folds) < u128Bound
  f5 : 2 * lv.folds + 4 < u128Bound
  pwQ : digitsVal (osPowDigits lv.queries) 1 = lv.queries
  qsh : ∃ loop first sh, QShapeOk lvl lv loop first sh
  q11 : lv.queries ≤ 2 ^ 11
  it : lv.queries / (1 + lvBase lvl) < 128
  d64 : lv.depth ≤ 64
  lc : lv.logCols = c.yrLog
  van : ∀ i < c.yrLog,
    (osVals (lrVo c.yrLog) c.yrLog).getD i 0 = ofK ((subspaceRoots c.yrLog).getD i 0)
  mu64 : c.yrLog < 64
  hsn : ∀ i < c.yrLen, K.ofBits (hsScale lv.vanish c.yrLog i 1) = hsNorm c.yrLog c.yrLog i
  folds1 : 1 ≤ lv.folds
  folds7 : lv.folds < 7

/-- The final level's callees and the closing rounds', by their meanings. -/
structure FinCalls (rd : Reader) (C : CallRel) (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) :
    Prop where
  gc : GcOk C rd σ
  fmsg : ∀ a r, C (omName (c.yrLen, 1)) a r → MeaningOpeningMessage c.yrLen 1 rd a r
  rate : LvRate σ c lvl lv
  lp : ∀ a r, WinTabs rd (a.getD 3 0) → a.getD 4 0 = gen ^ lv.squeezes → C (osPositionsName lv) a r →
    MeaningLevelPositions lv.squeezes lv.depth lv.capDepth rd a r
  lq : FnIs (osQueriesName c lvl lv) (osParams 6) (osLqBody c lvl lv)
  q : QCalls rd C lvl lv
  ff : ∀ a r, C (finalFoldsName lv.logCols) a r → MeaningFinalFolds lv.logCols rd a r
  pr : ∀ a r, C fn_idx% «plain_round» a r → MeaningPlainRound rd a r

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
      gs.length = lv.folds ∧ fold.length = c.yrLen ∧ T.length = c.yrLog ∧
      RunsWith ((levelFolds level.fold ws).bind fun p ↦ levelLast logN lane lvl level p.1 p.2)
        ⟨S, []⟩ xs
        [osLevelW rd V c lvl lv ((osQCallOf c lvl lv (osPreQ c lvl lv st)).1.map σ)
          ((osQCallOf c lvl lv (osPreQ c lvl lv st)).2.map σ)] R
        ⟨((ws.alphas ++ gs) ++ T).drop lane ++ ((ws.alphas ++ gs) ++ T).take lane,
          ws.glued.foldl (fun w g ↦ w + g.scalar * g.weightAt (((ws.alphas ++ gs) ++ T).drop g.foldStart)) 0,
          multilinearEval fold T,
          σ (.n (osTail c (osLevel c lvl lv st).2).2.1.claim) +
            T.prod * (gs.prod * recsDeficit recs ws.alphas)⟩
        ⟨S', []⟩ R ∧
      SpOf rd σ (osTail c (osLevel c lvl lv st).2).2.1 S' ∧
      ReadsAt rd (σ (.n (osFmsg c))) fold ∧
      ReadsAt rd (σ (.n (osTail c (osLevel c lvl lv st).2).2.2)) T ∧
      (∀ j < lv.folds, LoadHolds rd (σ (.n (osFch c))) (lv.foldsOff + j) (gs.getD j 0)) ∧
      MatsOk σ (osTail c (osLevel c lvl lv st).2).2.1.mats ∧
      PhaseAgrees keccak256 (osLevelW rd V c lvl lv
        ((osQCallOf c lvl lv (osPreQ c lvl lv st)).1.map σ)
        ((osQCallOf c lvl lv (osPreQ c lvl lv st)).2.map σ)) ∧
      ∃ e, (osTail c (osLevel c lvl lv st).2).2.1.rts = st.rts ++ [e] ∧ RtOk σ e lv := by
  obtain ⟨loop, first, sh, hsh⟩ := hF.qsh
  have hfin := hF.fin
  have hpre : osPreQ c lvl lv st = (osHsFinal c lv (osPositions c lvl (osQGrind
      (osFinalMsg c (osRounds c lv.foldsOff lv.folds (osRates c lvl st).2).2).2).2).2).2 := by
    simp only [osPreQ, hfin, ↓reduceIte]
  have hlev : osLevel c lvl lv st =
      let rt := osRates c lvl st
      let f := osRounds c lv.foldsOff lv.folds rt.2
      let m := osFinalMsg c f.2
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
  set m := osFinalMsg c f.2 with hm
  set gr := osQGrind m.2 with hgr
  set sq := osPositions c lvl gr.2 with hsq
  set h := osHsFinal c lv sq.2 with hh
  set q := osQueries c lvl lv h.2 with hq
  simp only [allOk_append] at hok
  obtain ⟨⟨⟨⟨⟨⟨hoR, hoF⟩, hoM⟩, hoG⟩, hoS⟩, hoH⟩, hoQ⟩ := hok
  set D := recsDeficit recs ws.alphas with hD
  -- the rates and the folds
  obtain ⟨xs0, gs, S0, hFo⟩ := osLvFolds_sound hcal.pr hcal.rate hF.posOff hin ht hoR hoF
  -- the final polynomial
  have hcoF : f.2.co < u128Bound := lt_of_le_of_lt hFo.co (by unfold u128Bound; omega)
  obtain ⟨fold, nn, hM⟩ := osFinalMsg_sound hFo.sp hcal.fmsg hcoF hoM
  set F0 : Fs := ⟨S0, []⟩ with hF0
  set S' := (F0.absorbAll fold dsObserve).nonceState nn with hS'
  have emf : m.2.rts = f.2.rts ∧ m.2.lp = f.2.lp ∧ m.2.claim = f.2.claim ∧ m.2.mats = f.2.mats ∧
      m.2.pad = f.2.pad := by
    rw [hM.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hgq := hcal.gc queryGrind m.2.k (.n m.2.pow0) (.n osTabs) (by decide) hwt hoG
  have hgok : (F0.absorbAll fold dsObserve).GrindOk Whir.queryGrindingBits nn := by
    refine (grindOk_iff nn).mpr ?_
    have := hgq
    rw [hM.pow0] at this
    exact this
  -- the positions, the normalized polynomial
  have hsqv : σ (.n ((gr.2.rts.getLast?.getD []).getD 1 0)) = gen ^ lv.squeezes := by
    have e : gr.2.rts = st.rts ++ [[osRatesK st + 2 * 0 + 1, osRatesK st + 2 * 1 + 1,
        osRatesK st + 2 * 2 + 1, osRatesK st + 2 * 3 + 1]] := emf.1.trans hFo.rts
    rw [e, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have := hFo.rv 1 (by decide)
    simp only [Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
    rw [this]
    have hsq5 := hF.sq5
    exact gw_eq (by simp [osRateVals]; unfold u128Bound at *; omega)
  have hspm : SpOf rd σ gr.2 S' := by
    show SpAt rd σ m.2.run m.2.sp S'
    unfold SpAt; rw [hM.run]; exact hM.sp
  have hSq := osPositions_sound hcal.lp hcal.rate hwt (st := gr.2)
    (by rw [show gr.2.lp = f.2.lp from emf.2.1]; exact hFo.lp) hsqv
    (S := S') hspm (w0 := challengeOf S') (show σ (.n gr.2.word0) = challengeOf S' from hM.word0) hoS
  obtain ⟨hhs, hhse⟩ := osHsFinal_sound hoH
  have hmh : MatsOk σ h.2.mats := by
    rw [hhse, hSq.mats, show gr.2.mats = m.2.mats from rfl, emf.2.2.2.1, hFo.mats]; exact hin.mats
  have hAl : ReadsAt rd (σ (.n (osFch c)) * gen ^ lv.foldsOff) gs := fun k hk ↦ by
    rw [loadHolds_mul_gen_pow]
    have := hFo.fch k (by rw [← hFo.glen]; exact hk)
    rwa [List.getD_eq_getElem _ _ hk] at this
  set P := 192 / lv.depth with hP
  set qs := sqPositions lv.depth (sqSample (challengeOf S') S') lv.queries with hqs
  have hqsl : qs.length = lv.queries := by simp [qs, sqPositions]
  have hpos := sq_positions (rd := rd) (d := lv.depth) (cd := lv.capDepth) (po := lv.posOff)
    (S := lv.squeezes) (Q := lv.queries) (w := sqSample (challengeOf S') S')
    (queries := σ (.n (osQpos c))) (tabs := σ (.n osTabs)) hF.P1 hF.sq hSq.dec
  obtain ⟨hargs, hidx, hopen, hag, hfoldc, hzq, hffC, -, hmq, hqe⟩ :=
    osLvQueries_sound hU hcal.rate hcal.lq hsh hcal.q hF.qu hF.pwQ hF.q11 hF.it hF.d64
      hF.folds1 hF.folds7 hmh
      (lt_of_le_of_lt (by omega) hF.r3)
      (show σ (.n gr.2.lp) = _ by rw [show gr.2.lp = f.2.lp from emf.2.1]; exact hFo.lp)
      hFo.glen hAl hin.r0 hin.r1 hst qs hqsl hpos hoQ
  set A := osQArgs σ c lvl lv h.2 with hA
  set os := osLevelW rd V c lvl lv A ((osQCallOf c lvl lv h.2).2.map σ) with hos
  have hW : osLevelW rd V c lvl lv ((osQCallOf c lvl lv h.2).1.map σ)
      ((osQCallOf c lvl lv h.2).2.map σ) = os := by rw [hargs]
  have hosl : os.length = qs.length := by rw [← hidx, List.length_map]
  have eq_q : q.2.sp = sq.2.sp ∧ q.2.run = sq.2.run ∧ q.2.cb = sq.2.cb ∧ q.2.co = sq.2.co ∧
      q.2.claim = f.2.claim ∧ q.2.rts = m.2.rts := by
    rw [hqe, hhse]
    exact ⟨rfl, rfl, rfl, rfl, by rw [hSq.claim]; exact emf.2.2.1, rfl⟩
  obtain ⟨eqtok, eqrun, eqcb, eqco, eqcl, eqrts⟩ := eq_q
  have hqcur : q.2.cur σ = sq.2.cur σ := by simp only [OsSt.cur, eqcb, eqco]
  -- the final level's checks: each query's fold is the polynomial at its position
  have hfl : fold.length = c.yrLen := hM.len
  set hsv : List E := (List.range fold.length).map fun i ↦
    fold.getD i 0 * ofK (hsNorm c.yrLog c.yrLog i) with hhsvd
  have hhsv : ∀ i < fold.length, hsv.getD i 0 =
      fold.getD i 0 * ofK (hsNorm c.yrLog c.yrLog i) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa [hsv] using hi)]
    simp [hsv]
  have hhsl : ∀ i < c.yrLen, LoadHolds rd (σ (.n h.2.hs)) i (hsv.getD i 0) := fun i hi ↦ by
    obtain ⟨v, hv1, hv2⟩ := hhs i hi
    have hi' : i < fold.length := by rw [hfl]; exact hi
    have ev : v = fold.getD i 0 := by
      rw [List.getD_eq_getElem _ _ hi']; exact loadHolds_unique hv1 (hM.fmsg i hi')
    have e : v * word (hsScale lv.vanish c.yrLog i 1) 0 = hsv.getD i 0 := by
      rw [hhsv i hi', ev, word_eOfNat, eOfNat, hF.hsn i hi]
    rw [← e]
    exact hv2
  have hA2 : A.getD 2 0 = σ (.n h.2.hs) := by simp [A, osQArgs, hfin]
  have hffv : ∀ s < lv.queries, ∃ x,
      LoadHolds rd (σ (.n (osQpos c)) * gen ^ lv.posOff) s x ∧
      LoadHolds rd (σ (.n (osQpos c)) * gen ^ lv.posOff) (qFold + s) (ffVal lv.logCols hsv x) :=
    hcal.ff _ _ (hffC hfin) lv.queries hF.q0 (lt_of_le_of_lt hF.q11 (by decide)) rfl hsv
      (by simp [hsv, hfl, hF.lc, hF.ylen]) (fun i hi ↦ by
        show LoadHolds rd (A.getD 2 0) i _
        rw [hA2]
        exact hhsl i (by rw [← hF.ylen, ← hF.lc]; exact hi))
  have hreq : ∀ k (hk : k < qs.length) (ho : k < os.length),
      foldRow (specLanes lvl os[k].leaf) gs = novelEval fold (subspaceAt c.yrLog (K.ofBits qs[k])) := by
    intro k hk ho
    have hkq : k < lv.queries := by rw [← hqsl]; exact hk
    obtain ⟨x, hx1, hx2⟩ := hffv k hkq
    have ex : x = ofK (K.ofBits qs[k]) := by
      rw [← List.getD_eq_getElem _ 0 hk]
      exact loadHolds_unique hx1 (hpos k hkq).1
    have e1 := loadHolds_unique (hfoldc k hkq) hx2
    have el : (os.map (·.leaf)).getD k [] = os[k].leaf := by
      rw [List.getD_eq_getElem _ _ (by simpa using ho), List.getElem_map]
    rw [el] at e1
    rw [e1, ex, hF.lc]
    exact ffVal_eq_novelEval hF.mu64 _ fold hsv hF.van (by rw [hfl, hF.ylen]) (by simp [hsv]) hhsv
  -- the closing rounds
  set F3 : Fs := ((⟨S', []⟩ : Fs).squeezeN (sqCount P lv.queries - 1)).2 with hF3
  have htq : SpOf rd σ q.2 F3.state := by
    have := hSq.sp; rw [hF.sq] at this
    unfold SpOf; rw [eqtok, eqrun]; exact this
  have hcoq : q.2.co < u128Bound := by
    rw [eqco, hSq.co, show gr.2.co = m.2.co from rfl, hM.eq]; unfold u128Bound; positivity
  obtain ⟨pairs, hpl, hrdT, htT, hclT, hT, hTl⟩ :=
    osTail_sound (c := c) hcal.pr htq hcoq hokT
  -- the Spec's level
  have hlead : ∀ o ∈ os, o.leaf.take (lvWidth lvl lv - row) =
      List.replicate (lvWidth lvl lv - row) 0 :=
    hin.leaves (os := os) hzq
  set ws1 : WhirState :=
    { ws with claim := σ (.n f.2.claim) + gs.prod * D, alphas := ws.alphas ++ gs } with hws1
  have hg1 : ws1.alphas.length = lv.foldsOff + lv.folds := by simp [ws1, hin.glen, hFo.glen]
  have hmu : logN - ws1.alphas.length = c.yrLog := by rw [hg1]; exact hF.cols
  have hqcl : σ (.n q.2.claim) = σ (.n f.2.claim) := by rw [eqcl]
  rw [hqcl] at htT hclT hT hTl
  obtain ⟨tadd1, tadd2, tadd3⟩ := tailRun_add pairs F3.state (σ (.n f.2.claim)) (gs.prod * D)
  set T := (tailRun pairs F3.state (σ (.n f.2.claim))).1 with hTd
  have hrun1 := levelLast_run logN lane lvl level ws1 gs F0 R hin.R fold
    (by rw [hmu, hF.ylen, hfl]) nn (by rw [hmu, ← hF.depth]; exact hF.P1)
    (by rw [hF.queries]; exact hF.q0) hgok qs (by rw [hmu, ← hF.depth, hF.queries])
    F3 (by rw [hmu, ← hF.depth, hF.queries])
    os hosl hin.rowLe hlead
    (open_at hidx (P := fun q o ↦ Id.run (Compile.openOneWithHash (m := Id) keccak256 root
      lv.depth (lvWidth lvl lv) q o) = true) hopen) hidx
    (fun k hk ho ↦ by rw [hmu]; exact hreq k hk ho) pairs (by rw [hmu, hpl])
  have hws1c : ws1.claim = σ (.n f.2.claim) + gs.prod * D := rfl
  rw [hws1c, tadd1, tadd2, tadd3] at hrun1
  have hrts' : (osTail c q.2).2.1.rts = st.rts ++ [[osRatesK st + 2 * 0 + 1, osRatesK st + 2 * 1 + 1,
      osRatesK st + 2 * 2 + 1, osRatesK st + 2 * 3 + 1]] := by
    rw [osTail_rts, eqrts, emf.1, hFo.rts]
  refine ⟨xs0 ++ (fold ++ [nn] ++ tailWords pairs), gs, fold, T,
    (tailRun pairs F3.state (σ (.n f.2.claim))).2.2, ?_, ?_, hFo.glen, hfl, ?_,
    ?_, htT, hM.fmsg, hT, hFo.fch, ?_, by rw [hW]; exact hag, _, hrts', rtOk_of hFo.rv⟩
  · simp [lvWords, hfin, hFo.xlen, hfl, tailWords_length, hpl]; ring
  · refine readsAt_append hFo.reads (readsAt_append ?_ ?_)
    · rw [hFo.xlen, ← hFo.cur]; exact hM.reads
    · rw [hFo.xlen, ← hFo.cur, show (fold ++ [nn]).length = c.yrLen + 1 by simp [hfl],
        ← hM.cur, show m.2.cur σ = gr.2.cur σ from rfl, ← hSq.cur, ← hqcur]
      exact hrdT
  · rw [hTd, hTl]
  · have h0 := RunsTo.withRoots hFo.run R
    rw [hF.fold]
    refine RunsWith.of_eq (RunsWith.bind' (f := fun p ↦ levelLast logN lane lvl level p.1 p.2) h0 hrun1)
      rfl (by simp) (by rw [hW]; rfl) rfl ?_ rfl rfl
    simp only [ws1, hclT]
  · rw [osTail_mats, hqe]; exact hmq

end
end LeanVM.Guest.B1.Whir
