/-
  LeanVM.Guest.B1.Whir.LevelMid

  A level's rates and fold rounds run the Spec's `levelFolds`; a non-final level of
  `open_stacked` runs its folds, then `levelNext`.
-/

module

public import LeanVM.Protocol.KeccakHash
public import LeanVM.Guest.B1.Whir.Level
public import LeanVM.Guest.B1.Whir.Interface
public import LeanVM.Guest.B1.Whir.TailRun
import LeanVM.Guest.B1.Whir.Lam
import LeanVM.Guest.B1.Whir.LevelRun
import LeanVM.Guest.B1.Whir.SqLoop
import LeanVM.Guest.B1.Whir.Run
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# A non-final level, soundly

`osLvFolds_sound`: a level's rates (`osRates`) and its fold rounds (`plain_round` calls into
`fold_challenges`) run `levelFolds` from `LvIn`, the folded claim the guest's plus the deficit
times the `α`s (`FoldsOut`). `osLevelMid_sound`: from `LvIn`, a non-final level's template runs
`levelFolds` then `levelNext`, reading `lvWords` words at the cursor and one phase of openings (the
witness's, `osLevelW` at the level's `level_queries` call), and leaves the next level's `LvIn`, the
level's record appended (`RecStored`); the level's openings agree where they meet (`PhaseAgrees`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-- The rates' values the level appends to `rts`. -/
theorem osRates_rts (c : OsCfg) (lvl : ℕ) (st : OsSt) :
    (osRates c lvl st).2.rts = st.rts ++ [[osRatesK st + 2 * 0 + 1, osRatesK st + 2 * 1 + 1,
      osRatesK st + 2 * 2 + 1, osRatesK st + 2 * 3 + 1]] := rfl

theorem rtOk_of {σ : Val} {k : ℕ} {lv : OsLv}
    (h : ∀ i < 4, σ (.n (k + 2 * i + 1)) = gw ((osRateVals lv).getD i 0)) :
    RtOk σ [k + 2 * 0 + 1, k + 2 * 1 + 1, k + 2 * 2 + 1, k + 2 * 3 + 1] lv := by
  intro j hj
  interval_cases j
  exacts [h 0 (by native_decide), h 1 (by native_decide), h 2 (by native_decide), h 3 (by native_decide)]

/-! ## The rates and the fold rounds -/

/-- What a level's rates and fold rounds `f` leave, from the state `S` and the level's start: the
words `xs` at the cursor, the run of `levelFolds` to the `α`s `gs`, the sponge holding `S0`, the
`α`s stored in `fold_challenges`, the cursor, the padding run, the cursor's offset, the queries'
cells and the rates' values. -/
structure FoldsOut (rd : Reader) (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) (st : OsSt)
    (ws : WhirState) (recs : List OsRec) (S : KeccakState) (f : OsSt) (xs gs : List E)
    (S0 : KeccakState) : Prop where
  xlen : xs.length = 2 * lv.folds
  glen : gs.length = lv.folds
  reads : ReadsAt rd (st.cur σ) xs
  run : RunsTo (levelFolds lv.folds ws) ⟨S, []⟩ xs
    ({ ws with claim := σ (.n f.claim) + gs.prod * recsDeficit recs ws.alphas,
               alphas := ws.alphas ++ gs }, gs) ⟨S0, []⟩
  sp : SpOf rd σ f S0
  fch : ∀ j < lv.folds, LoadHolds rd (σ (.n (osFch c))) (lv.foldsOff + j) (gs.getD j 0)
  cur : f.cur σ = st.cur σ * gen ^ (2 * lv.folds)
  pad : PadOk σ f.pad
  mats : f.mats = st.mats
  co : f.co ≤ 4
  co0 : 1 ≤ lv.folds → f.co = 0
  lp : σ (.n f.lp) = σ (.n (osQpos c)) * gen ^ lv.posOff
  rts : f.rts = st.rts ++ [[osRatesK st + 2 * 0 + 1, osRatesK st + 2 * 1 + 1,
    osRatesK st + 2 * 2 + 1, osRatesK st + 2 * 3 + 1]]
  rv : ∀ i < 4, σ (.n (osRatesK st + 2 * i + 1)) = gw ((osRateVals lv).getD i 0)

/-- **A level's rates and fold rounds, soundly**, from its start and the sponge holding `S`. -/
theorem osLvFolds_sound (hpr : ∀ a r, C fn_idx% «plain_round» a r → MeaningPlainRound rd a r)
    {lvl : ℕ} {lv : OsLv} (hr : LvRate σ c lvl lv) (hpo : lv.posOff < u128Bound) {st : OsSt}
    {ws : WhirState} {recs : List OsRec} {R : List (Digest256 × ℕ × ℕ × ℕ)} {root : Digest256}
    {row : ℕ} (hin : LvIn rd σ c lvl lv st ws recs R root row) {S : KeccakState}
    (ht : SpOf rd σ st S) (hoR : AllOk C rd σ (osRates c lvl st).1)
    (hoF : AllOk C rd σ (osRounds c lv.foldsOff lv.folds (osRates c lvl st).2).1) :
    ∃ xs gs S0, FoldsOut rd σ c lvl lv st ws recs S
      (osRounds c lv.foldsOff lv.folds (osRates c lvl st).2).2 xs gs S0 := by
  obtain ⟨hrv, hlpv, hrpd⟩ := osRates_sound hr hoR
  set rt := osRates c lvl st with hrt
  rw [osRounds_eq] at hoF ⊢
  have hco : rt.2.co < u128Bound := by
    show st.co < _
    have := hin.co; unfold u128Bound; omega
  obtain ⟨pairs, hpl, hrd, ht', hcl, hst, hTl, hcur, -⟩ :=
    osTailRounds_sound hpr (osFch c) lv.folds lv.foldsOff rt.2 S (show SpOf rd σ rt.2 S from ht) hco hoF
  obtain ⟨k, sp, run, cb, co, cl, he, hcoe, h1⟩ := osTailRounds_snd (osFch c) lv.foldsOff lv.folds rt.2
  set T := tailRun pairs S (σ (.n st.claim)) with hT
  have hrun := levelFolds_run pairs S ws (σ (.n st.claim)) (recsDeficit recs ws.alphas) hin.claim
  rw [hpl] at hrun
  have hcl' : σ (.n (osTailRounds (osFch c) lv.foldsOff lv.folds rt.2).2.claim) = T.2.1 := hcl
  refine ⟨tailWords pairs, T.1, T.2.2, by rw [tailWords_length, hpl], hTl, hrd, ?_, ht', hst, hcur,
    ?_, ?_, ?_, fun h ↦ ?_, ?_, ?_, hrv⟩
  · rw [hcl']; exact hrun
  · rw [he]; exact osPad_some hin.pad hrpd
  · rw [he]; rfl
  · rw [he]; exact le_trans hcoe hin.co
  · rw [he]; exact (h1 h).2
  · rw [he]; show σ (.n rt.2.lp) = _; rw [hlpv, gw_eq hpo]
  · rw [he]; exact osRates_rts c lvl st

/-! ## A non-final level -/

/-- **A non-final level, soundly**, from the Spec's sponge `S` the carried pointer names. -/
theorem osLevelMid_sound {V : FrameMap}
    (hU : UnfoldsV rd C V)
    (hwt : WinTabs rd (σ (.n osTabs))) (hst : SplitTabs rd (σ (.n osTabs)))
    {c : OsCfg} {logN lvl : ℕ} {lv lv' : OsLv} {level next : Whir.Level}
    (hF : MidFacts c logN lvl lv level next lv') (hcal : MidCalls rd C σ c lvl lv)
    {st : OsSt} {ws : WhirState} {recs : List OsRec} {R : List (Digest256 × ℕ × ℕ × ℕ)} {root : Digest256}
    {row : ℕ} (hin : LvIn rd σ c lvl lv st ws recs R root row) {S : KeccakState}
    (ht : SpOf rd σ st S)
    (hok : AllOk C rd σ (osLevel c lvl lv st).1) :
    ∃ (xs : List E) (ws' : WhirState) (r : OsRec) (root' : Digest256) (S' : KeccakState),
      xs.length = lvWords c lvl lv ∧ ReadsAt rd (st.cur σ) xs ∧
      RunsWith ((levelFolds level.fold ws).bind fun p ↦ levelNext logN lvl level next p.1 p.2)
        ⟨S, []⟩ xs
        [osLevelW rd V c lvl lv ((osQCallOf c lvl lv (osPreQ c lvl lv st)).1.map σ)
          ((osQCallOf c lvl lv (osPreQ c lvl lv st)).2.map σ)]
        R ws' ⟨S', []⟩
        (R ++ [(root', lv'.depth, lvWidth (lvl + 1) lv', lvWidth (lvl + 1) lv')]) ∧
      SpOf rd σ (osLevel c lvl lv st).2 S' ∧
      LvIn rd σ c (lvl + 1) lv' (osLevel c lvl lv st).2 ws' (recs ++ [r])
        (R ++ [(root', lv'.depth, lvWidth (lvl + 1) lv', lvWidth (lvl + 1) lv')]) root'
        (lvWidth (lvl + 1) lv') ∧
      RecStored rd σ c lvl lv r ∧
      (osLevel c lvl lv st).2.cur σ = st.cur σ * gen ^ xs.length ∧
      (∃ gs, ws'.alphas = ws.alphas ++ gs ∧ gs.length = lv.folds) ∧
      PhaseAgrees keccak256 (osLevelW rd V c lvl lv
        ((osQCallOf c lvl lv (osPreQ c lvl lv st)).1.map σ)
        ((osQCallOf c lvl lv (osPreQ c lvl lv st)).2.map σ)) ∧
      ∃ e, (osLevel c lvl lv st).2.rts = st.rts ++ [e] ∧ RtOk σ e lv := by
  obtain ⟨loop, first, sh, hsh⟩ := hF.qsh
  have hnf := hF.nf
  -- the blocks
  have hpre : osPreQ c lvl lv st = (osLam (osPositions c lvl (osQGrind
      (osCommit c lvl lv (osRounds c lv.foldsOff lv.folds (osRates c lvl st).2).2).2).2).2).2 := by
    simp only [osPreQ, hnf, ↓reduceIte]
  have hlev : osLevel c lvl lv st =
      let rt := osRates c lvl st
      let f := osRounds c lv.foldsOff lv.folds rt.2
      let m := osCommit c lvl lv f.2
      let gr := osQGrind m.2
      let sq := osPositions c lvl gr.2
      let la := osLam sq.2
      let q := osQueries c lvl lv la.2
      let g := osGlue c lvl q.2
      (rt.1 ++ f.1 ++ m.1 ++ gr.1 ++ sq.1 ++ la.1 ++ q.1 ++ g.1, g.2) := by
    simp only [osLevel, hnf, ↓reduceIte, List.append_assoc, List.nil_append]
  rw [hpre]
  rw [hlev] at hok ⊢
  simp only at hok ⊢
  set rt := osRates c lvl st with hrt
  set f := osRounds c lv.foldsOff lv.folds rt.2 with hf
  set m := osCommit c lvl lv f.2 with hm
  set gr := osQGrind m.2 with hgr
  set sq := osPositions c lvl gr.2 with hsq
  set la := osLam sq.2 with hla
  set q := osQueries c lvl lv la.2 with hq
  set g := osGlue c lvl q.2 with hg
  simp only [allOk_append] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hoR, hoF⟩, hoM⟩, hoG⟩, hoS⟩, hoL⟩, hoQ⟩, hoGl⟩ := hok
  set D := recsDeficit recs ws.alphas with hD
  -- the rates and the folds
  obtain ⟨xs0, gs, S0, hFo⟩ := osLvFolds_sound hcal.pr hcal.rate hF.posOff hin ht hoR hoF
  -- the commitment
  obtain ⟨x0, x1, y0, nn, hC⟩ := osCommit_sound hFo.pad hFo.sp hF.cols2 hcal.spf
    (by rw [hFo.mats]; exact hin.mats) hF.ood hoM
  set F0 : Fs := ⟨S0, []⟩ with hF0
  set Q := oodQ F0 x0 x1 lv.logCols y0 nn with hQ
  have emf : m.2.rts = f.2.rts ∧ m.2.lp = f.2.lp ∧ m.2.claim = f.2.claim ∧ m.2.cb = f.2.cb ∧
      m.2.co = f.2.co + 4 := by
    rw [hC.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- the query grind
  have hgq := hcal.gc queryGrind m.2.k (.n m.2.pow0) (.n osTabs) (by native_decide) hwt hoG
  have hgok : ((oodPt F0 x0 x1 lv.logCols).2.absorb y0 dsObserve).GrindOk
      Whir.queryGrindingBits nn := by
    refine (grindOk_iff nn).mpr ?_
    have := hgq
    rw [hC.pow0] at this
    exact this
  -- the positions
  have hsqv : σ (.n ((gr.2.rts.getLast?.getD []).getD 1 0)) = gen ^ lv.squeezes := by
    have e : gr.2.rts = st.rts ++ [[osRatesK st + 2 * 0 + 1, osRatesK st + 2 * 1 + 1,
        osRatesK st + 2 * 2 + 1, osRatesK st + 2 * 3 + 1]] := emf.1.trans hFo.rts
    rw [e, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have := hFo.rv 1 (by native_decide)
    simp only [Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
    rw [this]
    have hsq5 := hF.sq5
    exact gw_eq (by simp [osRateVals]; unfold u128Bound at *; omega)
  have hSq := osPositions_sound hcal.lp hcal.rate hwt (st := gr.2)
    (by rw [show gr.2.lp = f.2.lp from emf.2.1]; exact hFo.lp) hsqv
    (S := Q) (show SpOf rd σ gr.2 Q from hC.sp) (w0 := challengeOf Q)
    (show σ (.n gr.2.word0) = challengeOf Q from hC.word0) hoS
  -- λ
  set P := 192 / lv.depth with hP
  set F3 : Fs := ((⟨Q, []⟩ : Fs).squeezeN (sqCount P lv.queries - 1)).2 with hF3
  have hsqt : SpOf rd σ sq.2 F3.state := by
    have := hSq.sp; rw [hF.sq] at this; exact this
  have hsqp : PadOk σ sq.2.pad := by rw [hSq.pad]; exact hC.pad
  have hL := osLam_sound hsqp hsqt hcal.iz hoL
  have e3 : (⟨F3.state, []⟩ : Fs) = F3 := (fs_of_pend (squeezeN_pend rfl _)).symm
  have hlam : σ (.n la.2.lam) = F3.squeeze.1 := by rw [hL.lam, e3]
  have htokL : SpOf rd σ la.2 F3.squeeze.2.state := by
    have := hL.sp; rw [e3] at this; exact this
  -- the queries
  set qs := sqPositions lv.depth (sqSample (challengeOf Q) Q) lv.queries with hqs
  have hqsl : qs.length = lv.queries := by simp [qs, sqPositions]
  have hpos := sq_positions (rd := rd) (d := lv.depth) (cd := lv.capDepth) (po := lv.posOff)
    (S := lv.squeezes) (Q := lv.queries) (w := sqSample (challengeOf Q) Q)
    (queries := σ (.n (osQpos c))) (tabs := σ (.n osTabs)) hF.P1 hF.sq hSq.dec
  have hmh : MatsOk σ la.2.mats := by rw [hL.mats, hSq.mats]; exact hC.mats
  have hAl : ReadsAt rd (σ (.n (osFch c)) * gen ^ lv.foldsOff) gs := fun k hk ↦ by
    rw [loadHolds_mul_gen_pow]
    have := hFo.fch k (by rw [← hFo.glen]; exact hk)
    rwa [List.getD_eq_getElem _ _ hk] at this
  obtain ⟨hargs, hidx, hopen, hag, hfoldc, hzq, -, epow, hmq, hqe⟩ :=
    osLvQueries_sound hU hcal.rate hcal.lq hsh hcal.q hF.qu hF.pwQ hF.q11 hF.q0 hF.d64
      hF.folds1 hF.folds7 hmh
      (lt_of_le_of_lt (by omega) hF.r3)
      (show σ (.n gr.2.lp) = _ by rw [show gr.2.lp = f.2.lp from emf.2.1]; exact hFo.lp)
      hFo.glen hAl hin.r0 hin.r1 hst qs hqsl hpos hoQ
  set A := osQArgs σ c lvl lv la.2 with hA
  set os := osLevelW rd V c lvl lv A ((osQCallOf c lvl lv la.2).2.map σ) with hos
  have hW : osLevelW rd V c lvl lv ((osQCallOf c lvl lv la.2).1.map σ)
      ((osQCallOf c lvl lv la.2).2.map σ) = os := by rw [hargs]
  have hosl : os.length = qs.length := by rw [← hidx, List.length_map]
  -- the glue
  obtain ⟨hcl, lsc0, lbeta, lmu, hge⟩ := osGlue_sound hoGl
  -- the states' fields
  have eq_q : q.2.lam = la.2.lam ∧ q.2.lamInv = la.2.lamInv ∧ q.2.ys = m.2.ys ∧
      q.2.claim = f.2.claim ∧ q.2.sp = la.2.sp ∧ q.2.run = la.2.run ∧ q.2.cb = la.2.cb ∧
      q.2.co = la.2.co ∧ q.2.pad = la.2.pad ∧ q.2.rts = m.2.rts := by
    rw [hqe]
    exact ⟨rfl, rfl, rfl, by rw [← emf.2.2.1, hL.claim, hSq.claim]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨eql, eqli, eqys, eqcl, eqtok, eqrun, eqcb, eqco, eqpad, eqrts⟩ := eq_q
  have eq_g : g.2.sp = q.2.sp ∧ g.2.run = q.2.run ∧ g.2.mats = q.2.mats ∧ g.2.cb = q.2.cb ∧
      g.2.co = q.2.co ∧ g.2.pad = q.2.pad ∧ g.2.rts = q.2.rts := by
    rw [hge]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨egtok, egrun, egmats, egcb, egco, egpad, egrts⟩ := eq_g
  -- the Spec's level
  have hlead : ∀ o ∈ os, o.leaf.take (lvWidth lvl lv - row) =
      List.replicate (lvWidth lvl lv - row) 0 :=
    hin.leaves (os := os) hzq
  set ws1 : WhirState := { ws with claim := σ (.n f.2.claim) + gs.prod * D, alphas := ws.alphas ++ gs }
    with hws1
  have hg1 : ws1.alphas.length = lv.foldsOff + lv.folds := by simp [ws1, hin.glen, hFo.glen]
  have hmu : logN - ws1.alphas.length = lv.logCols := by rw [hg1]; exact hF.cols
  set lam := F3.squeeze.1 with hlamd
  have hrun1 := levelNext_run logN lvl level next ws1 gs F0 R hin.R x0 x1 y0 nn hC.top.1 hC.top.2
    (by rw [hmu, ← hF.depth]; exact hF.P1) (by rw [hF.queries]; exact hF.q0)
    (by rw [hmu]; exact hgok) qs (by rw [hmu, ← hF.depth, hF.queries])
    F3 (by rw [hmu, ← hF.depth, hF.queries]) os hosl hin.rowLe hlead
    (open_at hidx (P := fun q o ↦ Id.run (Compile.openOneWithHash (m := Id) keccak256 root
      lv.depth (lvWidth lvl lv) q o) = true) hopen) hidx
  rw [hmu] at hrun1
  -- the record
  set Z0 := (oodPt F0 x0 x1 lv.logCols).1 with hZ0
  set fds : List E := (List.range lv.queries).map fun k ↦
    foldRow (specLanes lvl ((os.map (·.leaf)).getD k [])) gs with hfds
  have hfd : ∀ k < lv.queries, fds.getD k 0 =
      foldRow (specLanes lvl ((os.map (·.leaf)).getD k [])) gs := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa [fds] using hk)]
    simp [fds]
  set r : OsRec := ⟨lam, lv.foldsOff + lv.folds, lv.logCols, Z0, qs, fds⟩ with hr
  set ws' := glueLevel ws1 lam lv.logCols Z0 y0 qs (powers lam qs.length)
    (levelBatched lvl gs (os.map (·.leaf)) lam qs.length) with hws'
  set root' := digestFromHalves (x0, x1) with hroot'
  have hwlen : (os.map (·.leaf)).length = qs.length := by rw [List.length_map, hosl]
  have hB : levelBatched lvl gs (os.map (·.leaf)) lam qs.length = recH r := by
    rw [levelBatched_eq lvl gs _ lam qs.length hwlen]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hfd k (by rw [← hqsl]; exact Finset.mem_range.mp hk)]
  -- the claim
  have hclaim : ws'.claim = σ (.n g.2.claim) + recsDeficit (recs ++ [r]) (ws.alphas ++ gs) := by
    show ws1.claim + lam * y0 + lam * lam *
      levelBatched lvl gs (os.map (·.leaf)) lam qs.length = _
    rw [hB, recsDeficit_snoc _ _ _ (by simp [r, hin.glen, hFo.glen]),
      recsDeficit_append_alphas _ _ _ hin.recF, hcl]
    have e1 : σ (.n q.2.lam) = lam := by rw [eql, hlam]
    have e2 : σ (.n (q.2.ys.getD 0 0)) = y0 := by rw [eqys]; exact hC.ys.2
    rw [e1, e2, eqcl]
    simp only [ws1, r]
    ring
  have hgcur : g.2.cur σ = la.2.cur σ := by
    simp only [OsSt.cur, egcb, egco, eqcb, eqco]
  have hgrts : g.2.rts = st.rts ++ [[osRatesK st + 2 * 0 + 1, osRatesK st + 2 * 1 + 1,
      osRatesK st + 2 * 2 + 1, osRatesK st + 2 * 3 + 1]] := by
    rw [egrts, eqrts, emf.1, hFo.rts]
  have hsqe : F3.squeeze.2.pend = [] := rfl
  have hco4 : m.2.co = 4 := by rw [emf.2.2.2.2, hFo.co0 hF.folds1]
  refine ⟨xs0 ++ [x0, x1, y0, nn], ws', r, root', F3.squeeze.2.state, ?_,
    readsAt_append hFo.reads (by rw [hFo.xlen, ← hFo.cur]; exact hC.reads),
    ?_, by unfold SpOf; rw [egtok, egrun, eqtok, eqrun]; exact htokL, ?_, ?_, ?_,
    ⟨gs, by simp [ws', glueLevel, ws1], hFo.glen⟩, by rw [hW]; exact hag, _, hgrts,
    rtOk_of hFo.rv⟩
  · simp [lvWords, hnf, hFo.xlen]
  · -- the run
    have h0 := RunsTo.withRoots hFo.run R
    rw [hF.fold]
    refine RunsWith.of_eq (RunsWith.bind' (f := fun p ↦ levelNext logN lvl level next p.1 p.2) h0 hrun1)
      rfl rfl (by rw [hW]; rfl) rfl rfl (fs_of_pend hsqe) ?_
    obtain ⟨hs1, hs2⟩ := Prod.mk.inj hF.shape
    rw [hs1, hs2]
  · -- the next level's start
    refine ⟨?_, ?_, ?_, hclaim, ?_, ?_, ?_, ?_, le_rfl,
      fun h0 ↦ absurd h0 (Nat.succ_ne_zero lvl), fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [egco, eqco, hL.co, hSq.co, show gr.2.co = m.2.co from rfl, hco4]
    · rw [egpad, eqpad]; exact hL.pad
    · rw [egmats]; exact hmq
    · simp [ws', glueLevel, ws1, hin.glen, hFo.glen, hF.off']
    · intro j hj
      simp only [ws', glueLevel, ws1] at hj ⊢
      by_cases hj0 : j < ws.alphas.length
      · rw [List.getElem_append_left hj0]; exact hin.fch j hj0
      · rw [List.getElem_append_right (by omega)]
        have hj' : j - ws.alphas.length < lv.folds := by simp [hFo.glen] at hj; omega
        have hjg : j - ws.alphas.length < gs.length := by rw [hFo.glen]; exact hj'
        have := hFo.fch (j - ws.alphas.length) hj'
        rw [List.getD_eq_getElem _ _ hjg, ← hin.glen, Nat.add_sub_cancel' (by omega)] at this
        exact this
    · simp [hin.rlen]
    · rw [List.getElem?_append_right (by rw [hin.rlen]), hin.rlen, Nat.sub_self]; rfl
    · rw [show 2 * (lvl + 1) = 2 * lvl + 2 by ring,
        digestScalars_digestOfScalars (x0, x1) hC.top.1 hC.top.2]
      exact hC.root0
    · rw [show 2 * (lvl + 1) + 1 = 2 * lvl + 3 by ring,
        digestScalars_digestOfScalars (x0, x1) hC.top.1 hC.top.2]
      exact hC.root1
    · simp only [ws', glueLevel, ws1, hin.glued, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, recGlued, r, List.length_append, hin.glen, hFo.glen]
    · intro r' hr'
      simp only [ws', glueLevel, ws1, List.length_append, hFo.glen]
      rcases List.mem_append.mp hr' with h1 | h1
      · have := hin.recF r' h1; omega
      · simp only [List.mem_singleton] at h1; subst h1; simp [r, hin.glen]
    · rw [hgrts, List.length_append, hin.rtl]; rfl
  · -- the record
    have e1 : σ (.n q.2.lam) = r.lam := by rw [eql, hlam]
    refine ⟨rfl, rfl, hqsl, ?_, ?_, hC.ood, ?_, ?_, ?_, by simp [r, fds], ?_⟩
    · rw [← e1]; exact lsc0
    · show Z0.length = lv.logCols
      rw [hZ0, oodPt, squeezeN_length]
    · have epow' : σ (.n q.2.lamPow) = σ (.n q.2.lam) ^ lv.queries := by
        rw [epow, eql, hA]
        simp only [osQArgs, hnf, ↓reduceIte, List.getD_cons_zero]
      rw [← e1, ← epow']; exact lbeta
    · refine ⟨σ (.n q.2.lamInv), lmu, ?_⟩
      rw [← e1, eql, eqli]; exact hL.inv
    · intro k hk
      have := (hpos k hk).1
      rwa [loadHolds_mul_gen_pow] at this
    · intro k hk
      show LoadHolds rd (σ (.n (osQpos c))) (qFold + lv.posOff + k) (fds.getD k 0)
      rw [hfd k hk, show qFold + lv.posOff + k = lv.posOff + (qFold + k) by omega,
        ← loadHolds_mul_gen_pow]
      exact hfoldc k hk
  · rw [hgcur, hL.cur, hSq.cur, show gr.2.cur σ = m.2.cur σ from rfl]
    have : m.2.cur σ = f.2.cur σ * gen ^ 4 := by
      simp only [OsSt.cur, emf.2.2.2.1, emf.2.2.2.2, pow_add, mul_assoc]
    rw [this, hFo.cur]
    simp only [List.length_append, List.length_cons, List.length_nil, hFo.xlen]
    rw [mul_assoc, ← pow_add]

end
end LeanVM.Guest.B1.Whir
