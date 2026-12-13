/-
  Guest.Functions.Whir.LevelMid

  A non-final level of `open_stacked` runs the Spec's: its fold rounds, then `levelNext`.
-/

module

public import Guest.Functions.Whir.Level
public import Guest.Functions.Whir.Interface
import Guest.Functions.Whir.Lam
import Guest.Functions.Whir.LevelRun
import Guest.Functions.Whir.SqLoop
import Guest.Functions.Whir.Run
import Guest.Functions.FiatShamir.Templates
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# A non-final level, soundly

`osLevelMid_sound`: from `LvIn`, a non-final level's template runs `foldRounds` then
`levelNext`, reading `lvWords` words at the cursor and one phase of openings (the witness's,
`osLevelW` at the level's `level_queries` call), and leaves the next level's `LvIn`, the
level's record appended (`RecStored`); the level's openings agree where they meet
(`PhaseAgrees`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Guest.Functions LeanVM.Protocol.Compile LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest
  LeanVM.Guest.Functions Common Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash Snark.KeccakHash
  LeanVM.Protocol.Compile Common Common.KeccakHash Common.Transcript
open LeanVM.Protocol.Verifier Iop Pcs.Verifier Common.Parameters

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-- The rounds `queries_open` reads at `coefs` are the stored ones. -/
theorem rounds_eq {coefs : E} {n : ℕ} {rs rs' : List FoldRound} (hl : rs.length = n)
    (hl' : rs'.length = n) (h1 : RoundsAt rd coefs rs')
    (h2 : ∀ j < n, LoadHolds rd coefs (2 * j) rs[j]!.alpha ∧
      LoadHolds rd coefs (2 * j + 1) rs[j]!.beta) :
    rs' = rs := by
  refine List.ext_getElem (by rw [hl, hl']) fun j hj' hj ↦ ?_
  obtain ⟨a1, b1⟩ := h1 j hj'
  obtain ⟨a2, b2⟩ := h2 j (by omega)
  rw [List.getD_eq_getElem _ _ hj'] at a1 b1
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at a2 b2
  have ea := loadHolds_unique a1 a2
  have eb := loadHolds_unique b1 b2
  have ext : ∀ x y : FoldRound, x.alpha = y.alpha → x.beta = y.beta → x = y := by
    rintro ⟨⟩ ⟨⟩ h1 h2; simp_all
  exact ext _ _ ea eb

/-- The rates' values the level appends to `rts`. -/
theorem osRates_rts (c : OsCfg) (lvl : ℕ) (st : OsSt) :
    (osRates c lvl st).2.rts = st.rts ++ [[osRatesK st + 2 * 0 + 1, osRatesK st + 2 * 1 + 1,
      osRatesK st + 2 * 2 + 1, osRatesK st + 2 * 3 + 1]] := rfl

theorem rtOk_of {σ : Val} {k : ℕ} {lv : OsLv}
    (h : ∀ i < 4, σ (.n (k + 2 * i + 1)) = gw ((osRateVals lv).getD i 0)) :
    RtOk σ [k + 2 * 0 + 1, k + 2 * 1 + 1, k + 2 * 2 + 1, k + 2 * 3 + 1] lv := by
  intro j hj
  interval_cases j
  exacts [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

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
      RunsWith ((foldRounds level.fold ws).bind fun p ↦ levelNext logN lvl level next p.1 p.2)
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
  obtain ⟨-, -, -, -, -, -, hcd8, -⟩ := id hsh
  have hnf := hF.nf
  -- the blocks
  have hpre : osPreQ c lvl lv st = (osHsMid c lvl lv (osLam (osPositions c lvl (osQGrind
      (osCommit c lvl lv (osRounds c lv.foldsOff lv.folds (osRates c lvl st).2).2).2).2).2).2).2 := by
    simp only [osPreQ, hnf, ↓reduceIte]
  have hlev : osLevel c lvl lv st =
      let rt := osRates c lvl st
      let f := osRounds c lv.foldsOff lv.folds rt.2
      let m := osCommit c lvl lv f.2
      let gr := osQGrind m.2
      let sq := osPositions c lvl gr.2
      let la := osLam sq.2
      let h := osHsMid c lvl lv la.2
      let q := osQueries c lvl lv h.2
      let g := osGlue c lvl q.2
      (rt.1 ++ f.1 ++ m.1 ++ gr.1 ++ sq.1 ++ la.1 ++ h.1 ++ q.1 ++ g.1, g.2) := by
    simp only [osLevel, hnf, ↓reduceIte, List.append_assoc]
  rw [hpre]
  rw [hlev] at hok ⊢
  simp only at hok ⊢
  set rt := osRates c lvl st with hrt
  set f := osRounds c lv.foldsOff lv.folds rt.2 with hf
  set m := osCommit c lvl lv f.2 with hm
  set gr := osQGrind m.2 with hgr
  set sq := osPositions c lvl gr.2 with hsq
  set la := osLam sq.2 with hla
  set h := osHsMid c lvl lv la.2 with hh
  set q := osQueries c lvl lv h.2 with hq
  set g := osGlue c lvl q.2 with hg
  simp only [allOk_append] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hoR, hoF⟩, hoM⟩, hoG⟩, hoS⟩, hoL⟩, hoH⟩, hoQ⟩, hoGl⟩ := hok
  set D := recsDeficit recs ws.alphas with hD
  -- the rates
  obtain ⟨hrv, hlpv, hrpd⟩ := osRates_sound hcal.rate hoR
  have hpo : lv.posOff < u128Bound := hF.posOff
  obtain ⟨_, _, _, _, _, _, hfe⟩ := osRounds_snd (c := c) lv.foldsOff lv.folds rt.2
  have hflp : f.2.lp = rt.2.lp := by rw [hfe]
  have hfrts : f.2.rts = rt.2.rts := by rw [hfe]
  -- the folds
  obtain ⟨xs0, gs, rounds, S0, hx0, hgl, hrl, hrd0, hrun0, ht0, hz0, hcur0, hm0, hco0, -, lg, lc⟩ :=
    osRounds_sound hcal.gc hwt lv.folds lv.foldsOff rt.2 ws D S (osPad_some hin.pad hrpd)
      ht hin.claim hoF
  replace hcur0 : f.2.cur σ = st.cur σ * gen ^ (5 * lv.folds) := hcur0
  replace hrd0 : ReadsAt rd (st.cur σ) xs0 := hrd0
  have hmF : MatsOk σ f.2.mats := by rw [hm0]; exact hin.mats
  have hcoF : f.2.co < u128Bound := by
    rw [hco0]
    have := hin.co; have := hF.f5
    show st.co + 5 * lv.folds < u128Bound
    omega
  -- the message
  obtain ⟨x0, x1, high, n1, y0, nn, hC⟩ :=
    osCommit_sound hz0 ht0 hF.cols2 hcal.msg hcal.gc hwt hcal.spf hmF hcoF hF.ood hoM
  set F0 : Fs := ⟨S0, []⟩ with hF0
  set S' := oodQ F0 (x0 :: x1 :: high) n1 lv.logCols y0 nn with hS'
  set G := (oodPt F0 (x0 :: x1 :: high) n1 lv.logCols).2.absorbAll [y0] dsObserve with hG
  -- the query grind
  have hgq := hcal.gc queryGrind m.2.k (.n m.2.pow0) (.n osTabs) (by decide) hwt hoG
  obtain ⟨gok, -, -⟩ := grindSqueeze_cells (s := G) (bits := queryGrind) (by decide) nn _ _
    hC.word0 hC.pow0 hgq
  have hpow1 : powOk queryGrind (Keccak.lane S' 2) = true :=
    gok.resolve_left (by decide)
  -- the positions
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
    (S := S') hC.sp (w0 := challengeOf S')
    (show σ (.n m.2.word0) = challengeOf S' from hC.word0) hoS
  -- λ
  set P := 128 / lv.depth with hP
  set F3 : Fs := ((⟨S', []⟩ : Fs).squeezeN (sqCount P lv.queries - 1)).2 with hF3
  have hF3p : F3.pend = [] := squeezeN_pend rfl _
  have hsqt : PtrOf rd (σ (.n sq.2.sp)) F3.state := by
    have := hSq.sp; rw [hF.sq] at this; exact this
  have hsqp : PadOk σ sq.2.pad := by rw [hSq.pad]; exact hC.pad
  have hL := osLam_sound hsqp hsqt hcal.iz hoL
  have e3 : (⟨F3.state, []⟩ : Fs) = F3 := (fs_of_pend hF3p).symm
  have hlamL : σ (.n la.2.lam) = F3.squeeze.1 := by rw [hL.lam, e3]
  have htokL : SpOf rd σ la.2 F3.squeeze.2.state := by
    have := hL.sp; rw [e3] at this; exact this
  -- the high part
  obtain ⟨hhs, hhse⟩ := osHsMid_sound hoH
  -- the queries
  have hmh : MatsOk σ h.2.mats := by rw [hhse, hL.mats, hSq.mats]; exact hC.mats
  have hf3 : 2 * lv.foldsOff < u128Bound := lt_of_le_of_lt (by omega) hF.r3
  obtain ⟨hargs, hcapC, hcpl, hflg, hlast, hdist, -, hoqC, hall, hrepC, -, epow, lr0, lr1, hmq,
    hqe⟩ := osLq_sound hU hcal.rate hcal.lq hF.qu hcd8 hF.pwQ hmh hf3 hF.hs8
      (by rw [show h.2.lp = rt.2.lp from hflp, hlpv, gw_eq hpo]) hoQ
  set A := osQArgs σ c lvl lv h.2 with hA
  set Vq := V (osQueriesName c lvl lv) A ((osQCallOf c lvl lv h.2).2.map σ) with hVq
  -- the glue
  obtain ⟨hcl, lsc0, lbeta, lmu, hge⟩ := osGlue_sound hoGl
  -- the states' fields
  have eq_q : q.2.lam = la.2.lam ∧ q.2.lamInv = la.2.lamInv ∧ q.2.ys = m.2.ys ∧
      q.2.claim = f.2.claim ∧ q.2.sp = la.2.sp ∧ q.2.cb = la.2.cb ∧ q.2.co = la.2.co ∧
      q.2.pad = la.2.pad := by
    rw [hqe, hhse]
    exact ⟨rfl, rfl, rfl, by rw [hL.claim, hSq.claim]; rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨eql, eqli, eqys, eqcl, eqtok, eqcb, eqco, eqpad⟩ := eq_q
  have eq_g : g.2.sp = la.2.sp ∧ g.2.mats = q.2.mats ∧ g.2.cb = la.2.cb ∧ g.2.co = la.2.co ∧
      g.2.pad = la.2.pad := by
    rw [hge]; exact ⟨eqtok, rfl, eqcb, eqco, eqpad⟩
  obtain ⟨egtok, egmats, egcb, egco, egpad⟩ := eq_g
  have hgcur : g.2.cur σ = la.2.cur σ := by simp only [OsSt.cur, egcb, egco]
  have hgrts : g.2.rts = f.2.rts := by rw [hge, hqe, hhse]; rfl
  -- the root
  have hroot : (Vq (.n (lqRoot (lvBase lvl))), Vq (.n (lqRoot (lvBase lvl) + 1))) =
      digestHalves root := by
    rw [loadHolds_unique lr0 hin.r0, loadHolds_unique lr1 hin.r1]
  -- the positions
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
  -- the rounds are the stored ones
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
  -- the Spec's level
  have hlead : ∀ o ∈ os, o.leaf.take (lvWidth lvl lv - row) =
      List.replicate (lvWidth lvl lv - row) 0 :=
    hin.leaves (os := os) hzq
  set ws1 : WhirState := { ws with claim := σ (.n f.2.claim) + gs.prod * D, alphas := ws.alphas ++ gs }
    with hws1
  have hg1 : ws1.alphas.length = lv.foldsOff + lv.folds := by simp [ws1, hin.glen, hgl]
  have hmu : logN - ws1.alphas.length = lv.logCols := by rw [hg1]; exact hF.cols
  have hlam : σ (.n la.2.lam) = F3.squeeze.1 := hlamL
  set lam := F3.squeeze.1 with hlamd
  have hwlen : (os.map (·.leaf)).length = qs.length := by rw [List.length_map, hosl, hqsl]
  have hrun1 := levelNext_run logN lvl level next ws1 rounds' F0 R hin.R x0 x1 high
    (by rw [hC.high_len, hF.fold]) n1 y0 nn (by rw [hmu]; have := hF.cols2; omega)
    (by rw [hmu, ← hF.depth]; exact hF.P1) (by rw [hF.queries]; exact hF.q0) hC.oodOk
    (by rw [hmu]; exact hpow1) qs (by rw [hmu, ← hF.depth, hF.queries])
    F3 (by rw [hmu, ← hF.depth, hF.queries]) os (by rw [hosl, hqsl]) hin.rowLe hlead
    (open_at hidx (P := fun q o ↦ Id.run (Snark.openOneWithHash (m := Id) keccak256 root
      lv.depth (lvWidth lvl lv) q o) = true) hopen) hidx
  rw [hmu] at hrun1
  -- the record
  set Z0 := (oodPt F0 (x0 :: x1 :: high) n1 lv.logCols).1 with hZ0
  set fds : List E := (List.range lv.queries).map fun k ↦
    foldRow (specLanes lvl ((os.map (·.leaf)).getD k [])) (K.ofBits (qs.getD k 0)) rounds' with hfds
  have hfd : ∀ k < lv.queries, fds.getD k 0 =
      foldRow (specLanes lvl ((os.map (·.leaf)).getD k [])) (K.ofBits (qs.getD k 0)) rounds' :=
    fun k hk ↦ by
      rw [List.getD_eq_getElem _ _ (by simpa [fds] using hk)]
      simp [fds]
  set r : OsRec := ⟨lam, lv.foldsOff + lv.folds, lv.logCols, Z0, qs, fds, high⟩ with hr
  set ws' := glueLevel ws1 lam lv.logCols Z0 y0 qs (powers lam qs.length)
    (levelBatched lv.logCols lvl rounds' high qs (os.map (·.leaf)) lam) with hws'
  set root' := digestFromHalves (x0, x1) with hroot'
  -- the batch: each query's fold and its share of the high part
  have hB : levelBatched lv.logCols lvl rounds' high qs (os.map (·.leaf)) lam = recH r := by
    rw [levelBatched_eq lv.logCols lvl rounds' high qs (os.map (·.leaf)) hwlen lam,
      ← Finset.sum_add_distrib]
    show _ = ∑ k ∈ Finset.range qs.length,
      lam ^ k * (fds.getD k 0 + highTerm lv.logCols high (qs.getD k 0))
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hfd k (by rw [← hqsl]; exact Finset.mem_range.mp hk), mul_add]
  -- `λ^n`
  have epow' : σ (.n q.2.lamPow) = σ (.n q.2.lam) ^ lv.queries := by
    rw [epow, eql, hA]
    simp only [osQArgs, hnf, ↓reduceIte, List.getD_cons_zero]
    rfl
  -- the claim
  have hclaim : ws'.claim = σ (.n g.2.claim) + recsDeficit (recs ++ [r]) (ws.alphas ++ gs) := by
    show ws1.claim + lam * y0 + lam * lam *
      levelBatched lv.logCols lvl rounds' high qs (os.map (·.leaf)) lam = _
    rw [hB, recsDeficit_snoc _ _ _ (by simp [r, hin.glen, hgl]),
      recsDeficit_append_alphas _ _ _ hin.recF, hcl]
    have e1 : σ (.n q.2.lam) = lam := by rw [eql, hlam]
    have e2 : σ (.n (q.2.ys.getD 0 0)) = y0 := by rw [eqys]; exact hC.ys.2
    rw [e1, e2, eqcl]
    simp only [ws1, r]
    ring
  -- the reads
  have hxs1 : ReadsAt rd (st.cur σ) (xs0 ++ (x0 :: x1 :: high ++ [n1, y0, nn])) :=
    readsAt_append hrd0 (by rw [hx0, ← hcur0]; exact hC.reads)
  have hrts' : g.2.rts = st.rts ++ [[osRatesK st + 2 * 0 + 1, osRatesK st + 2 * 1 + 1,
      osRatesK st + 2 * 2 + 1, osRatesK st + 2 * 3 + 1]] := (hgrts.trans hfrts).trans (osRates_rts c lvl st)
  have egrun : g.2.run = la.2.run := by rw [hge, hqe, hhse]
  have hsqe : F3.squeeze.2.pend = [] := rfl
  refine ⟨xs0 ++ (x0 :: x1 :: high ++ [n1, y0, nn]), ws', r, root', F3.squeeze.2.state, ?_, hxs1,
    ?_, by unfold SpOf; rw [egtok, egrun]; exact htokL, ?_, ?_, ?_,
    ⟨gs, by simp [ws', glueLevel, ws1], hgl⟩, by rw [hW]; exact hag, _, hrts', rtOk_of hrv⟩
  · simp [lvWords, hnf, hx0, hC.high_len]
  · -- the run
    have h0 := RunsTo.withRoots hrun0 R
    rw [hF.fold]
    refine RunsWith.of_eq (RunsWith.bind' h0 hrun1) rfl rfl (by rw [hW]; rfl) rfl rfl
      (fs_of_pend hsqe) ?_
    obtain ⟨hs1, hs2⟩ := Prod.mk.inj hF.shape
    rw [hs1, hs2]
  · -- the next level's start
    refine ⟨?_, by rw [egpad]; exact hL.pad, ?_, hclaim, ?_, ?_, ?_, ?_, le_rfl,
      fun h0 ↦ absurd h0 (Nat.succ_ne_zero lvl), fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [egco, hL.co, hSq.co, show gr.2.co = m.2.co from rfl, hC.co]
    · rw [egmats]; exact hmq
    · simp [ws', glueLevel, ws1, hin.glen, hgl, hF.off']
    · intro j hj
      simp only [ws', glueLevel, ws1] at hj ⊢
      by_cases hj0 : j < ws.alphas.length
      · rw [List.getElem_append_left hj0]; exact hin.fch j hj0
      · rw [List.getElem_append_right (by omega)]
        have := lg (j - ws.alphas.length) (by simp at hj; omega)
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hj; omega),
          Option.getD_some, ← hin.glen, Nat.add_sub_cancel' (by omega)] at this
        exact this
    · simp [hin.rlen]
    · rw [List.getElem?_append_right (by rw [hin.rlen]), hin.rlen, Nat.sub_self]; rfl
    · rw [show 2 * (lvl + 1) = 2 * lvl + 2 by ring, digestScalars_digestOfScalars]; exact hC.root0
    · rw [show 2 * (lvl + 1) + 1 = 2 * lvl + 3 by ring, digestScalars_digestOfScalars]
      exact hC.root1
    · simp only [ws', glueLevel, ws1, hin.glued, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, recGlued, r, List.length_append, hin.glen, hgl]
    · intro r' hr'
      simp only [ws', glueLevel, ws1, List.length_append, hgl]
      rcases List.mem_append.mp hr' with h1 | h1
      · have := hin.recF r' h1; omega
      · simp only [List.mem_singleton] at h1; subst h1; simp [r, hin.glen]
    · rw [hrts', List.length_append, hin.rtl]; rfl
  · -- the record
    have e1 : σ (.n q.2.lam) = r.lam := by rw [eql, hlam]
    refine ⟨rfl, rfl, hqsl, ?_, ?_, ?_, hC.ood, ?_, ?_, ?_, ?_, by simp [r, fds], ?_⟩
    · exact hC.high_len
    · rw [← e1]; exact lsc0
    · show Z0.length = lv.logCols
      rw [hZ0, oodPt_eq]
      simp only [List.length_cons, squeezeN_length]
      have := hF.cols2; omega
    · rw [← e1, ← epow']; exact lbeta
    · refine ⟨σ (.n q.2.lamInv), lmu, ?_⟩
      rw [← e1, eql, eqli]; exact hL.inv
    · intro cc hcc
      obtain ⟨v, hv1, hv2⟩ := hhs cc hcc
      have hs' : la.2.sent = m.2.sent := rfl
      rw [hs'] at hv1
      have hlt : 2 + cc < (x0 :: x1 :: high).length := by simp [hC.high_len]; omega
      have := hC.sent (2 + cc) hlt
      rw [loadHolds_unique hv1 this] at hv2
      convert hv2 using 2
      rw [List.getD_eq_getElem _ _ (by rw [hC.high_len]; exact hcc)]
      simp [show 2 + cc = cc + 1 + 1 by ring, r]
    · intro k hk
      have := (hpos k hk).1
      rwa [loadHolds_mul_gen_pow] at this
    · intro k hk
      show LoadHolds rd (σ (.n (osQpos c))) (qFold + lv.posOff + k) (fds.getD k 0)
      rw [hfd k hk, show qFold + lv.posOff + k = lv.posOff + (qFold + k) by omega,
        ← loadHolds_mul_gen_pow]
      exact hfoldc k hk
  · rw [hgcur, hL.cur, hSq.cur, show gr.2.cur σ = m.2.cur σ from rfl, hC.cur, hcur0]
    simp only [List.length_append, List.length_cons, hx0, hC.high_len, List.length_nil]
    ring

end
end LeanVM.Guest.Functions.Whir
