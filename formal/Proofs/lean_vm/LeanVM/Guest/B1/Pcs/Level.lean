/-
  LeanVM.Guest.B1.Pcs.Level

  B1 for `pcs_level`: a level of leanPCS's opening before the final one, soundly.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelParts
public import LeanVM.Guest.B1.Pcs.LevelRun
public import LeanVM.Guest.B1.Pcs.Power
public import LeanVM.Guest.B1.Whir.Level
public import LeanVM.Guest.B1.Main.Frames
import LeanVM.Guest.B1.Whir.IsZero
import LeanVM.Guest.B1.Whir.SlowSpec
import LeanVM.Guest.B1.Fs.SqueezePoint
import LeanVM.Guest.B1.Bits.Grind
import LeanVM.Guest.B1.Tables.Perms
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# `pcs_level`, soundly

From a call of `pcs_level` on a level's record and shape (`LevelBody.lean`'s template), the level
runs (`LevelRuns`):

* the fold rounds' dispatch gives a run of the rounds from the guest's claim (`FoldRoundsOut`);
* the next root's two scalars, the out-of-domain value and the query nonce are read at the cursor,
  the three permutations are the carried sponge's, the query grind passes, the positions are the
  samples' and `λ` the next squeeze;
* the tree's call opens a phase at the positions against the root the record pins;
* `levelStep_runs` composes them into the Spec's run of `levelStep`, from any Spec claim.

The tree's call is assumed to open a given phase (`MeaningPcsTreeAt`), which is then the level's:

* **`pcs_level_soundW`**: under a call relation that unfolds at a frame map `V`, a call of a
  specialization runs the level, its phase the one the witness reads off the frames
  (`levelPhaseOf`, `pcsLevelOf`'s).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (dsObserve dsPowNonce challengeOf rateScalars)
open LeanVM.Guest.B1.Whir (FnIs osParams queryGrind MeaningLevelPositions oodPt oodQ sqPositions
  sqSample sqCount sq_positions squeezeN_length squeezeN_pend fs_of_pend zeroOf zeroOf_of_meaning
  zeroOf_eq_zero levelBatched specLanes lanesOf_base)
open LeanPcs

@[expose] public section

variable {rd : Reader}

/-! ## The level's numbers -/

/-- A level folds fewer rounds than a word has bits. -/
theorem levelFold_lt (i : ℕ) : levelFold i < 64 := by
  unfold levelFold
  split <;> decide

/-- The width of the rows of level `i`'s tree is the next commitment's, at the level after. -/
theorem levelWidth_succ (i : ℕ) : 3 * 2 ^ (levelAt 0 (i + 1)).whir.fold = levelWidth (i + 1) := by
  simp [levelAt, levelFold, levelWidth]

/-- The Spec's batch of a level's rows is the batch of their folds. -/
theorem levelBatched_eq_batched (i : ℕ) (alphas : List E) (phase : List LeanPcs.Opening) (lam : E)
    (q : ℕ) :
    levelBatched i alphas (phase.map (·.leaf)) lam q =
      sumE (List.zipWith (fun fold weight ↦ weight * fold)
        (phase.map fun o ↦ foldRow (lanesOf (levelBase i) o.leaf) alphas) (powers lam q)) := by
  rw [levelBatched, List.zipWith_map_left, List.zipWith_map_left, levelBase, lanesOf_base]

/-! ## The body -/

/-- **The template, soundly**, at a valuation `σ` whose calls are the program's: it returns
nothing, and on a memory image, from the level's start, its shape and the tables, the level runs,
its phase the one the tree's call opens (`ph`, by the call's words). -/
theorem level_holds {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 < levelCount n)
    {C : CallRel} (hle : CallRel.Le C (coreProgram.Rel rd)) {tree : FnId}
    {ph : List E → List E → List LeanPcs.Opening}
    (htree : ∀ a r, C tree a r → MeaningPcsTreeAt n i rd (ph a r) a r) {σ : Val} {rets : List E}
    (hb : Stmt.HoldsList C rd σ (levelBody (levelFold i) tree) False fun rs ↦ rs = rets) :
    rets = [] ∧ ∀ (S : KeccakState) (st : LevelStart), GrindImage rd →
      LevelStartAt rd (σ (.n LevelV.lv)) st → PtrOf rd st.fs S →
      LevelShapeAt rd (σ (.n LevelV.ls)) n i → WinTabs rd (σ (.n LevelV.tabs)) →
      SplitTabs rd (σ (.n LevelV.tabs)) →
      ∃ (d : LevelData) (next : LevelStart) (g : LevelGlue),
        LevelRuns rd n i (σ (.n LevelV.lv)) (σ (.n LevelV.pt)) S st d next g ∧
          d.phase = ph (σ (.n LevelV.queries) :: σ (.n LevelV.pt) :: σ (.n LevelV.tabs) ::
              treeShapeArgs n i) [σ (.n LevelV.r0), σ (.n LevelV.r1), σ (.n LevelV.r2)] := by
  rw [levelBody, holdsList_append, holdsList_append] at hb
  -- the head: the record's start and the shape's counts
  simp only [levelHead, rcT, holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds, true_and,
    and_assoc] at hb
  obtain ⟨lFs, lCur, lClaim, lGrind, lSqz, lMusel, lPair, lQ, lW, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, cFold, hb⟩ := hb
  -- the sponge's steps
  simp only [levelMid, levelMidA, levelMidB, holdsList_append, holds_fsNextT, holds_fsNextCellT,
    holds_fsNonceT, holds_stLoadT, holds_padRunT, holds_challengeT, holds_challengeLanesT, permA,
    addrT, Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hb
  obtain ⟨hfd, ⟨lX0, pX0⟩, ⟨lX1, pX1⟩, hst1, hpad, hk1, hch1, haddr1, hod, ⟨lY0, pY0⟩,
    ⟨lNonce, pNonce⟩, hst2, hk2, hcl, hgc⟩ := hb
  obtain ⟨-, -, -, haddr2, cTwo, mSq, hpd, hb⟩ := (holds_gcInlineT _ _ _ _ _ _).mp hgc
  simp only [Atom.Holds] at cTwo mSq
  -- the tail: `λ`, the tree, the record
  simp only [levelTail, holdsList_append, holds_stLoadT, holds_challengeT, permA, addrT,
    Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hb
  obtain ⟨hst3, hk3, hch3, cOne, hiz, aLamSum, mInv, lCap, htc, lLo, cYInv, mLo, cY, mHi, aRoot,
    qLo, lHi, qHi, gQueries, gLam, gLamInv, mLam2, hpw, mScale, gScale, gOod, haddr3, nFs, cFour,
    mCur, nCur, mOod, aClaim, nClaim, nLo, nHi, hret⟩ := hb
  simp only [Atom.Holds] at cOne aLamSum mInv lCap lLo cYInv mLo cY mHi aRoot qLo lHi qHi
  simp only [Atom.Holds] at gQueries gLam gLamInv mLam2 mScale gScale gOod nFs cFour mCur nCur
  simp only [Atom.Holds] at mOod aClaim nClaim nLo nHi
  refine ⟨hret.symm, fun S st hG hst hS hls hwt hsp ↦ ?_⟩
  obtain ⟨κ, hκ8, hκ, L, hrd⟩ := id hG
  -- the level's numbers
  have hin : i < levelCount n := by omega
  have hrow := levelTables h16 h32 hin
  have hQlt := hrow.queries_lt
  have hGlt := hrow.grind_lt
  have hPlt := hrow.pair_lt
  have hPD := hrow.pairDepth_eq
  have hPC := hrow.pairCap_eq
  have hmu := hrow.vars_bounds
  obtain ⟨hmuMin, hmuMax⟩ := hmu hi
  have hQpos := levelQueries_pos h16 h32 hin
  obtain ⟨sQ, -, -, sSqz, sGrind, sPair, sW, sCap, sMuAll⟩ := hls
  obtain ⟨sMusel, -⟩ := sMuAll hi
  obtain ⟨tFs, tCur, tClaim, tLo, tHi⟩ := id hst
  set mu := levelVars n i with hmud
  set depth := levelDepth n i with hdepth
  set Q := levelQueries n i with hQd
  have eFs : σ (.n LevelV.fs0) = st.fs := loadHolds_unique lFs tFs
  have eCur : σ (.n LevelV.cur) = st.cursor := loadHolds_unique lCur tCur
  have eClaim : σ (.n LevelV.claim) = st.claim := loadHolds_unique lClaim tClaim
  have eGrind : σ (.n LevelV.grind) = gen ^ levelFoldGrind n i := loadHolds_unique lGrind sGrind
  have eSqz : σ (.n LevelV.stored) = gen ^ (levelSqueezes n i - 2) := loadHolds_unique lSqz sSqz
  have hSq2 := levelSqueezes_two h16 h32 hin
  have eSq : σ (.n LevelV.sqzG) = gen ^ levelSqueezes n i := by
    rw [mSq, cTwo, eSqz, show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide), ← pow_add,
      Nat.sub_add_cancel hSq2]
  have eMusel : σ (.n LevelV.musel) = gen ^ (mu - pcsMuMin) := loadHolds_unique lMusel sMusel
  have ePair : σ (.n LevelV.pair) = gen ^ levelPair n i := loadHolds_unique lPair sPair
  have eQ : σ (.n LevelV.nq) = gen ^ Q := loadHolds_unique lQ sQ
  have eFold : σ (.n LevelV.foldG) = gen ^ levelFold i := by
    rw [cFold, word_two_pow (levelFold_lt i)]
  -- the fold rounds
  rw [eFold] at hfd
  obtain ⟨rounds, hlen, hreads, as, claim', S', hrun, hA, p, hp, hfr⟩ :=
    foldDispatch_sound hle L hκ hκ8 hrd hfd eGrind hGlt
      (lt_of_lt_of_le (levelFold_lt i) (by unfold ordG; omega)) (eFs ▸ hS) hwt
  simp only [List.cons.injEq, and_true] at hfr
  obtain ⟨eP1, eCur1, eClaim1⟩ := hfr
  rw [eCur] at eCur1 hreads
  rw [eClaim] at hrun
  have haslen : as.length = levelFold i := (length_foldRun hrun).trans hlen
  -- the next root's two scalars and their permutation
  set x0 := σ (.n LevelV.x0) with hx0
  set x1 := σ (.n LevelV.x1) with hx1
  have hp1 : PtrOf rd (σ (.n LevelV.p1)) S' := eP1 ▸ hp
  have hk1' : Stmt.HoldsList C rd σ
      [permA (rateIns 2 rootRate LevelV.zero ++ vRun LevelV.cap1 5) (vRun LevelV.sz 13)
        LevelV.zero] True fun _ ↦ True := by
    simpa only [permA, Stmt.HoldsList, Stmt.Holds, and_true] using hk1
  have hz1 := Tables.permLimbs_of (by simp [rateIns, rootRate]) hk1'
  have hx1z : x1.c2 = 0 := by
    have := hz1 (.n (LevelV.x1 + 1)) (by simp [rateIns, rootRate])
    rwa [pX1.1] at this
  set F1 : Fs := (⟨S', []⟩ : Fs).absorbAll [x0, x1] dsObserve with hF1
  have hF1e : F1 = ⟨S', [(x0, dsObserve), (x1, dsObserve)]⟩ := by
    simp [hF1, Fs.absorbAll, Fs.absorb, rateScalars]
  have rK1 : RunOf σ (vRun LevelV.sz 13) F1.perm := by
    rw [hF1e]
    refine Tables.perm_ptr (z := LevelV.zero) (rate := rateIns 2 rootRate LevelV.zero) rfl
      (fun hz ↦ ?_) hp1 hst1 ⟨_, hk1'⟩
    have c0 := fsPackT_cells pX0 (hz (.n (LevelV.x0 + 6)) (by simp [rateIns, rootRate]))
    have c1 := fsPackCellT_cells pX1 hx1z
    refine rateIns_words (ps := [(x0, dsObserve), (x1, dsObserve)]) (rate := rootRate)
      (z := LevelV.zero) (by simp) (by simp) hpad (by decide) ?_
    simp only [pendCells, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
    rw [show Keccak.scalarCells x0 dsObserve = _ from c0.symm,
      show Keccak.scalarCells x1 dsObserve = _ from c1.symm]
    rfl
  -- the out-of-domain point
  have hch : σ (.n LevelV.zFirst) = challengeOf F1.perm := Tables.runOf_challenge rK1 hch1
  have hptr1 : PtrOf rd (σ (.n LevelV.q1)) F1.perm := (addrT_stateAt (by simp) haddr1 rK1).ptrOf
  rw [eMusel] at hod
  obtain ⟨hmk, hodc⟩ := dispatch_arm hod rfl (by unfold pcsMuMin pcsMus at *; omega)
    (by simp only [oodArms, List.length_map, List.length_range]; decide)
  simp only [oodArms, List.getElem_map, List.getElem_range] at hodc
  rw [show mu - pcsMuMin + pcsMuMin = mu by omega] at hodc
  have hmu2 : 2 ≤ mu := le_trans (by decide) hmuMin
  obtain ⟨rP1, tq, htq, eP2⟩ := ((squeeze_point_from_holds mu
    (by simp only [spfDeployed, List.mem_map, List.mem_range]
        exact ⟨mu - 6, by unfold pcsMuMin pcsMus at *; omega, by unfold pcsMuMin at *; omega⟩)
    rd _ _).mp (hle _ _ _ hodc)).sound hmu2 hptr1
  simp only [List.cons.injEq, and_true] at eP2
  rw [← eP2] at htq
  set G := (⟨F1.perm, []⟩ : Fs).squeezeN (mu - 1) with hGd
  obtain ⟨m, hmm⟩ : ∃ m, mu = m + 1 := ⟨mu - 1, by omega⟩
  have hPt : oodPt ⟨S', []⟩ x0 x1 mu = (σ (.n LevelV.zFirst) :: G.1, G.2) := by
    rw [oodPt, ← hF1, hch, hGd, hmm, Nat.add_sub_cancel]; rfl
  have hG2 : G.2 = ⟨G.2.state, []⟩ := fs_of_pend (squeezeN_pend rfl _)
  -- the out-of-domain value, the query nonce and their permutation
  set y0 := σ (.n LevelV.y0) with hy0
  set nn := σ (.n LevelV.nn) with hnn
  have hk2' : Stmt.HoldsList C rd σ
      [permA (rateIns 2 queryRate LevelV.zero ++ vRun LevelV.cap2 5) (vRun LevelV.sq 13)
        LevelV.zero] True fun _ ↦ True := by
    simpa only [permA, Stmt.HoldsList, Stmt.Holds, and_true] using hk2
  set Qs := oodQ ⟨S', []⟩ x0 x1 mu y0 nn with hQs
  have hQe : Qs = (⟨G.2.state, [(y0, dsObserve), (nn, dsPowNonce)]⟩ : Fs).perm := by
    rw [hQs, oodQ, hPt]
    dsimp only
    rw [hG2]
    simp [Fs.nonceState, Fs.absorb, rateScalars]
  have rK2 : RunOf σ (vRun LevelV.sq 13) Qs := by
    rw [hQe]
    refine Tables.perm_ptr (z := LevelV.zero) (rate := rateIns 2 queryRate LevelV.zero) rfl
      (fun hz ↦ ?_) htq.ptrOf hst2 ⟨_, hk2'⟩
    have c0 := fsPackT_cells pY0 (hz (.n (LevelV.y0 + 6)) (by simp [rateIns, queryRate]))
    have c1 := fsPackT_cells pNonce (hz (.n (LevelV.nn + 6)) (by simp [rateIns, queryRate]))
    refine rateIns_words (ps := [(y0, dsObserve), (nn, dsPowNonce)]) (rate := queryRate)
      (z := LevelV.zero) (by simp) (by simp) hpad (by decide) ?_
    simp only [pendCells, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
    rw [show Keccak.scalarCells y0 dsObserve = _ from c0.symm,
      show Keccak.scalarCells nn dsPowNonce = _ from c1.symm]
    rfl
  obtain ⟨hw0, hpow⟩ := challengeLanesT_values hcl (Tables.runOf_cells01 rK2).1
    (Tables.runOf_cells01 rK2).2
  -- the query grind
  obtain ⟨hlow, -⟩ := gcInline_sound hκ hκ8 L hrd (b := queryGrind) (by decide) hwt hgc
  have hgok : ((oodPt ⟨S', []⟩ x0 x1 mu).2.absorb y0 dsObserve).GrindOk Whir.queryGrindingBits
      nn := by
    refine (grindOk_iff nn).mpr ?_
    have := hlow
    rw [show σ (.n LevelV.pow0) = _ from hpow] at this
    exact this
  -- the positions
  have hptr2 : PtrOf rd (σ (.n LevelV.q2)) Qs := (addrT_stateAt (by simp) haddr2 rK2).ptrOf
  have hdP : pairDepth (levelPair n i) = depth := hPD
  have hcP : pairCap (levelPair n i) = levelCapDepth n i := hPC
  have hP1 : 1 ≤ 192 / depth := hdP ▸ pairDepth_pos hPlt
  have hSqe : levelSqueezes n i = sqCount (192 / depth) Q := rfl
  have hSq1 : 1 ≤ levelSqueezes n i := le_trans (by decide) hSq2
  have hSqo := levelSqueezes_lt_ordG h16 h32 hin
  have hlpm := positionsDispatch_sound hle L hκ hrd hpd ePair hPlt hSq1 hSqo (by simpa using hwt)
    (by simpa using eSq)
  rw [hdP, hcP] at hlpm
  obtain ⟨hdec, t', ht', eP3⟩ := hlpm.sound hptr2
  simp only [List.cons.injEq, and_true] at eP3
  rw [show σ (.n LevelV.word0) = _ from hw0] at hdec
  set qs := sqPositions depth (sqSample (challengeOf Qs) Qs) Q with hqs
  have hqlen : qs.length = Q := by simp [hqs, sqPositions]
  have hpos := sq_positions (po := 0) (Q := Q) hP1 hSqe (by simpa using hdec)
  simp only [pow_zero, mul_one] at hpos
  -- `λ`
  set F3 : Fs := ((⟨Qs, []⟩ : Fs).squeezeN (sqCount (192 / depth) Q - 1)).2 with hF3
  have hF3e : F3 = ⟨F3.state, []⟩ := fs_of_pend (squeezeN_pend rfl _)
  have hk3' : Stmt.HoldsList C rd σ
      [permA (rateIns 0 [] LevelV.zero ++ vRun LevelV.cap3 5) (vRun LevelV.sl 13) LevelV.zero] True
        fun _ ↦ True := by
    simpa only [permA, Stmt.HoldsList, Stmt.Holds, and_true] using hk3
  have rK3 : RunOf σ (vRun LevelV.sl 13) F3.perm := by
    rw [hF3e]
    refine Tables.perm_ptr (z := LevelV.zero) (rate := rateIns 0 [] LevelV.zero) (pend := []) rfl
      (fun _ ↦ ?_) (p := .n LevelV.p3) (by rw [eP3]; exact ht') hst3 ⟨_, hk3'⟩
    exact rateIns_words (ps := []) (rate := []) (z := LevelV.zero) (by simp) (by simp) hpad
      (by decide) (by simp [pendCells])
  set lam := σ (.n LevelV.lam) with hlam
  have hlamv : lam = F3.squeeze.1 := Tables.runOf_challenge rK3 hch3
  have hptr3 : PtrOf rd (σ (.n LevelV.q3)) F3.squeeze.2.state :=
    (addrT_stateAt (by simp) haddr3 rK3).ptrOf
  -- `λ`'s inverse and the scale
  have hzv : σ (.n LevelV.lamZero) = zeroOf lam :=
    zeroOf_of_meaning ((is_zero_iff rd _ _).mp (hle _ _ _ hiz))
  have hinv : lam ≠ 0 → σ (.n LevelV.lamInv) = lam⁻¹ := fun hne ↦ by
    have e : (1 : E) = σ (.n LevelV.lamInv) * lam := by
      have h1 := mInv
      rw [cOne, word_one, aLamSum, hzv, zeroOf_eq_zero hne, add_zero] at h1
      exact h1
    exact eq_inv_of_mul_eq_one_left e.symm
  obtain ⟨mq, hmq, emq, epw⟩ := (pcs_power_holds rd _ _).mp (hle _ _ _ hpw)
  rw [eQ] at emq
  obtain rfl : Q = mq := gen_pow_inj (by have hq : Q < 2 ^ 9 := hQlt; omega)
    (by have : mq < 2 ^ 9 := hmq; omega) emq
  simp only [List.cons.injEq, and_true] at epw
  have hscale : σ (.n LevelV.scale) = lam * lam * lam ^ Q := by rw [mScale, mLam2, epw]
  -- the tree and the root's pin
  have hposL : ∀ j (hj : j < qs.length), LoadHolds rd (σ (.n LevelV.queries)) j (eOfNat qs[j]) :=
      fun j hj ↦ by
    have := (hpos j (hqlen ▸ hj)).1
    rwa [List.getD_eq_getElem _ _ hj] at this
  have hargsT : [σ (.n LevelV.nq), σ (.n LevelV.capsel), σ (.n LevelV.wsel)] =
      treeShapeArgs n i := by
    rw [treeShapeArgs, eQ, loadHolds_unique lCap sCap, loadHolds_unique lW sW]
  set phase := ph (σ (.n LevelV.queries) :: σ (.n LevelV.pt) :: σ (.n LevelV.tabs) ::
    treeShapeArgs n i) [σ (.n LevelV.r0), σ (.n LevelV.r1), σ (.n LevelV.r2)] with hphase
  have htc' : C tree (σ (.n LevelV.queries) :: σ (.n LevelV.pt) :: σ (.n LevelV.tabs) ::
      treeShapeArgs n i) [σ (.n LevelV.r0), σ (.n LevelV.r1), σ (.n LevelV.r2)] := by
    rw [← hargsT]; exact htc
  obtain ⟨root, hroot, hopens⟩ := htree _ _ htc' rfl hG hwt hsp as qs haslen hA hqlen
    fun j hj ↦ by
      have := hpos j (hqlen ▸ hj)
      rwa [List.getD_eq_getElem _ _ hj] at this
  have hrooteq : root = st.root := by
    refine root_pin hst hroot lLo ?_ lHi qHi
    have h := qLo
    rw [aRoot, mLo, cYInv, mHi, cY, word_y_inv, word_y] at h
    exact h
  subst hrooteq
  have hphlen : phase.length = Q := by
    rw [← hqlen, ← hopens.index, List.length_map]
  -- what the level read and drew
  refine ⟨⟨foldWords (levelFoldGrind n i) rounds ++ [x0, x1, y0, nn], as, phase, qs, lam,
      (oodPt ⟨S', []⟩ x0 x1 mu).1, y0, F3.squeeze.2.state, rootOfScalars (x0, x1)⟩,
    ⟨σ (.n LevelV.q3), σ (.n LevelV.curNext), σ (.n LevelV.claimNext), rootOfScalars (x0, x1)⟩,
    ⟨σ (.n LevelV.queries), lam, σ (.n LevelV.lamInv), σ (.n LevelV.scale), σ (.n LevelV.ood)⟩,
    ⟨?_, hA, hopens.agrees,
    ⟨haslen, by show (oodPt ⟨S', []⟩ x0 x1 mu).1.length = mu; rw [oodPt, squeezeN_length], hqlen,
      hopens.index⟩, ?_, ?_, ?_⟩, rfl⟩
  · -- the stream
    refine readsAt_append.mpr ⟨hreads, ?_⟩
    rw [length_foldWords, hlen, ← eCur1]
    intro k hk
    match k, hk with
    | 0, _ => exact lX0
    | 1, _ => exact lX1
    | 2, _ => exact lY0
    | 3, _ => exact lNonce
  · -- the Spec's run
    intro ws roots hws hroots
    have hmuw : mu = n - (ws.alphas ++ as).length := by
      rw [List.length_append, haslen]; omega
    have hrun' := levelStep_runs n i (levelAt n i) (levelAt n (i + 1)).whir ws
      (rounds := rounds) hlen hrun roots hroots x0 x1 y0 nn hx1z hmuw hP1 hQpos hgok qs hqs F3
      hF3 phase hopens.openPhase
    refine ⟨claim' + (ws.claim - st.claim) * as.prod, ?_, ?_⟩
    · have hroot' : (rootOfScalars (x0, x1), levelHeight mu (levelAt n (i + 1)).whir,
          3 * 2 ^ (levelAt n (i + 1)).whir.fold, 3 * 2 ^ (levelAt n (i + 1)).whir.fold) =
          levelRoot n (i + 1) (rootOfScalars (x0, x1)) := by
        rw [levelRoot, levelHeight_succ]
        exact congrArg (fun w ↦ (rootOfScalars (x0, x1), levelDepth n (i + 1), w, w))
          (levelWidth_succ i)
      rw [hroot', levelBatched_eq_batched, ← hlamv] at hrun'
      exact hrun'
    · show claim' + (ws.claim - st.claim) * as.prod -
        (σ (.n LevelV.claimNext) - lam * y0) = (ws.claim - st.claim) * as.prod
      rw [aClaim, mOod, eClaim1]
      ring
  · -- the next record's start
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hptr3, ?_, rfl⟩
    · exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr nFs
    · exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr nCur
    · exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr nClaim
    · rw [rootScalars_rootOfScalars x0 x1 hx1z]
      exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr nLo
    · rw [rootScalars_rootOfScalars x0 x1 hx1z]
      exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr nHi
    · show σ (.n LevelV.curNext) =
        st.cursor * gen ^ (foldWords _ rounds ++ [x0, x1, y0, nn]).length
      rw [mCur, cFour, eCur1, show (16 : ℕ) = 2 ^ 4 from rfl, word_two_pow (by decide),
        List.length_append, length_foldWords, hlen, mul_assoc, ← pow_add]
      rfl
  · -- the glued part
    refine ⟨⟨gQueries, gLam, gLamInv, gScale, gOod⟩, rfl, hinv, by rw [hscale, hqlen], ?_, ?_, ?_⟩
    · rw [hPt]; exact rP1
    · simp [LevelData.folds, hphlen, hqlen]
    · intro j hj
      refine ⟨hposL j hj, ?_⟩
      have hjp : j < phase.length := by rw [hphlen, ← hqlen]; exact hj
      have := hopens.fold j hjp
      simpa [LevelData.folds, List.getD_eq_getElem?_getD, hjp] using this

/-! ## The two specializations -/

/-- The specialization of level `i` is the template at the level's folds and tree. -/
theorem levelFn_is (i : ℕ) :
    FnIs (levelFn i) (osParams 4) (levelBody (levelFold i) (treeFn i)) := by
  by_cases h0 : i = 0
  · have := levelTable_ok _ (List.mem_cons_self)
    rw [show levelFold i = pcsFold0 by rw [h0]; exact constTables.fold0_eq.symm, levelFn, treeFn,
      ite_eq_left h0, ite_eq_left h0]
    exact this
  · have := levelTable_ok _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [show levelFold i = pcsFold by
        rw [constTables.fold_eq]; simp [levelFold, h0], levelFn, treeFn, ite_eq_right h0,
      ite_eq_right h0]
    exact this

/-- **The phase of a level before the final one**, off the frames: `pcsLevelOf`'s, from the
level's call `pcs_level(lv, ls, pt, tabs)` and its tree's. -/
noncomputable def levelPhaseOf (rd : Reader) (V : FrameMap) (n i : ℕ) (lv ls pt tabs : E) :
    List LeanPcs.Opening :=
  let σl := V (levelFn i) [lv, ls, pt, tabs] []
  let queries := σl (.n LevelV.queries)
  pcsPhaseOf rd V n i
    (V (treeFn i) (queries :: pt :: tabs :: treeShapeArgs n i)
      [σl (.n LevelV.r0), σl (.n LevelV.r1), σl (.n LevelV.r2)])
    queries tabs

/-- **`pcs_level` is sound, on the frames**: under a call relation `C` that unfolds at the frame
map `V`, at level `i` of `2^n` words, a level before the final one, a call returns nothing and, on
a memory image, from the level's start, its shape and the tables, the level runs (`LevelRuns`), its
phase the one the witness reads off the frames. -/
theorem pcs_level_soundW {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 < levelCount n)
    {C : CallRel} {V : FrameMap} (hU : UnfoldsV rd C V)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (htree : TreeSoundW rd C V n i)
    {lv ls pt tabs : E} {rets : List E} (hc : C (levelFn i) [lv, ls, pt, tabs] rets) :
    rets = [] ∧ ∀ (S : KeccakState) (st : LevelStart), GrindImage rd → LevelStartAt rd lv st →
      PtrOf rd st.fs S → LevelShapeAt rd ls n i → WinTabs rd tabs → SplitTabs rd tabs →
      ∃ (d : LevelData) (next : LevelStart) (g : LevelGlue),
        LevelRuns rd n i lv pt S st d next g ∧ d.phase = levelPhaseOf rd V n i lv ls pt tabs := by
  obtain ⟨fn, hfind, hps, hbody⟩ := levelFn_is i
  obtain ⟨fn', hfind', hargs, hb⟩ := hU _ _ _ hc
  obtain rfl : fn' = fn := Option.some.inj (hfind'.symm.trans hfind)
  set σ := V (levelFn i) [lv, ls, pt, tabs] rets with hσ
  obtain ⟨eLv, eLs, ePt, eTabs⟩ : σ (.n LevelV.lv) = lv ∧ σ (.n LevelV.ls) = ls ∧
      σ (.n LevelV.pt) = pt ∧ σ (.n LevelV.tabs) = tabs := by
    simpa [hps, osParams, List.range_succ, LevelV.lv, LevelV.ls, LevelV.pt, LevelV.tabs] using
      hargs
  rw [hbody] at hb
  obtain ⟨hr, hrun⟩ := level_holds h16 h32 hi hle htree hb
  subst hr
  refine ⟨rfl, fun S st hG hst hS hls hwt hsp ↦ ?_⟩
  obtain ⟨d, next, g, hruns, hphase⟩ := hrun S st hG (eLv ▸ hst) hS (eLs ▸ hls) (eTabs ▸ hwt)
    (eTabs ▸ hsp)
  rw [eLv, ePt] at hruns
  refine ⟨d, next, g, hruns, ?_⟩
  rw [hphase, ePt, eTabs]
  rfl

end
end LeanVM.Guest.B1.Pcs
