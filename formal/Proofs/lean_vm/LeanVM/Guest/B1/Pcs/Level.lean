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
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_level__L»
import LeanVM.Guest.B1.Whir.IsZero
import LeanVM.Guest.B1.Whir.SlowSpec
import LeanVM.Guest.B1.Fs.SqueezePoint
import LeanVM.Guest.B1.Bits.Grind
import LeanVM.Guest.B1.Tables.Perms
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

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
  (`levelPhaseOf`, `pcsLevelOf`'s);
* **`pcs_level_sound`**: both specializations' relations give `MeaningPcsLevel`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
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
      LevelStartAt rd (σ (.n 0)) st → PtrOf rd st.fs S → LevelShapeAt rd (σ (.n 1)) n i →
      WinTabs rd (σ (.n 3)) → SplitTabs rd (σ (.n 3)) →
      ∃ (d : LevelData) (next : LevelStart) (g : LevelGlue),
        LevelRuns rd n i (σ (.n 0)) (σ (.n 2)) S st d next g ∧
          d.phase = ph (σ (.n 14) :: σ (.n 2) :: σ (.n 3) :: treeShapeArgs n i)
            [σ (.n 201), σ (.n 202), σ (.n 203)] := by
  rw [levelBody, holdsList_append, holdsList_append] at hb
  -- the head: the record's start and the shape's counts
  simp only [levelHead, rcT, holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds, true_and,
    and_assoc] at hb
  obtain ⟨l4, l5, l6, l7, l8, l9, l10, l11, l12, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -,
    -, -, c35, hb⟩ := hb
  -- the sponge's steps
  simp only [levelMid, holdsList_append, holds_fsNextT, holds_fsNextCellT, holds_fsNonceT,
    holds_stLoadT, holds_padRunT, holds_challengeT, holds_challengeLanesT, permA, addrT,
    Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hb
  obtain ⟨hfd, ⟨l39, p39⟩, ⟨l48, p48⟩, hst1, hpad, hk1, hch1, haddr1, hod, ⟨l79, p79⟩,
    ⟨l88, p88⟩, hst2, hk2, hcl, hgc⟩ := hb
  obtain ⟨-, -, -, haddr2, cSq, mSq, hpd, hb⟩ := (holds_gcInlineT _ _ _ _ _ _).mp hgc
  -- the tail: `λ`, the tree, the record
  simp only [levelTail, holdsList_append, holds_stLoadT, holds_challengeT, permA, addrT,
    Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hb
  obtain ⟨hst3, hk3, hch3, a1, hiz, a3, a4, l200, htc, l204, c205, m206, c207, m208, a209, q1,
    l210, q2, s14, s195, s199, m211, hpw, m213, s213, s13, haddr3, s214, c215, m216, s216, m217,
    a218, s218, s39, s48, hret⟩ := hb
  simp only [Atom.Holds, Nat.reduceAdd] at a1 a3 a4 l200 l204 c205 m206 c207 m208 a209 q1 l210 q2
  simp only [Atom.Holds, Nat.reduceAdd] at s195 s199 m211 m213 s213 s214 c215 m216 s216 m217 a218
  simp only [Atom.Holds, Nat.reduceAdd] at s218
  simp only [Atom.Holds] at s14 s13 s39 s48
  simp only [Nat.reduceAdd, Nat.reduceSub] at hst3 hk3 hch3 hiz htc hpw haddr3
  refine ⟨hret.symm, fun S st hG hst hS hls hwt hsp ↦ ?_⟩
  obtain ⟨κ, hκ11, hκ, L, hrd⟩ := id hG
  -- the level's numbers
  have hin : i < levelCount n := by omega
  obtain ⟨-, hQlt, -, hGlt, hPlt, hPD, hPC, -, -, -, -, -, -, -, -, -, hmu⟩ :=
    levelTables h16 h32 hin
  obtain ⟨hmuMin, hmuMax⟩ := hmu hi
  have hQpos := levelQueries_pos h16 h32 hin
  obtain ⟨sQ, -, -, sSqz, sGrind, sPair, sW, sCap, sMuAll⟩ := hls
  obtain ⟨sMusel, -⟩ := sMuAll hi
  obtain ⟨tFs, tCur, tClaim, tLo, tHi⟩ := id hst
  set mu := levelVars n i with hmud
  set depth := levelDepth n i with hdepth
  set Q := levelQueries n i with hQd
  have e4 : σ (.n 4) = st.fs := loadHolds_unique l4 tFs
  have e5 : σ (.n 5) = st.cursor := loadHolds_unique l5 tCur
  have e6 : σ (.n 6) = st.claim := loadHolds_unique l6 tClaim
  have e7 : σ (.n 7) = gen ^ levelFoldGrind n i := loadHolds_unique l7 sGrind
  have e8 : σ (.n 8) = gen ^ (levelSqueezes n i - 2) := loadHolds_unique l8 sSqz
  have hSq2 := levelSqueezes_two h16 h32 hin
  have eSq : σ (.n 173) = gen ^ levelSqueezes n i := by
    rw [show σ (.n 173) = σ (.n 8) * σ (.n 172) from mSq, show σ (.n 172) = word 4 0 from cSq, e8,
      show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide), ← pow_add,
      Nat.sub_add_cancel hSq2]
  have e9 : σ (.n 9) = gen ^ (mu - pcsMuMin) := loadHolds_unique l9 sMusel
  have e10 : σ (.n 10) = gen ^ levelPair n i := loadHolds_unique l10 sPair
  have e11 : σ (.n 11) = gen ^ Q := loadHolds_unique l11 sQ
  have e35 : σ (.n 35) = gen ^ levelFold i := by rw [c35, word_two_pow (levelFold_lt i)]
  -- the fold rounds
  rw [e35] at hfd
  obtain ⟨rounds, hlen, hreads, as, claim', S', hrun, hA, p, hp, hfr⟩ :=
    foldDispatch_sound hle L hκ hκ11 hrd hfd e7 hGlt
      (lt_of_lt_of_le (levelFold_lt i) (by unfold ordG; omega)) (e4 ▸ hS) hwt
  simp only [List.cons.injEq, and_true] at hfr
  obtain ⟨e36, e37, e38⟩ := hfr
  rw [e5] at e37 hreads
  rw [e6] at hrun
  have haslen : as.length = levelFold i := (length_foldRun hrun).trans hlen
  -- the next root's two scalars and their permutation
  set x0 := σ (.n 39) with hx0
  set x1 := σ (.n 48) with hx1
  have hp41 : PtrOf rd (σ (.n 36)) S' := e36 ▸ hp
  have hk1' : Stmt.HoldsList C rd σ
      [permA ([.n 45, .n 47, .n 49, .n 50, .n 57, .n 58, .n 59, .n 60] ++ vRun 51 5) (vRun 61 13)
        57] True fun _ ↦ True := by
    simpa only [permA, Stmt.HoldsList, Stmt.Holds, and_true] using hk1
  have hz1 := Tables.permLimbs_of (by simp) hk1'
  have hx1z : x1.c2 = 0 := by
    have := hz1 (.n 49) (by simp)
    rwa [p48.1] at this
  set F1 : Fs := (⟨S', []⟩ : Fs).absorbAll [x0, x1] dsObserve with hF1
  have hF1e : F1 = ⟨S', [(x0, dsObserve), (x1, dsObserve)]⟩ := by
    simp [hF1, Fs.absorbAll, Fs.absorb, rateScalars]
  have rK1 : RunOf σ (vRun 61 13) F1.perm := by
    rw [hF1e]
    refine Tables.perm_ptr (z := 57)
      (rate := [.n 45, .n 47, .n 49, .n 50, .n 57, .n 58, .n 59, .n 60]) rfl (fun hz ↦ ?_) hp41
      hst1 ⟨_, hk1'⟩
    have c0 := fsPackT_cells p39 (hz (.n 45) (by simp))
    have c1 := fsPackCellT_cells p48 hx1z
    refine rateIns_words (ps := [(x0, dsObserve), (x1, dsObserve)])
      (rate := [.n 45, .n 47, .n 49, .n 50]) (z := 57) (by simp) (by simp) hpad (by omega) ?_
    simp only [pendCells, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
    rw [show Keccak.scalarCells x0 dsObserve = _ from c0.symm,
      show Keccak.scalarCells x1 dsObserve = _ from c1.symm]
    rfl
  -- the out-of-domain point
  have hch : σ (.n 76) = challengeOf F1.perm := Tables.runOf_challenge rK1 hch1
  have hptr1 : PtrOf rd (σ (.n 77)) F1.perm := (addrT_stateAt (by simp) haddr1 rK1).ptrOf
  rw [e9] at hod
  obtain ⟨hmk, hodc⟩ := dispatch_arm hod rfl (by unfold pcsMuMin pcsMus at *; omega)
    (by simp only [oodArms, List.length_map, List.length_range]; decide)
  simp only [oodArms, List.getElem_map, List.getElem_range] at hodc
  rw [show mu - pcsMuMin + pcsMuMin = mu by omega] at hodc
  have hmu2 : 2 ≤ mu := le_trans (by decide) hmuMin
  obtain ⟨rP1, tq, htq, eq78⟩ := ((squeeze_point_from_holds mu
    (by simp only [spfDeployed, List.mem_map, List.mem_range]
        exact ⟨mu - 6, by unfold pcsMuMin pcsMus at *; omega, by unfold pcsMuMin at *; omega⟩)
    rd _ _).mp (hle _ _ _ hodc)).sound hmu2 hptr1
  simp only [List.cons.injEq, and_true] at eq78
  rw [← eq78] at htq
  set G := (⟨F1.perm, []⟩ : Fs).squeezeN (mu - 1) with hGd
  obtain ⟨m, hmm⟩ : ∃ m, mu = m + 1 := ⟨mu - 1, by omega⟩
  have hPt : oodPt ⟨S', []⟩ x0 x1 mu = (σ (.n 76) :: G.1, G.2) := by
    rw [oodPt, ← hF1, hch, hGd, hmm, Nat.add_sub_cancel]; rfl
  have hG2 : G.2 = ⟨G.2.state, []⟩ := fs_of_pend (squeezeN_pend rfl _)
  -- the out-of-domain value, the query nonce and their permutation
  set y0 := σ (.n 79) with hy0
  set nn := σ (.n 88) with hnn
  have hk2' : Stmt.HoldsList C rd σ
      [permA ([.n 85, .n 87, .n 94, .n 96, .n 57, .n 58, .n 59, .n 60] ++ vRun 97 5)
        (vRun 102 13) 57] True fun _ ↦ True := by
    simpa only [permA, Stmt.HoldsList, Stmt.Holds, and_true] using hk2
  set Qs := oodQ ⟨S', []⟩ x0 x1 mu y0 nn with hQs
  have hQe : Qs = (⟨G.2.state, [(y0, dsObserve), (nn, dsPowNonce)]⟩ : Fs).perm := by
    rw [hQs, oodQ, hPt]
    dsimp only
    rw [hG2]
    simp [Fs.nonceState, Fs.absorb, rateScalars]
  have rK2 : RunOf σ (vRun 102 13) Qs := by
    rw [hQe]
    refine Tables.perm_ptr (z := 57)
      (rate := [.n 85, .n 87, .n 94, .n 96, .n 57, .n 58, .n 59, .n 60]) rfl (fun hz ↦ ?_)
      htq.ptrOf hst2 ⟨_, hk2'⟩
    have c0 := fsPackT_cells p79 (hz (.n 85) (by simp))
    have c1 := fsPackT_cells p88 (hz (.n 94) (by simp))
    refine rateIns_words (ps := [(y0, dsObserve), (nn, dsPowNonce)])
      (rate := [.n 85, .n 87, .n 94, .n 96]) (z := 57) (by simp) (by simp) hpad (by omega) ?_
    simp only [pendCells, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
    rw [show Keccak.scalarCells y0 dsObserve = _ from c0.symm,
      show Keccak.scalarCells nn dsPowNonce = _ from c1.symm]
    rfl
  obtain ⟨hw0, hpow⟩ := challengeLanesT_values hcl (Tables.runOf_cells01 rK2).1
    (Tables.runOf_cells01 rK2).2
  -- the query grind
  obtain ⟨hlow, -⟩ := gcInline_sound hκ hκ11 L hrd (b := queryGrind) (by decide) hwt hgc
  have hgok : ((oodPt ⟨S', []⟩ x0 x1 mu).2.absorb y0 dsObserve).GrindOk Whir.queryGrindingBits
      nn := by
    refine (grindOk_iff nn).mpr ?_
    have := hlow
    rw [show σ (.n 118) = _ from hpow] at this
    exact this
  -- the positions
  have hptr2 : PtrOf rd (σ (.n 171)) Qs := (addrT_stateAt (by simp) haddr2 rK2).ptrOf
  have hdP : pairDepth (levelPair n i) = depth := hPD
  have hcP : pairCap (levelPair n i) = levelCapDepth n i := hPC
  have hP1 : 1 ≤ 192 / depth := hdP ▸ pairDepth_pos hPlt
  have hSqe : levelSqueezes n i = sqCount (192 / depth) Q := rfl
  have hSq1 : 1 ≤ levelSqueezes n i := le_trans (by decide) hSq2
  have hSqo := levelSqueezes_lt_ordG h16 h32 hin
  have hlpm := positionsDispatch_sound hle L hκ hrd hpd e10 hPlt hSq1 hSqo (by simpa using hwt)
    (by simpa using eSq)
  rw [hdP, hcP] at hlpm
  obtain ⟨hdec, t', ht', e174⟩ := hlpm.sound hptr2
  simp only [List.cons.injEq, and_true] at e174
  rw [show σ (.n 121) = _ from hw0] at hdec
  set qs := sqPositions depth (sqSample (challengeOf Qs) Qs) Q with hqs
  have hqlen : qs.length = Q := by simp [hqs, sqPositions]
  have hpos := sq_positions (po := 0) (Q := Q) hP1 hSqe (by simpa using hdec)
  simp only [pow_zero, mul_one] at hpos
  -- `λ`
  set F3 : Fs := ((⟨Qs, []⟩ : Fs).squeezeN (sqCount (192 / depth) Q - 1)).2 with hF3
  have hF3e : F3 = ⟨F3.state, []⟩ := fs_of_pend (squeezeN_pend rfl _)
  have hk3' : Stmt.HoldsList C rd σ
      [permA (rateIns 0 [] 57 ++ vRun 175 5) (vRun 180 13) 57] True fun _ ↦ True := by
    simpa only [permA, Stmt.HoldsList, Stmt.Holds, and_true] using hk3
  have rK3 : RunOf σ (vRun 180 13) F3.perm := by
    rw [hF3e]
    refine Tables.perm_ptr (z := 57) (rate := rateIns 0 [] 57) (pend := []) rfl (fun _ ↦ ?_)
      (p := .n 174) (by rw [e174]; exact ht') hst3 ⟨_, hk3'⟩
    exact rateIns_words (ps := []) (rate := []) (z := 57) (by simp) (by simp) hpad (by omega)
      (by simp [pendCells])
  set lam := σ (.n 195) with hlam
  have hlamv : lam = F3.squeeze.1 := Tables.runOf_challenge rK3 hch3
  have hptr3 : PtrOf rd (σ (.n 214)) F3.squeeze.2.state :=
    (addrT_stateAt (by simp) haddr3 rK3).ptrOf
  -- `λ`'s inverse and the scale
  have hzv : σ (.n 197) = zeroOf lam :=
    zeroOf_of_meaning ((is_zero_iff rd _ _).mp (hle _ _ _ hiz))
  have hinv : lam ≠ 0 → σ (.n 199) = lam⁻¹ := fun hne ↦ by
    have e : (1 : E) = σ (.n 199) * lam := by
      have h1 : σ (.n 196) = σ (.n 199) * σ (.n 198) := a4
      rw [show σ (.n 196) = word 1 0 from a1, word_one, show σ (.n 198) = lam + σ (.n 197) from a3,
        hzv, zeroOf_eq_zero hne, add_zero] at h1
      exact h1
    exact eq_inv_of_mul_eq_one_left e.symm
  obtain ⟨mq, hmq, emq, epw⟩ := (pcs_power_holds rd _ _).mp (hle _ _ _ hpw)
  rw [e11] at emq
  obtain rfl : Q = mq := gen_pow_inj (by have hq : Q < 2 ^ 9 := hQlt; omega)
    (by have : mq < 2 ^ 9 := hmq; omega) emq
  simp only [List.cons.injEq, and_true] at epw
  have hscale : σ (.n 213) = lam * lam * lam ^ Q := by
    rw [show σ (.n 213) = σ (.n 211) * σ (.n 212) from m213, show σ (.n 211) = lam * lam from m211,
      epw]
  -- the tree and the root's pin
  have hposL : ∀ j (hj : j < qs.length), LoadHolds rd (σ (.n 14)) j (eOfNat qs[j]) := fun j hj ↦ by
    have := (hpos j (hqlen ▸ hj)).1
    rwa [List.getD_eq_getElem _ _ hj] at this
  have hargsT : [σ (.n 11), σ (.n 200), σ (.n 12)] = treeShapeArgs n i := by
    rw [treeShapeArgs, e11, loadHolds_unique l200 sCap, loadHolds_unique l12 sW]
  set phase := ph (σ (.n 14) :: σ (.n 2) :: σ (.n 3) :: treeShapeArgs n i)
    [σ (.n 201), σ (.n 202), σ (.n 203)] with hphase
  have htc' : C tree (σ (.n 14) :: σ (.n 2) :: σ (.n 3) :: treeShapeArgs n i)
      [σ (.n 201), σ (.n 202), σ (.n 203)] := by rw [← hargsT]; exact htc
  obtain ⟨root, hroot, hopens⟩ := htree _ _ htc' rfl hG hwt hsp as qs haslen hA hqlen
    fun j hj ↦ by
      have := hpos j (hqlen ▸ hj)
      rwa [List.getD_eq_getElem _ _ hj] at this
  have hrooteq : root = st.root := by
    refine root_pin hst hroot l204 ?_ l210 q2
    have h := q1
    rw [show σ (.n 209) = σ (.n 206) + σ (.n 208) from a209,
      show σ (.n 206) = σ (.n 201) * σ (.n 205) from m206, show σ (.n 205) = word 1 0 1 from c205,
      show σ (.n 208) = σ (.n 202) * σ (.n 207) from m208, show σ (.n 207) = word 0 1 from c207,
      word_y_inv, word_y] at h
    exact h
  subst hrooteq
  have hphlen : phase.length = Q := by
    rw [← hqlen, ← hopens.index, List.length_map]
  -- what the level read and drew
  refine ⟨⟨foldWords (levelFoldGrind n i) rounds ++ [x0, x1, y0, nn], as, phase, qs, lam,
      (oodPt ⟨S', []⟩ x0 x1 mu).1, y0, F3.squeeze.2.state, rootOfScalars (x0, x1)⟩,
    ⟨σ (.n 214), σ (.n 216), σ (.n 218), rootOfScalars (x0, x1)⟩,
    ⟨σ (.n 14), lam, σ (.n 199), σ (.n 213), σ (.n 13)⟩, ⟨?_, hA, hopens.agrees,
    ⟨haslen, by show (oodPt ⟨S', []⟩ x0 x1 mu).1.length = mu; rw [oodPt, squeezeN_length], hqlen,
      hopens.index⟩, ?_, ?_, ?_⟩, rfl⟩
  · -- the stream
    refine readsAt_append.mpr ⟨hreads, ?_⟩
    rw [length_foldWords, hlen, ← e37]
    intro k hk
    match k, hk with
    | 0, _ => exact l39
    | 1, _ => exact l48
    | 2, _ => exact l79
    | 3, _ => exact l88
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
        (σ (.n 218) - lam * y0) = (ws.claim - st.claim) * as.prod
      rw [show σ (.n 218) = σ (.n 38) + σ (.n 217) from a218,
        show σ (.n 217) = lam * y0 from m217, e38]
      ring
  · -- the next record's start
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hptr3, ?_, rfl⟩
    · exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr s214
    · exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr s216
    · exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr s218
    · rw [rootScalars_rootOfScalars x0 x1 hx1z]
      exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr s39
    · rw [rootScalars_rootOfScalars x0 x1 hx1z]
      exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr s48
    · show σ (.n 216) = st.cursor * gen ^ (foldWords _ rounds ++ [x0, x1, y0, nn]).length
      rw [show σ (.n 216) = σ (.n 37) * σ (.n 215) from m216, show σ (.n 215) = word 16 0 from c215,
        e37, show (16 : ℕ) = 2 ^ 4 from rfl, word_two_pow (by decide), List.length_append,
        length_foldWords, hlen, mul_assoc, ← pow_add]
      rfl
  · -- the glued part
    refine ⟨⟨s14, s195, s199, s213, s13⟩, rfl, hinv, by rw [hscale, hqlen], ?_, ?_, ?_⟩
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
  have hc := constTables
  by_cases h0 : i = 0
  · have := levelTable_ok _ (List.mem_cons_self)
    rw [show levelFold i = pcsFold0 by rw [h0]; exact hc.2.2.2.2.1.symm, levelFn, treeFn,
      ite_eq_left h0, ite_eq_left h0]
    exact this
  · have := levelTable_ok _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [show levelFold i = pcsFold by
        rw [hc.2.2.2.2.2.1]; simp [levelFold, h0], levelFn, treeFn, ite_eq_right h0,
      ite_eq_right h0]
    exact this

/-- **The phase of a level before the final one**, off the frames: `pcsLevelOf`'s, from the
level's call `pcs_level(lv, ls, pt, tabs)` and its tree's. -/
noncomputable def levelPhaseOf (rd : Reader) (V : FrameMap) (n i : ℕ) (lv ls pt tabs : E) :
    List LeanPcs.Opening :=
  let σl := V (levelFn i) [lv, ls, pt, tabs] []
  let queries := σl (.n (valf% «pcs_level» "queries"))
  pcsPhaseOf rd V n i
    (V (treeFn i) (queries :: pt :: tabs :: treeShapeArgs n i)
      [σl (.n (valf% «pcs_level» "r0")), σl (.n (valf% «pcs_level» "r1")),
        σl (.n (valf% «pcs_level» "r2"))])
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
  obtain ⟨e0, e1, e2, e3⟩ : σ (.n 0) = lv ∧ σ (.n 1) = ls ∧ σ (.n 2) = pt ∧ σ (.n 3) = tabs := by
    simpa [hps, osParams, List.range_succ] using hargs
  rw [hbody] at hb
  obtain ⟨hr, hrun⟩ := level_holds h16 h32 hi hle htree hb
  subst hr
  refine ⟨rfl, fun S st hG hst hS hls hwt hsp ↦ ?_⟩
  obtain ⟨d, next, g, hruns, hphase⟩ := hrun S st hG (e0 ▸ hst) hS (e1 ▸ hls) (e3 ▸ hwt)
    (e3 ▸ hsp)
  rw [e0, e2] at hruns
  refine ⟨d, next, g, hruns, ?_⟩
  rw [hphase, e2, e3]
  rfl

open Classical in
/-- **`pcs_level` is sound**: at level `i` of `2^n` words, a level before the final one, its
relation gives `MeaningPcsLevel`, once its tree's relation opens some phase (`MeaningPcsTreeAt`). -/
theorem pcs_level_sound {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 < levelCount n)
    (rd : Reader)
    (htree : ∀ a r, coreProgram.Rel rd (treeFn i) a r → ∃ phase, MeaningPcsTreeAt n i rd phase a r)
    (args rets : List E) (h : coreProgram.Rel rd (levelFn i) args rets) :
    MeaningPcsLevel n i rd args rets := by
  obtain ⟨fn, hfind, hps, hbody⟩ := levelFn_is i
  obtain ⟨σ, hargs, hb⟩ := (rel_iff_fnSem hfind _ _).mp h
  obtain rfl : args = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3)] := by
    rw [← hargs, hps]
    simp [osParams, List.range_succ]
  rw [hbody] at hb
  obtain ⟨hr, hrun⟩ := level_holds (ph := fun a r ↦
      if h : ∃ phase, MeaningPcsTreeAt n i rd phase a r then h.choose else [])
    h16 h32 hi (fun _ _ _ h ↦ h) (fun a r hc ↦ by
      have hex := htree a r hc
      rw [dite_eq_left hex]
      exact hex.choose_spec) hb
  refine ⟨hr, fun S st hG hst hS hls hwt hsp ↦ ?_⟩
  obtain ⟨d, next, g, hruns, -⟩ := hrun S st hG hst hS hls hwt hsp
  exact ⟨d, next, g, hruns⟩

end
end LeanVM.Guest.B1.Pcs
