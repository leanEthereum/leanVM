/-
  LeanVM.Guest.B1.Pcs.Final

  B1 for `pcs_final`: the final level of leanPCS's opening runs the verifier's, soundly.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalRun
public import LeanVM.Guest.B1.Pcs.FinalParts
public import LeanVM.Guest.B1.Pcs.LevelParts
public import LeanVM.Guest.B1.Pcs.Closing
public import LeanVM.Guest.B1.Whir.Level
public import LeanVM.Guest.B1.Fs.Message
public import LeanVM.Guest.B1.Main.Frames
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_final»
import LeanVM.Guest.B1.Fs.MessageComplete
import LeanVM.Guest.B1.Bits.Grind
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.StmtsAppend
import LeanVM.KernelRfl
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_final`

`pcs_final(lv, ls, pt, tabs, yrsel)` (`LeanVM/Guest/Program/`) is the final level of leanPCS's
opening: its fold rounds, the final polynomial and the query nonce (`opening_message`), the query
grind, the positions, the tree, whose root is the record's, every query checked against the
polynomial (`pcs_final_folds`), the closing sumcheck and the polynomial at its challenges
(`pcs_closing`). It dispatches on the grind's bits, on the pair of the tree's depth and its cap's,
and three times on `yrsel = g^(yr - 1)`, `yr` the polynomial's variables.

* `finalBody`: its body, a template in segments (`pcs_final_body`, the kernel's check): the loads
  of the record and the shape (`finalLoads`), the buffers and the range checks (`finalChecks`),
  the fold rounds and the message (`finalMessage`), the inline grind, the queries
  (`finalQueries`) and the closing (`finalClosing`).
* `final_holds`: the template, soundly, at a valuation whose calls are the program's: the final
  level runs (`FinalRuns`), its phase the one the tree's call opens.

The tree's call is assumed to open a given phase (`MeaningPcsTreeAt`), which is then the level's:

* **`pcs_final_soundW`**: under a call relation that unfolds at a frame map `V`, a call runs the
  final level, its phase the one the witness reads off the frames (`finalPhaseOf`,
  `pcsLevelOf`'s).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (dsObserve challengeOf)
open LeanVM.Guest.B1.Whir (FnIs osParams queryGrind AllOk StmtOk allOk_append allOk_cons
  allOk_nil holdsList_flat_ret holdsList_of_allOk gcInlineT_flat MeaningFinalFolds
  MeaningLevelPositions sqPositions sqSample sqCount sq_positions specLanes lanesOf_base)
open LeanPcs

@[expose] public section

/-! ## The body -/

/-- The final polynomial's message's arms: `opening_message__L{2^yr}_L1`, by `yr - 1`. -/
def messageArms : List FnId := (List.range pcsYrCap).map fun y ↦ omName (2 ^ (y + 1), 1)

/-- **The level's start** from its record `lv` (the value `0`): the sponge's pointer at `5`, the
cursor at `6`, the claim at `7`; and its counts from its shape `ls` (the value `1`), the squeezes
as the record stores them, less two. -/
def finalLoads : List Stmt :=
  [.atom (.load (.n 5) (.n 0) lvFs), .atom (.load (.n 6) (.n 0) lvCursor),
    .atom (.load (.n 7) (.n 0) lvClaim), .atom (.load (.n 8) (.n 1) lsGrind),
    .atom (.load (.n 9) (.n 1) lsSqz), .atom (.load (.n 10) (.n 1) lsPair),
    .atom (.load (.n 11) (.n 1) lsQ), .atom (.load (.n 12) (.n 1) lsW)]

/-- The final polynomial's buffer at `13`, the queries' at `14`, and the range checks of what the
level dispatches on and of the counts it passes on. -/
def finalChecks : List Stmt :=
  [.atom (.hint (.alloc (.n 13) (2 ^ pcsYrCap))),
    .atom (.hint (.alloc (.n 14) (4 * guest_const% LIG_POS_CAP)))] ⧺
  rcT 8 15 pcsGrindArms ⧺ rcT 4 19 pcsYrCap ⧺ rcT 10 23 pcsPairs ⧺
  rcT 9 27 (guest_const% PCS_SQZ_CAP - 2) ⧺ rcT 11 31 (2 ^ pcsQBits)

/-- **The fold rounds and the final polynomial's message**: after the rounds the sponge's pointer
is `36`, the cursor `37`, the claim `38`; the message returns the nonce's challenge at `39`, its
proof-of-work lane at `40`, its sponge's pointer at `41` and the cursor at `42`. -/
def finalMessage : List Stmt :=
  [.atom (.const (.n 35) (word (2 ^ pcsFold) 0)),
    .dispatch (.n 8) foldArms [.n 5, .n 6, .n 7, .n 2, .n 3, .n 35] [.n 36, .n 37, .n 38],
    .dispatch (.n 4) messageArms [.n 36, .n 37, .n 13] [.n 39, .n 40, .n 41, .n 42]]

/-- **The queries**: the squeezes, the stored count and two, at `103`; the positions, their
sponge's pointer at `104`; the tree's root at `106 .. 108`, pinned to the record's; and every query
checked against the polynomial. -/
def finalQueries : List Stmt :=
  [.atom (.const (.n 102) (word (2 ^ 2) 0)), .atom (.mul (.n 103) (.n 9) (.n 102)),
    .dispatch (.n 10) positionsArms [.n 39, .n 41, .n 14, .n 3, .n 103] [.n 104],
    .atom (.load (.n 105) (.n 1) lsCap),
    .call fn_idx% «pcs_tree__L0_L5» [.n 14, .n 2, .n 3, .n 11, .n 105, .n 12]
      [.n 106, .n 107, .n 108],
    .atom (.load (.n 109) (.n 0) lvRootLo),
    .atom (.const (.n 110) (word 1 0 1)),
    .atom (.mul (.n 111) (.n 106) (.n 110)),
    .atom (.const (.n 112) (word 0 1)),
    .atom (.mul (.n 113) (.n 107) (.n 112)),
    .atom (.add (.n 114) (.n 111) (.n 113)),
    .atom (.assertEq (.n 109) (.n 114)),
    .atom (.load (.n 115) (.n 0) lvRootHi),
    .atom (.assertEq (.n 115) (.n 108)),
    .dispatch (.n 4) (finalFoldsTable.map (·.2.1)) [.n 14, .n 13, .n 11] [.n 116]]

/-- **The closing**: the closing rounds from the positions' sponge, their challenges after the
level's in `pt`, and the polynomial at them: the closing claim at `119` and the polynomial's value
at `120`. -/
def finalClosing : List Stmt :=
  [.atom (.const (.n 117) (word (2 ^ pcsFold) 0)),
    .atom (.mul (.n 118) (.n 2) (.n 117)),
    .dispatch (.n 4) (closingTable.map (·.2)) [.n 104, .n 42, .n 38, .n 118, .n 13]
      [.n 119, .n 120],
    .atom (.copy (.n 121) (.n 119)), .atom (.copy (.n 122) (.n 120))]

/-- `pcs_final`'s body but its return. -/
def finalFlat : List Stmt :=
  finalLoads ⧺ finalChecks ⧺ finalMessage ⧺ gcInlineT queryGrind 43 (.n 40) (.n 3) ⧺
    finalQueries ⧺ finalClosing

/-- **`pcs_final`'s body.** -/
def finalBody : List Stmt := finalFlat ⧺ [.ret [.n 121, .n 122]]

/-- **`pcs_final`'s core function is its template.** -/
theorem pcs_final_body : FnIs fn_idx% «pcs_final» (osParams 5) finalBody :=
  ⟨_, find% «pcs_final», rfl, by kernel_rfl⟩

theorem finalFlat_flat : finalFlat.all Whir.Stmt.flat = true := by
  simp only [finalFlat, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, gcInlineT_flat _ _ _ _⟩, rfl⟩, rfl⟩

/-! ## The tables' arms -/

theorem finalFoldsTable_idx :
    ∀ j (hj : j < finalFoldsTable.length), finalFoldsTable[j].1 = j + 1 := by decide

theorem closingTable_idx : ∀ j (hj : j < closingTable.length), closingTable[j].1 = j + 1 := by
  decide

/-- A final polynomial's message is deployed. -/
theorem message_deployed {yr : ℕ} (h1 : 1 ≤ yr) (h5 : yr ≤ 5) : (2 ^ yr, 1) ∈ omDeployed := by
  interval_cases yr <;> simp [omDeployed]

/-- A word read at an offset is a run of one word past the offset. -/
theorem readsAt_one {rd : Reader} {p x : E} {j : ℕ} (h : LoadHolds rd p j x) :
    ReadsAt rd (p * gen ^ j) [x] := by
  intro k hk
  obtain rfl : k = 0 := by simpa using hk
  rw [loadHolds_mul_gen_pow]
  exact h

/-! ## Soundness -/

/-- **The template, soundly**, at a valuation `σ` whose calls are the program's: on a memory image,
from the level's start, the final level's shape, `yrsel` and the tables, the final level runs, its
phase the one the tree's call opens (`ph`, by the call's words), and the body's last two values are
the closing claim and the final polynomial at the closing point. -/
theorem final_holds {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {rd : Reader} {C : CallRel}
    (hle : CallRel.Le C (coreProgram.Rel rd)) {ph : List E → List E → List LeanPcs.Opening}
    (htree : ∀ a r, C fn_idx% «pcs_tree__L0_L5» a r →
      MeaningPcsTreeAt n (levelCount n - 1) rd (ph a r) a r) {σ : Val} {S : KeccakState}
    {st : LevelStart} (himg : GrindImage rd) (hst : LevelStartAt rd (σ (.n 0)) st)
    (hS : PtrOf rd st.fs S) (hshape : LevelShapeAt rd (σ (.n 1)) n (levelCount n - 1))
    (hyr : σ (.n 4) = gen ^ (residualVars n - 1)) (hwt : WinTabs rd (σ (.n 3)))
    (hsplit : SplitTabs rd (σ (.n 3))) (hok : AllOk C rd σ finalFlat) :
    ∃ (d : FinalData), FinalRuns rd n (levelCount n - 1) (σ (.n 2)) S st d (σ (.n 121))
        (σ (.n 122)) ∧
      d.phase = ph (σ (.n 14) :: σ (.n 2) :: σ (.n 3) :: treeShapeArgs n (levelCount n - 1))
        [σ (.n 106), σ (.n 107), σ (.n 108)] := by
  -- the level's numbers
  obtain ⟨hc2, hc6⟩ := levelCount_bounds h16 h32
  set i := levelCount n - 1 with hid
  have hi : i < levelCount n := by omega
  have hi0 : i ≠ 0 := by omega
  obtain ⟨hlast, hy1, hy5⟩ := levelVars_last h16 h32
  rw [← hid] at hlast
  rw [← hlast] at hyr hy1 hy5
  set Y := levelVars n i with hY
  have hrow := levelTables h16 h32 hi
  have hQlt := hrow.queries_lt
  have hGlt := hrow.grind_lt
  have hPlt := hrow.pair_lt
  have hPD := hrow.pairDepth_eq
  have hPC := hrow.pairCap_eq
  have hQ0 := levelQueries_pos h16 h32 hi
  have hfold : levelFold i = pcsFold := by
    have hf := constTables.fold_eq
    rw [hf]
    simp [levelFold, hi0]
  have hpf : pcsFold < 64 := by decide
  have hP1 : 1 ≤ 192 / levelDepth n i := by
    have := pairDepth_pos hPlt
    rwa [show pairDepth (levelPair n i) = levelDepth n i from hPD] at this
  have hS1 : 1 ≤ levelSqueezes n i := by
    rw [levelSqueezes, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hSo : levelSqueezes n i < ordG := by
    have h1 : levelSqueezes n i ≤ levelQueries n i + 192 / levelDepth n i - 1 := Nat.div_le_self _ _
    have h2 : 192 / levelDepth n i ≤ 192 := Nat.div_le_self _ _
    have h3 : levelQueries n i < 2 ^ 9 := hQlt
    have : ordG = 2 ^ 64 - 1 := rfl
    omega
  obtain ⟨κ, hκ8, hκ, L, hrd⟩ := id himg
  -- the segments
  simp only [finalFlat, allOk_append] at hok
  obtain ⟨⟨⟨⟨⟨hL, -⟩, hM⟩, hG⟩, hQ⟩, hC⟩ := hok
  -- the record's start and the shape's counts
  simp only [finalLoads, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds] at hL
  obtain ⟨lFs, lCur, lClaim, lGrind, lSqz, lPair, lQ, lW⟩ := hL
  obtain ⟨tFs, tCur, tClaim, -, -⟩ := id hst
  obtain ⟨sQ, -, -, sSqz, sGrind, sPair, sW, sCap, -⟩ := hshape
  have eFs : σ (.n 5) = st.fs := loadHolds_unique lFs tFs
  have eCur : σ (.n 6) = st.cursor := loadHolds_unique lCur tCur
  have eClaim : σ (.n 7) = st.claim := loadHolds_unique lClaim tClaim
  have eGrind : σ (.n 8) = gen ^ levelFoldGrind n i := loadHolds_unique lGrind sGrind
  have eSqz : σ (.n 9) = gen ^ (levelSqueezes n i - 2) := loadHolds_unique lSqz sSqz
  have ePair : σ (.n 10) = gen ^ levelPair n i := loadHolds_unique lPair sPair
  have eQ : σ (.n 11) = gen ^ levelQueries n i := loadHolds_unique lQ sQ
  -- the fold rounds
  simp only [finalMessage, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds, List.map_cons,
    List.map_nil] at hM
  obtain ⟨cFold, hfd, hmd⟩ := hM
  rw [cFold, word_two_pow hpf] at hfd
  obtain ⟨rs, hrsl, hrsR, as, claim1, S1, hrun, hasR, p1, hp1, hrets1⟩ :=
    foldDispatch_sound hle L hκ hκ8 hrd hfd eGrind hGlt (lt_of_lt_of_le hpf (by decide))
      (by rw [eFs]; exact hS) hwt
  simp only [List.cons.injEq, and_true] at hrets1
  obtain ⟨eP1, eCur1, eClaim1⟩ := hrets1
  have hasl : as.length = pcsFold := by rw [length_foldRun hrun, hrsl]
  -- the final polynomial and the query nonce
  obtain ⟨hk1, hmc⟩ := dispatch_arm hmd hyr (by omega) (by simp [messageArms]; decide)
  simp only [messageArms, List.getElem_map, List.getElem_range] at hmc
  rw [show Y - 1 + 1 = Y by omega] at hmc
  obtain ⟨fold, hfl, hfR, hfO, nn, hnn, p2, hp2, hrets2⟩ :=
    ((opening_message_holds _ (message_deployed hy1 hy5) rd _ _).mp (hle _ _ _ hmc)).sound
      (by rw [eP1]; exact hp1)
  simp only [↓reduceIte, List.cons.injEq, and_true] at hrets2
  obtain ⟨eW0, ePow, eP2, eCur2⟩ := hrets2
  set Q := ((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn with hQd
  have hp2' : StateAt rd p2 Q := hp2
  -- the query grind
  have hgc := (gcInline_sound hκ hκ8 L hrd (b := queryGrind) (by decide) (w := .n 40)
    (tabs := .n 3) hwt (holdsList_of_allOk (gcInlineT_flat _ _ _ _) hG)).1
  have hgok : ((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).GrindOk Whir.queryGrindingBits nn :=
    (grindOk_iff nn).mpr (by rw [ePow] at hgc; exact hgc)
  -- the positions
  simp only [finalQueries, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds, List.map_cons,
    List.map_nil] at hQ
  obtain ⟨cTwo, mSq, hpd, lcap, htc, lLo, cYi, mLo, cY, mHi, aRoot, aeq, lHi, aeq2, hffd⟩ := hQ
  have eSq : σ (.n 103) = gen ^ levelSqueezes n i := by
    rw [mSq, cTwo, word_two_pow (show 2 < 64 by decide), eSqz, ← pow_add,
      Nat.sub_add_cancel (levelSqueezes_two h16 h32 hi)]
  have hlp := positionsDispatch_sound hle L hκ hrd hpd ePair hPlt hS1 hSo hwt eSq
  rw [show pairDepth (levelPair n i) = levelDepth n i from hPD,
    show pairCap (levelPair n i) = levelCapDepth n i from hPC] at hlp
  obtain ⟨hdec, t3, ht3, eP3⟩ := hlp.sound (by rw [eP2]; exact hp2'.ptrOf)
  simp only [List.cons.injEq, and_true] at eP3
  rw [eW0] at hdec
  set qs := sqPositions (levelDepth n i) (sqSample (challengeOf Q) Q) (levelQueries n i) with hqs
  have hqsl : qs.length = levelQueries n i := by simp [qs, sqPositions]
  have hpos := sq_positions (rd := rd) (d := levelDepth n i) (cd := levelCapDepth n i)
    (po := 0) (S := levelSqueezes n i) (Q := levelQueries n i) (w := sqSample (challengeOf Q) Q)
    (queries := σ (.n 14)) (tabs := σ (.n 3)) hP1 rfl
    (fun j hj ↦ by rw [Nat.zero_add]; exact hdec j hj)
  simp only [pow_zero, mul_one] at hpos
  have hposAt : ∀ j (hj : j < qs.length), LoadHolds rd (σ (.n 14)) j (eOfNat qs[j]) := fun j hj ↦ by
    have := (hpos j (by rw [← hqsl]; exact hj)).1
    rwa [List.getD_eq_getElem _ _ hj] at this
  -- the tree, and its root
  have hargsT : [σ (.n 11), σ (.n 105), σ (.n 12)] = treeShapeArgs n i := by
    rw [treeShapeArgs, eQ, loadHolds_unique lcap sCap, loadHolds_unique lW sW]
  set phase := ph (σ (.n 14) :: σ (.n 2) :: σ (.n 3) :: treeShapeArgs n i)
    [σ (.n 106), σ (.n 107), σ (.n 108)] with hphase
  have htc' : C fn_idx% «pcs_tree__L0_L5» (σ (.n 14) :: σ (.n 2) :: σ (.n 3) :: treeShapeArgs n i)
      [σ (.n 106), σ (.n 107), σ (.n 108)] := by rw [← hargsT]; exact htc
  obtain ⟨root, hroot, hopens⟩ := htree _ _ htc' rfl himg hwt hsplit as qs (hasl.trans hfold.symm)
    hasR hqsl fun j hj ↦ by
      have := hpos j (hqsl ▸ hj)
      rwa [List.getD_eq_getElem _ _ hj] at this
  obtain rfl : root = st.root :=
    root_pin hst hroot lLo
      (by rw [← word_y_inv, ← word_y, ← cYi, ← cY, ← mLo, ← mHi, ← aRoot]; exact aeq) lHi aeq2
  have hphl : phase.length = qs.length := by rw [← hopens.index, List.length_map]
  -- every query against the polynomial
  obtain ⟨hk3, hffc⟩ := dispatch_arm hffd hyr (by omega) (by decide)
  simp only [List.getElem_map] at hffc
  have hffM := pcs_final_folds_sound _ (List.getElem_mem _) rd _ _ (hle _ _ _ hffc)
  rw [finalFoldsTable_idx, show Y - 1 + 1 = Y by omega, eQ] at hffM
  have hreq : ∀ k (_ : k < qs.length) (ho : k < phase.length),
      foldRow (specLanes i phase[k].leaf) as = novelEval fold (subspaceAt Y (K.ofBits qs[k])) := by
    intro k hk ho
    have hv : LoadHolds rd (σ (.n 14)) (qFold + k)
        (foldRow (lanesOf (if i = 0 then 1 else 0) phase[k].leaf) as) := hopens.fold k ho
    rw [lanesOf_base i] at hv
    exact final_check hy1 hy5 hQ0 (lt_of_lt_of_le hQlt (by decide)) hffM hfl hfO
      (by rw [← hqsl]; exact hk) (hposAt k hk) hv
  -- the closing rounds and the polynomial at their challenges
  simp only [finalClosing, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds, List.map_cons,
    List.map_nil] at hC
  obtain ⟨cTail, mTail, hcd, cpClaim, cpRes⟩ := hC
  set F3 : Fs := ((⟨Q, []⟩ : Fs).squeezeN (levelSqueezes n i - 1)).2 with hF3
  obtain ⟨hk4, hcc⟩ := dispatch_arm hcd hyr (by omega) (by decide)
  simp only [List.getElem_map] at hcc
  have hcM := pcs_closing_sound _ (List.getElem_mem _) rd (S := F3.state)
    (by rw [eP3]; exact ht3) (hle _ _ _ hcc)
  rw [closingTable_idx, show Y - 1 + 1 = Y by omega] at hcM
  obtain ⟨crounds, hcl, hcR, tail, claimF, S2, hclose, htailR, m, hml, hmR, hrets3⟩ := hcM
  simp only [List.cons.injEq, and_true] at hrets3
  obtain ⟨eClaimF, eRes⟩ := hrets3
  have htl : tail.length = Y := by rw [length_foldRun hclose, hcl]
  have eTail : σ (.n 118) = σ (.n 2) * gen ^ as.length := by
    rw [mTail, cTail, word_two_pow hpf, hasl]
  obtain rfl : fold = m := readsAt_unique hfO hmR (by rw [hfl, hml])
  -- the run
  rw [eClaim1] at hclose
  refine ⟨⟨foldWords (levelFoldGrind n i) rs ++ (fold ++ [nn] ++ foldWords 0 crounds), as, tail,
    phase⟩, ⟨?_, ?_, hopens.agrees, ⟨by rw [hasl, hfold], htl⟩, ?_⟩, rfl⟩
  · -- the stream
    have hcur1 : σ (.n 37) = st.cursor * gen ^ (foldWords (levelFoldGrind n i) rs).length := by
      rw [eCur1, eCur, length_foldWords, hrsl]
    have hcur2 : σ (.n 42) = σ (.n 37) * gen ^ (fold ++ [nn]).length := by
      rw [eCur2, List.length_append, hfl]
      rfl
    refine readsAt_append.mpr ⟨by rw [← eCur]; exact hrsR, readsAt_append.mpr
      ⟨readsAt_append.mpr ⟨by rw [← hcur1]; exact hfR, ?_⟩, by rw [← hcur1, ← hcur2]; exact hcR⟩⟩
    rw [← hcur1, hfl]
    exact readsAt_one (hnn rfl)
  · -- the challenges
    exact readsAt_append.mpr ⟨hasR, by rw [← eTail]; exact htailR⟩
  · -- the Spec's final level
    intro ws roots hlen hroots
    have hmu : Y = n - (ws.alphas ++ as).length := by
      rw [List.length_append, hasl, ← hfold]
      omega
    have hr := finalStep_runs n (levelFold 0) i (levelAt n i) ws (rounds := rs)
      (by rw [hrsl]; exact hfold.symm) hrun roots hroots hmu fold hfl nn hP1 hQ0 hgok qs rfl F3 rfl
      phase hphl hopens.openPhase hreq hcl hclose
    refine ⟨_, _, hr, by rw [cpRes, eRes], rfl, rfl, ?_⟩
    show claimF + (ws.claim - σ (.n 7)) * as.prod * tail.prod - σ (.n 121) = _
    rw [cpClaim, eClaimF, eClaim, List.prod_append]
    ring

/-! ## The call -/

/-- The final level's tree is a later level's. -/
theorem treeFn_last {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    treeFn (levelCount n - 1) = fn_idx% «pcs_tree__L0_L5» := by
  have := (levelCount_bounds h16 h32).1
  rw [treeFn, ite_eq_right (by omega)]

/-- **The phase of the final level**, off the frames: `pcsLevelOf`'s at the last level, from the
call `pcs_final(lv, ls, pt, tabs, yrsel)` that returned `claim` and `residual`, and its tree's. -/
noncomputable def finalPhaseOf (rd : Reader) (V : FrameMap) (n : ℕ)
    (lv ls pt tabs claim residual : E) : List LeanPcs.Opening :=
  let σl := V (fn_idx% «pcs_final») [lv, ls, pt, tabs, gen ^ (residualVars n - 1)]
    [claim, residual]
  let queries := σl (.n (val% «pcs_final» "queries"))
  pcsPhaseOf rd V n (levelCount n - 1)
    (V (treeFn (levelCount n - 1))
      (queries :: pt :: tabs :: treeShapeArgs n (levelCount n - 1))
      [σl (.n (val% «pcs_final» "r0")), σl (.n (val% «pcs_final» "r1")),
        σl (.n (val% «pcs_final» "r2"))])
    queries tabs

/-- **`pcs_final` is sound, on the frames**: under a call relation `C` that unfolds at the frame
map `V`, for `2^n` words, `16 ≤ n ≤ 32`, on a memory image, from the level's start, the final
level's shape, `yrsel = g^(the final polynomial's variables - 1)` and the tables, a call returns
the closing claim and the final polynomial at the closing point, and the final level runs
(`FinalRuns`), its phase the one the witness reads off the frames. -/
theorem pcs_final_soundW {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {rd : Reader} {C : CallRel}
    {V : FrameMap} (hU : UnfoldsV rd C V) (hle : CallRel.Le C (coreProgram.Rel rd))
    (htree : TreeSoundW rd C V n (levelCount n - 1)) {lv ls pt tabs yrsel : E} {rets : List E}
    (hc : C fn_idx% «pcs_final» [lv, ls, pt, tabs, yrsel] rets) :
    ∀ (S : KeccakState) (st : LevelStart), GrindImage rd → LevelStartAt rd lv st →
      PtrOf rd st.fs S → LevelShapeAt rd ls n (levelCount n - 1) →
      yrsel = gen ^ (residualVars n - 1) → WinTabs rd tabs → SplitTabs rd tabs →
      ∃ (d : FinalData) (claim residual : E), rets = [claim, residual] ∧
        FinalRuns rd n (levelCount n - 1) pt S st d claim residual ∧
        d.phase = finalPhaseOf rd V n lv ls pt tabs claim residual := by
  obtain ⟨fn, hfind, hps, hbody⟩ := pcs_final_body
  obtain ⟨fn', hfind', hargs, hb⟩ := hU _ _ _ hc
  obtain rfl : fn' = fn := Option.some.inj (hfind'.symm.trans hfind)
  obtain ⟨e0, e1, e2, e3, e4⟩ :
      V (fn_idx% «pcs_final») [lv, ls, pt, tabs, yrsel] rets (.n 0) = lv ∧
      V (fn_idx% «pcs_final») [lv, ls, pt, tabs, yrsel] rets (.n 1) = ls ∧
      V (fn_idx% «pcs_final») [lv, ls, pt, tabs, yrsel] rets (.n 2) = pt ∧
      V (fn_idx% «pcs_final») [lv, ls, pt, tabs, yrsel] rets (.n 3) = tabs ∧
      V (fn_idx% «pcs_final») [lv, ls, pt, tabs, yrsel] rets (.n 4) = yrsel := by
    simpa [hps, osParams, List.range_succ] using hargs
  rw [hbody, finalBody, holdsList_flat_ret _ finalFlat_flat] at hb
  obtain ⟨hok, hret⟩ := hb
  intro S st himg hst hS hshape hyr hwt hsplit
  obtain ⟨d, hd, hph⟩ := final_holds h16 h32 hle
    (ph := fun a r ↦ pcsPhaseOf rd V n (levelCount n - 1) (V (treeFn (levelCount n - 1)) a r)
      (a.getD 0 0) (a.getD 2 0))
    (fun a r hc ↦ htree a r (by rw [treeFn_last h16 h32]; exact hc)) himg
    (by rw [e0]; exact hst) hS (by rw [e1]; exact hshape) (by rw [e4]; exact hyr)
    (by rw [e3]; exact hwt) (by rw [e3]; exact hsplit) hok
  rw [e2] at hd
  refine ⟨d, _, _, hret.symm, hd, ?_⟩
  subst hyr
  rw [hph, e2, e3, finalPhaseOf]
  simp only [List.map_cons, List.map_nil] at hret
  rw [hret]
  rfl

end
end LeanVM.Guest.B1.Pcs
