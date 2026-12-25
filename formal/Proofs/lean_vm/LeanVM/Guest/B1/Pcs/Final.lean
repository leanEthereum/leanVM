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

* `FinalV`: the body's values by name (`scripts/val-names/names.tsv`).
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

/-! ## The values -/

namespace FinalV

/-- The parameters: the record, the shape, the point's buffer, the tables and the selector of the
final polynomial's variables. -/
abbrev lv : ℕ := val% «pcs_final» "lv"
abbrev ls : ℕ := val% «pcs_final» "ls"
abbrev pt : ℕ := val% «pcs_final» "pt"
abbrev tabs : ℕ := val% «pcs_final» "tabs"
abbrev yrsel : ℕ := val% «pcs_final» "yrsel"

/-- The record's sponge, cursor and claim; the shape's grind selector, squeezes less two, pair and
queries' count, and its windows' selector; the final polynomial's buffer and the queries'. -/
abbrev fs0 : ℕ := val% «pcs_final» "fs0@1"
abbrev cur : ℕ := val% «pcs_final» "cursor@1"
abbrev claim : ℕ := val% «pcs_final» "claim@1"
abbrev grind : ℕ := val% «pcs_final» "grind_g"
abbrev stored : ℕ := val% «pcs_final» "stored"
abbrev pair : ℕ := val% «pcs_final» "pair"
abbrev nq : ℕ := val% «pcs_final» "n_g"
abbrev wsel : ℕ := val% «pcs_final» "wsel"
abbrev fmsg : ℕ := val% «pcs_final» "final_msg"
abbrev queries : ℕ := val% «pcs_final» "queries"

/-- The first value of each range check: of the grind selector, the final polynomial's selector,
the pair, the stored squeezes and the queries' count. -/
abbrev rcGrind : ℕ := val% «pcs_final» "grind_g.rc"
abbrev rcYrsel : ℕ := val% «pcs_final» "yrsel.rc"
abbrev rcPair : ℕ := val% «pcs_final» "pair.rc"
abbrev rcStored : ℕ := val% «pcs_final» "stored.rc"
abbrev rcNq : ℕ := val% «pcs_final» "n_g.rc"

/-- `g^PCS_FOLD`, and what the fold rounds return: the sponge's pointer, the cursor and the claim;
what the message returns: the nonce's challenge, its proof-of-work lane, the sponge's pointer and
the cursor; the inline grind's first value. -/
abbrev foldG : ℕ := val% «pcs_final» "folds_g"
abbrev p1 : ℕ := val% «pcs_final» "fs0@2"
abbrev cur1 : ℕ := val% «pcs_final» "cursor@2"
abbrev claim1 : ℕ := val% «pcs_final» "claim@2"
abbrev word0 : ℕ := val% «pcs_final» "word0"
abbrev pow0 : ℕ := val% «pcs_final» "pow0"
abbrev p2 : ℕ := val% «pcs_final» "fs0@3"
abbrev cur2 : ℕ := val% «pcs_final» "cursor@3"
abbrev grind0 : ℕ := val% «pcs_final» "grind[0]"

/-- `g^2`, the squeezes' count and the pointer the positions return; the cap's selector and the
tree's root; the record's root's low cell with its pin's terms, and its high cell; what the
queries' checks return. -/
abbrev sqzTwo : ℕ := val% «pcs_final» "sqz_two"
abbrev sqzG : ℕ := val% «pcs_final» "sqz_g"
abbrev p3 : ℕ := val% «pcs_final» "fs0@4"
abbrev capsel : ℕ := val% «pcs_final» "capsel"
abbrev r0 : ℕ := val% «pcs_final» "r0"
abbrev r1 : ℕ := val% «pcs_final» "r1"
abbrev r2 : ℕ := val% «pcs_final» "r2"
abbrev pinLo : ℕ := val% «pcs_final» "pin_lo"
abbrev yInv : ℕ := val% «pcs_final» "y_inv"
abbrev r0y : ℕ := val% «pcs_final» "r0y"
abbrev y : ℕ := val% «pcs_final» "y"
abbrev r1y : ℕ := val% «pcs_final» "r1y"
abbrev pinSum : ℕ := val% «pcs_final» "pin_sum"
abbrev pinHi : ℕ := val% «pcs_final» "pin_hi"
abbrev checked : ℕ := val% «pcs_final» "checked"

/-- `g^PCS_FOLD` and the closing point's pointer; the closing claim and the final polynomial at the
closing point; the two returned words. -/
abbrev tailG : ℕ := val% «pcs_final» "tail_g"
abbrev tail : ℕ := val% «pcs_final» "tail"
abbrev claimF : ℕ := val% «pcs_final» "claim@3"
abbrev res : ℕ := val% «pcs_final» "yr_at_tail"
abbrev retClaim : ℕ := val% «pcs_final» "ret0"
abbrev retRes : ℕ := val% «pcs_final» "ret1"

end FinalV

/-! ## The template -/

/-- **The level's start** from its record `lv`, the sponge's pointer, the cursor and the claim, and
its counts from its shape `ls`, the squeezes as the record stores them, less two. -/
def finalLoads : List Stmt :=
  [.atom (.load (.n FinalV.fs0) (.n FinalV.lv) lvFs),
    .atom (.load (.n FinalV.cur) (.n FinalV.lv) lvCursor),
    .atom (.load (.n FinalV.claim) (.n FinalV.lv) lvClaim),
    .atom (.load (.n FinalV.grind) (.n FinalV.ls) lsGrind),
    .atom (.load (.n FinalV.stored) (.n FinalV.ls) lsSqz),
    .atom (.load (.n FinalV.pair) (.n FinalV.ls) lsPair),
    .atom (.load (.n FinalV.nq) (.n FinalV.ls) lsQ),
    .atom (.load (.n FinalV.wsel) (.n FinalV.ls) lsW)]

/-- The final polynomial's buffer and the queries', and the range checks of what the level
dispatches on and of the counts it passes on. -/
def finalChecks : List Stmt :=
  [.atom (.hint (.alloc (.n FinalV.fmsg) (2 ^ pcsYrCap))),
    .atom (.hint (.alloc (.n FinalV.queries) (4 * guest_const% LIG_POS_CAP)))] ⧺
  rcT FinalV.grind FinalV.rcGrind pcsGrindArms ⧺ rcT FinalV.yrsel FinalV.rcYrsel pcsYrCap ⧺
  rcT FinalV.pair FinalV.rcPair pcsPairs ⧺
  rcT FinalV.stored FinalV.rcStored (guest_const% PCS_SQZ_CAP - 2) ⧺
  rcT FinalV.nq FinalV.rcNq (2 ^ pcsQBits)

/-- **The fold rounds and the final polynomial's message**: the rounds return the sponge's pointer,
the cursor and the claim; the message returns the nonce's challenge, its proof-of-work lane, its
sponge's pointer and the cursor. -/
def finalMessage : List Stmt :=
  [.atom (.const (.n FinalV.foldG) (word (2 ^ pcsFold) 0)),
    .dispatch (.n FinalV.grind) foldArms
      [.n FinalV.fs0, .n FinalV.cur, .n FinalV.claim, .n FinalV.pt, .n FinalV.tabs, .n FinalV.foldG]
      [.n FinalV.p1, .n FinalV.cur1, .n FinalV.claim1],
    .dispatch (.n FinalV.yrsel) messageArms [.n FinalV.p1, .n FinalV.cur1, .n FinalV.fmsg]
      [.n FinalV.word0, .n FinalV.pow0, .n FinalV.p2, .n FinalV.cur2]]

/-- **The queries**: the squeezes' count, the stored one times `g^2`; the positions, which return
their sponge's pointer; the tree's root, pinned to the record's; and every query checked against
the polynomial. -/
def finalQueries : List Stmt :=
  [.atom (.const (.n FinalV.sqzTwo) (word (2 ^ 2) 0)),
    .atom (.mul (.n FinalV.sqzG) (.n FinalV.stored) (.n FinalV.sqzTwo)),
    .dispatch (.n FinalV.pair) positionsArms
      [.n FinalV.word0, .n FinalV.p2, .n FinalV.queries, .n FinalV.tabs, .n FinalV.sqzG]
      [.n FinalV.p3],
    .atom (.load (.n FinalV.capsel) (.n FinalV.ls) lsCap),
    .call fn_idx% «pcs_tree__L0_L5»
      [.n FinalV.queries, .n FinalV.pt, .n FinalV.tabs, .n FinalV.nq, .n FinalV.capsel,
        .n FinalV.wsel]
      [.n FinalV.r0, .n FinalV.r1, .n FinalV.r2],
    .atom (.load (.n FinalV.pinLo) (.n FinalV.lv) lvRootLo),
    .atom (.const (.n FinalV.yInv) (word 1 0 1)),
    .atom (.mul (.n FinalV.r0y) (.n FinalV.r0) (.n FinalV.yInv)),
    .atom (.const (.n FinalV.y) (word 0 1)),
    .atom (.mul (.n FinalV.r1y) (.n FinalV.r1) (.n FinalV.y)),
    .atom (.add (.n FinalV.pinSum) (.n FinalV.r0y) (.n FinalV.r1y)),
    .atom (.assertEq (.n FinalV.pinLo) (.n FinalV.pinSum)),
    .atom (.load (.n FinalV.pinHi) (.n FinalV.lv) lvRootHi),
    .atom (.assertEq (.n FinalV.pinHi) (.n FinalV.r2)),
    .dispatch (.n FinalV.yrsel) (finalFoldsTable.map (·.2.1))
      [.n FinalV.queries, .n FinalV.fmsg, .n FinalV.nq] [.n FinalV.checked]]

/-- **The closing**: the closing rounds from the positions' sponge, their challenges after the
level's in `pt`, and the polynomial at them: the closing claim and the polynomial's value. -/
def finalClosing : List Stmt :=
  [.atom (.const (.n FinalV.tailG) (word (2 ^ pcsFold) 0)),
    .atom (.mul (.n FinalV.tail) (.n FinalV.pt) (.n FinalV.tailG)),
    .dispatch (.n FinalV.yrsel) (closingTable.map (·.2))
      [.n FinalV.p3, .n FinalV.cur2, .n FinalV.claim1, .n FinalV.tail, .n FinalV.fmsg]
      [.n FinalV.claimF, .n FinalV.res],
    .atom (.copy (.n FinalV.retClaim) (.n FinalV.claimF)),
    .atom (.copy (.n FinalV.retRes) (.n FinalV.res))]

/-- `pcs_final`'s body but its return. -/
def finalFlat : List Stmt :=
  finalLoads ⧺ finalChecks ⧺ finalMessage ⧺
    gcInlineT queryGrind FinalV.grind0 (.n FinalV.pow0) (.n FinalV.tabs) ⧺
    finalQueries ⧺ finalClosing

/-- **`pcs_final`'s body.** -/
def finalBody : List Stmt := finalFlat ⧺ [.ret [.n FinalV.retClaim, .n FinalV.retRes]]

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
    {st : LevelStart} (himg : GrindImage rd) (hst : LevelStartAt rd (σ (.n FinalV.lv)) st)
    (hS : PtrOf rd st.fs S) (hshape : LevelShapeAt rd (σ (.n FinalV.ls)) n (levelCount n - 1))
    (hyr : σ (.n FinalV.yrsel) = gen ^ (residualVars n - 1)) (hwt : WinTabs rd (σ (.n FinalV.tabs)))
    (hsplit : SplitTabs rd (σ (.n FinalV.tabs))) (hok : AllOk C rd σ finalFlat) :
    ∃ (d : FinalData), FinalRuns rd n (levelCount n - 1) (σ (.n FinalV.pt)) S st d
        (σ (.n FinalV.retClaim)) (σ (.n FinalV.retRes)) ∧
      d.phase = ph (σ (.n FinalV.queries) :: σ (.n FinalV.pt) :: σ (.n FinalV.tabs) ::
          treeShapeArgs n (levelCount n - 1))
        [σ (.n FinalV.r0), σ (.n FinalV.r1), σ (.n FinalV.r2)] := by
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
  have eFs : σ (.n FinalV.fs0) = st.fs := loadHolds_unique lFs tFs
  have eCur : σ (.n FinalV.cur) = st.cursor := loadHolds_unique lCur tCur
  have eClaim : σ (.n FinalV.claim) = st.claim := loadHolds_unique lClaim tClaim
  have eGrind : σ (.n FinalV.grind) = gen ^ levelFoldGrind n i := loadHolds_unique lGrind sGrind
  have eSqz : σ (.n FinalV.stored) = gen ^ (levelSqueezes n i - 2) := loadHolds_unique lSqz sSqz
  have ePair : σ (.n FinalV.pair) = gen ^ levelPair n i := loadHolds_unique lPair sPair
  have eQ : σ (.n FinalV.nq) = gen ^ levelQueries n i := loadHolds_unique lQ sQ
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
  have hgc := (gcInline_sound hκ hκ8 L hrd (b := queryGrind) (by decide) (w := .n FinalV.pow0)
    (tabs := .n FinalV.tabs) hwt (holdsList_of_allOk (gcInlineT_flat _ _ _ _) hG)).1
  have hgok : ((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).GrindOk Whir.queryGrindingBits nn :=
    (grindOk_iff nn).mpr (by rw [ePow] at hgc; exact hgc)
  -- the positions
  simp only [finalQueries, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds, List.map_cons,
    List.map_nil] at hQ
  obtain ⟨cTwo, mSq, hpd, lcap, htc, lLo, cYi, mLo, cY, mHi, aRoot, aeq, lHi, aeq2, hffd⟩ := hQ
  have eSq : σ (.n FinalV.sqzG) = gen ^ levelSqueezes n i := by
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
    (queries := σ (.n FinalV.queries)) (tabs := σ (.n FinalV.tabs)) hP1 rfl
    (fun j hj ↦ by rw [Nat.zero_add]; exact hdec j hj)
  simp only [pow_zero, mul_one] at hpos
  have hposAt : ∀ j (hj : j < qs.length), LoadHolds rd (σ (.n FinalV.queries)) j (eOfNat qs[j]) :=
      fun j hj ↦ by
    have := (hpos j (by rw [← hqsl]; exact hj)).1
    rwa [List.getD_eq_getElem _ _ hj] at this
  -- the tree, and its root
  have hargsT : [σ (.n FinalV.nq), σ (.n FinalV.capsel), σ (.n FinalV.wsel)] =
      treeShapeArgs n i := by
    rw [treeShapeArgs, eQ, loadHolds_unique lcap sCap, loadHolds_unique lW sW]
  set phase := ph (σ (.n FinalV.queries) :: σ (.n FinalV.pt) :: σ (.n FinalV.tabs) ::
    treeShapeArgs n i) [σ (.n FinalV.r0), σ (.n FinalV.r1), σ (.n FinalV.r2)] with hphase
  have htc' : C fn_idx% «pcs_tree__L0_L5» (σ (.n FinalV.queries) :: σ (.n FinalV.pt) ::
      σ (.n FinalV.tabs) :: treeShapeArgs n i)
      [σ (.n FinalV.r0), σ (.n FinalV.r1), σ (.n FinalV.r2)] := by
    rw [← hargsT]
    exact htc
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
    have hv : LoadHolds rd (σ (.n FinalV.queries)) (qFold + k)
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
  have eTail : σ (.n FinalV.tail) = σ (.n FinalV.pt) * gen ^ as.length := by
    rw [mTail, cTail, word_two_pow hpf, hasl]
  obtain rfl : fold = m := readsAt_unique hfO hmR (by rw [hfl, hml])
  -- the run
  rw [eClaim1] at hclose
  refine ⟨⟨foldWords (levelFoldGrind n i) rs ++ (fold ++ [nn] ++ foldWords 0 crounds), as, tail,
    phase⟩, ⟨?_, ?_, hopens.agrees, ⟨by rw [hasl, hfold], htl⟩, ?_⟩, rfl⟩
  · -- the stream
    have hcur1 : σ (.n FinalV.cur1) =
        st.cursor * gen ^ (foldWords (levelFoldGrind n i) rs).length := by
      rw [eCur1, eCur, length_foldWords, hrsl]
    have hcur2 : σ (.n FinalV.cur2) = σ (.n FinalV.cur1) * gen ^ (fold ++ [nn]).length := by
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
    show claimF + (ws.claim - σ (.n FinalV.claim)) * as.prod * tail.prod -
      σ (.n FinalV.retClaim) = _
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
  let queries := σl (.n FinalV.queries)
  pcsPhaseOf rd V n (levelCount n - 1)
    (V (treeFn (levelCount n - 1))
      (queries :: pt :: tabs :: treeShapeArgs n (levelCount n - 1))
      [σl (.n FinalV.r0), σl (.n FinalV.r1), σl (.n FinalV.r2)])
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
      V (fn_idx% «pcs_final») [lv, ls, pt, tabs, yrsel] rets (.n FinalV.lv) = lv ∧
      V (fn_idx% «pcs_final») [lv, ls, pt, tabs, yrsel] rets (.n FinalV.ls) = ls ∧
      V (fn_idx% «pcs_final») [lv, ls, pt, tabs, yrsel] rets (.n FinalV.pt) = pt ∧
      V (fn_idx% «pcs_final») [lv, ls, pt, tabs, yrsel] rets (.n FinalV.tabs) = tabs ∧
      V (fn_idx% «pcs_final») [lv, ls, pt, tabs, yrsel] rets (.n FinalV.yrsel) = yrsel := by
    simpa [hps, osParams, List.range_succ, FinalV.lv, FinalV.ls, FinalV.pt, FinalV.tabs,
      FinalV.yrsel] using hargs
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
