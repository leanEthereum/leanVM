/-
  LeanVM.Guest.B1.Pcs.FinalPlaced

  `pcs_final` is complete, placed: its node at its honest valuation, from its six callees.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalKids
public import LeanVM.Guest.B1.Pcs.FinalVal
public import LeanVM.Guest.B1.KeccakGkr.FlatGRBE
public import LeanVM.Guest.B1.Pcs.FlatExact
public import LeanVM.Guest.B1.Pcs.LevelAt
public import LeanVM.Guest.B1.Place.ArmLay
public import LeanVM.Guest.B1.Place.ArmKidsMem
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Common.Find

/-!
# `pcs_final`, placed

`completeAt_flatGRBK` composes `pcs_final` from its six callees at its honest valuation
`finalVal rd (finalW …)`: its two buffers hold the final polynomial and the query records, and a
callee reads the caller's words, the buffers and the runs earlier callees returned.

* `finalLoadOk`, `finalFlat_loads`, `final_loadsAt`: every load of the body is through the record,
  the shape or the inlined grind's table reads, and lies in the caller's words.
* `final_exact`: the body's events are exact at the honest valuation.
* `finalFlat_disp`, `finalFlat_callsAt`: the body dispatches on its three selectors and sets up six
  frames.
* `finalBuf_runs`, `finalCaller_runs`: the runs inside the query records' buffer (the level's,
  `levelQueriesW_subs`) and inside the caller's stream and point.
* `finalFoldL` to `finalClosingL`, with their `_sub` lemmas: each callee's words, inside the
  caller's, the buffers and a run an earlier callee returned.
* `finalKidsG`, `finalKids_complete`, `finalOuts`, `finalKids_reads`, `finalKids_calls`: the six
  callees, complete at the frame pointer; what they return; the memory that holds what they read;
  the frames that match them.
* **`final_hnode`**: `pcs_final` is complete at the frame pointer by its node at the honest
  valuation, its callees' trees of `FinalKidT`, within the words of `finalShp`.
* **`pcs_final_placed_of_tree`**: `PcsFinalPlaced H n`, from the tree's placed statement.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_limb ptr_add)
open LeanVM.Guest.B1.Whir (osParams queryGrind dqwName)
open LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## The loads -/

/-- A load of `pcs_final`'s body, by its pointer's value and its offset: through the record's
start, the shape (the queries' count, the five cells from the squeezes'), or a table read of the
inlined grind. -/
def finalLoadOk (q : V × ℕ) : Bool :=
  (decide (q.1 = .n 0) && decide (q.2 < 5)) ||
  (decide (q.1 = .n 1) && (decide (q.2 = lsQ) || decide (lsSqz ≤ q.2 ∧ q.2 < lsSqz + 5))) ||
  gcLoadOk queryGrind 43 q

/-- Every load of the body is one of `finalLoadOk`. -/
theorem finalFlat_loads : (finalFlat.filterMap Stmt.loadS).all finalLoadOk = true := rfl

/-- **The body's loads lie in the caller's words**, at a valuation whose pointers are the honest
ones: the record's start, the shape's two entries or the exponent table. -/
theorem final_loadsAt {rd : Reader} {σ : Val} {lvE lsE sqE : ℕ} {w : E} {L : Layout}
    {wlv w1 w5 : List E} (hlv : (lvE, wlv) ∈ L) (hlvl : wlv.length = 5) (hlsq : (lsE + lsQ, w1) ∈ L)
    (h1l : w1.length = 1) (hls : (lsE + lsSqz, w5) ∈ L) (h5l : w5.length = 5)
    (hsq : (sqE, expTabAllWords) ∈ L) (s0 : σ (.n 0) = ptr lvE) (s1 : σ (.n 1) = ptr lsE)
    (G : ∀ j, 2 ≤ j → j < gcLen queryGrind →
      σ (.n (43 + j - 2)) = gcVals rd queryGrind w (ptr sqE * gen ^ winTabAt) j) {q : V × ℕ}
    (hq : finalLoadOk q = true) :
    ∃ j, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex j ∧ RegionL L j := by
  obtain ⟨v, off⟩ := q
  simp only [finalLoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with (⟨rfl, h⟩ | ⟨rfl, h⟩) | h
  · exact ⟨lvE + off, by
      show (σ (.n 0)).limb 0 * addressOfIndex off = _
      rw [s0]
      exact ptr_limb _ off, ⟨_, hlv, Nat.le_add_right _ _, by
        show lvE + off < lvE + wlv.length
        omega⟩⟩
  · refine ⟨lsE + off, by
      show (σ (.n 1)).limb 0 * addressOfIndex off = _
      rw [s1]
      exact ptr_limb _ off, ?_⟩
    rcases h with rfl | h
    · exact ⟨_, hlsq, le_rfl, by
        show lsE + lsQ < lsE + lsQ + w1.length
        omega⟩
    · exact ⟨_, hls, by
        show lsE + lsSqz ≤ lsE + off
        omega, by
        show lsE + off < lsE + lsSqz + w5.length
        omega⟩
  · exact gc_loadAt (by decide) hsq G h

/-! ## Exactness -/

/-- The body before the inlined grind. -/
def finalPreA : List Stmt := finalLoads ⧺ finalChecks ⧺ finalMessage

/-- The body after the inlined grind, before its `ret`. -/
def finalPreB : List Stmt := finalQueries ⧺ finalClosing

/-- The body before its `ret` around its inlined grind. -/
theorem finalFlat_split :
    finalFlat = finalPreA ++ (gcInlineT queryGrind 43 (.n 40) (.n 3) ++ finalPreB) := rfl

theorem finalPreA_noWin : finalPreA.all noWinS = true := rfl

theorem finalPreB_noWin : finalPreB.all noWinS = true := rfl

/-- **`pcs_final`'s events are exact at a valuation under which its body holds**, with the inlined
grind's honest values on its own. -/
theorem final_exact {C : CallRel} {rd rd0 : Reader} {σ : Val} (hdo : ∀ s ∈ finalFlat, DispOk σ s)
    {kret : List E → Prop} (hh : Stmt.HoldsList C rd σ finalBody False kret)
    (hv : ∀ k, 2 ≤ k → k < gcLen queryGrind →
      σ (.n (43 + k - 2)) = gcVals rd0 queryGrind (σ (.n 40)) (σ (.n 3)) k) :
    ∀ e ∈ finalFlat.flatMap (flEvs σ), e.Exact rd σ := by
  obtain ⟨fn, hfind, -, hbody⟩ := pcs_final_body
  exact flat_exact_gc hfind (show fn.body = finalFlat ⧺ [.ret [.n 111, .n 112]] from hbody)
    finalFlat_cflat (by rw [hbody]; exact finalBody_pins) (by decide) finalFlat_split
    finalPreA_noWin finalPreB_noWin hdo (by rw [hbody]; exact hh) hv

/-! ## The dispatches -/

/-- The body dispatches on the grind's bits, the final polynomial's selector and the pair. -/
theorem finalFlat_disp :
    finalFlat.all (dispIn [(.n 8, pcsGrindArms), (.n 4, pcsYrCap), (.n 10, pcsPairs)]) = true :=
  rfl

/-- The six frames the body sets up. -/
theorem finalFlat_callsAt (σ : Val) :
    flatCalls finalFlat σ =
      [⟨foldArms.getD (logG (σ (.n 8))) 0, [.n 5, .n 6, .n 7, .n 2, .n 3, .n 35],
          [.n 36, .n 37, .n 38], true⟩,
        ⟨messageArms.getD (logG (σ (.n 4))) 0, [.n 36, .n 37, .n 13],
          [.n 39, .n 40, .n 41, .n 42], true⟩,
        ⟨positionsArms.getD (logG (σ (.n 10))) 0, [.n 39, .n 41, .n 14, .n 3, .n 93], [.n 94],
          true⟩,
        ⟨fn_idx% «pcs_tree__L0_L5», [.n 14, .n 2, .n 3, .n 11, .n 95, .n 12],
          [.n 96, .n 97, .n 98], true⟩,
        ⟨(finalFoldsTable.map (·.2.1)).getD (logG (σ (.n 4))) 0, [.n 14, .n 13, .n 11],
          [.n 106], true⟩,
        ⟨(closingTable.map (·.2)).getD (logG (σ (.n 4))) 0,
          [.n 94, .n 42, .n 38, .n 108, .n 13], [.n 109, .n 110], true⟩] :=
  rfl

/-- `pcs_final` is not a loop. -/
theorem final_not_loop : coreProgram.loop fn_idx% «pcs_final» = false := by decide +kernel

/-! ## The addresses -/

/-- The stream's cursor after the fold rounds' words. -/
def finalCur1 (n curE : ℕ) : ℕ :=
  curE + roundLen (levelFoldGrind n (levelCount n - 1)) * pcsFold

/-- The stream's cursor after the final polynomial and the query nonce. -/
def finalCur2 (n curE : ℕ) : ℕ := finalCur1 n curE + (2 ^ residualVars n + 1)

/-- The final polynomial's buffer, `pcs_final` entered at `fp`. -/
def finalMsgAt (fp : ℕ) : ℕ := fp + LeanVM.Guest.Deployed.fs fn_idx% «pcs_final»

/-- The query records' buffer. -/
def finalQueriesAt (fp : ℕ) : ℕ := finalMsgAt fp + 2 ^ pcsYrCap

/-- The final level's numbers: its index, its queries within its squeezes' positions, a position
a squeeze at least, two squeezes at least. -/
theorem final_numbers {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    levelCount n - 1 < levelCount n ∧
      levelQueries n (levelCount n - 1) ≤
        levelSqueezes n (levelCount n - 1) * (192 / levelDepth n (levelCount n - 1)) ∧
      1 ≤ 192 / levelDepth n (levelCount n - 1) ∧ 2 ≤ levelSqueezes n (levelCount n - 1) := by
  obtain ⟨hc2, -⟩ := levelCount_bounds h16 h32
  have hi : levelCount n - 1 < levelCount n := by omega
  have hrow := levelTables h16 h32 hi
  have hPlt := hrow.pair_lt
  have hPD := hrow.pairDepth_eq
  have hc := finalFoldsOk h16 h32
  simp only [finalFoldsOkG, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hi, hc.1.1, hPD ▸ pairDepth_pos hPlt, levelSqueezes_two h16 h32 hi⟩

/-! ## The callees' words -/

/-- The fold rounds' words: the sponge, the rounds' words in the stream, the level's challenges and
the tables. -/
def finalFoldL (H : FinalHonest) (n fsE curE ptE sqE : ℕ) : Layout :=
  [(fsE, cellsList H.S), (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds),
    (ptE, H.alphas), (sqE, expTabAllWords)]

/-- The message's words: the sponge after the fold rounds at `a0`, the polynomial and the nonce in
the stream, the polynomial's buffer. -/
def finalMsgL (H : FinalHonest) (a0 cur1E fmsgE : ℕ) : Layout :=
  [(a0, cellsList H.S1), (cur1E, H.fold ++ [H.nn]), (fmsgE, H.fold)]

/-- The positions' words: the query nonce's permutation at `a1`, the positions and the windows'
pointers in the records, the tables. -/
def finalPosL (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) (loop : FnId) (a1 qE sqE p : ℕ) :
    Layout :=
  [(a1, cellsList H.Q), (qE, finalPosW H n),
    (qE + qWins, levelWinPtrs cert n (levelCount n - 1) loop p),
    (sqE, expTabAllWords)]

/-- The tree's words, the positions' arm entered at `p2`. -/
def finalTreeL (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) (loop : FnId) (sqE ptE qE p2 : ℕ) :
    Layout :=
  [(sqE, expTabAllWords), (ptE, H.alphas),
    (qE + qWins, (List.range (levelQueries n (levelCount n - 1))).map fun s ↦
      ptr (levelWinsE cert n (levelCount n - 1) loop p2 s)),
    (qE + qMark, H.marks), (qE + qFold, H.folds (levelCount n - 1))] ++
  (List.range (levelQueries n (levelCount n - 1))).map fun s ↦
    (levelWinsE cert n (levelCount n - 1) loop p2 s,
      levelWinsW n (levelCount n - 1) (H.pos (levelDepth n (levelCount n - 1)) s))

/-- The queries' checks' words: the queries' positions and folds in the records, and the
polynomial. -/
def finalChecksL (H : FinalHonest) (n qE fmsgE : ℕ) : Layout :=
  [(qE, (finalPosW H n).take (levelQueries n (levelCount n - 1))),
    (qE + qFold, H.folds (levelCount n - 1)), (fmsgE, H.fold)]

/-- The closing's words: the sponge the positions left at `a3`, the rounds' words, their
challenges and the polynomial. -/
def finalClosingL (H : FinalHonest) (n a3 cur2E tlE fmsgE : ℕ) : Layout :=
  [(a3, cellsList (H.S5 (levelSqueezes n (levelCount n - 1)))), (cur2E, foldWords 0 H.crounds),
    (tlE, H.tail), (fmsgE, H.fold)]

/-- The query records' buffer's words, the positions' arm entered at `p2`. -/
def finalBufW (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) (loop : FnId) (p2 : ℕ) : List E :=
  levelQueriesW (finalPosW H n) (levelWinPtrs cert n (levelCount n - 1) loop p2) H.marks
    (H.folds (levelCount n - 1))

/-- `pcs_final`'s two buffers, entered at `fp`. -/
def finalBufL (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) (loop : FnId) (fp p2 : ℕ) :
    Layout :=
  [(finalMsgAt fp, H.fold), (finalQueriesAt fp, finalBufW cert H n loop p2)]

/-- The query records' buffer's regions fit: the positions, the windows' pointers and the marks
within `qWins` words each, the queries within the squeezes' positions, the whole within the
buffer. -/
theorem finalBuf_nums {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    (loop : FnId) (p2 : ℕ) :
    (finalPosW H n).length ≤ qWins ∧
      (levelWinPtrs cert n (levelCount n - 1) loop p2).length ≤ qWins ∧
      H.marks.length ≤ qWins ∧
      levelQueries n (levelCount n - 1) ≤
        levelSqueezes n (levelCount n - 1) * (192 / levelDepth n (levelCount n - 1)) ∧
      (finalBufW cert H n loop p2).length ≤ 4 * guest_const% LIG_POS_CAP := by
  obtain ⟨hi, hQsq, -, -⟩ := final_numbers h16 h32
  have hfit := levelPos_fit h16 h32 hi
  have hpl : (finalPosW H n).length = levelSqueezes n (levelCount n - 1) *
      (192 / levelDepth n (levelCount n - 1)) := by simp [finalPosW]
  have hwl : (levelWinPtrs cert n (levelCount n - 1) loop p2).length =
      levelSqueezes n (levelCount n - 1) * (192 / levelDepth n (levelCount n - 1)) := by
    simp [levelWinPtrs]
  have hml : H.marks.length = levelQueries n (levelCount n - 1) := by
    simp [FinalHonest.marks, hok.queries]
  have hfl : (H.folds (levelCount n - 1)).length = levelQueries n (levelCount n - 1) := by
    simp [FinalHonest.folds, hok.queries]
  have c3 : qFold + qWins ≤ 4 * guest_const% LIG_POS_CAP := by decide
  refine ⟨by omega, by omega, by omega, hQsq, ?_⟩
  rw [finalBufW, length_levelQueriesW (by omega) (by omega) (by omega), hfl]
  omega

/-- **The runs inside the query records' buffer**: every squeeze's positions and the queries',
the windows' pointers and the queries', the marks and the folds. -/
theorem finalBuf_runs {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    (loop : FnId) (fp p2 : ℕ) :
    InRun (finalBufL cert H n loop fp p2) (finalQueriesAt fp, finalPosW H n) ∧
    InRun (finalBufL cert H n loop fp p2)
      (finalQueriesAt fp, (finalPosW H n).take (levelQueries n (levelCount n - 1))) ∧
    InRun (finalBufL cert H n loop fp p2)
      (finalQueriesAt fp + qWins, levelWinPtrs cert n (levelCount n - 1) loop p2) ∧
    InRun (finalBufL cert H n loop fp p2)
      (finalQueriesAt fp + qWins, (List.range (levelQueries n (levelCount n - 1))).map fun s ↦
        ptr (levelWinsE cert n (levelCount n - 1) loop p2 s)) ∧
    InRun (finalBufL cert H n loop fp p2) (finalQueriesAt fp + qMark, H.marks) ∧
    InRun (finalBufL cert H n loop fp p2)
      (finalQueriesAt fp + qFold, H.folds (levelCount n - 1)) := by
  obtain ⟨hp, hw, hm, hQ, -⟩ := finalBuf_nums (cert := cert) h16 h32 hok loop p2
  obtain ⟨sP, sW, sM, sF⟩ := levelQueriesW_subs (folds := H.folds (levelCount n - 1)) hp hw hm
  have hb : (finalQueriesAt fp, finalBufW cert H n loop p2) ∈ finalBufL cert H n loop fp p2 :=
    mem_at1
  exact ⟨inRun_at hb sP rfl,
    inRun_at hb (sP.trans (subAt_of_prefix (k := 0) (List.take_prefix _ _))) rfl,
    inRun_at hb sW rfl, inRun_at hb (sW.trans (levelWinPtrs_queries loop p2 hQ)) rfl,
    inRun_at hb sM rfl, inRun_at hb sF rfl⟩

/-- **The runs inside the caller's stream and point**: the fold rounds' words, the polynomial and
the nonce, the closing rounds' words; the level's challenges and the closing rounds'. -/
theorem finalCaller_runs {n : ℕ} {H : FinalHonest} {Lin : Layout} {curE ptE : ℕ} (hok : H.Ok n)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin) (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) :
    InRun Lin (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds) ∧
    InRun Lin (finalCur1 n curE, H.fold ++ [H.nn]) ∧
    InRun Lin (finalCur2 n curE, foldWords 0 H.crounds) ∧
    InRun Lin (ptE, H.alphas) ∧ InRun Lin (ptE + pcsFold, H.tail) := by
  have hfw : (foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds).length =
      roundLen (levelFoldGrind n (levelCount n - 1)) * pcsFold := by
    rw [length_foldWords, hok.rounds]
  have hfn : (H.fold ++ [H.nn]).length = 2 ^ residualVars n + 1 := by
    rw [List.length_append, hok.fold]
    rfl
  have hal : H.alphas.length = pcsFold := (length_foldRun hok.run).trans hok.rounds
  exact ⟨inRun_at hcur (subAt_left (subAt_self _)) rfl,
    inRun_at hcur (subAt_left (subAt_append_right _ _)) (by rw [hfw]; rfl),
    inRun_at hcur (subAt_right (subAt_append_right _ _))
      (by rw [hfw, hfn]; exact Nat.add_assoc _ _ _),
    inRun_at hpt (subAt_left (subAt_self _)) rfl,
    inRun_at hpt (subAt_append_right _ _) (by rw [hal])⟩

/-! ### The callees' words, inside the caller's, the buffers and the returned runs -/

section Subs

variable {n : ℕ} {H : FinalHonest} {Lin B C : Layout} {fsE curE ptE sqE : ℕ}

theorem finalFoldL_sub (hok : H.Ok n) (hfs : (fsE, cellsList H.S) ∈ Lin)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin) (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin)
    (hsq : (sqE, expTabAllWords) ∈ Lin) :
    ∀ q ∈ finalFoldL H n fsE curE ptE sqE, InRun Lin q ∨ InRun B q ∨ InRun C q := by
  obtain ⟨hr, -, -, ha, -⟩ := finalCaller_runs hok hcur hpt
  intro q hq
  simp only [finalFoldL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  exacts [Or.inl (InRun.self hfs), Or.inl hr, Or.inl ha, Or.inl (InRun.self hsq)]

theorem finalMsgL_sub (hok : H.Ok n)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin) (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) {a0 fmsgE : ℕ}
    (hB : (fmsgE, H.fold) ∈ B) (hC : (a0, cellsList H.S1) ∈ C) :
    ∀ q ∈ finalMsgL H a0 (finalCur1 n curE) fmsgE, InRun Lin q ∨ InRun B q ∨ InRun C q := by
  obtain ⟨-, hm, -, -, -⟩ := finalCaller_runs hok hcur hpt
  intro q hq
  simp only [finalMsgL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  exacts [Or.inr (Or.inr (InRun.self hC)), Or.inl hm, Or.inr (Or.inl (InRun.self hB))]

theorem finalPosL_sub (h16 : 16 ≤ n) (h32 : n ≤ 32) (hok : H.Ok n) (loop : FnId) (fp p2 : ℕ)
    (hsq : (sqE, expTabAllWords) ∈ Lin) {a1 : ℕ} (hC : (a1, cellsList H.Q) ∈ C) :
    ∀ q ∈ finalPosL cert H n loop a1 (finalQueriesAt fp) sqE p2,
      InRun Lin q ∨ InRun (finalBufL cert H n loop fp p2) q ∨ InRun C q := by
  obtain ⟨hp, -, hw, -, -, -⟩ := finalBuf_runs (cert := cert) h16 h32 hok loop fp p2
  intro q hq
  simp only [finalPosL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  exacts [Or.inr (Or.inr (InRun.self hC)), Or.inr (Or.inl hp), Or.inr (Or.inl hw),
    Or.inl (InRun.self hsq)]

theorem finalTreeL_sub (h16 : 16 ≤ n) (h32 : n ≤ 32) (hok : H.Ok n) (loop : FnId) (fp p2 : ℕ)
    (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin) (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) :
    ∀ q ∈ finalTreeL cert H n loop sqE ptE (finalQueriesAt fp) p2,
      InRun Lin q ∨ InRun (finalBufL cert H n loop fp p2) q ∨
        InRun (lpRuns LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) H.Q H.word p2) q := by
  obtain ⟨-, -, -, ha, -⟩ := finalCaller_runs hok hcur hpt
  obtain ⟨-, -, -, hwq, hm, hf⟩ := finalBuf_runs (cert := cert) h16 h32 hok loop fp p2
  intro q hq
  simp only [finalTreeL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl) | ⟨s, hs, rfl⟩
  · exact Or.inl (InRun.self hsq)
  · exact Or.inl ha
  · exact Or.inr (Or.inl hwq)
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inl hf)
  · exact Or.inr (Or.inr (levelWins_inRun loop p2 H.Q H.word
      (lt_of_lt_of_le hs (final_numbers h16 h32).2.1)))

theorem finalChecksL_sub (h16 : 16 ≤ n) (h32 : n ≤ 32) (hok : H.Ok n) (loop : FnId) (fp p2 : ℕ) :
    ∀ q ∈ finalChecksL H n (finalQueriesAt fp) (finalMsgAt fp),
      InRun Lin q ∨ InRun (finalBufL cert H n loop fp p2) q ∨ InRun C q := by
  obtain ⟨-, hpq, -, -, -, hf⟩ := finalBuf_runs (cert := cert) h16 h32 hok loop fp p2
  intro q hq
  simp only [finalChecksL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  exacts [Or.inr (Or.inl hpq), Or.inr (Or.inl hf),
    Or.inr (Or.inl (InRun.self List.mem_cons_self))]

theorem finalClosingL_sub (hok : H.Ok n)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin) (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) (loop : FnId) (fp p2 : ℕ)
    {a3 : ℕ} (hC : (a3, cellsList (H.S5 (levelSqueezes n (levelCount n - 1)))) ∈ C) :
    ∀ q ∈ finalClosingL H n a3 (finalCur2 n curE) (ptE + pcsFold) (finalMsgAt fp),
      InRun Lin q ∨ InRun (finalBufL cert H n loop fp p2) q ∨ InRun C q := by
  obtain ⟨-, -, hc, -, ht⟩ := finalCaller_runs hok hcur hpt
  intro q hq
  simp only [finalClosingL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  exacts [Or.inr (Or.inr (InRun.self hC)), Or.inl hc, Or.inl ht,
    Or.inr (Or.inl (InRun.self List.mem_cons_self))]

end Subs

/-! ## The callees -/

/-- The run the fold rounds return, by the frame pointers before the reader. -/
def finalRun1 (q0 : ℕ → ℕ) (ps : List ℕ) : ℕ := q0 (ps.getD 0 0)

/-- The run the message returns. -/
def finalRun2 (q0 : ℕ → ℕ) (q1 : ℕ → ℕ → ℕ → ℕ) (fp : ℕ) (ps : List ℕ) : ℕ :=
  q1 (finalRun1 q0 ps) (finalMsgAt fp) (ps.getD 1 0)

/-- The positions' last row's run. -/
def finalRun3 (q0 : ℕ → ℕ) (q1 : ℕ → ℕ → ℕ → ℕ) (i5 : ℕ → E → ℕ) (fp : ℕ) (ps : List ℕ) : ℕ :=
  i5 (ps.getD 2 0) (ptr (finalRun2 q0 q1 fp ps))

/-- **`pcs_final`'s six callees**, entered at `fp`, each on the words it reads: the fold rounds,
the message, the positions, the tree, the queries' checks and the closing. `q0` and `q1` give the
runs the fold rounds and the message return, `i5` the positions' last row's. -/
def finalKidsG (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) (loop : FnId) (q0 : ℕ → ℕ)
    (q1 : ℕ → ℕ → ℕ → ℕ) (i5 : ℕ → E → ℕ) (ptE sqE fsE curE fp : ℕ) : List KidG :=
  [{ f := (finalKidNames n).getD 0 0, taken := true
     args := fun _ ↦ [ptr fsE, ptr curE, H.claim, ptr ptE, ptr sqE * gen ^ winTabAt,
       gen ^ pcsFold]
     Lin := fun _ ↦ finalFoldL H n fsE curE ptE sqE
     Out := fun l rets L ↦
       rets = [] ++ ofK (addressOfIndex (q0 (l.getLastD 0))) ::
           [ptr (finalCur1 n curE), H.claim1] ∧
         L = [(q0 (l.getLastD 0), cellsList H.S1)] },
   { f := (finalKidNames n).getD 1 0, taken := true
     args := fun ps ↦ [ptr (finalRun1 q0 ps), ptr (finalCur1 n curE), ptr (finalMsgAt fp)]
     Lin := fun l ↦ finalMsgL H (finalRun1 q0 l.dropLast) (finalCur1 n curE) (finalMsgAt fp)
     Out := fun l rets L ↦
       rets = [challengeOf H.Q, powLane H.Q] ++
           ofK (addressOfIndex (q1 (finalRun1 q0 l.dropLast) (finalMsgAt fp) (l.getLastD 0))) ::
             [ptr (finalCur1 n curE + (2 ^ residualVars n + 1))] ∧
         L = [(q1 (finalRun1 q0 l.dropLast) (finalMsgAt fp) (l.getLastD 0), cellsList H.Q)] },
   { f := (finalKidNames n).getD 2 0, taken := true
     args := fun ps ↦ [challengeOf H.Q, ptr (finalRun2 q0 q1 fp ps), ptr (finalQueriesAt fp),
       ptr sqE * gen ^ winTabAt, gen ^ levelSqueezes n (levelCount n - 1)]
     Lin := fun l ↦ finalPosL cert H n loop (finalRun2 q0 q1 fp l.dropLast) (finalQueriesAt fp)
       sqE (l.getLastD 0)
     Out := fun l rets L ↦
       rets = [lpLast LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) (l.getLastD 0)
           (ptr (finalRun2 q0 q1 fp l.dropLast))] ∧
         L = lpRuns LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) H.Q H.word (l.getLastD 0) },
   { f := (finalKidNames n).getD 3 0, taken := true
     args := fun _ ↦ [ptr (finalQueriesAt fp), ptr ptE, ptr sqE * gen ^ winTabAt] ++
       treeShapeArgs n (levelCount n - 1)
     Lin := fun l ↦ finalTreeL cert H n loop sqE ptE (finalQueriesAt fp) (l.getD 2 0)
     Out := fun _ ↦ Returns (digestOdd H.root) },
   { f := (finalKidNames n).getD 4 0, taken := true
     args := fun _ ↦ [ptr (finalQueriesAt fp), ptr (finalMsgAt fp),
       gen ^ levelQueries n (levelCount n - 1)]
     Lin := fun _ ↦ finalChecksL H n (finalQueriesAt fp) (finalMsgAt fp)
     Out := fun _ ↦ Returns [0] },
   { f := (finalKidNames n).getD 5 0, taken := true
     args := fun ps ↦ [ptr (finalRun3 q0 q1 i5 fp ps), ptr (finalCur2 n curE), H.claim1,
       ptr (ptE + pcsFold), ptr (finalMsgAt fp)]
     Lin := fun l ↦ finalClosingL H n (finalRun3 q0 q1 i5 fp l.dropLast) (finalCur2 n curE)
       (ptE + pcsFold) (finalMsgAt fp)
     Out := fun _ ↦ Returns [H.claimF, multilinearEval H.fold H.tail] }]

/-- **The callees are complete at the frame pointer**, each within its entry of the shape's
words: for some loop of the positions' helper and some places `q0`, `q1`, `i5` of the returned
runs, the positions' last row's holding the sponge the closing starts from. -/
theorem finalKids_complete (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (H : FinalHonest) (hok : H.Ok n)
    (htree : LevelTreeKid cert n (levelCount n - 1) H.openings H.alphas H.root
      (H.pos (levelDepth n (levelCount n - 1)))) {v0 v1 v2 v3 v4 v5 : ℕ}
    (hvk : ∀ j < 6, ((finalKidShps n).getD j (.skip 0)).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some ([v0, v1, v2, v3, v4, v5].getD j 0))
    (ptE sqE fsE curE : ℕ) :
    ∃ (loop : FnId) (q0 : ℕ → ℕ) (q1 : ℕ → ℕ → ℕ → ℕ) (i5 : ℕ → E → ℕ),
      (∀ (p : ℕ) (t0 : E), lpLast LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) p t0 = ofK (addressOfIndex (i5 p t0)) ∧
        (i5 p t0, cellsList (H.S5 (levelSqueezes n (levelCount n - 1)))) ∈ lpRuns LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) H.Q H.word p) ∧
      ∀ fp, KidsGBT LeanVM.Guest.Deployed.fs cert 16 (FinalKidT H.openings n)
        (finalKidsG cert H n loop q0 q1 i5 ptE sqE fsE curE fp) [v0, v1, v2, v3, v4, v5] := by
  obtain ⟨-, -, -, hSq2⟩ := final_numbers h16 h32
  obtain ⟨q0, hq0⟩ := finalKid_runAt (j := 0) (hvk 0 (by omega))
    (finalKid_fold hR h16 h32 hok (Lin := finalFoldL H n fsE curE ptE sqE) List.mem_cons_self
      mem_at1 mem_at2 mem_at3)
  have h1 : ∀ a0 fmsgE : ℕ, ∃ q : ℕ → ℕ,
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 ((finalKidNames n).getD 1 0)
        (fun _ ↦ finalMsgL H a0 (finalCur1 n curE) fmsgE)
        [ptr a0, ptr (finalCur1 n curE), ptr fmsgE]
        (fun fp rets L ↦ rets = [challengeOf H.Q, powLane H.Q] ++
            ofK (addressOfIndex (q fp)) :: [ptr (finalCur1 n curE + (2 ^ residualVars n + 1))] ∧
          L = [(q fp, cellsList H.Q)]) (FinalKidT H.openings n) v1 :=
    fun a0 fmsgE ↦ finalKid_runAt (j := 1) (hvk 1 (by omega))
      (finalKid_message hR h16 h32 hok List.mem_cons_self mem_at1 mem_at2)
  choose q1 hq1 using h1
  obtain ⟨loop, hk2⟩ := finalKid_positions hR h16 h32 H (hvk 2 (by omega))
  have h5 : ∀ (p : ℕ) (t0 : E), ∃ i,
      lpLast LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) p t0 = ofK (addressOfIndex i) ∧
        (i, cellsList (H.S5 (levelSqueezes n (levelCount n - 1)))) ∈ lpRuns LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) H.Q H.word p := fun p t0 ↦ by
    obtain ⟨i, e, hm⟩ := Arm.lpLast_run (fs := LeanVM.Guest.Deployed.fs)
      (cert := cert)
      (name := pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) (loop := loop)
      (d := levelDepth n (levelCount n - 1)) (cd := levelCapDepth n (levelCount n - 1))
      (S0 := H.Q) (w := H.word) (p := p) (t0 := t0) hSq2
    rw [Arm.sqStateD_eq] at hm
    exact ⟨i, e, hm⟩
  choose i5 h5 using h5
  refine ⟨loop, q0, q1, i5, h5, fun fp ↦ ⟨fun _ ps ↦ ?_, fun _ ps ↦ ?_, fun _ ps ↦ ?_,
    fun _ ps ↦ ?_, fun _ ps ↦ ?_, fun _ ps ↦ ?_, trivial⟩⟩
  · -- the fold rounds
    simp only [List.getLastD_concat]
    exact hq0
  · -- the message
    simp only [List.getLastD_concat, List.dropLast_concat]
    exact hq1 (finalRun1 q0 ps) (finalMsgAt fp)
  · -- the positions
    simp only [List.getLastD_concat, List.dropLast_concat]
    exact hk2 (finalRun2 q0 q1 fp ps) (finalQueriesAt fp) sqE _ (fun _ ↦ List.mem_cons_self)
      (fun _ ↦ mem_at1) (fun _ ↦ mem_at2) (fun _ ↦ mem_at3)
  · -- the tree
    exact fun p ↦ finalKid_at (j := 3) (hvk 3 (by omega))
      (finalKid_tree h16 h32 htree
        (Lin := finalTreeL cert H n loop sqE ptE (finalQueriesAt fp) ((ps ++ [p]).getD 2 0))
        (winsE := levelWinsE cert n (levelCount n - 1) loop ((ps ++ [p]).getD 2 0))
        (List.mem_append_left _ List.mem_cons_self) (List.mem_append_left _ mem_at1)
        (List.mem_append_left _ mem_at2) (List.mem_append_left _ mem_at3)
        (List.mem_append_left _ mem_at4)
        (fun s hs ↦ List.mem_append_right _
          (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩))) p
  · -- the queries' checks
    exact finalKid_at (j := 4) (hvk 4 (by omega))
      (finalKid_checks h16 h32 hok List.mem_cons_self mem_at1 mem_at2)
  · -- the closing
    simp only [List.dropLast_concat]
    exact finalKid_at (j := 5) (hvk 5 (by omega))
      (finalKid_closing hR h16 h32 hok List.mem_cons_self mem_at1 mem_at2 mem_at3)

section Node

variable {n : ℕ} {H : FinalHonest} {Lin : Layout} {loop : FnId} {q0 : ℕ → ℕ}
  {q1 : ℕ → ℕ → ℕ → ℕ} {i5 : ℕ → E → ℕ} {lvE lsE ptE sqE fsE curE fp : ℕ}
  {p0 p1 p2 p3 p4 p5 : ℕ} {o0 o1 o2 o3 o4 o5 : List E × Layout}

/-- **What the six callees return**, entered at `p0 … p5`: the fold rounds and the message a
pointer to a run they wrote, the positions their last row's pointer and their runs, the tree the
root's node, the checks `0`, the closing the claim and the polynomial's value. -/
theorem finalOuts
    (ho : OutsOk (atAllG [] (finalKidsG cert H n loop q0 q1 i5 ptE sqE fsE curE fp) [p0, p1, p2, p3, p4, p5]) [o0, o1, o2, o3, o4, o5]) :
    (o0.1 = [ptr (q0 p0), ptr (finalCur1 n curE), H.claim1] ∧
        o0.2 = [(q0 p0, cellsList H.S1)]) ∧
      (o1.1 = [challengeOf H.Q, powLane H.Q, ptr (q1 (q0 p0) (finalMsgAt fp) p1),
          ptr (finalCur2 n curE)] ∧ o1.2 = [(q1 (q0 p0) (finalMsgAt fp) p1, cellsList H.Q)]) ∧
      (o2.1 = [lpLast LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) p2 (ptr (q1 (q0 p0) (finalMsgAt fp) p1))] ∧
        o2.2 = lpRuns LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) H.Q H.word p2) ∧
      (o3.1 = digestOdd H.root ∧ o3.2 = []) ∧ (o4.1 = [0] ∧ o4.2 = []) ∧
      (o5.1 = [H.claimF, multilinearEval H.fold H.tail] ∧ o5.2 = []) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := ho
  exact ⟨h0 rfl, h1 rfl, h2 rfl, h3 rfl, h4 rfl, h5 rfl⟩

/-- **A memory holding the caller's words, the buffers and the returned runs holds what the
callees read**, each in the caller's region `R`, which contains the caller's words and the
buffers, or in a run an earlier callee returned. -/
theorem finalKids_reads (h16 : 16 ≤ n) (h32 : n ≤ 32) (hok : H.Ok n)
    (hsq : (sqE, expTabAllWords) ∈ Lin) (hfs : (fsE, cellsList H.S) ∈ Lin)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin) (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin)
    (h5 : ∀ (p : ℕ) (t0 : E), lpLast LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) p t0 = ofK (addressOfIndex (i5 p t0)) ∧
      (i5 p t0, cellsList (H.S5 (levelSqueezes n (levelCount n - 1)))) ∈ lpRuns LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) H.Q H.word p)
    (ho : OutsOk (atAllG [] (finalKidsG cert H n loop q0 q1 i5 ptE sqE fsE curE fp) [p0, p1, p2, p3, p4, p5]) [o0, o1, o2, o3, o4, o5])
    {rd : Reader} (hLin : MemL rd Lin) (hB : MemL rd (finalBufL cert H n loop fp p2))
    (hto : MemL rd (takenOuts (atAllG [] (finalKidsG cert H n loop q0 q1 i5 ptE sqE fsE curE fp) [p0, p1, p2, p3, p4, p5]) [o0, o1, o2, o3, o4, o5]))
    {R : ℕ → Prop} (hRL : ∀ i, RegionL Lin i → R i)
    (hRB : ∀ i, RegionL (finalBufL cert H n loop fp p2) i → R i) :
    MemL rd (Kid.lins (atAllG [] (finalKidsG cert H n loop q0 q1 i5 ptE sqE fsE curE fp) [p0, p1, p2, p3, p4, p5])) ∧
      RegionsOk R (fun _ ↦ False) (atAllG [] (finalKidsG cert H n loop q0 q1 i5 ptE sqE fsE curE fp) [p0, p1, p2, p3, p4, p5]) [o0, o1, o2, o3, o4, o5] := by
  obtain ⟨⟨-, hL0⟩, ⟨-, hL1⟩, ⟨-, hL2⟩, -, -, -⟩ := finalOuts ho
  -- the memory behind the returned runs
  have hto' : MemL rd (o0.2 ++ (o1.2 ++ (o2.2 ++ (o3.2 ++ (o4.2 ++ (o5.2 ++ [])))))) := hto
  obtain ⟨hm0, hto'⟩ := Main.memL_append.mp hto'
  obtain ⟨hm1, hto'⟩ := Main.memL_append.mp hto'
  obtain ⟨hm2, -⟩ := Main.memL_append.mp hto'
  rw [hL0] at hm0
  rw [hL1] at hm1
  rw [hL2] at hm2
  -- each callee's words, inside the caller's, the buffers and a returned run
  have S0 := finalFoldL_sub (B := finalBufL cert H n loop fp p2) (C := ([] : Layout)) hok hfs
    hcur hpt hsq
  have S1 := finalMsgL_sub (B := finalBufL cert H n loop fp p2) (C := [(q0 p0, cellsList H.S1)])
    hok hcur hpt (a0 := q0 p0) (fmsgE := finalMsgAt fp) List.mem_cons_self List.mem_cons_self
  have S2 := finalPosL_sub (cert := cert) (C := [(q1 (q0 p0) (finalMsgAt fp) p1, cellsList H.Q)]) h16 h32 hok loop fp
    p2 hsq (a1 := q1 (q0 p0) (finalMsgAt fp) p1) List.mem_cons_self
  have S3 := finalTreeL_sub (cert := cert) h16 h32 hok loop fp p2 hsq hcur hpt
  have S4 := finalChecksL_sub (cert := cert) (Lin := Lin) (C := ([] : Layout)) h16 h32 hok loop
    fp p2
  have S5 := finalClosingL_sub (cert := cert) hok hcur hpt loop fp p2
    (h5 p2 (ptr (q1 (q0 p0) (finalMsgAt fp) p1))).2
  refine ⟨fun q hq ↦ ?_, fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, fun _ i hi ↦ ?_,
    fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, trivial⟩
  · simp only [finalKidsG, atAllG, Kid.lins, List.flatMap_cons, List.flatMap_nil,
      List.mem_append, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq | hq | hq | hq | hq
    · exact memL_of_subs S0 hLin hB memL_nil q hq
    · exact memL_of_subs S1 hLin hB hm0 q hq
    · exact memL_of_subs S2 hLin hB hm1 q hq
    · exact memL_of_subs S3 hLin hB hm2 q hq
    · exact memL_of_subs S4 hLin hB memL_nil q hq
    · exact memL_of_subs S5 hLin hB hm2 q hq
  · rcases region_of_subs S0 hi with h | h | h
    exacts [Or.inl (hRL i h), Or.inl (hRB i h), (regionL_nil h).elim]
  · rcases region_of_subs S1 hi with h | h | h
    exacts [Or.inl (hRL i h), Or.inl (hRB i h), Or.inr (Or.inr ⟨rfl, by rw [hL0]; exact h⟩)]
  · rcases region_of_subs S2 hi with h | h | h
    exacts [Or.inl (hRL i h), Or.inl (hRB i h), Or.inr (Or.inr ⟨rfl, by rw [hL1]; exact h⟩)]
  · rcases region_of_subs S3 hi with h | h | h
    exacts [Or.inl (hRL i h), Or.inl (hRB i h), Or.inr (Or.inr ⟨rfl, by rw [hL2]; exact h⟩)]
  · rcases region_of_subs S4 hi with h | h | h
    exacts [Or.inl (hRL i h), Or.inl (hRB i h), (regionL_nil h).elim]
  · rcases region_of_subs S5 hi with h | h | h
    exacts [Or.inl (hRL i h), Or.inl (hRB i h),
      Or.inr (Or.inl (Or.inl (Or.inr ⟨rfl, by rw [hL2]; exact h⟩)))]

/-- **The body's frames are the callees'**, at a valuation with the honest values and the level's
selectors: each frame's arguments are its callee's, and its returns what the callee returned. -/
theorem finalKids_calls (hSq2 : 2 ≤ levelSqueezes n (levelCount n - 1))
    (h5 : ∀ (p : ℕ) (t0 : E), lpLast LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) p t0 = ofK (addressOfIndex (i5 p t0)) ∧
      (i5 p t0, cellsList (H.S5 (levelSqueezes n (levelCount n - 1)))) ∈ lpRuns LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
      (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
      (levelCapDepth n (levelCount n - 1)) H.Q H.word p)
    (ho : OutsOk (atAllG [] (finalKidsG cert H n loop q0 q1 i5 ptE sqE fsE curE fp) [p0, p1, p2, p3, p4, p5]) [o0, o1, o2, o3, o4, o5]) {σ : Val}
    (hV : FinalValAt σ (finalW H n lvE lsE ptE sqE fsE curE (ptr (finalMsgAt fp))
      (ptr (finalQueriesAt fp)) (ptr (q0 p0)) (ptr (q1 (q0 p0) (finalMsgAt fp) p1))
      (ptr (i5 p2 (ptr (q1 (q0 p0) (finalMsgAt fp) p1))))))
    (hsel : FinalSel n σ) :
    CallsMatch σ (flatCalls finalFlat σ) (atAllG [] (finalKidsG cert H n loop q0 q1 i5 ptE sqE fsE curE fp) [p0, p1, p2, p3, p4, p5]) [o0, o1, o2, o3, o4, o5] := by
  obtain ⟨⟨hr0, -⟩, ⟨hr1, -⟩, ⟨hr2, -⟩, ⟨hr3, -⟩, ⟨hr4, -⟩, ⟨hr5, -⟩⟩ := finalOuts ho
  obtain ⟨h8, h4, h10⟩ := hsel
  have eSq : σ (.n 93) = gen ^ levelSqueezes n (levelCount n - 1) := by
    rw [hV.squeezes]
    show gen ^ (levelSqueezes n (levelCount n - 1) - 2 + 2) = _
    rw [Nat.sub_add_cancel hSq2]
  have eTail : σ (.n 108) = ptr (ptE + pcsFold) := hV.tail.trans (ptr_add _ _).symm
  rw [finalFlat_callsAt, h8, h4, h10]
  refine ⟨rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, rfl, rfl,
    fun _ ↦ ⟨?_, ?_⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, rfl, rfl,
    fun _ ↦ ⟨?_, ?_⟩, trivial⟩
  · simp only [List.map_cons, List.map_nil, hV.fs0, hV.cur, hV.claim, hV.pt, hV.tabs, hV.foldG]
    rfl
  · rw [hr0]
    simp only [List.map_cons, List.map_nil, hV.p1, hV.cur1, hV.claim1]
    rfl
  · simp only [List.map_cons, List.map_nil, hV.p1, hV.cur1, hV.fmsg]
    rfl
  · rw [hr1]
    simp only [List.map_cons, List.map_nil, hV.w0, hV.pow0, hV.p2, hV.cur2]
    rfl
  · simp only [List.map_cons, List.map_nil, hV.w0, hV.p2, hV.queries, hV.tabs, eSq]
    rfl
  · rw [hr2, (h5 _ _).1]
    simp only [List.map_cons, List.map_nil, hV.p3]
    rfl
  · simp only [List.map_cons, List.map_nil, hV.queries, hV.pt, hV.tabs, hV.nq, hV.capsel,
      hV.wsel]
    rfl
  · rw [hr3]
    simp only [List.map_cons, List.map_nil, hV.r0, hV.r1, hV.r2]
    rfl
  · simp only [List.map_cons, List.map_nil, hV.queries, hV.fmsg, hV.nq]
    rfl
  · rw [hr4]
    simp only [List.map_cons, List.map_nil, hV.checked]
  · simp only [List.map_cons, List.map_nil, hV.p3, hV.cur2, hV.claim1, eTail, hV.fmsg]
    rfl
  · rw [hr5]
    simp only [List.map_cons, List.map_nil, hV.claimF, hV.res]
    rfl

end Node

/-! ## The honest valuation, as the composition reads it -/

/-- **The honest valuation**: the body holds at it, with its values and the inlined grind's. -/
theorem final_sigma {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (H : FinalHonest) (hok : H.Ok n)
    {rd : Reader} (hlow : LowDef 16 rd) {lvE lsE ptE sqE fsE curE : ℕ} {Lin : Layout}
    (hLin : MemL rd Lin) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hlv : (lvE, [ptr fsE, ptr curE, H.claim, (rootScalars H.root).1,
      (rootScalars H.root).2]) ∈ Lin)
    (hlsq : (lsE + lsQ, [gen ^ levelQueries n (levelCount n - 1)]) ∈ Lin)
    (hls : (lsE + lsSqz, [gen ^ (levelSqueezes n (levelCount n - 1) - 2),
      gen ^ levelFoldGrind n (levelCount n - 1), gen ^ levelPair n (levelCount n - 1),
      gen ^ (levelCapDepth n (levelCount n - 1) - pcsCapMin),
      gen ^ (levelWindows n (levelCount n - 1) - 1)]) ∈ Lin) (fmsg queries p1 p2 p3 : E) :
    ∃ σ : Val,
      (osParams 5).map σ =
        [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ (residualVars n - 1)] ∧
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ finalBody False
        (fun r ↦ r = [H.claimF, multilinearEval H.fold H.tail]) ∧
      FinalValAt σ (finalW H n lvE lsE ptE sqE fsE curE fmsg queries p1 p2 p3) ∧
      ∀ k, 2 ≤ k → k < gcLen queryGrind →
        σ (.n (43 + k - 2)) = gcVals rd queryGrind (powLane H.Q) (ptr sqE * gen ^ winTabAt) k := by
  obtain ⟨hargs, hh⟩ := final_body_holds h16 h32 H hok hlow hLin hsq hlv hlsq hls fmsg queries
    p1 p2 p3
  exact ⟨_, hargs, hh, finalVal_at rd _,
    fun k h2 hk ↦ finalVal_gc h2 (by rw [gcLen_queryGrind] at hk; exact hk)⟩

/-! ## The node -/

/-- **`pcs_final` is complete at the frame pointer by its node at its honest valuation**: for
`2^n` words on the accepted final level `H`, on the caller's words, within the words `v` of
`finalShp`, it returns the closing claim and the polynomial at the closing challenges; its tree is
the node at a valuation whose dispatches are in range, at the level's selectors, its path's events
exact and its callees' trees of `FinalKidT`. -/
theorem final_hnode (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    (H : FinalHonest) (hok : H.Ok n)
    (htree : LevelTreeKid cert n (levelCount n - 1) H.openings H.alphas H.root
      (H.pos (levelDepth n (levelCount n - 1)))) {v : ℕ}
    (hvS : (finalShp n (levelCount n - 1)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    (lvE lsE ptE sqE fsE curE : ℕ) (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hlv : (lvE, [ptr fsE, ptr curE, H.claim, (rootScalars H.root).1,
      (rootScalars H.root).2]) ∈ Lin) (hfs : (fsE, cellsList H.S) ∈ Lin)
    (hlsq : (lsE + lsQ, [gen ^ levelQueries n (levelCount n - 1)]) ∈ Lin)
    (hls : (lsE + lsSqz, [gen ^ (levelSqueezes n (levelCount n - 1) - 2),
      gen ^ levelFoldGrind n (levelCount n - 1), gen ^ levelPair n (levelCount n - 1),
      gen ^ (levelCapDepth n (levelCount n - 1) - pcsCapMin),
      gen ^ (levelWindows n (levelCount n - 1) - 1)]) ∈ Lin)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin) (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 fn_idx% «pcs_final»
      (fun _ ↦ Lin)
      [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ (residualVars n - 1)]
      (fun _ rets _ ↦ rets = [H.claimF, multilinearEval H.fold H.tail])
      (fun rd t ↦ ∃ σ ks bufs, t = .node fn_idx% «pcs_final» σ bufs ks ∧
        (∀ s ∈ finalFlat, DispOk σ s) ∧ (∀ e ∈ finalFlat.flatMap (flEvs σ), e.Exact rd σ) ∧
        FinalSel n σ ∧
        KidsT (flatCalls finalFlat σ) (List.replicate 6 (FinalKidT H.openings n rd)) ks) v := by
  -- the level's numbers
  obtain ⟨hi, -, -, hSq2⟩ := final_numbers h16 h32
  obtain ⟨-, hY1, hY5⟩ := levelVars_last h16 h32
  have hrow := levelTables h16 h32 hi
  have hGlt := hrow.grind_lt
  have hPlt := hrow.pair_lt
  have hyi : residualVars n - 1 < pcsYrCap := by
    have : pcsYrCap = 5 := rfl
    omega
  -- the shape's words and the callees
  obtain ⟨vs, hvl, hvk, hv⟩ := finalShp_eval hvS
  obtain ⟨v0, v1, v2, v3, v4, v5, rfl⟩ := list_six hvl
  obtain ⟨loop, q0, q1, i5, h5, hkids⟩ := finalKids_complete hR h16 h32 H hok htree hvk ptE sqE
    fsE curE
  have hfoldle : H.fold.length ≤ 2 ^ pcsYrCap := by
    rw [hok.fold]
    exact Nat.pow_le_pow_right (by norm_num) (by have : pcsYrCap = 5 := rfl; omega)
  -- the composition
  obtain ⟨fn, hfind, hps, hbody⟩ := pcs_final_body
  refine CompleteAtFBT.mono_bound (CompleteAtFBT.monoN
    (completeAt_flatGRBK (fs := LeanVM.Guest.Deployed.fs) (cert := cert) hfind
      final_not_loop 16 (fun _ ↦ Lin)
      [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ (residualVars n - 1)]
      (show fn.body = finalFlat ⧺ [.ret [.n 111, .n 112]] from hbody) finalFlat_cflat
      finalFlat_noLoadIte [2 ^ pcsYrCap, 4 * guest_const% LIG_POS_CAP]
      (fun _ fps ↦ [H.fold, finalBufW cert H n loop (fps.getD 2 0)])
      (fun _ fps ↦ .cons hfoldle
        (.cons (finalBuf_nums (cert := cert) h16 h32 hok loop _).2.2.2.2 .nil))
      (fun _ _ ↦ []) (fun _ _ ↦ []) (fun _ _ q hq ↦ absurd hq List.not_mem_nil)
      (fun _ _ ↦ List.Pairwise.nil) (fun _ _ ↦ [H.claimF, multilinearEval H.fold H.tail])
      (fun _ rets _ ↦ rets = [H.claimF, multilinearEval H.fold H.tail]) (fun _ _ ↦ rfl)
      (fun fp ↦ finalKidsG cert H n loop q0 q1 i5 ptE sqE fsE curE fp)
      [v0, v1, v2, v3, v4, v5] (v0 + v1 + v2 + v3 + v4 + v5)
      (FinalKidT H.openings n) (fun _ _ σ ↦ FinalSel n σ) hkids (fun fp ↦ ?_) ?_)
    (fun rd t rets _ _ ⟨σ, ks, fp, ht, hdo, hex, hQ, hK⟩ ↦ ⟨σ, ks, _, ht, hdo, hex, hQ, hK⟩)) ?_
  · -- the callees' words
    simp only [finalKidsG, kidsGBound, List.headD_cons, List.tail_cons, ↓reduceIte]
    omega
  · -- the honest valuation
    intro fp fps outs hlf _ ho rd hlow _ hB hLin hto
    obtain ⟨p0, p1, p2, p3, p4, p5, rfl⟩ := list_six (hlf.trans rfl)
    obtain ⟨o0, o1, o2, o3, o4, o5, rfl⟩ := list_six (ho.length.trans rfl)
    have hB' : MemL rd (finalBufL cert H n loop fp p2) := hB
    obtain ⟨hlins, hreg⟩ := finalKids_reads
      (R := fun i ↦ RegionL Lin i ∨ RegionL (([] : Layout) ++ []) i ∨
        RegionL (finalBufL cert H n loop fp p2) i)
      h16 h32 hok hsq hfs hcur hpt h5 ho hLin hB' hto (fun _ h ↦ Or.inl h)
      (fun _ h ↦ Or.inr (Or.inr h))
    obtain ⟨σ, hargs, hh, hV, hG⟩ := final_sigma h16 h32 H hok hlow hLin hsq hlv hlsq hls
      (ptr (finalMsgAt fp)) (ptr (finalQueriesAt fp)) (ptr (q0 p0)) (ptr (q1 (q0 p0) (finalMsgAt fp) p1))
      (ptr (i5 p2 (ptr (q1 (q0 p0) (finalMsgAt fp) p1))))
    have e8 : σ (.n 8) = gen ^ levelFoldGrind n (levelCount n - 1) := hV.grind
    have e4 : σ (.n 4) = gen ^ (residualVars n - 1) := hV.yrsel
    have e10 : σ (.n 10) = gen ^ levelPair n (levelCount n - 1) := hV.pair
    have hsel : FinalSel n σ :=
      ⟨by rw [e8]; exact logG_gen_pow (lt_of_lt_of_le hGlt (by decide)),
        by rw [e4]; exact logG_gen_pow (lt_of_lt_of_le hyi (by decide)),
        by rw [e10]; exact logG_gen_pow (lt_of_lt_of_le hPlt (by decide))⟩
    have hdo : ∀ s ∈ finalFlat, DispOk σ s := dispOk_of_dispIn (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨_, hGlt, lt_of_lt_of_le hGlt (by decide), e8⟩
      · exact ⟨_, hyi, lt_of_lt_of_le hyi (by decide), e4⟩
      · exact ⟨_, hPlt, lt_of_lt_of_le hPlt (by decide), e10⟩) finalFlat_disp
    refine ⟨hlins, hreg, σ, by rw [hps]; exact hargs, hdo, by rw [hbody]; exact hh, ?_, ?_, ?_,
      ?_, finalKids_calls hSq2 h5 ho hV hsel, ?_,
      final_exact hdo hh fun k h2 hk ↦ by rw [hV.pow0, hV.tabs]; exact hG k h2 hk, hsel⟩
    · rw [finalFlat_allocs]
      rfl
    · rw [finalFlat_allocs]
      show [σ (.n 13), σ (.n 14)] = _
      rw [hV.fmsg, hV.queries]
      rfl
    · rw [finalFlat_addrs]
      exact fun q hq ↦ absurd hq List.not_mem_nil
    · rintro i ⟨q, hq, -⟩
      exact absurd hq List.not_mem_nil
    · -- the loads
      intro q hq
      obtain ⟨j, e, hr⟩ := final_loadsAt hlv rfl hlsq rfl hls rfl hsq hV.lv hV.ls hG
        (List.all_eq_true.mp finalFlat_loads q hq)
      exact ⟨j, e, Or.inl hr⟩
  · -- the words
    rw [hv]
    simp only [List.sum_cons, List.sum_nil]
    omega

/-- **`pcs_final` is complete, placed**, for `2^n` words on the accepted final level `H`, from its
tree's placed statement, where `v` is the words of `finalShp`. -/
theorem pcs_final_placed_of_tree (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    (htree : LevelTreeKid cert n (levelCount n - 1) H.openings H.alphas H.root
      (H.pos (levelDepth n (levelCount n - 1)))) {v : ℕ}
    (hv : (finalShp n (levelCount n - 1)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    PcsFinalPlaced cert H n :=
  pcs_final_placed_of_node H (finalKidNames_nodup h16 h32) hv
    fun lvE lsE ptE sqE fsE curE Lin hsq hlv hfs hlsq hls hcur hpt ↦
      final_hnode hR h16 h32 H hok htree hv lvE lsE ptE sqE fsE curE Lin hsq hlv hfs hlsq hls hcur
        hpt

end
end LeanVM.Guest.B1.Pcs
