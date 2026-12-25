/-
  LeanVM.Guest.B1.Pcs.FinalComplete

  `pcs_final`, completely: on a memory holding what an honest run of the final level writes, and
  its callees' relations at their honest words, the function relates its arguments to the closing
  claim and the final polynomial at the closing point.
-/

module

public import LeanVM.Guest.B1.Pcs.Final
public import LeanVM.Guest.B1.Pcs.LevelPartsC
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.StmtsAppend
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD

/-!
# `pcs_final`, completely

The converse of `Final.lean`, at the relation.

* `FinalWords`: the words of a call, those its body loads, allocates and gets back from its
  callees; `finalVal rd W`: the body's honest valuation, in three runs: the head's values
  (`finalHeadVals`, the values `0 .. 42`), the inline grind's own (`gcVals`, `43 .. 91`), the
  tail's (`finalTailVals`, from the squeezes' constant at `102`).
* `FinalValAt σ W`, `finalVal_at`: the valuation's values, each named for what it holds.
* **`final_body_complete`**: at that valuation the body holds, under any call relation that holds
  of the six calls at the words: the record's and the shape's cells loaded, the range checks on a
  memory defined below `2^κ`, `11 ≤ κ` (`LowDef`), the proof-of-work lane passing the query grind.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (dsObserve challengeOf)
open LeanVM.Guest.B1.Whir (osParams queryGrind AllOk StmtOk allOk_append allOk_cons allOk_nil
  holdsList_flat_ret)
open LeanPcs

@[expose] public section

/-! ## The honest valuation -/

/-- **The words of a `pcs_final` call**: its record `lv`, shape `ls`, point `pt` and the tables;
the record's sponge, cursor and claim; the shape's counts, as exponents, the squeezes as the
record stores them, less two, and its two selectors;
the two buffers; what the fold rounds, the message, the positions, the tree and the closing return:
pointers to sponges' runs (`p1`, `p2`, `p3`), cursors, claims, the positions' first word, the
proof-of-work lane, the root's three cells, the closing claim and the polynomial's value. -/
structure FinalWords where
  lv : E
  ls : E
  pt : E
  tabs : E
  fs0 : E
  cur : E
  claim : E
  bits : ℕ
  sq : ℕ
  pair : ℕ
  q : ℕ
  yi : ℕ
  wsel : E
  capsel : E
  fmsg : E
  queries : E
  p1 : E
  cur1 : E
  claim1 : E
  w0 : E
  pow0 : E
  p2 : E
  cur2 : E
  p3 : E
  r0 : E
  r1 : E
  r2 : E
  claimF : E
  res : E

/-- The honest values `0 .. 42` of the body: the parameters, the record's start and the shape's
counts, the buffers, the five range checks' words, `g^PCS_FOLD`, the fold rounds' and the
message's returns. -/
noncomputable def finalHeadVals (rd : Reader) (W : FinalWords) : List E :=
  [W.lv, W.ls, W.pt, W.tabs, gen ^ W.yi,
    W.fs0, W.cur, W.claim, gen ^ W.bits, gen ^ W.sq, gen ^ W.pair, gen ^ W.q,
    W.wsel, W.fmsg, W.queries,
    rcBound pcsGrindArms, (rcLow rd W.bits pcsGrindArms).1, (rcLow rd W.bits pcsGrindArms).2.1,
    (rcLow rd W.bits pcsGrindArms).2.2,
    rcBound pcsYrCap, (rcLow rd W.yi pcsYrCap).1, (rcLow rd W.yi pcsYrCap).2.1,
    (rcLow rd W.yi pcsYrCap).2.2,
    rcBound pcsPairs, (rcLow rd W.pair pcsPairs).1, (rcLow rd W.pair pcsPairs).2.1,
    (rcLow rd W.pair pcsPairs).2.2,
    rcBound (guest_const% PCS_SQZ_CAP - 2), (rcLow rd W.sq (guest_const% PCS_SQZ_CAP - 2)).1,
    (rcLow rd W.sq (guest_const% PCS_SQZ_CAP - 2)).2.1,
    (rcLow rd W.sq (guest_const% PCS_SQZ_CAP - 2)).2.2,
    rcBound (2 ^ pcsQBits), (rcLow rd W.q (2 ^ pcsQBits)).1, (rcLow rd W.q (2 ^ pcsQBits)).2.1,
    (rcLow rd W.q (2 ^ pcsQBits)).2.2,
    gen ^ pcsFold, W.p1, W.cur1, W.claim1, W.w0, W.pow0, W.p2, W.cur2]

/-- The honest values of the body from the squeezes on: `g^2` and the squeezes, the positions'
pointer, the cap's selector, the tree's root and its pin's terms, the checks' return, the closing
point's pointer, the closing's returns, and the two returned words. -/
def finalTailVals (W : FinalWords) : List E :=
  [gen ^ 2, gen ^ (W.sq + 2),
    W.p3, W.capsel, W.r0, W.r1, W.r2, W.r0 * word 1 0 1 + W.r1 * word 0 1, word 1 0 1,
    W.r0 * word 1 0 1, word 0 1, W.r1 * word 0 1, W.r0 * word 1 0 1 + W.r1 * word 0 1, W.r2, 0,
    gen ^ pcsFold, W.pt * gen ^ pcsFold, W.claimF, W.res, W.claimF, W.res]

/-- **The honest valuation of `pcs_final`'s body**: the head's values, the inline grind's own on
the proof-of-work lane, then the tail's. -/
noncomputable def finalVal (rd : Reader) (W : FinalWords) : Val :=
  setl (setv (Val.ofArgs (finalHeadVals rd W)) 43 (gcLen queryGrind - 2)
    (fun i ↦ gcVals rd queryGrind W.pow0 W.tabs (i + 2))) 102 (finalTailVals W)

section FinalVal

variable {rd : Reader} {W : FinalWords}

theorem finalVal_head {k : ℕ} (hk : k < 43) :
    finalVal rd W (.n k) = (finalHeadVals rd W).getD k 0 := by
  unfold finalVal setl
  rw [set_n_lt (by omega), set_n_lt hk]
  rfl

theorem finalVal_gc {k : ℕ} (h2 : 2 ≤ k) (hk : k < gcLen queryGrind) :
    finalVal rd W (.n (43 + k - 2)) = gcVals rd queryGrind W.pow0 W.tabs k := by
  have hlen := gcLen_queryGrind
  unfold finalVal setl
  rw [set_n_lt (by omega), set_n_in (by omega) (by omega), show 43 + k - 2 - 43 + 2 = k by omega]

theorem finalVal_tail {k : ℕ} (h1 : 102 ≤ k) (h2 : k < 123) :
    finalVal rd W (.n k) = (finalTailVals W).getD (k - 102) 0 := by
  have hlen : (finalTailVals W).length = 21 := rfl
  unfold finalVal setl
  rw [set_n_in h1 (by rw [hlen]; omega)]

end FinalVal

/-- **The values of a valuation of the body**, each named for what it holds: the parameters, the
record's start, the shape's counts, the buffers, `g^PCS_FOLD`, what the fold rounds and the message
return, the squeezes, what the positions and the tree return, the root's pin, the checks' return,
the closing point's pointer, what the closing returns and the two returned words. -/
structure FinalValAt (σ : Val) (W : FinalWords) : Prop where
  lv : σ (.n 0) = W.lv
  ls : σ (.n 1) = W.ls
  pt : σ (.n 2) = W.pt
  tabs : σ (.n 3) = W.tabs
  yrsel : σ (.n 4) = gen ^ W.yi
  fs0 : σ (.n 5) = W.fs0
  cur : σ (.n 6) = W.cur
  claim : σ (.n 7) = W.claim
  grind : σ (.n 8) = gen ^ W.bits
  stored : σ (.n 9) = gen ^ W.sq
  pair : σ (.n 10) = gen ^ W.pair
  nq : σ (.n 11) = gen ^ W.q
  wsel : σ (.n 12) = W.wsel
  fmsg : σ (.n 13) = W.fmsg
  queries : σ (.n 14) = W.queries
  foldG : σ (.n 35) = gen ^ pcsFold
  p1 : σ (.n 36) = W.p1
  cur1 : σ (.n 37) = W.cur1
  claim1 : σ (.n 38) = W.claim1
  w0 : σ (.n 39) = W.w0
  pow0 : σ (.n 40) = W.pow0
  p2 : σ (.n 41) = W.p2
  cur2 : σ (.n 42) = W.cur2
  two : σ (.n 102) = gen ^ 2
  squeezes : σ (.n 103) = gen ^ (W.sq + 2)
  p3 : σ (.n 104) = W.p3
  capsel : σ (.n 105) = W.capsel
  r0 : σ (.n 106) = W.r0
  r1 : σ (.n 107) = W.r1
  r2 : σ (.n 108) = W.r2
  rootLo : σ (.n 109) = W.r0 * word 1 0 1 + W.r1 * word 0 1
  yInv : σ (.n 110) = word 1 0 1
  r0y : σ (.n 111) = W.r0 * word 1 0 1
  y : σ (.n 112) = word 0 1
  r1y : σ (.n 113) = W.r1 * word 0 1
  rootSum : σ (.n 114) = W.r0 * word 1 0 1 + W.r1 * word 0 1
  rootHi : σ (.n 115) = W.r2
  checked : σ (.n 116) = 0
  tailG : σ (.n 117) = gen ^ pcsFold
  tail : σ (.n 118) = W.pt * gen ^ pcsFold
  claimF : σ (.n 119) = W.claimF
  res : σ (.n 120) = W.res
  retClaim : σ (.n 121) = W.claimF
  retRes : σ (.n 122) = W.res

/-- **The honest valuation's values.** -/
theorem finalVal_at (rd : Reader) (W : FinalWords) : FinalValAt (finalVal rd W) W where
  lv := finalVal_head (by omega)
  ls := finalVal_head (by omega)
  pt := finalVal_head (by omega)
  tabs := finalVal_head (by omega)
  yrsel := finalVal_head (by omega)
  fs0 := finalVal_head (by omega)
  cur := finalVal_head (by omega)
  claim := finalVal_head (by omega)
  grind := finalVal_head (by omega)
  stored := finalVal_head (by omega)
  pair := finalVal_head (by omega)
  nq := finalVal_head (by omega)
  wsel := finalVal_head (by omega)
  fmsg := finalVal_head (by omega)
  queries := finalVal_head (by omega)
  foldG := finalVal_head (by omega)
  p1 := finalVal_head (by omega)
  cur1 := finalVal_head (by omega)
  claim1 := finalVal_head (by omega)
  w0 := finalVal_head (by omega)
  pow0 := finalVal_head (by omega)
  p2 := finalVal_head (by omega)
  cur2 := finalVal_head (by omega)
  two := finalVal_tail (by omega) (by omega)
  squeezes := finalVal_tail (by omega) (by omega)
  p3 := finalVal_tail (by omega) (by omega)
  capsel := finalVal_tail (by omega) (by omega)
  r0 := finalVal_tail (by omega) (by omega)
  r1 := finalVal_tail (by omega) (by omega)
  r2 := finalVal_tail (by omega) (by omega)
  rootLo := finalVal_tail (by omega) (by omega)
  yInv := finalVal_tail (by omega) (by omega)
  r0y := finalVal_tail (by omega) (by omega)
  y := finalVal_tail (by omega) (by omega)
  r1y := finalVal_tail (by omega) (by omega)
  rootSum := finalVal_tail (by omega) (by omega)
  rootHi := finalVal_tail (by omega) (by omega)
  checked := finalVal_tail (by omega) (by omega)
  tailG := finalVal_tail (by omega) (by omega)
  tail := finalVal_tail (by omega) (by omega)
  claimF := finalVal_tail (by omega) (by omega)
  res := finalVal_tail (by omega) (by omega)
  retClaim := finalVal_tail (by omega) (by omega)
  retRes := finalVal_tail (by omega) (by omega)

/-! ## The body -/

section Body

variable {κ : ℕ} {rd : Reader} {C : CallRel} {W : FinalWords}

/-- The five range checks hold: the grind's bits, the final polynomial's selector, the pair, the
stored squeezes and the queries' count are within their bounds. -/
theorem finalChecks_complete (hκ : 11 ≤ κ) (hlow : LowDef κ rd) (hbits : W.bits < pcsGrindArms)
    (hyi : W.yi < pcsYrCap) (hpair : W.pair < pcsPairs)
    (hsq : W.sq < guest_const% PCS_SQZ_CAP - 2) (hq : W.q < 2 ^ pcsQBits) :
    AllOk C rd (finalVal rd W) finalChecks := by
  have hV := finalVal_at rd W
  have H : ∀ k, k < 43 → finalVal rd W (.n k) = (finalHeadVals rd W).getD k 0 :=
    fun k hk ↦ finalVal_head hk
  have h11 : (2 : ℕ) ^ 11 ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ
  simp only [finalChecks, allOk_append]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
  · exact rcT_complete hlow (le_trans (by decide) h11) (by decide) hbits hV.grind
      (H 15 (by omega)) (H 16 (by omega)) (H 17 (by omega)) (H 18 (by omega))
  · exact rcT_complete hlow (le_trans (by decide) h11) (by decide) hyi hV.yrsel
      (H 19 (by omega)) (H 20 (by omega)) (H 21 (by omega)) (H 22 (by omega))
  · exact rcT_complete hlow (le_trans (by decide) h11) (by decide) hpair hV.pair
      (H 23 (by omega)) (H 24 (by omega)) (H 25 (by omega)) (H 26 (by omega))
  · exact rcT_complete hlow (le_trans (by decide) h11) (by decide) hsq hV.stored
      (H 27 (by omega)) (H 28 (by omega)) (H 29 (by omega)) (H 30 (by omega))
  · exact rcT_complete hlow (le_trans (by decide) h11) (by decide) hq hV.nq
      (H 31 (by omega)) (H 32 (by omega)) (H 33 (by omega)) (H 34 (by omega))

/-- The queries' statements hold: the squeezes, the positions, the tree with its root pinned to the
record's, and the checks. -/
theorem finalQueries_complete (lLo : LoadHolds rd W.lv lvRootLo (W.r0 * y⁻¹ + W.r1 * y))
    (lHi : LoadHolds rd W.lv lvRootHi W.r2) (lCap : LoadHolds rd W.ls lsCap W.capsel)
    (hyi : W.yi < pcsYrCap) (hpair : W.pair < pcsPairs)
    (hpos : C (positionsArms.getD W.pair 0) [W.w0, W.p2, W.queries, W.tabs, gen ^ (W.sq + 2)]
      [W.p3])
    (htree : C fn_idx% «pcs_tree__L0_L5»
      [W.queries, W.pt, W.tabs, gen ^ W.q, W.capsel, W.wsel] [W.r0, W.r1, W.r2])
    (hff : C ((finalFoldsTable.map (·.2.1)).getD W.yi 0) [W.queries, W.fmsg, gen ^ W.q] [0]) :
    AllOk C rd (finalVal rd W) finalQueries := by
  have hV := finalVal_at rd W
  have hlf : W.yi < (finalFoldsTable.map (·.2.1)).length := hyi
  simp only [finalQueries, allOk_cons, allOk_nil, and_true]
  refine ⟨?_, ?_, dispatch_of (by rw [length_positionsArms]; exact hpair) hV.pair ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, dispatch_of hlf hV.yrsel ?_⟩
  · show finalVal rd W (.n 102) = word (2 ^ 2) 0
    rw [hV.two, word_two_pow (show 2 < 64 by decide)]
  · show finalVal rd W (.n 103) = finalVal rd W (.n 9) * finalVal rd W (.n 102)
    rw [hV.squeezes, hV.stored, hV.two]
    exact pow_add gen W.sq 2
  · simp only [List.map_cons, List.map_nil]
    rw [hV.w0, hV.p2, hV.queries, hV.tabs, hV.squeezes, hV.p3]
    exact hpos
  · show LoadHolds rd (finalVal rd W (.n 1)) lsCap (finalVal rd W (.n 105))
    rw [hV.ls, hV.capsel]
    exact lCap
  · show C _ ([.n 14, .n 2, .n 3, .n 11, .n 105, .n 12].map (finalVal rd W))
      ([.n 106, .n 107, .n 108].map (finalVal rd W))
    simp only [List.map_cons, List.map_nil]
    rw [hV.queries, hV.pt, hV.tabs, hV.nq, hV.capsel, hV.wsel, hV.r0, hV.r1, hV.r2]
    exact htree
  · show LoadHolds rd (finalVal rd W (.n 0)) lvRootLo (finalVal rd W (.n 109))
    rw [hV.lv, hV.rootLo, word_y_inv, word_y]
    exact lLo
  · exact hV.yInv
  · show finalVal rd W (.n 111) = finalVal rd W (.n 106) * finalVal rd W (.n 110)
    rw [hV.r0y, hV.r0, hV.yInv]
  · exact hV.y
  · show finalVal rd W (.n 113) = finalVal rd W (.n 107) * finalVal rd W (.n 112)
    rw [hV.r1y, hV.r1, hV.y]
  · show finalVal rd W (.n 114) = finalVal rd W (.n 111) + finalVal rd W (.n 113)
    rw [hV.rootSum, hV.r0y, hV.r1y]
  · show finalVal rd W (.n 109) + finalVal rd W (.n 114) = 0
    rw [hV.rootLo, hV.rootSum]
    exact e_add_self _
  · show LoadHolds rd (finalVal rd W (.n 0)) lvRootHi (finalVal rd W (.n 115))
    rw [hV.lv, hV.rootHi]
    exact lHi
  · show finalVal rd W (.n 115) + finalVal rd W (.n 108) = 0
    rw [hV.rootHi, hV.r2]
    exact e_add_self _
  · simp only [List.map_cons, List.map_nil]
    rw [hV.queries, hV.fmsg, hV.nq, hV.checked]
    exact hff

/-- **`pcs_final`'s body holds at its honest valuation**, under a call relation that holds of its
calls at the words `W`: on a memory defined below `2^κ`, `11 ≤ κ`, the record's and the shape's
cells hold the words (the squeezes' the count less two), the counts are within their range
checks, the window table is at `tabs`, and
the proof-of-work lane is in `K` and passes the query grind. -/
theorem final_body_complete (hκ : 11 ≤ κ) (hlow : LowDef κ rd)
    (W : FinalWords) (lFs : LoadHolds rd W.lv lvFs W.fs0) (lCur : LoadHolds rd W.lv lvCursor W.cur)
    (lClaim : LoadHolds rd W.lv lvClaim W.claim)
    (lLo : LoadHolds rd W.lv lvRootLo (W.r0 * y⁻¹ + W.r1 * y))
    (lHi : LoadHolds rd W.lv lvRootHi W.r2) (lGrind : LoadHolds rd W.ls lsGrind (gen ^ W.bits))
    (lSqz : LoadHolds rd W.ls lsSqz (gen ^ W.sq)) (lPair : LoadHolds rd W.ls lsPair (gen ^ W.pair))
    (lQ : LoadHolds rd W.ls lsQ (gen ^ W.q)) (lW : LoadHolds rd W.ls lsW W.wsel)
    (lCap : LoadHolds rd W.ls lsCap W.capsel) (hbits : W.bits < pcsGrindArms)
    (hyi : W.yi < pcsYrCap) (hpair : W.pair < pcsPairs) (hsq : W.sq < guest_const% PCS_SQZ_CAP - 2)
    (hq : W.q < 2 ^ pcsQBits) (hwt : WinTabs rd W.tabs) (hpk : IsInK W.pow0)
    (hpow : (W.pow0.limb 0).lane.toNat % 2 ^ queryGrind = 0)
    (hfold : C (foldArms.getD W.bits 0) [W.fs0, W.cur, W.claim, W.pt, W.tabs, gen ^ pcsFold]
      [W.p1, W.cur1, W.claim1])
    (hmsg : C (messageArms.getD W.yi 0) [W.p1, W.cur1, W.fmsg] [W.w0, W.pow0, W.p2, W.cur2])
    (hpos : C (positionsArms.getD W.pair 0) [W.w0, W.p2, W.queries, W.tabs, gen ^ (W.sq + 2)]
      [W.p3])
    (htree : C fn_idx% «pcs_tree__L0_L5»
      [W.queries, W.pt, W.tabs, gen ^ W.q, W.capsel, W.wsel] [W.r0, W.r1, W.r2])
    (hff : C ((finalFoldsTable.map (·.2.1)).getD W.yi 0) [W.queries, W.fmsg, gen ^ W.q] [0])
    (hclose : C ((closingTable.map (·.2)).getD W.yi 0)
      [W.p3, W.cur2, W.claim1, W.pt * gen ^ pcsFold, W.fmsg] [W.claimF, W.res]) :
    (osParams 5).map (finalVal rd W) = [W.lv, W.ls, W.pt, W.tabs, gen ^ W.yi] ∧
      AllOk C rd (finalVal rd W) finalFlat ∧
      [finalVal rd W (.n 121), finalVal rd W (.n 122)] = [W.claimF, W.res] := by
  have hV := finalVal_at rd W
  have hpf : pcsFold < 64 := by decide
  have hlm : W.yi < messageArms.length := by
    simp only [messageArms, List.length_map, List.length_range]
    exact hyi
  have hlc : W.yi < (closingTable.map (·.2)).length := hyi
  refine ⟨?_, ?_, ?_⟩
  · show [finalVal rd W (.n 0), finalVal rd W (.n 1), finalVal rd W (.n 2), finalVal rd W (.n 3),
      finalVal rd W (.n 4)] = _
    rw [hV.lv, hV.ls, hV.pt, hV.tabs, hV.yrsel]
  · simp only [finalFlat, allOk_append]
    refine ⟨⟨⟨⟨⟨?_, finalChecks_complete hκ hlow hbits hyi hpair hsq hq⟩, ?_⟩, ?_⟩,
      finalQueries_complete lLo lHi lCap hyi hpair hpos htree hff⟩, ?_⟩
    · -- the record's start and the shape's counts
      simp only [finalLoads, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
      rw [hV.lv, hV.ls, hV.fs0, hV.cur, hV.claim, hV.grind, hV.stored, hV.pair, hV.nq, hV.wsel]
      exact ⟨lFs, lCur, lClaim, lGrind, lSqz, lPair, lQ, lW⟩
    · -- the fold rounds and the message
      simp only [finalMessage, allOk_cons, allOk_nil, and_true]
      refine ⟨?_, dispatch_of (by rw [length_foldArms]; exact hbits) hV.grind ?_,
        dispatch_of hlm hV.yrsel ?_⟩
      · show finalVal rd W (.n 35) = word (2 ^ pcsFold) 0
        rw [hV.foldG, word_two_pow hpf]
      · simp only [List.map_cons, List.map_nil]
        rw [hV.fs0, hV.cur, hV.claim, hV.pt, hV.tabs, hV.foldG, hV.p1, hV.cur1, hV.claim1]
        exact hfold
      · simp only [List.map_cons, List.map_nil]
        rw [hV.p1, hV.cur1, hV.fmsg, hV.w0, hV.pow0, hV.p2, hV.cur2]
        exact hmsg
    · -- the query grind
      exact queryGrind_complete (by omega) hlow hV.pow0 hV.tabs hwt hpk hpow
        fun k h2 hk ↦ finalVal_gc h2 hk
    · -- the closing rounds and the polynomial at their challenges
      simp only [finalClosing, allOk_cons, allOk_nil, and_true]
      refine ⟨?_, ?_, dispatch_of hlc hV.yrsel ?_, ?_, ?_⟩
      · show finalVal rd W (.n 117) = word (2 ^ pcsFold) 0
        rw [hV.tailG, word_two_pow hpf]
      · show finalVal rd W (.n 118) = finalVal rd W (.n 2) * finalVal rd W (.n 117)
        rw [hV.tail, hV.pt, hV.tailG]
      · simp only [List.map_cons, List.map_nil]
        rw [hV.p3, hV.cur2, hV.claim1, hV.tail, hV.fmsg, hV.claimF, hV.res]
        exact hclose
      · show finalVal rd W (.n 121) = finalVal rd W (.n 119)
        rw [hV.retClaim, hV.claimF]
      · show finalVal rd W (.n 122) = finalVal rd W (.n 120)
        rw [hV.retRes, hV.res]
  · rw [hV.retClaim, hV.retRes]

end Body

end
end LeanVM.Guest.B1.Pcs
