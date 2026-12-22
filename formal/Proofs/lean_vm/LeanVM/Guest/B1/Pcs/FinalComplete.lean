/-
  LeanVM.Guest.B1.Pcs.FinalComplete

  `pcs_final`, completely: on a memory holding what an honest run of the final level writes, and
  its callees' relations at their honest words, the function relates its arguments to the closing
  claim and the final polynomial at the closing point.
-/

module

public import LeanVM.Guest.B1.Pcs.Final
public import LeanVM.Guest.B1.Pcs.LevelPartsC
import LeanVM.Guest.B1.Fs.MessageComplete
import LeanVM.Guest.B1.Eq.FoldFinal
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `pcs_final`, completely

The converse of `Final.lean`, at the relation.

* `FinalWords`: the words of a call, those its body loads, allocates and gets back from its
  callees; `finalVal rd W`: the body's honest valuation, in three runs: the head's values
  (`finalHeadVals`, the values `0 .. 48`), the inline grind's own (`gcVals`, `49 .. 97`), the
  tail's (`finalTailVals`, from the positions' pointer `98`).
* **`final_body_complete`**: at that valuation the body holds, under any call relation that holds
  of the nine calls at the words: the record's and the shape's cells loaded, the range checks on a
  memory defined below `2^κ`, `11 ≤ κ` (`LowDef`), the proof-of-work lane passing the query grind.
* `pcs_final_complete_of_calls`: so does the function's relation.
* **`pcs_final_complete`**: for `2^n` words, `16 ≤ n ≤ 32`, on the final level's start and shape,
  the final polynomial at the cursor and at its buffer with its scaled copy, the query nonce and
  its grind passing, the closing challenges after the level's in `pt`, and the relations of
  `pcs_fold_rounds`, `level_positions`, `pcs_tree`, `final_folds` and `pcs_closing` at these words,
  whose converses are their packages', `pcs_final` returns the closing claim and the polynomial
  at the closing challenges.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (dsObserve challengeOf)
open LeanVM.Guest.B1.Whir (osParams queryGrind AllOk StmtOk allOk_append allOk_cons allOk_nil
  holdsList_flat_ret)
open LeanPcs

@[expose] public section

/-! ## The honest valuation -/

/-- **The words of a `pcs_final` call**: its record `lv`, shape `ls`, point `pt` and the tables;
the record's sponge, cursor and claim; the shape's counts, as exponents, and its two selectors;
the three buffers; what the fold rounds, the message, the positions, the tree, the closing rounds
and the polynomial's evaluation return. -/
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
  nodes : ℕ
  yi : ℕ
  wsel : E
  capsel : E
  fmsg : E
  hs : E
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
  p4 : E
  claimF : E
  res : E

/-- The honest values `0 .. 48` of the body: the parameters, the record's start and the shape's
counts, the buffers, the six range checks' words, `g^PCS_FOLD`, the fold rounds' and the
message's returns. -/
noncomputable def finalHeadVals (rd : Reader) (W : FinalWords) : List E :=
  [W.lv, W.ls, W.pt, W.tabs, gen ^ W.yi,
    W.fs0, W.cur, W.claim, gen ^ W.bits, gen ^ W.sq, gen ^ W.pair, gen ^ W.q, gen ^ W.nodes,
    W.wsel, W.fmsg, W.hs, W.queries,
    rcBound pcsGrindArms, (rcLow rd W.bits pcsGrindArms).1, (rcLow rd W.bits pcsGrindArms).2.1,
    (rcLow rd W.bits pcsGrindArms).2.2,
    rcBound pcsYrCap, (rcLow rd W.yi pcsYrCap).1, (rcLow rd W.yi pcsYrCap).2.1,
    (rcLow rd W.yi pcsYrCap).2.2,
    rcBound pcsPairs, (rcLow rd W.pair pcsPairs).1, (rcLow rd W.pair pcsPairs).2.1,
    (rcLow rd W.pair pcsPairs).2.2,
    rcBound (guest_const% PCS_SQZ_CAP), (rcLow rd W.sq (guest_const% PCS_SQZ_CAP)).1,
    (rcLow rd W.sq (guest_const% PCS_SQZ_CAP)).2.1, (rcLow rd W.sq (guest_const% PCS_SQZ_CAP)).2.2,
    rcBound (2 ^ pcsQBits), (rcLow rd W.q (2 ^ pcsQBits)).1, (rcLow rd W.q (2 ^ pcsQBits)).2.1,
    (rcLow rd W.q (2 ^ pcsQBits)).2.2,
    rcBound (2 ^ (pcsCapMin + pcsCaps - 1) + 1),
    (rcLow rd W.nodes (2 ^ (pcsCapMin + pcsCaps - 1) + 1)).1,
    (rcLow rd W.nodes (2 ^ (pcsCapMin + pcsCaps - 1) + 1)).2.1,
    (rcLow rd W.nodes (2 ^ (pcsCapMin + pcsCaps - 1) + 1)).2.2,
    gen ^ pcsFold, W.p1, W.cur1, W.claim1, W.w0, W.pow0, W.p2, W.cur2]

/-- The honest values of the body from the positions' pointer on: the scaled copy's return, the
cap's selector, the tree's root and its pin's terms, the checks' return, the closing point's
pointer, the closing rounds' returns, the polynomial's value, and the two returned words. -/
def finalTailVals (W : FinalWords) : List E :=
  [W.p3, 0, W.capsel, W.r0, W.r1, W.r2, W.r0 * word 1 0 1 + W.r1 * word 0 1, word 1 0 1,
    W.r0 * word 1 0 1, word 0 1, W.r1 * word 0 1, W.r0 * word 1 0 1 + W.r1 * word 0 1, W.r2, 0,
    gen ^ pcsFold, W.pt * gen ^ pcsFold, W.p4, W.claimF, gen ^ pcsFold, W.pt * gen ^ pcsFold,
    W.res, W.claimF, W.res]

/-- **The honest valuation of `pcs_final`'s body**: the head's values, the inline grind's own on
the proof-of-work lane, then the tail's. -/
noncomputable def finalVal (rd : Reader) (W : FinalWords) : Val :=
  setl (setv (Val.ofArgs (finalHeadVals rd W)) 49 49
    (fun i ↦ gcVals rd queryGrind W.pow0 W.tabs (i + 2))) 98 (finalTailVals W)

section FinalVal

variable {rd : Reader} {W : FinalWords}

theorem finalVal_head {k : ℕ} (hk : k < 49) :
    finalVal rd W (.n k) = (finalHeadVals rd W).getD k 0 := by
  unfold finalVal setl
  rw [set_n_lt (by omega), set_n_lt hk]
  rfl

theorem finalVal_gc {k : ℕ} (h2 : 2 ≤ k) (hk : k < 51) :
    finalVal rd W (.n (49 + k - 2)) = gcVals rd queryGrind W.pow0 W.tabs k := by
  unfold finalVal setl
  rw [set_n_lt (by omega), set_n_in (by omega) (by omega), show 49 + k - 2 - 49 + 2 = k by omega]

theorem finalVal_tail {k : ℕ} (h1 : 98 ≤ k) (h2 : k < 121) :
    finalVal rd W (.n k) = (finalTailVals W).getD (k - 98) 0 := by
  have hlen : (finalTailVals W).length = 23 := rfl
  unfold finalVal setl
  rw [set_n_in h1 (by rw [hlen]; omega)]

end FinalVal

/-! ## The body -/

/-- **`pcs_final`'s body holds at its honest valuation**, under a call relation that holds of its
calls at the words `W`: on a memory defined below `2^κ`, `11 ≤ κ`, the record's and the shape's
cells hold the words, the counts are within their range checks, the window table is at `tabs`, and
the proof-of-work lane is in `K` and passes the query grind. -/
theorem final_body_complete {κ : ℕ} (hκ : 11 ≤ κ) {rd : Reader} (hlow : LowDef κ rd)
    {C : CallRel} (W : FinalWords)
    (lFs : LoadHolds rd W.lv lvFs W.fs0) (lCur : LoadHolds rd W.lv lvCursor W.cur)
    (lClaim : LoadHolds rd W.lv lvClaim W.claim)
    (lLo : LoadHolds rd W.lv lvRootLo (W.r0 * y⁻¹ + W.r1 * y))
    (lHi : LoadHolds rd W.lv lvRootHi W.r2)
    (lGrind : LoadHolds rd W.ls lsGrind (gen ^ W.bits))
    (lSqz : LoadHolds rd W.ls lsSqz (gen ^ W.sq)) (lPair : LoadHolds rd W.ls lsPair (gen ^ W.pair))
    (lQ : LoadHolds rd W.ls lsQ (gen ^ W.q)) (lNodes : LoadHolds rd W.ls lsNodes (gen ^ W.nodes))
    (lW : LoadHolds rd W.ls lsW W.wsel) (lCap : LoadHolds rd W.ls lsCap W.capsel)
    (hbits : W.bits < pcsGrindArms) (hyi : W.yi < pcsYrCap) (hpair : W.pair < pcsPairs)
    (hsq : W.sq < guest_const% PCS_SQZ_CAP) (hq : W.q < 2 ^ pcsQBits)
    (hnodes : W.nodes < 2 ^ (pcsCapMin + pcsCaps - 1) + 1)
    (hwt : WinTabs rd W.tabs) (hpk : IsInK W.pow0)
    (hpow : (W.pow0.limb 0).lane.toNat % 2 ^ queryGrind = 0)
    (hfold : C (foldArms.getD W.bits 0) [W.fs0, W.cur, W.claim, W.pt, W.tabs, gen ^ pcsFold]
      [W.p1, W.cur1, W.claim1])
    (hmsg : C (messageArms.getD W.yi 0) [W.p1, W.cur1, W.fmsg] [W.w0, W.pow0, W.p2, W.cur2])
    (hpos : C (positionsArms.getD W.pair 0) [W.w0, W.p2, W.queries, W.tabs, gen ^ W.sq] [W.p3])
    (hscaled : C ((scaledTable.map (·.2)).getD W.yi 0) [W.fmsg, W.hs] [0])
    (htree : C fn_idx% «pcs_tree__L0_L5»
      [W.queries, W.pt, W.tabs, gen ^ W.q, gen ^ W.nodes, W.capsel, W.wsel] [W.r0, W.r1, W.r2])
    (hff : C ((finalFoldsTable.map (·.2.1)).getD W.yi 0) [W.queries, W.hs, gen ^ W.q] [0])
    (hclose : C ((closingTable.map (·.2)).getD W.yi 0)
      [W.p3, W.cur2, W.claim1, W.pt * gen ^ pcsFold] [W.p4, W.claimF])
    (hffm : C ((foldFinalMsgNames.map (·.1)).getD W.yi 0) [W.fmsg, W.pt * gen ^ pcsFold]
      [W.res]) :
    (osParams 5).map (finalVal rd W) = [W.lv, W.ls, W.pt, W.tabs, gen ^ W.yi] ∧
      AllOk C rd (finalVal rd W) finalFlat ∧
      [finalVal rd W (.n 119), finalVal rd W (.n 120)] = [W.claimF, W.res] := by
  have H : ∀ k, k < 49 → finalVal rd W (.n k) = (finalHeadVals rd W).getD k 0 :=
    fun k hk ↦ finalVal_head hk
  have T : ∀ k, 98 ≤ k → k < 121 → finalVal rd W (.n k) = (finalTailVals W).getD (k - 98) 0 :=
    fun k h1 h2 ↦ finalVal_tail h1 h2
  have hpf : pcsFold < 64 := by decide
  have h11 : (2 : ℕ) ^ 11 ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ
  have hlm : W.yi < messageArms.length := by
    simp only [messageArms, List.length_map, List.length_range]
    exact hyi
  have hls : W.yi < (scaledTable.map (·.2)).length := hyi
  have hlf : W.yi < (finalFoldsTable.map (·.2.1)).length := hyi
  have hlc : W.yi < (closingTable.map (·.2)).length := hyi
  have hle : W.yi < (foldFinalMsgNames.map (·.1)).length := hyi
  refine ⟨?_, ?_, ?_⟩
  · show [finalVal rd W (.n 0), finalVal rd W (.n 1), finalVal rd W (.n 2), finalVal rd W (.n 3),
      finalVal rd W (.n 4)] = _
    rw [H 0 (by omega), H 1 (by omega), H 2 (by omega), H 3 (by omega), H 4 (by omega)]
    rfl
  · simp only [finalFlat, allOk_append]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- the record's start and the shape's counts
      simp only [finalLoads, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
      exact ⟨by rw [H 0 (by omega), H 5 (by omega)]; exact lFs,
        by rw [H 0 (by omega), H 6 (by omega)]; exact lCur,
        by rw [H 0 (by omega), H 7 (by omega)]; exact lClaim,
        by rw [H 1 (by omega), H 8 (by omega)]; exact lGrind,
        by rw [H 1 (by omega), H 9 (by omega)]; exact lSqz,
        by rw [H 1 (by omega), H 10 (by omega)]; exact lPair,
        by rw [H 1 (by omega), H 11 (by omega)]; exact lQ,
        by rw [H 1 (by omega), H 12 (by omega)]; exact lNodes,
        by rw [H 1 (by omega), H 13 (by omega)]; exact lW⟩
    · -- the buffers and the range checks
      simp only [finalChecks, allOk_append]
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simp only [allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
      · exact rcT_complete hlow (le_trans (by decide) h11) (by decide) hbits
          (by rw [H 8 (by omega)]; rfl) (by rw [H 17 (by omega)]; rfl)
          (by rw [H 18 (by omega)]; rfl) (by rw [H 19 (by omega)]; rfl)
          (by rw [H 20 (by omega)]; rfl)
      · exact rcT_complete hlow (le_trans (by decide) h11) (by decide) hyi
          (by rw [H 4 (by omega)]; rfl) (by rw [H 21 (by omega)]; rfl)
          (by rw [H 22 (by omega)]; rfl) (by rw [H 23 (by omega)]; rfl)
          (by rw [H 24 (by omega)]; rfl)
      · exact rcT_complete hlow (le_trans (by decide) h11) (by decide) hpair
          (by rw [H 10 (by omega)]; rfl) (by rw [H 25 (by omega)]; rfl)
          (by rw [H 26 (by omega)]; rfl) (by rw [H 27 (by omega)]; rfl)
          (by rw [H 28 (by omega)]; rfl)
      · exact rcT_complete hlow (le_trans (by decide) h11) (by decide) hsq
          (by rw [H 9 (by omega)]; rfl) (by rw [H 29 (by omega)]; rfl)
          (by rw [H 30 (by omega)]; rfl) (by rw [H 31 (by omega)]; rfl)
          (by rw [H 32 (by omega)]; rfl)
      · exact rcT_complete hlow (le_trans (by decide) h11) (by decide) hq
          (by rw [H 11 (by omega)]; rfl) (by rw [H 33 (by omega)]; rfl)
          (by rw [H 34 (by omega)]; rfl) (by rw [H 35 (by omega)]; rfl)
          (by rw [H 36 (by omega)]; rfl)
      · exact rcT_complete hlow (le_trans (by decide) h11) (by decide) hnodes
          (by rw [H 12 (by omega)]; rfl) (by rw [H 37 (by omega)]; rfl)
          (by rw [H 38 (by omega)]; rfl) (by rw [H 39 (by omega)]; rfl)
          (by rw [H 40 (by omega)]; rfl)
    · -- the fold rounds and the message
      simp only [finalMessage, allOk_cons, allOk_nil, and_true]
      refine ⟨?_, dispatch_of (by rw [length_foldArms]; exact hbits)
        (by rw [H 8 (by omega)]; rfl) ?_,
        dispatch_of hlm (by rw [H 4 (by omega)]; rfl) ?_⟩
      · show finalVal rd W (.n 41) = word (2 ^ pcsFold) 0
        rw [H 41 (by omega), word_two_pow hpf]
        rfl
      · simp only [List.map_cons, List.map_nil]
        rw [H 5 (by omega), H 6 (by omega), H 7 (by omega), H 2 (by omega), H 3 (by omega),
          H 41 (by omega), H 42 (by omega), H 43 (by omega), H 44 (by omega)]
        exact hfold
      · simp only [List.map_cons, List.map_nil]
        rw [H 42 (by omega), H 43 (by omega), H 14 (by omega), H 45 (by omega), H 46 (by omega),
          H 47 (by omega), H 48 (by omega)]
        exact hmsg
    · -- the query grind
      exact queryGrind_complete hκ hlow (pow := W.pow0) (tb := W.tabs)
        (by rw [H 46 (by omega)]; rfl) (by rw [H 3 (by omega)]; rfl) hwt hpk hpow
        fun k h2 hk ↦ finalVal_gc h2 hk
    · -- the queries
      simp only [finalQueries, allOk_cons, allOk_nil, and_true, Nat.reduceAdd]
      refine ⟨dispatch_of (by rw [length_positionsArms]; exact hpair)
          (by rw [H 10 (by omega)]; rfl) ?_,
        dispatch_of hls (by rw [H 4 (by omega)]; rfl) ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        dispatch_of hlf (by rw [H 4 (by omega)]; rfl) ?_⟩
      · simp only [List.map_cons, List.map_nil]
        rw [H 45 (by omega), H 47 (by omega), H 16 (by omega), H 3 (by omega), H 9 (by omega),
          T 98 (by omega) (by omega)]
        exact hpos
      · simp only [List.map_cons, List.map_nil]
        rw [H 14 (by omega), H 15 (by omega), T 99 (by omega) (by omega)]
        exact hscaled
      · show LoadHolds rd (finalVal rd W (.n 1)) lsCap (finalVal rd W (.n 100))
        rw [H 1 (by omega), T 100 (by omega) (by omega)]
        exact lCap
      · show C _ ([.n 16, .n 2, .n 3, .n 11, .n 12, .n 100, .n 13].map (finalVal rd W))
          ([.n 101, .n 102, .n 103].map (finalVal rd W))
        simp only [List.map_cons, List.map_nil]
        rw [H 16 (by omega), H 2 (by omega), H 3 (by omega), H 11 (by omega), H 12 (by omega),
          H 13 (by omega), T 100 (by omega) (by omega), T 101 (by omega) (by omega),
          T 102 (by omega) (by omega), T 103 (by omega) (by omega)]
        exact htree
      · show LoadHolds rd (finalVal rd W (.n 0)) lvRootLo (finalVal rd W (.n 104))
        rw [H 0 (by omega), T 104 (by omega) (by omega)]
        show LoadHolds rd W.lv lvRootLo (W.r0 * word 1 0 1 + W.r1 * word 0 1)
        rw [word_y_inv, word_y]
        exact lLo
      · show finalVal rd W (.n 105) = word 1 0 1
        rw [T 105 (by omega) (by omega)]
        rfl
      · show finalVal rd W (.n 106) = finalVal rd W (.n 101) * finalVal rd W (.n 105)
        rw [T 106 (by omega) (by omega), T 101 (by omega) (by omega), T 105 (by omega) (by omega)]
        rfl
      · show finalVal rd W (.n 107) = word 0 1
        rw [T 107 (by omega) (by omega)]
        rfl
      · show finalVal rd W (.n 108) = finalVal rd W (.n 102) * finalVal rd W (.n 107)
        rw [T 108 (by omega) (by omega), T 102 (by omega) (by omega), T 107 (by omega) (by omega)]
        rfl
      · show finalVal rd W (.n 109) = finalVal rd W (.n 106) + finalVal rd W (.n 108)
        rw [T 109 (by omega) (by omega), T 106 (by omega) (by omega), T 108 (by omega) (by omega)]
        rfl
      · show finalVal rd W (.n 104) + finalVal rd W (.n 109) = 0
        rw [T 104 (by omega) (by omega), T 109 (by omega) (by omega)]
        exact e_add_self _
      · show LoadHolds rd (finalVal rd W (.n 0)) lvRootHi (finalVal rd W (.n 110))
        rw [H 0 (by omega), T 110 (by omega) (by omega)]
        exact lHi
      · show finalVal rd W (.n 110) + finalVal rd W (.n 103) = 0
        rw [T 110 (by omega) (by omega), T 103 (by omega) (by omega)]
        exact e_add_self _
      · simp only [List.map_cons, List.map_nil]
        rw [H 16 (by omega), H 15 (by omega), H 11 (by omega), T 111 (by omega) (by omega)]
        exact hff
    · -- the closing rounds and the polynomial at their challenges
      simp only [finalClosing, allOk_cons, allOk_nil, and_true, Nat.reduceAdd]
      refine ⟨?_, ?_, dispatch_of hlc (by rw [H 4 (by omega)]; rfl) ?_, ?_, ?_,
        dispatch_of hle (by rw [H 4 (by omega)]; rfl) ?_, ?_, ?_⟩
      · show finalVal rd W (.n 112) = word (2 ^ pcsFold) 0
        rw [T 112 (by omega) (by omega), word_two_pow hpf]
        rfl
      · show finalVal rd W (.n 113) = finalVal rd W (.n 2) * finalVal rd W (.n 112)
        rw [T 113 (by omega) (by omega), H 2 (by omega), T 112 (by omega) (by omega)]
        rfl
      · simp only [List.map_cons, List.map_nil]
        rw [T 98 (by omega) (by omega), H 48 (by omega), H 44 (by omega),
          T 113 (by omega) (by omega), T 114 (by omega) (by omega), T 115 (by omega) (by omega)]
        exact hclose
      · show finalVal rd W (.n 116) = word (2 ^ pcsFold) 0
        rw [T 116 (by omega) (by omega), word_two_pow hpf]
        rfl
      · show finalVal rd W (.n 117) = finalVal rd W (.n 2) * finalVal rd W (.n 116)
        rw [T 117 (by omega) (by omega), H 2 (by omega), T 116 (by omega) (by omega)]
        rfl
      · simp only [List.map_cons, List.map_nil]
        rw [H 14 (by omega), T 117 (by omega) (by omega), T 118 (by omega) (by omega)]
        exact hffm
      · show finalVal rd W (.n 119) = finalVal rd W (.n 115)
        rw [T 119 (by omega) (by omega), T 115 (by omega) (by omega)]
        rfl
      · show finalVal rd W (.n 120) = finalVal rd W (.n 118)
        rw [T 120 (by omega) (by omega), T 118 (by omega) (by omega)]
        rfl
  · rw [T 119 (by omega) (by omega), T 120 (by omega) (by omega)]
    rfl

/-- **`pcs_final`'s relation holds** of the words `W`, where its body's loads, range checks and
grind do and its callees' relations hold at the words (`final_body_complete`'s hypotheses, at the
program's relation). -/
theorem pcs_final_complete_of_calls {κ : ℕ} (hκ : 11 ≤ κ) {rd : Reader} (hlow : LowDef κ rd)
    (W : FinalWords)
    (lFs : LoadHolds rd W.lv lvFs W.fs0) (lCur : LoadHolds rd W.lv lvCursor W.cur)
    (lClaim : LoadHolds rd W.lv lvClaim W.claim)
    (lLo : LoadHolds rd W.lv lvRootLo (W.r0 * y⁻¹ + W.r1 * y))
    (lHi : LoadHolds rd W.lv lvRootHi W.r2)
    (lGrind : LoadHolds rd W.ls lsGrind (gen ^ W.bits))
    (lSqz : LoadHolds rd W.ls lsSqz (gen ^ W.sq)) (lPair : LoadHolds rd W.ls lsPair (gen ^ W.pair))
    (lQ : LoadHolds rd W.ls lsQ (gen ^ W.q)) (lNodes : LoadHolds rd W.ls lsNodes (gen ^ W.nodes))
    (lW : LoadHolds rd W.ls lsW W.wsel) (lCap : LoadHolds rd W.ls lsCap W.capsel)
    (hbits : W.bits < pcsGrindArms) (hyi : W.yi < pcsYrCap) (hpair : W.pair < pcsPairs)
    (hsq : W.sq < guest_const% PCS_SQZ_CAP) (hq : W.q < 2 ^ pcsQBits)
    (hnodes : W.nodes < 2 ^ (pcsCapMin + pcsCaps - 1) + 1)
    (hwt : WinTabs rd W.tabs) (hpk : IsInK W.pow0)
    (hpow : (W.pow0.limb 0).lane.toNat % 2 ^ queryGrind = 0)
    (hfold : coreProgram.Rel rd (foldArms.getD W.bits 0)
      [W.fs0, W.cur, W.claim, W.pt, W.tabs, gen ^ pcsFold] [W.p1, W.cur1, W.claim1])
    (hmsg : coreProgram.Rel rd (messageArms.getD W.yi 0) [W.p1, W.cur1, W.fmsg]
      [W.w0, W.pow0, W.p2, W.cur2])
    (hpos : coreProgram.Rel rd (positionsArms.getD W.pair 0)
      [W.w0, W.p2, W.queries, W.tabs, gen ^ W.sq] [W.p3])
    (hscaled : coreProgram.Rel rd ((scaledTable.map (·.2)).getD W.yi 0) [W.fmsg, W.hs] [0])
    (htree : coreProgram.Rel rd fn_idx% «pcs_tree__L0_L5»
      [W.queries, W.pt, W.tabs, gen ^ W.q, gen ^ W.nodes, W.capsel, W.wsel] [W.r0, W.r1, W.r2])
    (hff : coreProgram.Rel rd ((finalFoldsTable.map (·.2.1)).getD W.yi 0)
      [W.queries, W.hs, gen ^ W.q] [0])
    (hclose : coreProgram.Rel rd ((closingTable.map (·.2)).getD W.yi 0)
      [W.p3, W.cur2, W.claim1, W.pt * gen ^ pcsFold] [W.p4, W.claimF])
    (hffm : coreProgram.Rel rd ((foldFinalMsgNames.map (·.1)).getD W.yi 0)
      [W.fmsg, W.pt * gen ^ pcsFold] [W.res]) :
    coreProgram.Rel rd fn_idx% «pcs_final» [W.lv, W.ls, W.pt, W.tabs, gen ^ W.yi]
      [W.claimF, W.res] := by
  obtain ⟨fn, hfind, hps, hbody⟩ := pcs_final_body
  obtain ⟨hargs, hok, hret⟩ := final_body_complete hκ hlow (C := coreProgram.Rel rd) W lFs lCur
    lClaim lLo lHi lGrind lSqz lPair lQ lNodes lW lCap hbits hyi hpair hsq hq hnodes hwt hpk hpow
    hfold hmsg hpos hscaled htree hff hclose hffm
  rw [rel_iff_fnSem hfind]
  refine ⟨finalVal rd W, by rw [hps]; exact hargs, ?_⟩
  rw [hbody, finalBody, holdsList_flat_ret _ finalFlat_flat]
  exact ⟨hok, hret⟩

/-! ## The final level -/

/-- **`pcs_final` is complete**: for `2^n` words, `16 ≤ n ≤ 32`, on a memory defined below `2^κ`,
`11 ≤ κ`, holding the final level's start `st` at `lv`, its shape at `ls` and the window table.
With `Y` the final polynomial's variables:

* the fold rounds' call returns a pointer `p1` to the capacity of `S1`, the cursor `cur1` and the
  claim `claim1`;
* the final polynomial `fold`, of `2^Y` words, is at `cur1` and in its buffer `fmsg`, its scaled
  copy at `hs`, the query nonce `nn` after it at `cur1`, its grind passing, and `p2` is a run of
  the nonce's permutation's state `Q`;
* the positions' call, on `Q`'s challenge, returns the pointer `p3`; the tree's call returns the
  record's root; `final_folds` holds of the queries and the scaled copy;
* the closing rounds' call returns `p4` and the claim `claimF`, and their challenges `tail` are
  after the level's in `pt`.

Then `pcs_final` returns `claimF` and the polynomial at `tail`. -/
theorem pcs_final_complete {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {κ : ℕ} (hκ : 11 ≤ κ)
    {rd : Reader} (hlow : LowDef κ rd) {lv ls pt tabs : E} {st : LevelStart}
    (hst : LevelStartAt rd lv st) (hshape : LevelShapeAt rd ls n (levelCount n - 1))
    (hwt : WinTabs rd tabs) {p1 cur1 claim1 : E}
    (hfold : coreProgram.Rel rd (foldArms.getD (levelFoldGrind n (levelCount n - 1)) 0)
      [st.fs, st.cursor, st.claim, pt, tabs, gen ^ pcsFold] [p1, cur1, claim1])
    {S1 : KeccakState} (hcap : CapAt rd p1 (capOf S1)) {fold : List E}
    (hfl : fold.length = 2 ^ residualVars n) {fmsg : E} (hfR : ReadsAt rd cur1 fold)
    (hfO : ReadsAt rd fmsg fold) {nn : E} (hnn : LoadHolds rd cur1 (2 ^ residualVars n) nn)
    (hgok : ((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).GrindOk Whir.queryGrindingBits nn)
    {p2 : E} (hp2 : StateAt rd p2 (((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn))
    {queries p3 : E}
    (hpos : coreProgram.Rel rd (positionsArms.getD (levelPair n (levelCount n - 1)) 0)
      [challengeOf (((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn), p2, queries, tabs,
        gen ^ levelSqueezes n (levelCount n - 1)] [p3])
    {hs : E} (hhs : ∀ c < 2 ^ residualVars n, LoadHolds rd hs c
      (fold.getD c 0 * ofK (hsNorm (residualVars n) (residualVars n) c)))
    (htree : coreProgram.Rel rd fn_idx% «pcs_tree__L0_L5»
      (queries :: pt :: tabs :: treeShapeArgs n (levelCount n - 1)) (digestOdd st.root))
    (hff : coreProgram.Rel rd ((finalFoldsTable.map (·.2.2)).getD (residualVars n - 1) 0)
      [queries, hs, gen ^ levelQueries n (levelCount n - 1)] [])
    {p4 claimF : E}
    (hclose : coreProgram.Rel rd ((closingTable.map (·.2)).getD (residualVars n - 1) 0)
      [p3, cur1 * gen ^ (2 ^ residualVars n + 1), claim1, pt * gen ^ pcsFold] [p4, claimF])
    {tail : List E} (htl : tail.length = residualVars n)
    (htailR : ReadsAt rd (pt * gen ^ pcsFold) tail) :
    coreProgram.Rel rd fn_idx% «pcs_final» [lv, ls, pt, tabs, gen ^ (residualVars n - 1)]
      [claimF, multilinearEval fold tail] := by
  -- the level's numbers
  obtain ⟨hc2, hc6⟩ := levelCount_bounds h16 h32
  set i := levelCount n - 1 with hid
  have hi : i < levelCount n := by omega
  obtain ⟨-, hy1, hy5⟩ := levelVars_last h16 h32
  set Y := residualVars n with hY
  obtain ⟨-, hQlt, -, hGlt, hPlt, -, -, -, -, hCmax, -⟩ := levelTables h16 h32 hi
  have hyi : Y - 1 < pcsYrCap := by
    have : pcsYrCap = 5 := rfl
    omega
  have hYY : Y - 1 + 1 = Y := by omega
  obtain ⟨tFs, tCur, tClaim, tLo, tHi⟩ := hst
  obtain ⟨sQ, -, -, sSqz, sGrind, sPair, sNodes, sW, sCap, -⟩ := hshape
  obtain ⟨hlo, hhi⟩ := digestOdd_scalars st.root
    (r0 := (digestOdd st.root).getD 0 0) (r1 := (digestOdd st.root).getD 1 0)
    (r2 := (digestOdd st.root).getD 2 0) rfl
  set Q := ((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn with hQd
  -- the callees whose meanings are exact
  have hmsg : coreProgram.Rel rd (messageArms.getD (Y - 1) 0) [p1, cur1, fmsg]
      [challengeOf Q, powLane Q, p2, cur1 * gen ^ (2 ^ Y + 1)] := by
    have hlm : Y - 1 < messageArms.length := by
      simp only [messageArms, List.length_map, List.length_range]
      exact hyi
    have ha : messageArms.getD (Y - 1) 0 = omName (2 ^ Y, 1) := by
      rw [List.getD_eq_getElem _ _ hlm]
      simp only [messageArms, List.getElem_map, List.getElem_range]
      rw [hYY]
    have hom : omState (Fs.ofWords (capOf S1)) fold (if (1 : ℕ) = 1 then some nn else none) =
        Q := by
      rw [(sim_ofWords S1).omState]
      rfl
    rw [ha]
    exact (opening_message_holds _ (message_deployed hy1 hy5) rd _ _).mpr
      ⟨fold, hfl, hfR, hfO, nn, fun _ ↦ hnn, capOf S1, hcap, p2, by rw [hom]; exact hp2,
        by rw [hom]⟩
  have hscaled : coreProgram.Rel rd ((scaledTable.map (·.2)).getD (Y - 1) 0) [fmsg, hs] [0] := by
    have hlt : Y - 1 < scaledTable.length := hyi
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map]
    refine pcs_final_scaled_complete _ (List.getElem_mem hlt) rd (fun c ↦ fold.getD c 0)
      fun c hc ↦ ?_
    rw [scaledTable_idx, hYY] at hc ⊢
    have hc' : c < fold.length := by rw [hfl]; exact hc
    exact ⟨by rw [List.getD_eq_getElem _ _ hc']; exact hfO c hc', hhs c hc⟩
  have hffc : coreProgram.Rel rd ((finalFoldsTable.map (·.2.1)).getD (Y - 1) 0)
      [queries, hs, gen ^ levelQueries n i] [0] := by
    have hlt : Y - 1 < finalFoldsTable.length := hyi
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map] at hff
    exact pcs_final_folds_complete _ (List.getElem_mem hlt) rd hff
  have hffm : coreProgram.Rel rd ((foldFinalMsgNames.map (·.1)).getD (Y - 1) 0)
      [fmsg, pt * gen ^ pcsFold] [multilinearEval fold tail] := by
    have hlt : Y - 1 < foldFinalMsgNames.length := hyi
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map]
    refine (fold_final_msg_holds _ (List.getElem_mem hlt) rd _ _).mpr ?_
    rw [foldFinalMsgNames_idx, hYY]
    exact ⟨fold, tail, hfl, htl, hfO, htailR, rfl⟩
  -- the words
  have hnodes : 2 ^ levelCapDepth n i < 2 ^ (pcsCapMin + pcsCaps - 1) + 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show levelCapDepth n i ≤ pcsCapMin + pcsCaps - 1 by omega)
    omega
  exact pcs_final_complete_of_calls hκ hlow
    { lv := lv, ls := ls, pt := pt, tabs := tabs, fs0 := st.fs, cur := st.cursor,
      claim := st.claim, bits := levelFoldGrind n i, sq := levelSqueezes n i,
      pair := levelPair n i, q := levelQueries n i, nodes := 2 ^ levelCapDepth n i, yi := Y - 1,
      wsel := gen ^ (levelWindows n i - 1), capsel := gen ^ (levelCapDepth n i - pcsCapMin),
      fmsg := fmsg, hs := hs, queries := queries, p1 := p1, cur1 := cur1, claim1 := claim1,
      w0 := challengeOf Q, pow0 := powLane Q, p2 := p2, cur2 := cur1 * gen ^ (2 ^ Y + 1),
      p3 := p3, r0 := (digestOdd st.root).getD 0 0, r1 := (digestOdd st.root).getD 1 0,
      r2 := (digestOdd st.root).getD 2 0, p4 := p4, claimF := claimF,
      res := multilinearEval fold tail }
    tFs tCur tClaim (by rw [hlo]; exact tLo) (by rw [hhi]; exact tHi) sGrind sSqz sPair sQ sNodes
    sW sCap hGlt hyi hPlt (levelSqueezes_lt h16 h32 hi) hQlt hnodes hwt (powLane_isInK Q)
    ((grindOk_iff nn).mp hgok) hfold hmsg hpos hscaled htree hffc hclose hffm

end
end LeanVM.Guest.B1.Pcs
