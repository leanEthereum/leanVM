/-
  LeanVM.Guest.B1.Pcs.FinalComplete

  `pcs_final`, completely: on a memory holding what an honest run of the final level writes, the
  function's body holds at its honest valuation, its calls unconstrained, and returns the closing
  claim and the final polynomial at the closing point.
-/

module

public import LeanVM.Guest.B1.Pcs.Final
public import LeanVM.Guest.B1.Pcs.LevelPartsC
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.StmtsAppend
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD

/-!
# `pcs_final`, completely

The converse of `Final.lean`, at the body.

* `FinalWords`: the words of a call, those its body loads, allocates and gets back from its
  callees.
* `finalRuns rd W`, `finalVal rd W`: the body's honest valuation, by its runs: each named value's
  word, and the words of each range check and of the inline grind from its first value on
  (`valOfRuns`).
* `FinalValAt`, `finalVal_at`: a valuation that holds those runs, and the values a proof reads of
  it, each named for what it holds.
* `FinalWords.Ok`, `FinalMem`: the words are an honest final level's, and the memory holds them.
* **`final_body_complete`**: at that valuation the body holds, its calls unconstrained, on a memory
  defined below `2^16` (`LowDef`) that holds the words: `finalLoads_holds`, `finalChecks_holds`,
  `finalMessage_holds`, `finalQueries_holds`, `finalClosing_holds`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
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
  word0 : E
  pow0 : E
  p2 : E
  cur2 : E
  p3 : E
  r0 : E
  r1 : E
  r2 : E
  claimF : E
  res : E

/-- **The honest runs of `pcs_final`'s body** on the words `W`, in the body's order: each named
value's word, and the words of each range check and of the inline grind from its first value
on. -/
noncomputable def finalRuns (rd : Reader) (W : FinalWords) : List (ℕ × List E) :=
  [(FinalV.lv, [W.lv]), (FinalV.ls, [W.ls]), (FinalV.pt, [W.pt]), (FinalV.tabs, [W.tabs]),
    (FinalV.yrsel, [gen ^ W.yi]), (FinalV.fs0, [W.fs0]), (FinalV.cur, [W.cur]),
    (FinalV.claim, [W.claim]), (FinalV.grind, [gen ^ W.bits]), (FinalV.stored, [gen ^ W.sq]),
    (FinalV.pair, [gen ^ W.pair]), (FinalV.nq, [gen ^ W.q]), (FinalV.wsel, [W.wsel]),
    (FinalV.fmsg, [W.fmsg]), (FinalV.queries, [W.queries]),
    (FinalV.rcGrind, rcRun rd W.bits pcsGrindArms), (FinalV.rcYrsel, rcRun rd W.yi pcsYrCap),
    (FinalV.rcPair, rcRun rd W.pair pcsPairs),
    (FinalV.rcStored, rcRun rd W.sq (guest_const% PCS_SQZ_CAP - 2)),
    (FinalV.rcNq, rcRun rd W.q (2 ^ pcsQBits)),
    (FinalV.foldG, [gen ^ pcsFold]), (FinalV.p1, [W.p1]), (FinalV.cur1, [W.cur1]),
    (FinalV.claim1, [W.claim1]), (FinalV.word0, [W.word0]), (FinalV.pow0, [W.pow0]),
    (FinalV.p2, [W.p2]), (FinalV.cur2, [W.cur2]), (FinalV.grind0, gcRun rd W.pow0 W.tabs),
    (FinalV.sqzTwo, [gen ^ 2]), (FinalV.sqzG, [gen ^ (W.sq + 2)]), (FinalV.p3, [W.p3]),
    (FinalV.capsel, [W.capsel]), (FinalV.r0, [W.r0]), (FinalV.r1, [W.r1]), (FinalV.r2, [W.r2]),
    (FinalV.pinLo, [W.r0 * word 1 0 1 + W.r1 * word 0 1]), (FinalV.yInv, [word 1 0 1]),
    (FinalV.r0y, [W.r0 * word 1 0 1]), (FinalV.y, [word 0 1]), (FinalV.r1y, [W.r1 * word 0 1]),
    (FinalV.pinSum, [W.r0 * word 1 0 1 + W.r1 * word 0 1]), (FinalV.pinHi, [W.r2]),
    (FinalV.checked, [0]), (FinalV.tailG, [gen ^ pcsFold]), (FinalV.tail, [W.pt * gen ^ pcsFold]),
    (FinalV.claimF, [W.claimF]), (FinalV.res, [W.res]), (FinalV.retClaim, [W.claimF]),
    (FinalV.retRes, [W.res])]

/-- **The honest valuation of `pcs_final`'s body.** -/
noncomputable def finalVal (rd : Reader) (W : FinalWords) : Val := valOfRuns (finalRuns rd W)

/-! ## The valuation's values -/

/-- **A valuation holds the body's honest values**: each run of `finalRuns`, from its first value
on. -/
def FinalValAt (rd : Reader) (σ : Val) (W : FinalWords) : Prop :=
  ∀ b, RunIs σ b (runOf (finalRuns rd W) b)

/-- **The honest valuation's values.** -/
theorem finalVal_at (rd : Reader) (W : FinalWords) : FinalValAt rd (finalVal rd W) W :=
  valOfRuns_run (lo := 0) (rs := finalRuns rd W) rfl

namespace FinalValAt

variable {rd : Reader} {σ : Val} {W : FinalWords} (h : FinalValAt rd σ W)
include h

/-! The values a proof reads, each named for what it holds. -/

theorem lv : σ (.n FinalV.lv) = W.lv := (h FinalV.lv).head
theorem ls : σ (.n FinalV.ls) = W.ls := (h FinalV.ls).head
theorem pt : σ (.n FinalV.pt) = W.pt := (h FinalV.pt).head
theorem tabs : σ (.n FinalV.tabs) = W.tabs := (h FinalV.tabs).head
theorem yrsel : σ (.n FinalV.yrsel) = gen ^ W.yi := (h FinalV.yrsel).head
theorem fs0 : σ (.n FinalV.fs0) = W.fs0 := (h FinalV.fs0).head
theorem cur : σ (.n FinalV.cur) = W.cur := (h FinalV.cur).head
theorem claim : σ (.n FinalV.claim) = W.claim := (h FinalV.claim).head
theorem grind : σ (.n FinalV.grind) = gen ^ W.bits := (h FinalV.grind).head
theorem stored : σ (.n FinalV.stored) = gen ^ W.sq := (h FinalV.stored).head
theorem pair : σ (.n FinalV.pair) = gen ^ W.pair := (h FinalV.pair).head
theorem nq : σ (.n FinalV.nq) = gen ^ W.q := (h FinalV.nq).head
theorem wsel : σ (.n FinalV.wsel) = W.wsel := (h FinalV.wsel).head
theorem fmsg : σ (.n FinalV.fmsg) = W.fmsg := (h FinalV.fmsg).head
theorem queries : σ (.n FinalV.queries) = W.queries := (h FinalV.queries).head
theorem foldG : σ (.n FinalV.foldG) = gen ^ pcsFold := (h FinalV.foldG).head
theorem p1 : σ (.n FinalV.p1) = W.p1 := (h FinalV.p1).head
theorem cur1 : σ (.n FinalV.cur1) = W.cur1 := (h FinalV.cur1).head
theorem claim1 : σ (.n FinalV.claim1) = W.claim1 := (h FinalV.claim1).head
theorem word0 : σ (.n FinalV.word0) = W.word0 := (h FinalV.word0).head
theorem pow0 : σ (.n FinalV.pow0) = W.pow0 := (h FinalV.pow0).head
theorem p2 : σ (.n FinalV.p2) = W.p2 := (h FinalV.p2).head
theorem cur2 : σ (.n FinalV.cur2) = W.cur2 := (h FinalV.cur2).head
theorem sqzTwo : σ (.n FinalV.sqzTwo) = gen ^ 2 := (h FinalV.sqzTwo).head
theorem sqzG : σ (.n FinalV.sqzG) = gen ^ (W.sq + 2) := (h FinalV.sqzG).head
theorem p3 : σ (.n FinalV.p3) = W.p3 := (h FinalV.p3).head
theorem capsel : σ (.n FinalV.capsel) = W.capsel := (h FinalV.capsel).head
theorem r0 : σ (.n FinalV.r0) = W.r0 := (h FinalV.r0).head
theorem r1 : σ (.n FinalV.r1) = W.r1 := (h FinalV.r1).head
theorem r2 : σ (.n FinalV.r2) = W.r2 := (h FinalV.r2).head
theorem pinLo : σ (.n FinalV.pinLo) = W.r0 * word 1 0 1 + W.r1 * word 0 1 := (h FinalV.pinLo).head
theorem yInv : σ (.n FinalV.yInv) = word 1 0 1 := (h FinalV.yInv).head
theorem r0y : σ (.n FinalV.r0y) = W.r0 * word 1 0 1 := (h FinalV.r0y).head
theorem y : σ (.n FinalV.y) = word 0 1 := (h FinalV.y).head
theorem r1y : σ (.n FinalV.r1y) = W.r1 * word 0 1 := (h FinalV.r1y).head
theorem pinSum : σ (.n FinalV.pinSum) = W.r0 * word 1 0 1 + W.r1 * word 0 1 :=
  (h FinalV.pinSum).head
theorem pinHi : σ (.n FinalV.pinHi) = W.r2 := (h FinalV.pinHi).head
theorem checked : σ (.n FinalV.checked) = 0 := (h FinalV.checked).head
theorem tailG : σ (.n FinalV.tailG) = gen ^ pcsFold := (h FinalV.tailG).head
theorem tail : σ (.n FinalV.tail) = W.pt * gen ^ pcsFold := (h FinalV.tail).head
theorem claimF : σ (.n FinalV.claimF) = W.claimF := (h FinalV.claimF).head
theorem res : σ (.n FinalV.res) = W.res := (h FinalV.res).head
theorem retClaim : σ (.n FinalV.retClaim) = W.claimF := (h FinalV.retClaim).head
theorem retRes : σ (.n FinalV.retRes) = W.res := (h FinalV.retRes).head

/-! The range checks' runs. -/

theorem rcGrind : RunIs σ FinalV.rcGrind (rcRun rd W.bits pcsGrindArms) := h FinalV.rcGrind
theorem rcYrsel : RunIs σ FinalV.rcYrsel (rcRun rd W.yi pcsYrCap) := h FinalV.rcYrsel
theorem rcPair : RunIs σ FinalV.rcPair (rcRun rd W.pair pcsPairs) := h FinalV.rcPair
theorem rcStored : RunIs σ FinalV.rcStored (rcRun rd W.sq (guest_const% PCS_SQZ_CAP - 2)) :=
  h FinalV.rcStored
theorem rcNq : RunIs σ FinalV.rcNq (rcRun rd W.q (2 ^ pcsQBits)) := h FinalV.rcNq

/-- The inline grind's honest values. -/
theorem gc {k : ℕ} (h2 : 2 ≤ k) (hk : k < gcLen queryGrind) :
    σ (.n (FinalV.grind0 + k - 2)) = gcVals rd queryGrind W.pow0 W.tabs k :=
  gcVals_of_run (h FinalV.grind0) h2 hk

end FinalValAt

/-! ## The words and the memory -/

/-- **The words of a call are an honest final level's**: the counts within their range checks, and
the proof-of-work lane in `K`, passing the query grind. -/
structure FinalWords.Ok (W : FinalWords) : Prop where
  bits : W.bits < pcsGrindArms
  yi : W.yi < pcsYrCap
  pair : W.pair < pcsPairs
  sq : W.sq < guest_const% PCS_SQZ_CAP - 2
  q : W.q < 2 ^ pcsQBits
  powK : IsInK W.pow0
  pow : (W.pow0.limb 0).lane.toNat % 2 ^ queryGrind = 0

/-- **The memory holds the words of a call**: the record's start and its pinned root, the shape's
cells, and the window table. -/
structure FinalMem (rd : Reader) (W : FinalWords) : Prop where
  fs : LoadHolds rd W.lv lvFs W.fs0
  cur : LoadHolds rd W.lv lvCursor W.cur
  claim : LoadHolds rd W.lv lvClaim W.claim
  rootLo : LoadHolds rd W.lv lvRootLo (W.r0 * y⁻¹ + W.r1 * y)
  rootHi : LoadHolds rd W.lv lvRootHi W.r2
  grind : LoadHolds rd W.ls lsGrind (gen ^ W.bits)
  sqz : LoadHolds rd W.ls lsSqz (gen ^ W.sq)
  pair : LoadHolds rd W.ls lsPair (gen ^ W.pair)
  nq : LoadHolds rd W.ls lsQ (gen ^ W.q)
  wsel : LoadHolds rd W.ls lsW W.wsel
  capsel : LoadHolds rd W.ls lsCap W.capsel
  tabs : WinTabs rd W.tabs

/-! ## The body -/

section Body

variable {rd : Reader} {σ : Val} {W : FinalWords} {C : CallRel}

/-- **The loads hold**: the record's start and the shape's counts are the loaded words. -/
theorem finalLoads_holds (hV : FinalValAt rd σ W) (hM : FinalMem rd W) :
    AllOk C rd σ finalLoads := by
  simp only [finalLoads, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
  rw [hV.lv, hV.ls, hV.fs0, hV.cur, hV.claim, hV.grind, hV.stored, hV.pair, hV.nq, hV.wsel]
  exact ⟨hM.fs, hM.cur, hM.claim, hM.grind, hM.sqz, hM.pair, hM.nq, hM.wsel⟩

/-- **The range checks hold**: the grind's bits, the final polynomial's selector, the pair, the
stored squeezes and the queries' count are within their bounds. -/
theorem finalChecks_holds (hlow : LowDef 16 rd) (hV : FinalValAt rd σ W) (hW : W.Ok) :
    AllOk C rd σ finalChecks := by
  simp only [finalChecks, allOk_append]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
  · exact rcT_complete hlow (by decide) (by decide) hW.bits hV.grind hV.rcGrind
  · exact rcT_complete hlow (by decide) (by decide) hW.yi hV.yrsel hV.rcYrsel
  · exact rcT_complete hlow (by decide) (by decide) hW.pair hV.pair hV.rcPair
  · exact rcT_complete hlow (by decide) (by decide) hW.sq hV.stored hV.rcStored
  · exact rcT_complete hlow (by decide) (by decide) hW.q hV.nq hV.rcNq

/-- **The fold rounds and the message hold**, under a call relation that holds of every call. -/
theorem finalMessage_holds (hV : FinalValAt rd σ W) (hW : W.Ok) (hC : ∀ f a r, C f a r) :
    AllOk C rd σ finalMessage := by
  have hlm : W.yi < messageArms.length := by
    simp only [messageArms, List.length_map, List.length_range]
    exact hW.yi
  simp only [finalMessage, allOk_cons, allOk_nil, and_true]
  refine ⟨?_, dispatch_of (by rw [length_foldArms]; exact hW.bits) hV.grind (hC _ _ _),
    dispatch_of hlm hV.yrsel (hC _ _ _)⟩
  simp only [StmtOk, Atom.Holds]
  rw [hV.foldG, word_two_pow (a := pcsFold) (by decide)]

/-- **The queries' statements hold**, under a call relation that holds of every call: the
squeezes, the positions, the tree with its root pinned to the record's, and the checks. -/
theorem finalQueries_holds (hV : FinalValAt rd σ W) (hW : W.Ok) (hM : FinalMem rd W)
    (hC : ∀ f a r, C f a r) : AllOk C rd σ finalQueries := by
  have hlf : W.yi < (finalFoldsTable.map (·.2.1)).length := hW.yi
  simp only [finalQueries, allOk_cons, allOk_nil, and_true]
  refine ⟨?_, ?_, dispatch_of (by rw [length_positionsArms]; exact hW.pair) hV.pair (hC _ _ _),
    ?_, hC _ _ _, ?_, hV.yInv, ?_, hV.y, ?_, ?_, ?_, ?_, ?_, dispatch_of hlf hV.yrsel (hC _ _ _)⟩
  all_goals simp only [StmtOk, Atom.Holds]
  -- the squeezes
  · rw [hV.sqzTwo, word_two_pow (a := 2) (by decide)]
  · rw [hV.sqzG, hV.stored, hV.sqzTwo]
    exact pow_add gen W.sq 2
  -- the tree and the root's pin
  · rw [hV.ls, hV.capsel]
    exact hM.capsel
  · rw [hV.lv, hV.pinLo, word_y_inv, word_y]
    exact hM.rootLo
  · rw [hV.r0y, hV.r0, hV.yInv]
  · rw [hV.r1y, hV.r1, hV.y]
  · rw [hV.pinSum, hV.r0y, hV.r1y]
  · rw [hV.pinLo, hV.pinSum]
    exact e_add_self _
  · rw [hV.lv, hV.pinHi]
    exact hM.rootHi
  · rw [hV.pinHi, hV.r2]
    exact e_add_self _

/-- **The closing holds**, under a call relation that holds of every call: the closing point's
pointer, the closing rounds and the two returned words. -/
theorem finalClosing_holds (hV : FinalValAt rd σ W) (hW : W.Ok) (hC : ∀ f a r, C f a r) :
    AllOk C rd σ finalClosing := by
  have hlc : W.yi < (closingTable.map (·.2)).length := hW.yi
  simp only [finalClosing, allOk_cons, allOk_nil, and_true]
  refine ⟨?_, ?_, dispatch_of hlc hV.yrsel (hC _ _ _), ?_, ?_⟩
  all_goals simp only [StmtOk, Atom.Holds]
  · rw [hV.tailG, word_two_pow (a := pcsFold) (by decide)]
  · rw [hV.tail, hV.pt, hV.tailG]
  · rw [hV.retClaim, hV.claimF]
  · rw [hV.retRes, hV.res]

/-- **`pcs_final`'s body holds at its honest valuation, its calls unconstrained**: on a memory
defined below `2^16` that holds the words of an honest final level, and it returns the closing
claim and the polynomial's value. -/
theorem final_body_complete (hlow : LowDef 16 rd) (hW : W.Ok) (hM : FinalMem rd W) :
    (osParams 5).map (finalVal rd W) = [W.lv, W.ls, W.pt, W.tabs, gen ^ W.yi] ∧
      Stmt.HoldsList (fun _ _ _ ↦ True) rd (finalVal rd W) finalBody False
        fun rs ↦ rs = [W.claimF, W.res] := by
  have hV := finalVal_at rd W
  have hC : ∀ (f : FnId) (a r : List E), (fun _ _ _ ↦ True : CallRel) f a r := fun _ _ _ ↦ trivial
  refine ⟨?_, (holdsList_flat_ret _ finalFlat_flat _ _).mpr ⟨?_, ?_⟩⟩
  · show [finalVal rd W (.n FinalV.lv), finalVal rd W (.n FinalV.ls), finalVal rd W (.n FinalV.pt),
      finalVal rd W (.n FinalV.tabs), finalVal rd W (.n FinalV.yrsel)] = _
    rw [hV.lv, hV.ls, hV.pt, hV.tabs, hV.yrsel]
  · simp only [finalFlat, allOk_append]
    exact ⟨⟨⟨⟨⟨finalLoads_holds hV hM, finalChecks_holds hlow hV hW⟩, finalMessage_holds hV hW hC⟩,
      queryGrind_complete (by decide) hlow hV.pow0 hV.tabs hM.tabs hW.powK hW.pow
        fun _ ↦ hV.gc⟩, finalQueries_holds hV hW hM hC⟩, finalClosing_holds hV hW hC⟩
  · show [finalVal rd W (.n FinalV.retClaim), finalVal rd W (.n FinalV.retRes)] = _
    rw [hV.retClaim, hV.retRes]

end Body

end
end LeanVM.Guest.B1.Pcs
