/-
  LeanVM.Guest.B1.Pcs.LevelComplete

  `pcs_level`, completely: on a memory holding what an honest run of a level before the final one
  writes, and its callees' relations at their honest words, the function's relation holds.
-/

module

public import LeanVM.Guest.B1.Pcs.Level
public import LeanVM.Guest.B1.Pcs.LevelPartsC
public import LeanVM.Guest.B1.Whir.SlowSpec
import LeanVM.Guest.B1.Tables.Perms
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.StmtsAppend
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD

/-!
# `pcs_level`, completely

The converse of `Level.lean`, at the relation.

* `LevelWords`: the words of a call: those its body loads, its two buffers, what its callees
  return, the stream's four words, and the three states the memory holds behind the pointers its
  permutations load through. Its three permutations' states are `rootState`, `queryState` and
  `lamState`, and `λ` is the last one's challenge.
* `levelRuns rd W`, `levelVal rd W`: the body's honest valuation, by its runs: each named value's
  word and each sub-template's words from its first value on (`valOfRuns`).
* `LevelValAt`, `levelVal_at`: a valuation that holds those runs, and the values a proof reads of
  it, each named for what it holds.
* `LevelWords.Ok`, `LevelMem`: the words are an honest level's, and the memory holds them.
* **`level_body_complete`**: at that valuation the body holds, its calls unconstrained, on a memory
  defined below `2^16` (`LowDef`) that holds the words: `levelHead_holds`, `levelMid_holds`,
  `levelTail_holds`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (dsObserve dsPowNonce challengeOf)
open LeanVM.Guest.B1.Whir (osParams queryGrind zeroOf)
open LeanPcs

@[expose] public section

/-! ## The sponge's states -/

/-- The state after the next root's two scalars: the permutation the out-of-domain point's first
coordinate is drawn from. -/
def rootState (S1 : KeccakState) (x0 x1 : E) : KeccakState :=
  (⟨S1, [(x0, dsObserve), (x1, dsObserve)]⟩ : Fs).perm

/-- The state after the out-of-domain value and the query nonce, from the state `S3` the point's
squeezes left: the query grind's permutation. -/
def queryState (S3 : KeccakState) (y0 nn : E) : KeccakState :=
  (⟨S3, [(y0, dsObserve), (nn, dsPowNonce)]⟩ : Fs).perm

/-- The state `λ` is drawn from, from the state `S5` the positions' squeezes left. -/
def lamState (S5 : KeccakState) : KeccakState := (⟨S5, []⟩ : Fs).perm

/-! ## The honest valuation -/

/-- **The words of a `pcs_level` call**: its record `lv`, shape `ls`, point `pt` and the tables;
the record's sponge, cursor and claim; the fold rounds and the shape's counts, as exponents, and
its two selectors; the two buffers; what the fold rounds return and the state `S1` behind their
pointer; the next root's scalars, the pointer `q1` to their permutation's run; the pointer `p2` the
out-of-domain point's squeezes return and the state `S3` behind it; the out-of-domain value and the
nonce, the pointer `q2` to their permutation's run; the pointer `p3` the positions return and the
state `S5` behind it; `λ`'s inverse, the tree's root, and the pointer `q3` to `λ`'s permutation's
run. -/
structure LevelWords where
  lv : E
  ls : E
  pt : E
  tabs : E
  fs0 : E
  cur : E
  claim : E
  folds : ℕ
  bits : ℕ
  sq : ℕ
  mm : ℕ
  pair : ℕ
  q : ℕ
  wsel : E
  capsel : E
  ood : E
  queries : E
  p1 : E
  cur1 : E
  claim1 : E
  S1 : KeccakState
  x0 : E
  x1 : E
  q1 : E
  p2 : E
  S3 : KeccakState
  y0 : E
  nn : E
  q2 : E
  p3 : E
  S5 : KeccakState
  lamInv : E
  r0 : E
  r1 : E
  r2 : E
  q3 : E

/-- The next root's permutation's state. -/
abbrev LevelWords.S2 (W : LevelWords) : KeccakState := rootState W.S1 W.x0 W.x1

/-- The query grind's permutation's state. -/
abbrev LevelWords.Q (W : LevelWords) : KeccakState := queryState W.S3 W.y0 W.nn

/-- `λ`'s permutation's state. -/
abbrev LevelWords.S6 (W : LevelWords) : KeccakState := lamState W.S5

/-- The level's batching challenge `λ`. -/
abbrev LevelWords.lam (W : LevelWords) : E := challengeOf W.S6

/-- **The honest runs of `pcs_level`'s body** on the words `W`, in the body's order: each named
value's word, and each sub-template's words from its first value on. -/
noncomputable def levelRuns (rd : Reader) (W : LevelWords) : List (ℕ × List E) :=
  [(LevelV.lv, [W.lv]), (LevelV.ls, [W.ls]), (LevelV.pt, [W.pt]), (LevelV.tabs, [W.tabs]),
    (LevelV.fs0, [W.fs0]), (LevelV.cur, [W.cur]), (LevelV.claim, [W.claim]),
    (LevelV.grind, [gen ^ W.bits]), (LevelV.stored, [gen ^ W.sq]), (LevelV.musel, [gen ^ W.mm]),
    (LevelV.pair, [gen ^ W.pair]), (LevelV.nq, [gen ^ W.q]), (LevelV.wsel, [W.wsel]),
    (LevelV.ood, [W.ood]), (LevelV.queries, [W.queries]),
    (LevelV.rcGrind, rcRun rd W.bits pcsGrindArms), (LevelV.rcMusel, rcRun rd W.mm pcsMus),
    (LevelV.rcPair, rcRun rd W.pair pcsPairs),
    (LevelV.rcStored, rcRun rd W.sq (guest_const% PCS_SQZ_CAP - 2)),
    (LevelV.rcNq, rcRun rd W.q (2 ^ pcsQBits)),
    (LevelV.foldG, [word (2 ^ W.folds) 0]), (LevelV.p1, [W.p1]), (LevelV.cur1, [W.cur1]),
    (LevelV.claim1, [W.claim1]),
    (LevelV.x0, packRun W.x0 dsObserve), (LevelV.x1, cellRun W.x1 dsObserve),
    (LevelV.cap1, capOf W.S1), (LevelV.pad, padRun), (LevelV.sz, cellsList W.S2),
    (LevelV.zChal, challengeRun W.S2), (LevelV.q1, [W.q1]), (LevelV.p2, [W.p2]),
    (LevelV.y0, packRun W.y0 dsObserve), (LevelV.nn, packRun W.nn dsPowNonce),
    (LevelV.cap2, capOf W.S3), (LevelV.sq, cellsList W.Q), (LevelV.lanes, lanesRun W.Q),
    (LevelV.grind0, gcRun rd (powLane W.Q) W.tabs),
    (LevelV.q2, [W.q2]), (LevelV.sqzTwo, [gen ^ 2]), (LevelV.sqzG, [gen ^ (W.sq + 2)]),
    (LevelV.p3, [W.p3]), (LevelV.cap3, capOf W.S5), (LevelV.sl, cellsList W.S6),
    (LevelV.lamChal, challengeRun W.S6), (LevelV.one, [1]), (LevelV.lamZero, [zeroOf W.lam]),
    (LevelV.lamSum, [W.lam + zeroOf W.lam]), (LevelV.lamInv, [W.lamInv]),
    (LevelV.capsel, [W.capsel]), (LevelV.r0, [W.r0]), (LevelV.r1, [W.r1]), (LevelV.r2, [W.r2]),
    (LevelV.pinLo, [W.r0 * word 1 0 1 + W.r1 * word 0 1]), (LevelV.yInv, [word 1 0 1]),
    (LevelV.r0y, [W.r0 * word 1 0 1]), (LevelV.y, [word 0 1]), (LevelV.r1y, [W.r1 * word 0 1]),
    (LevelV.pinSum, [W.r0 * word 1 0 1 + W.r1 * word 0 1]), (LevelV.pinHi, [W.r2]),
    (LevelV.lamSq, [W.lam * W.lam]), (LevelV.lamPow, [W.lam ^ W.q]),
    (LevelV.scale, [W.lam * W.lam * W.lam ^ W.q]), (LevelV.q3, [W.q3]), (LevelV.gFour, [gen ^ 4]),
    (LevelV.curNext, [W.cur1 * gen ^ 4]), (LevelV.lamY, [W.lam * W.y0]),
    (LevelV.claimNext, [W.claim1 + W.lam * W.y0])]

/-- **The honest valuation of `pcs_level`'s body.** -/
noncomputable def levelVal (rd : Reader) (W : LevelWords) : Val := valOfRuns (levelRuns rd W)

/-! ## The valuation's values -/

/-- **A valuation holds the body's honest values**: each run of `levelRuns`, from its first value
on. -/
def LevelValAt (rd : Reader) (σ : Val) (W : LevelWords) : Prop :=
  ∀ b, RunIs σ b (runOf (levelRuns rd W) b)

/-- **The honest valuation's values.** -/
theorem levelVal_at (rd : Reader) (W : LevelWords) : LevelValAt rd (levelVal rd W) W :=
  valOfRuns_run (lo := 0) (rs := levelRuns rd W) rfl

namespace LevelValAt

variable {rd : Reader} {σ : Val} {W : LevelWords} (h : LevelValAt rd σ W)
include h

/-! The values a proof reads, each named for what it holds. -/

theorem lv : σ (.n LevelV.lv) = W.lv := (h LevelV.lv).head
theorem ls : σ (.n LevelV.ls) = W.ls := (h LevelV.ls).head
theorem pt : σ (.n LevelV.pt) = W.pt := (h LevelV.pt).head
theorem tabs : σ (.n LevelV.tabs) = W.tabs := (h LevelV.tabs).head
theorem fs0 : σ (.n LevelV.fs0) = W.fs0 := (h LevelV.fs0).head
theorem cur : σ (.n LevelV.cur) = W.cur := (h LevelV.cur).head
theorem claim : σ (.n LevelV.claim) = W.claim := (h LevelV.claim).head
theorem grind : σ (.n LevelV.grind) = gen ^ W.bits := (h LevelV.grind).head
theorem stored : σ (.n LevelV.stored) = gen ^ W.sq := (h LevelV.stored).head
theorem musel : σ (.n LevelV.musel) = gen ^ W.mm := (h LevelV.musel).head
theorem pair : σ (.n LevelV.pair) = gen ^ W.pair := (h LevelV.pair).head
theorem nq : σ (.n LevelV.nq) = gen ^ W.q := (h LevelV.nq).head
theorem wsel : σ (.n LevelV.wsel) = W.wsel := (h LevelV.wsel).head
theorem ood : σ (.n LevelV.ood) = W.ood := (h LevelV.ood).head
theorem queries : σ (.n LevelV.queries) = W.queries := (h LevelV.queries).head
theorem foldG : σ (.n LevelV.foldG) = word (2 ^ W.folds) 0 := (h LevelV.foldG).head
theorem p1 : σ (.n LevelV.p1) = W.p1 := (h LevelV.p1).head
theorem cur1 : σ (.n LevelV.cur1) = W.cur1 := (h LevelV.cur1).head
theorem claim1 : σ (.n LevelV.claim1) = W.claim1 := (h LevelV.claim1).head
theorem x0 : σ (.n LevelV.x0) = W.x0 := (h LevelV.x0).head
theorem x1 : σ (.n LevelV.x1) = W.x1 := (h LevelV.x1).head
theorem q1 : σ (.n LevelV.q1) = W.q1 := (h LevelV.q1).head
theorem p2 : σ (.n LevelV.p2) = W.p2 := (h LevelV.p2).head
theorem y0 : σ (.n LevelV.y0) = W.y0 := (h LevelV.y0).head
theorem nn : σ (.n LevelV.nn) = W.nn := (h LevelV.nn).head
theorem q2 : σ (.n LevelV.q2) = W.q2 := (h LevelV.q2).head
theorem sqzTwo : σ (.n LevelV.sqzTwo) = gen ^ 2 := (h LevelV.sqzTwo).head
theorem sqzG : σ (.n LevelV.sqzG) = gen ^ (W.sq + 2) := (h LevelV.sqzG).head
theorem p3 : σ (.n LevelV.p3) = W.p3 := (h LevelV.p3).head
theorem one : σ (.n LevelV.one) = 1 := (h LevelV.one).head
theorem lamZero : σ (.n LevelV.lamZero) = zeroOf W.lam := (h LevelV.lamZero).head
theorem lamSum : σ (.n LevelV.lamSum) = W.lam + zeroOf W.lam := (h LevelV.lamSum).head
theorem lamInv : σ (.n LevelV.lamInv) = W.lamInv := (h LevelV.lamInv).head
theorem capsel : σ (.n LevelV.capsel) = W.capsel := (h LevelV.capsel).head
theorem r0 : σ (.n LevelV.r0) = W.r0 := (h LevelV.r0).head
theorem r1 : σ (.n LevelV.r1) = W.r1 := (h LevelV.r1).head
theorem r2 : σ (.n LevelV.r2) = W.r2 := (h LevelV.r2).head
theorem pinLo : σ (.n LevelV.pinLo) = W.r0 * word 1 0 1 + W.r1 * word 0 1 := (h LevelV.pinLo).head
theorem yInv : σ (.n LevelV.yInv) = word 1 0 1 := (h LevelV.yInv).head
theorem r0y : σ (.n LevelV.r0y) = W.r0 * word 1 0 1 := (h LevelV.r0y).head
theorem y : σ (.n LevelV.y) = word 0 1 := (h LevelV.y).head
theorem r1y : σ (.n LevelV.r1y) = W.r1 * word 0 1 := (h LevelV.r1y).head
theorem pinSum : σ (.n LevelV.pinSum) = W.r0 * word 1 0 1 + W.r1 * word 0 1 :=
  (h LevelV.pinSum).head
theorem pinHi : σ (.n LevelV.pinHi) = W.r2 := (h LevelV.pinHi).head
theorem lamSq : σ (.n LevelV.lamSq) = W.lam * W.lam := (h LevelV.lamSq).head
theorem lamPow : σ (.n LevelV.lamPow) = W.lam ^ W.q := (h LevelV.lamPow).head
theorem scale : σ (.n LevelV.scale) = W.lam * W.lam * W.lam ^ W.q := (h LevelV.scale).head
theorem q3 : σ (.n LevelV.q3) = W.q3 := (h LevelV.q3).head
theorem gFour : σ (.n LevelV.gFour) = gen ^ 4 := (h LevelV.gFour).head
theorem curNext : σ (.n LevelV.curNext) = W.cur1 * gen ^ 4 := (h LevelV.curNext).head
theorem lamY : σ (.n LevelV.lamY) = W.lam * W.y0 := (h LevelV.lamY).head
theorem claimNext : σ (.n LevelV.claimNext) = W.claim1 + W.lam * W.y0 := (h LevelV.claimNext).head

/-! The sub-templates' runs. -/

theorem rcGrind : RunIs σ LevelV.rcGrind (rcRun rd W.bits pcsGrindArms) := h LevelV.rcGrind
theorem rcMusel : RunIs σ LevelV.rcMusel (rcRun rd W.mm pcsMus) := h LevelV.rcMusel
theorem rcPair : RunIs σ LevelV.rcPair (rcRun rd W.pair pcsPairs) := h LevelV.rcPair
theorem rcStored : RunIs σ LevelV.rcStored (rcRun rd W.sq (guest_const% PCS_SQZ_CAP - 2)) :=
  h LevelV.rcStored
theorem rcNq : RunIs σ LevelV.rcNq (rcRun rd W.q (2 ^ pcsQBits)) := h LevelV.rcNq
theorem x0Pack : RunIs σ LevelV.x0 (packRun W.x0 dsObserve) := h LevelV.x0
theorem x1Cell : RunIs σ LevelV.x1 (cellRun W.x1 dsObserve) := h LevelV.x1
theorem cap1 : RunIs σ LevelV.cap1 (capOf W.S1) := h LevelV.cap1
theorem pad : RunIs σ LevelV.pad padRun := h LevelV.pad
theorem sz : RunIs σ LevelV.sz (cellsList W.S2) := h LevelV.sz
theorem zChal : RunIs σ LevelV.zChal (challengeRun W.S2) := h LevelV.zChal
theorem y0Pack : RunIs σ LevelV.y0 (packRun W.y0 dsObserve) := h LevelV.y0
theorem nnPack : RunIs σ LevelV.nn (packRun W.nn dsPowNonce) := h LevelV.nn
theorem cap2 : RunIs σ LevelV.cap2 (capOf W.S3) := h LevelV.cap2
theorem sq : RunIs σ LevelV.sq (cellsList W.Q) := h LevelV.sq
theorem lanes : RunIs σ LevelV.lanes (lanesRun W.Q) := h LevelV.lanes
theorem cap3 : RunIs σ LevelV.cap3 (capOf W.S5) := h LevelV.cap3
theorem sl : RunIs σ LevelV.sl (cellsList W.S6) := h LevelV.sl
theorem lamChal : RunIs σ LevelV.lamChal (challengeRun W.S6) := h LevelV.lamChal

/-- The inline grind's honest values. -/
theorem gc {k : ℕ} (h2 : 2 ≤ k) (hk : k < gcLen queryGrind) :
    σ (.n (LevelV.grind0 + k - 2)) = gcVals rd queryGrind (powLane W.Q) W.tabs k :=
  gcVals_of_run (h LevelV.grind0) h2 hk

/-! The values the sub-templates end on. -/

theorem zero : σ (.n LevelV.zero) = 0 ∧ σ (.n (LevelV.zero + 1)) = 0 :=
  ⟨h.pad.get 1 rfl, h.pad.get 2 rfl⟩

theorem zFirst : σ (.n LevelV.zFirst) = challengeOf W.S2 := h.zChal.get 2 rfl

theorem lam : σ (.n LevelV.lam) = W.lam := h.lamChal.get 2 rfl

theorem lanesOk : ChallengeLanesOk σ (.n LevelV.sq) (.n (LevelV.sq + 1)) LevelV.lanes :=
  challengeLanesOk_of_run h.sq h.lanes

theorem word0 : σ (.n LevelV.word0) = challengeOf W.Q :=
  (challengeLanesT_values h.lanesOk h.sq.head (h.sq.get 1 rfl)).1

theorem pow0 : σ (.n LevelV.pow0) = powLane W.Q :=
  (challengeLanesT_values h.lanesOk h.sq.head (h.sq.get 1 rfl)).2

end LevelValAt

/-! ## The words and the memory -/

/-- **The words of a call are an honest level's**: fewer fold rounds than a word has bits, the
counts within their range checks, the next root's high scalar a `KECCAK` cell, the query
permutation's lane passing the grind, and `λ`'s inverse the inverse of `λ` plus its zero flag. -/
structure LevelWords.Ok (W : LevelWords) : Prop where
  folds : W.folds < 64
  bits : W.bits < pcsGrindArms
  mm : W.mm < pcsMus
  pair : W.pair < pcsPairs
  sq : W.sq < guest_const% PCS_SQZ_CAP - 2
  q : W.q < 2 ^ pcsQBits
  x1 : W.x1.limb 2 = 0
  pow : ((powLane W.Q).limb 0).lane.toNat % 2 ^ queryGrind = 0
  inv : 1 = W.lamInv * (W.lam + zeroOf W.lam)

/-- **The memory holds the words of a call**: the record's start, its pinned root, its glue cells
and the next record's start; the shape's cells; the stream's four words past the fold rounds'; the
window table; the three capacities behind their pointers and the three permutations' runs behind
theirs. -/
structure LevelMem (rd : Reader) (W : LevelWords) : Prop where
  fs : LoadHolds rd W.lv lvFs W.fs0
  cur : LoadHolds rd W.lv lvCursor W.cur
  claim : LoadHolds rd W.lv lvClaim W.claim
  rootLo : LoadHolds rd W.lv lvRootLo (W.r0 * y⁻¹ + W.r1 * y)
  rootHi : LoadHolds rd W.lv lvRootHi W.r2
  queries : LoadHolds rd W.lv lvQueries W.queries
  lam : LoadHolds rd W.lv lvLam W.lam
  lamInv : LoadHolds rd W.lv lvLamInv W.lamInv
  scale : LoadHolds rd W.lv lvScale (W.lam * W.lam * W.lam ^ W.q)
  ood : LoadHolds rd W.lv lvOod W.ood
  nextFs : LoadHolds rd W.lv (pcsLv + lvFs) W.q3
  nextCur : LoadHolds rd W.lv (pcsLv + lvCursor) (W.cur1 * gen ^ 4)
  nextClaim : LoadHolds rd W.lv (pcsLv + lvClaim) (W.claim1 + W.lam * W.y0)
  nextLo : LoadHolds rd W.lv (pcsLv + lvRootLo) W.x0
  nextHi : LoadHolds rd W.lv (pcsLv + lvRootHi) W.x1
  grind : LoadHolds rd W.ls lsGrind (gen ^ W.bits)
  sqz : LoadHolds rd W.ls lsSqz (gen ^ W.sq)
  musel : LoadHolds rd W.ls lsMusel (gen ^ W.mm)
  pair : LoadHolds rd W.ls lsPair (gen ^ W.pair)
  nq : LoadHolds rd W.ls lsQ (gen ^ W.q)
  wsel : LoadHolds rd W.ls lsW W.wsel
  capsel : LoadHolds rd W.ls lsCap W.capsel
  x0 : LoadHolds rd W.cur1 0 W.x0
  x1 : LoadHolds rd W.cur1 1 W.x1
  y0 : LoadHolds rd W.cur1 2 W.y0
  nn : LoadHolds rd W.cur1 3 W.nn
  tabs : WinTabs rd W.tabs
  p1 : PtrAt rd W.p1 W.S1
  q1 : StateAt rd W.q1 W.S2
  p2 : PtrAt rd W.p2 W.S3
  q2 : StateAt rd W.q2 W.Q
  p3 : PtrAt rd W.p3 W.S5
  q3 : StateAt rd W.q3 W.S6

/-! ## The body -/

section Body

variable {rd : Reader} {σ : Val} {W : LevelWords}

/-- **The head holds**: the record's start and the shape's counts are the loaded words, and the
counts are within their range checks. -/
theorem levelHead_holds (hlow : LowDef 16 rd) (hV : LevelValAt rd σ W) (hW : W.Ok)
    (hM : LevelMem rd W) {C : CallRel} {next : Prop} (hn : next) {kret : List E → Prop} :
    Stmt.HoldsList C rd σ (levelHead W.folds) next kret := by
  simp only [levelHead, holdsList_append, holds_rcT, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
    true_and]
  rw [hV.lv, hV.ls, hV.fs0, hV.cur, hV.claim, hV.grind, hV.stored, hV.musel, hV.pair, hV.nq,
    hV.wsel]
  exact ⟨hM.fs, hM.cur, hM.claim, hM.grind, hM.sqz, hM.musel, hM.pair, hM.nq, hM.wsel,
    rcOk_of_run hlow (by decide) (by decide) hW.bits hV.grind hV.rcGrind,
    rcOk_of_run hlow (by decide) (by decide) hW.mm hV.musel hV.rcMusel,
    rcOk_of_run hlow (by decide) (by decide) hW.pair hV.pair hV.rcPair,
    rcOk_of_run hlow (by decide) (by decide) hW.sq hV.stored hV.rcStored,
    rcOk_of_run hlow (by decide) (by decide) hW.q hV.nq hV.rcNq, hV.foldG, hn⟩

/-- **The sponge's steps hold**, under a call relation that holds of every call: the fold rounds,
the next root's permutation, the out-of-domain point, the query permutation, its grind and the
positions. -/
theorem levelMid_holds (hlow : LowDef 16 rd) (hV : LevelValAt rd σ W) (hW : W.Ok)
    (hM : LevelMem rd W) {C : CallRel} (hC : ∀ f a r, C f a r) {next : Prop} (hn : next)
    {kret : List E → Prop} : Stmt.HoldsList C rd σ levelMid next kret := by
  have hpad := padRunOk_of_run hV.pad
  -- the next root's scalars and their permutation
  have hx0 := packRun_cells hV.x0Pack
  have hx1 := cellRun_cells hV.x1Cell hW.x1
  have hrate1 : (rateIns 2 rootRate LevelV.zero).map σ =
      rateOf [(W.x0, dsObserve), (W.x1, dsObserve)] :=
    rateIns_words (ps := [(W.x0, dsObserve), (W.x1, dsObserve)]) (by simp) (by simp) hpad
      (by decide) (by
        show [σ (.n (LevelV.x0 + 6)), σ (.n (LevelV.x0 + 8)), σ (.n (LevelV.x1 + 1)),
          σ (.n (LevelV.x1 + 2))] = _
        rw [hx0.1, hx0.2, hx1.1, hx1.2]
        rfl)
  have hk1 := permA_holds_runs (rd := rd) (rate := rateIns 2 rootRate LevelV.zero) rfl hV.zero
    hrate1 hV.cap1 hV.sz
  have hfd : Whir.StmtOk C rd σ (.dispatch (.n LevelV.grind) foldArms
      [.n LevelV.fs0, .n LevelV.cur, .n LevelV.claim, .n LevelV.pt, .n LevelV.tabs,
        .n LevelV.foldG] [.n LevelV.p1, .n LevelV.cur1, .n LevelV.claim1]) :=
    dispatch_of (by rw [length_foldArms]; exact hW.bits) hV.grind (hC _ _ _)
  -- the out-of-domain point
  have hod : Whir.StmtOk C rd σ (.dispatch (.n LevelV.musel) oodArms
      [.n LevelV.q1, .n LevelV.zFirst, .n LevelV.ood] [.n LevelV.p2]) :=
    dispatch_of (by simp only [oodArms, List.length_map, List.length_range]; exact hW.mm)
      hV.musel (hC _ _ _)
  -- the out-of-domain value, the nonce and their permutation
  have hy0 := packRun_cells hV.y0Pack
  have hnn := packRun_cells hV.nnPack
  have hrate2 : (rateIns 2 queryRate LevelV.zero).map σ =
      rateOf [(W.y0, dsObserve), (W.nn, dsPowNonce)] :=
    rateIns_words (ps := [(W.y0, dsObserve), (W.nn, dsPowNonce)]) (by simp) (by simp) hpad
      (by decide) (by
        show [σ (.n (LevelV.y0 + 6)), σ (.n (LevelV.y0 + 8)), σ (.n (LevelV.nn + 6)),
          σ (.n (LevelV.nn + 8))] = _
        rw [hy0.1, hy0.2, hnn.1, hnn.2]
        rfl)
  have hk2 := permA_holds_runs (rd := rd) (rate := rateIns 2 queryRate LevelV.zero) rfl hV.zero
    hrate2 hV.cap2 hV.sq
  -- the positions
  have hpd : Whir.StmtOk C rd σ (.dispatch (.n LevelV.pair) positionsArms
      [.n LevelV.word0, .n LevelV.q2, .n LevelV.queries, .n LevelV.tabs, .n LevelV.sqzG]
      [.n LevelV.p3]) :=
    dispatch_of (by rw [length_positionsArms]; exact hW.pair) hV.pair (hC _ _ _)
  simp only [levelMid, levelMidA, levelMidB, holdsList_append, holds_fsNextT, holds_fsNextCellT,
    holds_fsNonceT, holds_stLoadT, holds_padRunT, holds_challengeT, holds_challengeLanesT, permA,
    addrT, Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
  refine ⟨hfd, ⟨by rw [hV.cur1, hV.x0]; exact hM.x0, fsPackOk_of_run hV.x0Pack⟩,
    ⟨by rw [hV.cur1, hV.x1]; exact hM.x1, fsPackCellOk_of_run hV.x1Cell⟩,
    stLoadOk_of hV.p1 hM.p1 hV.cap1, hpad, hk1, challengeOk_of_run hV.sz hV.zChal,
    addrT_holds_of hV.q1 hM.q1 (runOf_of_run hV.sz), hod,
    ⟨by rw [hV.cur1, hV.y0]; exact hM.y0, fsPackOk_of_run hV.y0Pack⟩,
    ⟨by rw [hV.cur1, hV.nn]; exact hM.nn, fsPackOk_of_run hV.nnPack⟩,
    stLoadOk_of hV.p2 hM.p2 hV.cap2, hk2, hV.lanesOk, ?_⟩
  refine queryGrind_holds (by decide) hlow (w := .n LevelV.pow0) (tabs := .n LevelV.tabs) hV.pow0
    hV.tabs hM.tabs (powLane_isInK _) hW.pow (fun k h2 hk ↦ hV.gc h2 hk)
    ⟨addrT_holds_of hV.q2 hM.q2 (runOf_of_run hV.sq), ?_, ?_, hpd, hn⟩
  · show σ (.n LevelV.sqzTwo) = word 4 0
    rw [hV.sqzTwo]
    exact (word_two_pow (a := 2) (by decide)).symm
  · show σ (.n LevelV.sqzG) = σ (.n LevelV.stored) * σ (.n LevelV.sqzTwo)
    rw [hV.sqzG, hV.stored, hV.sqzTwo]
    exact pow_add gen W.sq 2

/-- **The tail holds**, under a call relation that holds of every call: `λ`'s permutation and its
inverse, the tree's root pinned to the record's, the record's last cells and the next record's
start. -/
theorem levelTail_holds (hV : LevelValAt rd σ W) (hW : W.Ok) (hM : LevelMem rd W) {C : CallRel}
    (hC : ∀ f a r, C f a r) (tree : FnId) :
    Stmt.HoldsList C rd σ (levelTail tree) False fun rs ↦ rs = [] := by
  have hrate : (rateIns 0 [] LevelV.zero).map σ = rateOf [] :=
    rateIns_words (ps := []) (rate := []) (by simp) (by simp) (padRunOk_of_run hV.pad) (by decide)
      (by simp [pendCells])
  have hk3 := permA_holds_runs (rd := rd) (rate := rateIns 0 [] LevelV.zero) rfl hV.zero hrate
    hV.cap3 hV.sl
  simp only [levelTail, holdsList_append, holds_stLoadT, holds_challengeT, permA, addrT,
    Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
  refine ⟨stLoadOk_of hV.p3 hM.p3 hV.cap3, hk3, challengeOk_of_run hV.sl hV.lamChal, ?_, hC _ _ _,
    ?_, ?_, ?_, hC _ _ _, ?_, hV.yInv, ?_, hV.y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hC _ _ _, ?_,
    ?_, ?_, addrT_holds_of hV.q3 hM.q3 (runOf_of_run hV.sl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    trivial⟩
  all_goals simp only [Atom.Holds]
  -- `λ`'s inverse
  · rw [hV.one, word_one]
  · rw [hV.lamSum, hV.lam, hV.lamZero]
  · rw [hV.one, hV.lamInv, hV.lamSum]
    exact hW.inv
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
  -- the record's last cells
  · rw [hV.lv, hV.queries]
    exact hM.queries
  · rw [hV.lv, hV.lam]
    exact hM.lam
  · rw [hV.lv, hV.lamInv]
    exact hM.lamInv
  · rw [hV.lamSq, hV.lam]
  · rw [hV.scale, hV.lamSq, hV.lamPow]
  · rw [hV.lv, hV.scale]
    exact hM.scale
  · rw [hV.lv, hV.ood]
    exact hM.ood
  -- the next record's start
  · rw [hV.lv, hV.q3]
    exact hM.nextFs
  · rw [hV.gFour]
    exact (word_two_pow (a := 4) (by decide)).symm
  · rw [hV.curNext, hV.cur1, hV.gFour]
  · rw [hV.lv, hV.curNext]
    exact hM.nextCur
  · rw [hV.lamY, hV.lam, hV.y0]
  · rw [hV.claimNext, hV.claim1, hV.lamY]
  · rw [hV.lv, hV.claimNext]
    exact hM.nextClaim
  · rw [hV.lv, hV.x0]
    exact hM.nextLo
  · rw [hV.lv, hV.x1]
    exact hM.nextHi

/-- **`pcs_level`'s body holds at its honest valuation, its calls unconstrained**, at the fold
rounds `W.folds` and any tree: on a memory defined below `2^16` that holds the words of an honest
level. -/
theorem level_body_complete (hlow : LowDef 16 rd) (hW : W.Ok) (hM : LevelMem rd W) (tree : FnId) :
    (osParams 4).map (levelVal rd W) = [W.lv, W.ls, W.pt, W.tabs] ∧
      Stmt.HoldsList (fun _ _ _ ↦ True) rd (levelVal rd W) (levelBody W.folds tree) False
        fun rs ↦ rs = [] := by
  have hV := levelVal_at rd W
  have hC : ∀ (f : FnId) (a r : List E), (fun _ _ _ ↦ True : CallRel) f a r := fun _ _ _ ↦ trivial
  refine ⟨?_, ?_⟩
  · show [levelVal rd W (.n LevelV.lv), levelVal rd W (.n LevelV.ls), levelVal rd W (.n LevelV.pt),
      levelVal rd W (.n LevelV.tabs)] = _
    rw [hV.lv, hV.ls, hV.pt, hV.tabs]
  · rw [levelBody, holdsList_append, holdsList_append]
    exact levelHead_holds hlow hV hW hM
      (levelMid_holds hlow hV hW hM hC (levelTail_holds hV hW hM hC tree))

end Body

end
end LeanVM.Guest.B1.Pcs
