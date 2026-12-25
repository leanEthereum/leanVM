/-
  LeanVM.Guest.B1.Pcs.LevelComplete

  `pcs_level`, completely: on a memory holding what an honest run of a level before the final one
  writes, and its callees' relations at their honest words, the function's relation holds.
-/

module

public import LeanVM.Guest.B1.Pcs.Level
public import LeanVM.Guest.B1.Pcs.LevelPartsC
public import LeanVM.Guest.B1.Whir.SlowSpec
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_level__L»
import LeanVM.Guest.B1.Tables.Perms
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.StmtsAppend
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_level`, completely

The converse of `Level.lean`, at the relation.

* `LevelWords`: the words of a call: those its body loads, its two buffers, what its callees
  return, the stream's four words, and the three states the memory holds behind the pointers its
  permutations load through. Its three permutations' states are `rootState`, `queryState` and
  `lamState`, and `λ` is the last one's challenge.
* `levelVal rd W`: the body's honest valuation, in three runs: the values before the inlined grind
  (`levelHeadVals`: `levelStartVals`, `levelCheckVals`, `levelFoldVals`, `levelRootVals`,
  `levelQueryVals`), the grind's own (`gcVals`), and the tail's (`levelTailVals`, from the pointer
  to the query permutation's run).
* `LevelValAt`, `levelVal_at`: the values a proof reads of it, each named for what it holds.
* **`level_body_complete`**: at that valuation the body holds, under any call relation that holds
  of its six calls at the words: the record's, the shape's and the stream's cells loaded, the
  range checks on a memory defined below `2^κ`, `11 ≤ κ` (`LowDef`), the three capacities behind
  their pointers and the three permutations' runs behind theirs, the query grind passing.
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

/-- The parameters, the record's start, the shape's counts and the two buffers. -/
def levelStartVals (W : LevelWords) : List E :=
  [W.lv, W.ls, W.pt, W.tabs, W.fs0, W.cur, W.claim, gen ^ W.bits, gen ^ W.sq, gen ^ W.mm,
    gen ^ W.pair, gen ^ W.q, W.wsel, W.ood, W.queries]

/-- The five range checks' words: of the grind's bits, the selector of the variables left, the
pair, the stored squeezes and the queries' count. -/
noncomputable def levelCheckVals (rd : Reader) (W : LevelWords) : List E :=
  [rcBound pcsGrindArms, (rcLow rd W.bits pcsGrindArms).1, (rcLow rd W.bits pcsGrindArms).2.1,
    (rcLow rd W.bits pcsGrindArms).2.2,
    rcBound pcsMus, (rcLow rd W.mm pcsMus).1, (rcLow rd W.mm pcsMus).2.1,
    (rcLow rd W.mm pcsMus).2.2,
    rcBound pcsPairs, (rcLow rd W.pair pcsPairs).1, (rcLow rd W.pair pcsPairs).2.1,
    (rcLow rd W.pair pcsPairs).2.2,
    rcBound (guest_const% PCS_SQZ_CAP - 2), (rcLow rd W.sq (guest_const% PCS_SQZ_CAP - 2)).1,
    (rcLow rd W.sq (guest_const% PCS_SQZ_CAP - 2)).2.1,
    (rcLow rd W.sq (guest_const% PCS_SQZ_CAP - 2)).2.2,
    rcBound (2 ^ pcsQBits), (rcLow rd W.q (2 ^ pcsQBits)).1, (rcLow rd W.q (2 ^ pcsQBits)).2.1,
    (rcLow rd W.q (2 ^ pcsQBits)).2.2]

/-- `g^folds` and what the fold rounds return. -/
def levelFoldVals (W : LevelWords) : List E := [word (2 ^ W.folds) 0, W.p1, W.cur1, W.claim1]

/-- The next root's values: its two scalars packed, the capacity of `S1`, the padding run, their
permutation's run, its challenge and its pointer, and the out-of-domain point's pointer. -/
def levelRootVals (W : LevelWords) : List E :=
  [W.x0, fsPackVals W.x0 dsObserve 0, fsPackVals W.x0 dsObserve 1, fsPackVals W.x0 dsObserve 2,
    fsPackVals W.x0 dsObserve 3, fsPackVals W.x0 dsObserve 4, fsPackVals W.x0 dsObserve 5,
    fsPackVals W.x0 dsObserve 6, fsPackVals W.x0 dsObserve 7,
    W.x1, W.x1, word 0 dsObserve,
    cellsOfState W.S1 false 8, cellsOfState W.S1 false 9, cellsOfState W.S1 false 10,
    cellsOfState W.S1 false 11, cellsOfState W.S1 false 12,
    keccakPadValue, 0, 0, 0, 0,
    cellsOfState W.S2 false 0, cellsOfState W.S2 false 1, cellsOfState W.S2 false 2,
    cellsOfState W.S2 false 3, cellsOfState W.S2 false 4, cellsOfState W.S2 false 5,
    cellsOfState W.S2 false 6, cellsOfState W.S2 false 7, cellsOfState W.S2 false 8,
    cellsOfState W.S2 false 9, cellsOfState W.S2 false 10, cellsOfState W.S2 false 11,
    cellsOfState W.S2 false 12,
    word 0 0 1, word 0 0 1 * cellsOfState W.S2 false 1, challengeOf W.S2,
    W.q1, W.p2]

/-- The query grind's values: the out-of-domain value and the nonce packed, the capacity of `S3`,
their permutation's run and its lanes. -/
def levelQueryVals (W : LevelWords) : List E :=
  [W.y0, fsPackVals W.y0 dsObserve 0, fsPackVals W.y0 dsObserve 1, fsPackVals W.y0 dsObserve 2,
    fsPackVals W.y0 dsObserve 3, fsPackVals W.y0 dsObserve 4, fsPackVals W.y0 dsObserve 5,
    fsPackVals W.y0 dsObserve 6, fsPackVals W.y0 dsObserve 7,
    W.nn, fsPackVals W.nn dsPowNonce 0, fsPackVals W.nn dsPowNonce 1,
    fsPackVals W.nn dsPowNonce 2, fsPackVals W.nn dsPowNonce 3, fsPackVals W.nn dsPowNonce 4,
    fsPackVals W.nn dsPowNonce 5, fsPackVals W.nn dsPowNonce 6, fsPackVals W.nn dsPowNonce 7,
    cellsOfState W.S3 false 8, cellsOfState W.S3 false 9, cellsOfState W.S3 false 10,
    cellsOfState W.S3 false 11, cellsOfState W.S3 false 12,
    cellsOfState W.Q false 0, cellsOfState W.Q false 1, cellsOfState W.Q false 2,
    cellsOfState W.Q false 3, cellsOfState W.Q false 4, cellsOfState W.Q false 5,
    cellsOfState W.Q false 6, cellsOfState W.Q false 7, cellsOfState W.Q false 8,
    cellsOfState W.Q false 9, cellsOfState W.Q false 10, cellsOfState W.Q false 11,
    cellsOfState W.Q false 12,
    challengeLanesVals (cellsOfState W.Q false 0) (cellsOfState W.Q false 1) 0,
    challengeLanesVals (cellsOfState W.Q false 0) (cellsOfState W.Q false 1) 1,
    challengeLanesVals (cellsOfState W.Q false 0) (cellsOfState W.Q false 1) 2,
    challengeLanesVals (cellsOfState W.Q false 0) (cellsOfState W.Q false 1) 3,
    challengeLanesVals (cellsOfState W.Q false 0) (cellsOfState W.Q false 1) 4,
    challengeLanesVals (cellsOfState W.Q false 0) (cellsOfState W.Q false 1) 5,
    challengeLanesVals (cellsOfState W.Q false 0) (cellsOfState W.Q false 1) 6]

/-- The honest values of the body before the inlined grind's, in the body's order: the start, the
range checks, the fold rounds, the next root and the query grind's permutation. -/
noncomputable def levelHeadVals (rd : Reader) (W : LevelWords) : List E :=
  List.flatten [levelStartVals W, levelCheckVals rd W, levelFoldVals W, levelRootVals W,
    levelQueryVals W]

/-- The honest values of the body from the query permutation's pointer on: `g^2` and the
squeezes, the positions' pointer, the capacity of `S5`, `λ`'s permutation's run and challenge, `λ`'s
inverse's terms, the cap's selector, the tree's root and its pin's terms, the scale's terms, `λ`'s
pointer, and the next record's cursor and claim. -/
def levelTailVals (W : LevelWords) : List E :=
  [W.q2, gen ^ 2, gen ^ (W.sq + 2), W.p3,
    cellsOfState W.S5 false 8, cellsOfState W.S5 false 9, cellsOfState W.S5 false 10,
    cellsOfState W.S5 false 11, cellsOfState W.S5 false 12,
    cellsOfState W.S6 false 0, cellsOfState W.S6 false 1, cellsOfState W.S6 false 2,
    cellsOfState W.S6 false 3, cellsOfState W.S6 false 4, cellsOfState W.S6 false 5,
    cellsOfState W.S6 false 6, cellsOfState W.S6 false 7, cellsOfState W.S6 false 8,
    cellsOfState W.S6 false 9, cellsOfState W.S6 false 10, cellsOfState W.S6 false 11,
    cellsOfState W.S6 false 12,
    word 0 0 1, word 0 0 1 * cellsOfState W.S6 false 1, W.lam,
    1, zeroOf W.lam, W.lam + zeroOf W.lam, W.lamInv, W.capsel, W.r0, W.r1, W.r2,
    W.r0 * word 1 0 1 + W.r1 * word 0 1, word 1 0 1, W.r0 * word 1 0 1, word 0 1,
    W.r1 * word 0 1, W.r0 * word 1 0 1 + W.r1 * word 0 1, W.r2,
    W.lam * W.lam, W.lam ^ W.q, W.lam * W.lam * W.lam ^ W.q, W.q3, gen ^ 4, W.cur1 * gen ^ 4,
    W.lam * W.y0, W.claim1 + W.lam * W.y0]

/-- **The honest valuation of `pcs_level`'s body**: the values before the inlined grind, the
grind's own on the query permutation's proof-of-work lane, then the tail's from the pointer to that
permutation's run. -/
noncomputable def levelVal (rd : Reader) (W : LevelWords) : Val :=
  setl (setv (Val.ofArgs (levelHeadVals rd W)) (valf% «pcs_level» "grind[0]")
    (gcLen queryGrind - 2)
    (fun i ↦ gcVals rd queryGrind (powLane W.Q) W.tabs (i + 2))) (valf% «pcs_level» "sq.ptr")
    (levelTailVals W)

section LevelVal

variable {rd : Reader} {W : LevelWords}

theorem levelVal_head {k : ℕ} (hk : k < valf% «pcs_level» "grind[0]") :
    levelVal rd W (.n k) = (levelHeadVals rd W).getD k 0 := by
  unfold levelVal setl
  rw [set_n_lt (by omega), set_n_lt hk]
  rfl

theorem levelVal_gc {k : ℕ} (h2 : 2 ≤ k) (hk : k < gcLen queryGrind) :
    levelVal rd W (.n (valf% «pcs_level» "grind[0]" + k - 2)) =
      gcVals rd queryGrind (powLane W.Q) W.tabs k := by
  have hlen := gcLen_queryGrind
  unfold levelVal setl
  rw [set_n_lt (by omega), set_n_in (by omega) (by omega),
    show ∀ a, a + k - 2 - a + 2 = k from fun a ↦ by omega]

theorem levelVal_tail {k : ℕ} (h1 : valf% «pcs_level» "sq.ptr" ≤ k)
    (h2 : k < valf% «pcs_level» "sq.ptr" + 48) :
    levelVal rd W (.n k) = (levelTailVals W).getD (k - valf% «pcs_level» "sq.ptr") 0 := by
  have hlen : (levelTailVals W).length = 48 := rfl
  unfold levelVal setl
  rw [set_n_in h1 (by rw [hlen]; omega)]

end LevelVal

/-! ## The valuation's values -/

/-- **The values of a valuation of the body a proof reads**, each named for what it holds: the
parameters, the record's start, the selectors and the counts, the buffers, what the callees take
and return, and the three runs' pointers. -/
structure LevelValAt (σ : Val) (W : LevelWords) : Prop where
  lv : σ (.n (valf% «pcs_level» "lv")) = W.lv
  ls : σ (.n (valf% «pcs_level» "ls")) = W.ls
  pt : σ (.n (valf% «pcs_level» "pt")) = W.pt
  tabs : σ (.n (valf% «pcs_level» "tabs")) = W.tabs
  fs0 : σ (.n (valf% «pcs_level» "fs0@1")) = W.fs0
  cur : σ (.n (valf% «pcs_level» "cursor@1")) = W.cur
  claim : σ (.n (valf% «pcs_level» "claim@1")) = W.claim
  grind : σ (.n (valf% «pcs_level» "grind_g")) = gen ^ W.bits
  stored : σ (.n (valf% «pcs_level» "stored")) = gen ^ W.sq
  musel : σ (.n (valf% «pcs_level» "musel")) = gen ^ W.mm
  pair : σ (.n (valf% «pcs_level» "pair")) = gen ^ W.pair
  nq : σ (.n (valf% «pcs_level» "n_g")) = gen ^ W.q
  wsel : σ (.n (valf% «pcs_level» "wsel")) = W.wsel
  ood : σ (.n (valf% «pcs_level» "ood")) = W.ood
  queries : σ (.n (valf% «pcs_level» "queries")) = W.queries
  foldG : σ (.n (valf% «pcs_level» "folds_g")) = word (2 ^ W.folds) 0
  p1 : σ (.n (valf% «pcs_level» "fs0@2")) = W.p1
  cur1 : σ (.n (valf% «pcs_level» "cursor@2")) = W.cur1
  claim1 : σ (.n (valf% «pcs_level» "claim@2")) = W.claim1
  zFirst : σ (.n (valf% «pcs_level» "z_first")) = challengeOf W.S2
  q1 : σ (.n (valf% «pcs_level» "sz.ptr")) = W.q1
  p2 : σ (.n (valf% «pcs_level» "zp")) = W.p2
  pow0 : σ (.n (valf% «pcs_level» "pow0")) = powLane W.Q
  word0 : σ (.n (valf% «pcs_level» "word0")) = challengeOf W.Q
  q2 : σ (.n (valf% «pcs_level» "sq.ptr")) = W.q2
  squeezes : σ (.n (valf% «pcs_level» "fs0@3~3")) = gen ^ (W.sq + 2)
  p3 : σ (.n (valf% «pcs_level» "fs0@3")) = W.p3
  lam : σ (.n (valf% «pcs_level» "lam")) = W.lam
  lamZero : σ (.n (valf% «pcs_level» "lam_zero")) = zeroOf W.lam
  capsel : σ (.n (valf% «pcs_level» "r0~3")) = W.capsel
  r0 : σ (.n (valf% «pcs_level» "r0")) = W.r0
  r1 : σ (.n (valf% «pcs_level» "r1")) = W.r1
  r2 : σ (.n (valf% «pcs_level» "r2")) = W.r2
  lamPow : σ (.n (valf% «pcs_level» "lam_pow")) = W.lam ^ W.q
  q3 : σ (.n (valf% «pcs_level» "sl.ptr")) = W.q3

/-- The query permutation's two lanes at the honest valuation: its challenge and its
proof-of-work lane. -/
theorem levelVal_lanes (rd : Reader) (W : LevelWords) :
    levelVal rd W (.n (valf% «pcs_level» "word0")) = challengeOf W.Q ∧
      levelVal rd W (.n (valf% «pcs_level» "pow0")) = powLane W.Q := by
  have H : ∀ k, k < valf% «pcs_level» "grind[0]" →
      levelVal rd W (.n k) = (levelHeadVals rd W).getD k 0 :=
    fun k hk ↦ levelVal_head hk
  have hcl : ChallengeLanesOk (levelVal rd W) (.n 102) (.n 103) 115 :=
    challengeLanesOk_of_vals (by rw [H 103 (by omega)]; rfl) fun i hi ↦ by
      rw [H (115 + i) (by omega), H 102 (by omega), H 103 (by omega)]
      interval_cases i <;> rfl
  exact challengeLanesT_values (S := W.Q) hcl ((H 102 (by omega)).trans rfl)
    ((H 103 (by omega)).trans rfl)

/-- **The honest valuation's values.** -/
theorem levelVal_at (rd : Reader) (W : LevelWords) : LevelValAt (levelVal rd W) W where
  lv := (levelVal_head (by omega)).trans rfl
  ls := (levelVal_head (by omega)).trans rfl
  pt := (levelVal_head (by omega)).trans rfl
  tabs := (levelVal_head (by omega)).trans rfl
  fs0 := (levelVal_head (by omega)).trans rfl
  cur := (levelVal_head (by omega)).trans rfl
  claim := (levelVal_head (by omega)).trans rfl
  grind := (levelVal_head (by omega)).trans rfl
  stored := (levelVal_head (by omega)).trans rfl
  musel := (levelVal_head (by omega)).trans rfl
  pair := (levelVal_head (by omega)).trans rfl
  nq := (levelVal_head (by omega)).trans rfl
  wsel := (levelVal_head (by omega)).trans rfl
  ood := (levelVal_head (by omega)).trans rfl
  queries := (levelVal_head (by omega)).trans rfl
  foldG := (levelVal_head (by omega)).trans rfl
  p1 := (levelVal_head (by omega)).trans rfl
  cur1 := (levelVal_head (by omega)).trans rfl
  claim1 := (levelVal_head (by omega)).trans rfl
  zFirst := (levelVal_head (by omega)).trans rfl
  q1 := (levelVal_head (by omega)).trans rfl
  p2 := (levelVal_head (by omega)).trans rfl
  pow0 := (levelVal_lanes rd W).2
  word0 := (levelVal_lanes rd W).1
  q2 := (levelVal_tail (by omega) (by omega)).trans rfl
  squeezes := (levelVal_tail (by omega) (by omega)).trans rfl
  p3 := (levelVal_tail (by omega) (by omega)).trans rfl
  lam := (levelVal_tail (by omega) (by omega)).trans rfl
  lamZero := (levelVal_tail (by omega) (by omega)).trans rfl
  capsel := (levelVal_tail (by omega) (by omega)).trans rfl
  r0 := (levelVal_tail (by omega) (by omega)).trans rfl
  r1 := (levelVal_tail (by omega) (by omega)).trans rfl
  r2 := (levelVal_tail (by omega) (by omega)).trans rfl
  lamPow := (levelVal_tail (by omega) (by omega)).trans rfl
  q3 := (levelVal_tail (by omega) (by omega)).trans rfl

/-! ## The body -/

/-- **`pcs_level`'s body holds at its honest valuation**, at the fold rounds `W.folds` and any
tree, under a call relation that holds of its calls at the words `W`: on a memory defined below
`2^κ`, `11 ≤ κ`, the record's, the shape's and the stream's cells hold the words, the counts are
within their range checks, the window table is at `tabs`, the three capacities are behind their
pointers and the three permutations' runs behind theirs, the query permutation's lane passes the
grind, and `λ`'s inverse is the inverse of `λ` plus its zero flag. -/
theorem level_body_complete {κ : ℕ} (hκ : 11 ≤ κ) {rd : Reader} (hlow : LowDef κ rd) {C : CallRel}
    (W : LevelWords) (tree : FnId) (hfolds : W.folds < 64) (lFs : LoadHolds rd W.lv lvFs W.fs0)
    (lCur : LoadHolds rd W.lv lvCursor W.cur) (lClaim : LoadHolds rd W.lv lvClaim W.claim)
    (lLo : LoadHolds rd W.lv lvRootLo (W.r0 * y⁻¹ + W.r1 * y))
    (lHi : LoadHolds rd W.lv lvRootHi W.r2) (gQueries : LoadHolds rd W.lv lvQueries W.queries)
    (gLam : LoadHolds rd W.lv lvLam W.lam) (gLamInv : LoadHolds rd W.lv lvLamInv W.lamInv)
    (gScale : LoadHolds rd W.lv lvScale (W.lam * W.lam * W.lam ^ W.q))
    (gOod : LoadHolds rd W.lv lvOod W.ood) (nFs : LoadHolds rd W.lv (pcsLv + lvFs) W.q3)
    (nCur : LoadHolds rd W.lv (pcsLv + lvCursor) (W.cur1 * gen ^ 4))
    (nClaim : LoadHolds rd W.lv (pcsLv + lvClaim) (W.claim1 + W.lam * W.y0))
    (nLo : LoadHolds rd W.lv (pcsLv + lvRootLo) W.x0)
    (nHi : LoadHolds rd W.lv (pcsLv + lvRootHi) W.x1)
    (lGrind : LoadHolds rd W.ls lsGrind (gen ^ W.bits))
    (lSqz : LoadHolds rd W.ls lsSqz (gen ^ W.sq)) (lMusel : LoadHolds rd W.ls lsMusel (gen ^ W.mm))
    (lPair : LoadHolds rd W.ls lsPair (gen ^ W.pair)) (lQ : LoadHolds rd W.ls lsQ (gen ^ W.q))
    (lW : LoadHolds rd W.ls lsW W.wsel) (lCap : LoadHolds rd W.ls lsCap W.capsel)
    (hbits : W.bits < pcsGrindArms) (hmm : W.mm < pcsMus) (hpair : W.pair < pcsPairs)
    (hsq : W.sq < guest_const% PCS_SQZ_CAP - 2) (hq : W.q < 2 ^ pcsQBits)
    (sx0 : LoadHolds rd W.cur1 0 W.x0) (sx1 : LoadHolds rd W.cur1 1 W.x1)
    (sy0 : LoadHolds rd W.cur1 2 W.y0) (snn : LoadHolds rd W.cur1 3 W.nn) (hx1 : W.x1.limb 2 = 0)
    (hp1 : PtrAt rd W.p1 W.S1) (hq1 : StateAt rd W.q1 W.S2) (hp2 : PtrAt rd W.p2 W.S3)
    (hq2 : StateAt rd W.q2 W.Q) (hp3 : PtrAt rd W.p3 W.S5) (hq3 : StateAt rd W.q3 W.S6)
    (hwt : WinTabs rd W.tabs) (hpow : ((powLane W.Q).limb 0).lane.toNat % 2 ^ queryGrind = 0)
    (hinv : 1 = W.lamInv * (W.lam + zeroOf W.lam))
    (hfold : C (foldArms.getD W.bits 0)
      [W.fs0, W.cur, W.claim, W.pt, W.tabs, gen ^ W.folds] [W.p1, W.cur1, W.claim1])
    (hood : C (oodArms.getD W.mm 0) [W.q1, challengeOf W.S2, W.ood] [W.p2])
    (hpos : C (positionsArms.getD W.pair 0)
      [challengeOf W.Q, W.q2, W.queries, W.tabs, gen ^ (W.sq + 2)] [W.p3])
    (hizC : C fn_idx% «is_zero» [W.lam] [zeroOf W.lam])
    (htree : C tree [W.queries, W.pt, W.tabs, gen ^ W.q, W.capsel, W.wsel] [W.r0, W.r1, W.r2])
    (hpwC : C fn_idx% «pcs_power» [W.lam, gen ^ W.q] [W.lam ^ W.q]) :
    (osParams 4).map (levelVal rd W) = [W.lv, W.ls, W.pt, W.tabs] ∧
      Stmt.HoldsList C rd (levelVal rd W) (levelBody W.folds tree) False fun rs ↦ rs = [] := by
  set σ := levelVal rd W with hσ
  have hV : LevelValAt σ W := levelVal_at rd W
  have H : ∀ k, k < valf% «pcs_level» "grind[0]" →
      σ (.n k) = (levelHeadVals rd W).getD k 0 :=
    fun k hk ↦ levelVal_head hk
  have T : ∀ k, valf% «pcs_level» "sq.ptr" ≤ k → k < valf% «pcs_level» "sq.ptr" + 48 →
      σ (.n k) = (levelTailVals W).getD (k - valf% «pcs_level» "sq.ptr") 0 :=
    fun k h1 h2 ↦ levelVal_tail h1 h2
  have h11 : (2 : ℕ) ^ 11 ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ
  have hzero : σ (.n 57) = 0 ∧ σ (.n (57 + 1)) = 0 :=
    ⟨by rw [H 57 (by omega)]; rfl, by rw [H 58 (by omega)]; rfl⟩
  -- the head: the record's start, the shape's counts, the range checks
  have lFs' : LoadHolds rd (σ (.n 0)) lvFs (σ (.n 4)) := by
    rw [hV.lv, hV.fs0]; exact lFs
  have lCur' : LoadHolds rd (σ (.n 0)) lvCursor (σ (.n 5)) := by
    rw [hV.lv, hV.cur]; exact lCur
  have lClaim' : LoadHolds rd (σ (.n 0)) lvClaim (σ (.n 6)) := by
    rw [hV.lv, hV.claim]; exact lClaim
  have lGrind' : LoadHolds rd (σ (.n 1)) lsGrind (σ (.n 7)) := by
    rw [hV.ls, hV.grind]; exact lGrind
  have lSqz' : LoadHolds rd (σ (.n 1)) lsSqz (σ (.n 8)) := by
    rw [hV.ls, hV.stored]; exact lSqz
  have lMusel' : LoadHolds rd (σ (.n 1)) lsMusel (σ (.n 9)) := by
    rw [hV.ls, hV.musel]; exact lMusel
  have lPair' : LoadHolds rd (σ (.n 1)) lsPair (σ (.n 10)) := by
    rw [hV.ls, hV.pair]; exact lPair
  have lQ' : LoadHolds rd (σ (.n 1)) lsQ (σ (.n 11)) := by
    rw [hV.ls, hV.nq]; exact lQ
  have lW' : LoadHolds rd (σ (.n 1)) lsW (σ (.n 12)) := by
    rw [hV.ls, hV.wsel]; exact lW
  have rcGrind : RcOk rd σ 7 15 pcsGrindArms :=
    rcOk_of_low hlow (le_trans (by decide) h11) (by decide) hbits
      hV.grind (by rw [H 15 (by omega)]; rfl)
      (by rw [H 16 (by omega)]; rfl) (by rw [H 17 (by omega)]; rfl)
      (by rw [H 18 (by omega)]; rfl)
  have rcMusel : RcOk rd σ 9 19 pcsMus :=
    rcOk_of_low hlow (le_trans (by decide) h11) (by decide) hmm
      hV.musel (by rw [H 19 (by omega)]; rfl)
      (by rw [H 20 (by omega)]; rfl) (by rw [H 21 (by omega)]; rfl)
      (by rw [H 22 (by omega)]; rfl)
  have rcPair : RcOk rd σ 10 23 pcsPairs :=
    rcOk_of_low hlow (le_trans (by decide) h11) (by decide) hpair
      hV.pair (by rw [H 23 (by omega)]; rfl)
      (by rw [H 24 (by omega)]; rfl) (by rw [H 25 (by omega)]; rfl)
      (by rw [H 26 (by omega)]; rfl)
  have rcSqz : RcOk rd σ 8 27 (guest_const% PCS_SQZ_CAP - 2) :=
    rcOk_of_low hlow (le_trans (by decide) h11) (by decide) hsq
      hV.stored (by rw [H 27 (by omega)]; rfl)
      (by rw [H 28 (by omega)]; rfl) (by rw [H 29 (by omega)]; rfl)
      (by rw [H 30 (by omega)]; rfl)
  have rcQ : RcOk rd σ 11 31 (2 ^ pcsQBits) :=
    rcOk_of_low hlow (le_trans (by decide) h11) (by decide) hq
      hV.nq (by rw [H 31 (by omega)]; rfl)
      (by rw [H 32 (by omega)]; rfl) (by rw [H 33 (by omega)]; rfl)
      (by rw [H 34 (by omega)]; rfl)
  -- the fold rounds
  have hfd : Whir.StmtOk C rd σ (.dispatch (.n 7) foldArms
      [.n 4, .n 5, .n 6, .n 2, .n 3, .n 35] [.n 36, .n 37, .n 38]) :=
    dispatch_of (by rw [length_foldArms]; exact hbits) hV.grind (by
      simp only [List.map_cons, List.map_nil]
      rw [hV.fs0, hV.cur, hV.claim, hV.pt, hV.tabs, hV.foldG, hV.p1, hV.cur1, hV.claim1]
      show C _ [W.fs0, W.cur, W.claim, W.pt, W.tabs, word (2 ^ W.folds) 0] _
      rw [word_two_pow hfolds]
      exact hfold)
  -- the next root's scalars and their permutation
  have sx0' : LoadHolds rd (σ (.n 37)) 0 (σ (.n 39)) := by
    rw [hV.cur1, H 39 (by omega)]; exact sx0
  have pX0 : FsPackOk σ (.n 39) (39 + 1) dsObserve := fsPackOk_of_vals fun i hi ↦ by
    rw [H (39 + 1 + i) (by omega), H 39 (by omega)]
    interval_cases i <;> rfl
  have sx1' : LoadHolds rd (σ (.n 37)) 1 (σ (.n 48)) := by
    rw [hV.cur1, H 48 (by omega)]; exact sx1
  have pX1 : FsPackCellOk σ (.n 48) (48 + 1) dsObserve :=
    ⟨by rw [H 49 (by omega), H 48 (by omega)]; rfl, by rw [H 50 (by omega)]; rfl⟩
  have eX1 := fsPackCellT_cells pX1 (by rw [H 48 (by omega)]; exact hx1)
  have eX1Lo : σ (.n 49) = (Keccak.scalarCells W.x1 dsObserve).1 := by
    have := congrArg Prod.fst eX1
    rw [H 48 (by omega)] at this
    exact this
  have eX1Hi : σ (.n 50) = (Keccak.scalarCells W.x1 dsObserve).2 := by
    have := congrArg Prod.snd eX1
    rw [H 48 (by omega)] at this
    exact this
  have hst1 : StLoadOk rd σ (.n 36) 51 :=
    stLoadOk_of hV.p1 hp1 fun j hj ↦ by
      rw [H (51 + j) (by omega)]
      interval_cases j <;> rfl
  have hpad : PadRunOk σ 56 :=
    ⟨by rw [H 56 (by omega)]; rfl, by rw [H 57 (by omega)]; rfl, by rw [H 58 (by omega)]; rfl,
      by rw [H 59 (by omega)]; rfl, by rw [H 60 (by omega)]; rfl⟩
  have hrun1 : RunOf σ (vRun 61 13) W.S2 := runOf_of_cells fun k hk ↦ by
    rw [H (61 + k) (by omega)]
    interval_cases k <;> rfl
  have hin1 : (([.n 45, .n 47, .n 49, .n 50, .n 57, .n 58, .n 59, .n 60] : List V) ++
      vRun 51 5).map σ = rateOf [(W.x0, dsObserve), (W.x1, dsObserve)] ++ capOf W.S1 := by
    rw [rateOf_eq_cells _ (by simp)]
    show [σ (.n 45), σ (.n 47), σ (.n 49), σ (.n 50), σ (.n 57), σ (.n 58), σ (.n 59),
        σ (.n 60), σ (.n 51), σ (.n 52), σ (.n 53), σ (.n 54), σ (.n 55)] =
      [(Keccak.scalarCells W.x0 dsObserve).1, (Keccak.scalarCells W.x0 dsObserve).2,
        (Keccak.scalarCells W.x1 dsObserve).1, (Keccak.scalarCells W.x1 dsObserve).2, 0, 0, 0, 0,
        cellsOfState W.S1 false 8, cellsOfState W.S1 false 9, cellsOfState W.S1 false 10,
        cellsOfState W.S1 false 11, cellsOfState W.S1 false 12]
    rw [eX1Lo, eX1Hi, H 45 (by omega), H 47 (by omega), H 57 (by omega), H 58 (by omega),
      H 59 (by omega), H 60 (by omega), H 51 (by omega), H 52 (by omega), H 53 (by omega),
      H 54 (by omega), H 55 (by omega)]
    rfl
  have hk1 : (Atom.keccak ((([.n 45, .n 47, .n 49, .n 50, .n 57, .n 58, .n 59, .n 60] :
      List V) ++ vRun 51 5) ++ zeroSlots 57) (vRun 61 13) fsFlags).Holds rd σ :=
    permA_holds_of (by simp) (by simp) hzero hin1 hrun1
  have hc1 := Tables.runOf_cells01 hrun1
  have hch1 : ChallengeOk σ (.n 61) (.n 62) 74 :=
    challengeOk_of hc1.1 hc1.2 (by rw [H 74 (by omega)]; rfl) (by rw [H 75 (by omega)]; rfl)
      hV.zFirst
  have haddr1 : (Atom.frameAddr (.n 77) (vRun 61 13)).Holds rd σ :=
    addrT_holds_of hV.q1 hq1 hrun1
  -- the out-of-domain point
  have hod : Whir.StmtOk C rd σ (.dispatch (.n 9) oodArms [.n 77, .n 76, .n 13] [.n 78]) :=
    dispatch_of (by simp only [oodArms, List.length_map, List.length_range]; exact hmm)
      hV.musel (by
        simp only [List.map_cons, List.map_nil]
        rw [hV.q1, hV.zFirst, hV.ood, hV.p2]
        exact hood)
  -- the out-of-domain value, the nonce and their permutation
  have sy0' : LoadHolds rd (σ (.n 37)) 2 (σ (.n 79)) := by
    rw [hV.cur1, H 79 (by omega)]; exact sy0
  have pY0 : FsPackOk σ (.n 79) (79 + 1) dsObserve := fsPackOk_of_vals fun i hi ↦ by
    rw [H (79 + 1 + i) (by omega), H 79 (by omega)]
    interval_cases i <;> rfl
  have snn' : LoadHolds rd (σ (.n 37)) 3 (σ (.n 88)) := by
    rw [hV.cur1, H 88 (by omega)]; exact snn
  have pNonce : FsPackOk σ (.n 88) (88 + 1) dsPowNonce := fsPackOk_of_vals fun i hi ↦ by
    rw [H (88 + 1 + i) (by omega), H 88 (by omega)]
    interval_cases i <;> rfl
  have hst2 : StLoadOk rd σ (.n 78) 97 :=
    stLoadOk_of hV.p2 hp2 fun j hj ↦ by
      rw [H (97 + j) (by omega)]
      interval_cases j <;> rfl
  have hrun2 : RunOf σ (vRun 102 13) W.Q := runOf_of_cells fun k hk ↦ by
    rw [H (102 + k) (by omega)]
    interval_cases k <;> rfl
  have hin2 : (([.n 85, .n 87, .n 94, .n 96, .n 57, .n 58, .n 59, .n 60] : List V) ++
      vRun 97 5).map σ = rateOf [(W.y0, dsObserve), (W.nn, dsPowNonce)] ++ capOf W.S3 := by
    rw [rateOf_eq_cells _ (by simp)]
    show [σ (.n 85), σ (.n 87), σ (.n 94), σ (.n 96), σ (.n 57), σ (.n 58), σ (.n 59),
        σ (.n 60), σ (.n 97), σ (.n 98), σ (.n 99), σ (.n 100), σ (.n 101)] =
      [(Keccak.scalarCells W.y0 dsObserve).1, (Keccak.scalarCells W.y0 dsObserve).2,
        (Keccak.scalarCells W.nn dsPowNonce).1, (Keccak.scalarCells W.nn dsPowNonce).2, 0, 0, 0, 0,
        cellsOfState W.S3 false 8, cellsOfState W.S3 false 9, cellsOfState W.S3 false 10,
        cellsOfState W.S3 false 11, cellsOfState W.S3 false 12]
    rw [H 85 (by omega), H 87 (by omega), H 94 (by omega), H 96 (by omega), H 57 (by omega),
      H 58 (by omega), H 59 (by omega), H 60 (by omega), H 97 (by omega), H 98 (by omega),
      H 99 (by omega), H 100 (by omega), H 101 (by omega)]
    rfl
  have hk2 : (Atom.keccak ((([.n 85, .n 87, .n 94, .n 96, .n 57, .n 58, .n 59, .n 60] :
      List V) ++ vRun 97 5) ++ zeroSlots 57) (vRun 102 13) fsFlags).Holds rd σ :=
    permA_holds_of (by simp) (by simp) hzero hin2 hrun2
  have hc2 := Tables.runOf_cells01 hrun2
  have hcl : ChallengeLanesOk σ (.n 102) (.n 103) 115 :=
    challengeLanesOk_of_vals (by rw [H 103 (by omega)]; rfl) fun i hi ↦ by
      rw [H (115 + i) (by omega), H 102 (by omega), H 103 (by omega)]
      interval_cases i <;> rfl
  obtain ⟨hW0, hP0⟩ := challengeLanesT_values hcl hc2.1 hc2.2
  have hWord0 : σ (.n 121) = challengeOf W.Q := hW0
  have hPow0 : σ (.n 118) = powLane W.Q := hP0
  have haddr2 : (Atom.frameAddr (.n 181) (vRun 102 13)).Holds rd σ :=
    addrT_holds_of hV.q2 hq2 hrun2
  -- the positions
  have cTwo : σ (.n 182) = word 4 0 := by
    rw [T 182 (by omega) (by omega)]
    exact (word_two_pow (a := 2) (by decide)).symm
  have mSq : σ (.n 183) = σ (.n 8) * σ (.n 182) := by
    rw [hV.squeezes, hV.stored, T 182 (by omega) (by omega)]
    exact pow_add gen W.sq 2
  have hpd : Whir.StmtOk C rd σ (.dispatch (.n 10) positionsArms
      [.n 121, .n 181, .n 14, .n 3, .n 183] [.n 184]) :=
    dispatch_of (by rw [length_positionsArms]; exact hpair) hV.pair (by
      simp only [List.map_cons, List.map_nil]
      rw [hWord0, hV.q2, hV.queries, hV.tabs, hV.squeezes, hV.p3]
      exact hpos)
  -- `λ`
  have hst3 : StLoadOk rd σ (.n 184) 185 :=
    stLoadOk_of hV.p3 hp3 fun j hj ↦ by
      rw [T (185 + j) (by omega) (by omega)]
      interval_cases j <;> rfl
  have hrun3 : RunOf σ (vRun 190 13) W.S6 := runOf_of_cells fun k hk ↦ by
    rw [T (190 + k) (by omega) (by omega)]
    interval_cases k <;> rfl
  have hin3 : (rateIns 0 [] 57 ++ vRun 185 5).map σ = rateOf [] ++ capOf W.S5 := by
    rw [rateOf_eq_cells _ (by simp)]
    show [σ (.n 57), σ (.n 57), σ (.n 57), σ (.n 57), σ (.n 57), σ (.n 58), σ (.n 59),
        σ (.n 60), σ (.n 185), σ (.n 186), σ (.n 187), σ (.n 188), σ (.n 189)] =
      [0, 0, 0, 0, 0, 0, 0, 0, cellsOfState W.S5 false 8, cellsOfState W.S5 false 9,
        cellsOfState W.S5 false 10, cellsOfState W.S5 false 11, cellsOfState W.S5 false 12]
    rw [H 57 (by omega), H 58 (by omega), H 59 (by omega), H 60 (by omega),
      T 185 (by omega) (by omega), T 186 (by omega) (by omega), T 187 (by omega) (by omega),
      T 188 (by omega) (by omega), T 189 (by omega) (by omega)]
    rfl
  have hk3 : (Atom.keccak ((rateIns 0 [] 57 ++ vRun 185 5) ++ zeroSlots 57) (vRun 190 13)
      fsFlags).Holds rd σ :=
    permA_holds_of (by simp [rateIns]) (by simp) hzero hin3 hrun3
  have hc3 := Tables.runOf_cells01 hrun3
  have hch3 : ChallengeOk σ (.n 190) (.n 191) 203 :=
    challengeOk_of hc3.1 hc3.2 (by rw [T 203 (by omega) (by omega)]; rfl)
      (by rw [T 204 (by omega) (by omega)]; rfl) hV.lam
  have eLamSum : σ (.n 208) = W.lam + zeroOf W.lam := by rw [T 208 (by omega) (by omega)]; rfl
  have eLamInv : σ (.n 209) = W.lamInv := by rw [T 209 (by omega) (by omega)]; rfl
  have cOne : σ (.n 206) = word 1 0 := by
    rw [T 206 (by omega) (by omega)]; exact word_one.symm
  have hiz : C fn_idx% «is_zero» [σ (.n 205)] [σ (.n 207)] := by
    rw [hV.lam, hV.lamZero]; exact hizC
  have aLamSum : σ (.n 208) = σ (.n 205) + σ (.n 207) := by rw [eLamSum, hV.lam, hV.lamZero]
  have mInv : σ (.n 206) = σ (.n 209) * σ (.n 208) := by
    rw [cOne, word_one, eLamInv, eLamSum]; exact hinv
  -- the tree and the root's pin
  have lCap' : LoadHolds rd (σ (.n 1)) lsCap (σ (.n 210)) := by
    rw [hV.ls, hV.capsel]; exact lCap
  have htc : C tree [σ (.n 14), σ (.n 2), σ (.n 3), σ (.n 11), σ (.n 210), σ (.n 12)]
      [σ (.n 211), σ (.n 212), σ (.n 213)] := by
    rw [hV.queries, hV.pt, hV.tabs, hV.nq, hV.wsel, hV.capsel, hV.r0, hV.r1, hV.r2]
    exact htree
  have lLo' : LoadHolds rd (σ (.n 0)) lvRootLo (σ (.n 214)) := by
    rw [hV.lv, T 214 (by omega) (by omega)]
    show LoadHolds rd W.lv lvRootLo (W.r0 * word 1 0 1 + W.r1 * word 0 1)
    rw [word_y_inv, word_y]
    exact lLo
  have cYInv : σ (.n 215) = word 1 0 1 := by rw [T 215 (by omega) (by omega)]; rfl
  have mLo : σ (.n 216) = σ (.n 211) * σ (.n 215) := by
    rw [T 216 (by omega) (by omega), hV.r0, T 215 (by omega) (by omega)]
    rfl
  have cY : σ (.n 217) = word 0 1 := by rw [T 217 (by omega) (by omega)]; rfl
  have mHi : σ (.n 218) = σ (.n 212) * σ (.n 217) := by
    rw [T 218 (by omega) (by omega), hV.r1, T 217 (by omega) (by omega)]
    rfl
  have aRoot : σ (.n 219) = σ (.n 216) + σ (.n 218) := by
    rw [T 219 (by omega) (by omega), T 216 (by omega) (by omega), T 218 (by omega) (by omega)]
    rfl
  have qLo : σ (.n 214) + σ (.n 219) = 0 := by
    rw [T 214 (by omega) (by omega), T 219 (by omega) (by omega)]
    exact e_add_self _
  have lHi' : LoadHolds rd (σ (.n 0)) lvRootHi (σ (.n 220)) := by
    rw [hV.lv, T 220 (by omega) (by omega)]; exact lHi
  have qHi : σ (.n 220) + σ (.n 213) = 0 := by
    rw [T 220 (by omega) (by omega), hV.r2]
    exact e_add_self _
  -- the record's last cells
  have gQueries' : LoadHolds rd (σ (.n 0)) lvQueries (σ (.n 14)) := by
    rw [hV.lv, hV.queries]; exact gQueries
  have gLam' : LoadHolds rd (σ (.n 0)) lvLam (σ (.n 205)) := by
    rw [hV.lv, hV.lam]; exact gLam
  have gLamInv' : LoadHolds rd (σ (.n 0)) lvLamInv (σ (.n 209)) := by
    rw [hV.lv, eLamInv]; exact gLamInv
  have mLam2 : σ (.n 221) = σ (.n 205) * σ (.n 205) := by
    rw [T 221 (by omega) (by omega), hV.lam]; rfl
  have hpw : C fn_idx% «pcs_power» [σ (.n 205), σ (.n 11)] [σ (.n 222)] := by
    rw [hV.lam, hV.nq, hV.lamPow]; exact hpwC
  have mScale : σ (.n 223) = σ (.n 221) * σ (.n 222) := by
    rw [T 223 (by omega) (by omega), T 221 (by omega) (by omega), hV.lamPow]
    rfl
  have gScale' : LoadHolds rd (σ (.n 0)) lvScale (σ (.n 223)) := by
    rw [hV.lv, T 223 (by omega) (by omega)]; exact gScale
  have gOod' : LoadHolds rd (σ (.n 0)) lvOod (σ (.n 13)) := by
    rw [hV.lv, hV.ood]; exact gOod
  -- the next record's start
  have haddr3 : (Atom.frameAddr (.n 224) (vRun 190 13)).Holds rd σ :=
    addrT_holds_of hV.q3 hq3 hrun3
  have nFs' : LoadHolds rd (σ (.n 0)) (pcsLv + lvFs) (σ (.n 224)) := by
    rw [hV.lv, hV.q3]; exact nFs
  have cFour : σ (.n 225) = word 16 0 := by
    rw [T 225 (by omega) (by omega)]
    exact (word_two_pow (a := 4) (by decide)).symm
  have mCur : σ (.n 226) = σ (.n 37) * σ (.n 225) := by
    rw [T 226 (by omega) (by omega), hV.cur1, T 225 (by omega) (by omega)]
    rfl
  have nCur' : LoadHolds rd (σ (.n 0)) (pcsLv + lvCursor) (σ (.n 226)) := by
    rw [hV.lv, T 226 (by omega) (by omega)]; exact nCur
  have mOod : σ (.n 227) = σ (.n 205) * σ (.n 79) := by
    rw [T 227 (by omega) (by omega), hV.lam, H 79 (by omega)]; rfl
  have aClaim : σ (.n 228) = σ (.n 38) + σ (.n 227) := by
    rw [T 228 (by omega) (by omega), hV.claim1, T 227 (by omega) (by omega)]
    rfl
  have nClaim' : LoadHolds rd (σ (.n 0)) (pcsLv + lvClaim) (σ (.n 228)) := by
    rw [hV.lv, T 228 (by omega) (by omega)]; exact nClaim
  have nLo' : LoadHolds rd (σ (.n 0)) (pcsLv + lvRootLo) (σ (.n 39)) := by
    rw [hV.lv, H 39 (by omega)]; exact nLo
  have nHi' : LoadHolds rd (σ (.n 0)) (pcsLv + lvRootHi) (σ (.n 48)) := by
    rw [hV.lv, H 48 (by omega)]; exact nHi
  -- the body
  refine ⟨?_, ?_⟩
  · show [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3)] = _
    rw [hV.lv, hV.ls, hV.pt, hV.tabs]
  rw [levelBody, holdsList_append, holdsList_append]
  simp only [levelHead, holdsList_append, holds_rcT, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
    true_and]
  refine ⟨lFs', lCur', lClaim', lGrind', lSqz', lMusel', lPair', lQ', lW', rcGrind, rcMusel, rcPair,
    rcSqz, rcQ, hV.foldG, ?_⟩
  simp only [levelMid, holdsList_append, holds_fsNextT, holds_fsNextCellT, holds_fsNonceT,
    holds_stLoadT, holds_padRunT, holds_challengeT, holds_challengeLanesT, permA, addrT,
    Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
  refine ⟨hfd, ⟨sx0', pX0⟩, ⟨sx1', pX1⟩, hst1, hpad, hk1, hch1, haddr1, hod, ⟨sy0', pY0⟩,
    ⟨snn', pNonce⟩, hst2, hk2, hcl, ?_⟩
  refine queryGrind_holds (by omega) hlow (w := .n 118) (tabs := .n 3) hPow0
    hV.tabs hwt (powLane_isInK _) hpow (fun k h2 hk ↦ levelVal_gc h2 hk)
    ⟨haddr2, cTwo, mSq, hpd, ?_⟩
  simp only [levelTail, holdsList_append, holds_stLoadT, holds_challengeT, permA, addrT,
    Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil, Nat.reduceAdd, Nat.reduceSub]
  exact ⟨hst3, hk3, hch3, cOne, hiz, aLamSum, mInv, lCap', htc, lLo', cYInv, mLo, cY, mHi, aRoot,
    qLo, lHi', qHi, gQueries', gLam', gLamInv', mLam2, hpw, mScale, gScale', gOod', haddr3, nFs',
    cFour, mCur, nCur', mOod, aClaim, nClaim', nLo', nHi', trivial⟩

end
end LeanVM.Guest.B1.Pcs
