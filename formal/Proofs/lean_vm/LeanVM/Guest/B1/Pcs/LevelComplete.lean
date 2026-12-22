/-
  LeanVM.Guest.B1.Pcs.LevelComplete

  `pcs_level`, completely: on a memory holding what an honest run of a level before the final one
  writes, and its callees' relations at their honest words, the function's relation holds.
-/

module

public import LeanVM.Guest.B1.Pcs.Level
public import LeanVM.Guest.B1.Pcs.LevelPartsC
public import LeanVM.Guest.B1.Whir.SlowSpec
import LeanVM.Guest.B1.Whir.IsZero
import LeanVM.Guest.B1.Fs.SqueezePoint
import LeanVM.Guest.B1.Tables.Perms
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `pcs_level`, completely

The converse of `Level.lean`, at the relation.

* `LevelWords`: the words of a call: those its body loads, its two buffers, what its callees
  return, the stream's four words, and the three states the memory holds behind the pointers its
  permutations load through. Its three permutations' states are `rootState`, `queryState` and
  `lamState`, and `λ` is the last one's challenge.
* `levelVal rd W`: the body's honest valuation, in three runs: the head's and the sponge's values
  (`levelHeadVals`, the values `0 .. 126`), the inline grind's own (`gcVals`, `127 .. 175`), the
  tail's (`levelTailVals`, from the query permutation's pointer `176`).
* **`level_body_complete`**: at that valuation the body holds, under any call relation that holds
  of its six calls at the words: the record's, the shape's and the stream's cells loaded, the
  range checks on a memory defined below `2^κ`, `11 ≤ κ` (`LowDef`), the three capacities behind
  their pointers and the three permutations' runs behind theirs, the query grind passing.
* `pcs_level_complete_of_calls`: then the relation of level `i`'s specialization holds.
* **`pcs_level_complete`**: for level `i` of `2^n` words, a level before the final one, on the
  level's start and shape, the four words at the cursor, the out-of-domain point in its buffer,
  the record's last cells and the next record's start, and the relations of `pcs_fold_rounds`,
  `level_positions` and `pcs_tree` at these words, whose converses are their packages',
  `pcs_level` returns.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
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
  nodes : ℕ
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

/-- The honest values `0 .. 126` of the body: the parameters, the record's start and the shape's
counts, the buffers, the six range checks' words, `g^folds`, the fold rounds' returns; then the
sponge's: the next root's scalars packed, the capacity of `S1`, the padding run, the root's
permutation's run, its challenge and its pointer; the out-of-domain point's pointer; the value and
the nonce packed, the capacity of `S3`, their permutation's run and its lanes. -/
noncomputable def levelHeadVals (rd : Reader) (W : LevelWords) : List E :=
  [W.lv, W.ls, W.pt, W.tabs, W.fs0, W.cur, W.claim, gen ^ W.bits, gen ^ W.sq, gen ^ W.mm,
    gen ^ W.pair, gen ^ W.q, gen ^ W.nodes, W.wsel, W.ood, W.queries,
    rcBound pcsGrindArms, (rcLow rd W.bits pcsGrindArms).1, (rcLow rd W.bits pcsGrindArms).2.1,
    (rcLow rd W.bits pcsGrindArms).2.2,
    rcBound pcsMus, (rcLow rd W.mm pcsMus).1, (rcLow rd W.mm pcsMus).2.1,
    (rcLow rd W.mm pcsMus).2.2,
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
    word (2 ^ W.folds) 0, W.p1, W.cur1, W.claim1,
    W.x0, fsPackVals W.x0 dsObserve 0, fsPackVals W.x0 dsObserve 1, fsPackVals W.x0 dsObserve 2,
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
    W.q1, W.p2,
    W.y0, fsPackVals W.y0 dsObserve 0, fsPackVals W.y0 dsObserve 1, fsPackVals W.y0 dsObserve 2,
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

/-- The honest values of the body from the query permutation's pointer on: the positions'
pointer, the capacity of `S5`, `λ`'s permutation's run and challenge, `λ`'s inverse's terms, the
cap's selector, the tree's root and its pin's terms, the scale's terms, `λ`'s pointer, and the next
record's cursor and claim. -/
def levelTailVals (W : LevelWords) : List E :=
  [W.q2, W.p3,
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

/-- **The honest valuation of `pcs_level`'s body**: the head's and the sponge's values, the inline
grind's own on the query permutation's proof-of-work lane, then the tail's. -/
noncomputable def levelVal (rd : Reader) (W : LevelWords) : Val :=
  setl (setv (Val.ofArgs (levelHeadVals rd W)) 127 49
    (fun i ↦ gcVals rd queryGrind (powLane W.Q) W.tabs (i + 2))) 176 (levelTailVals W)

section LevelVal

variable {rd : Reader} {W : LevelWords}

theorem levelVal_head {k : ℕ} (hk : k < 127) :
    levelVal rd W (.n k) = (levelHeadVals rd W).getD k 0 := by
  unfold levelVal setl
  rw [set_n_lt (by omega), set_n_lt hk]
  rfl

theorem levelVal_gc {k : ℕ} (h2 : 2 ≤ k) (hk : k < 51) :
    levelVal rd W (.n (127 + k - 2)) = gcVals rd queryGrind (powLane W.Q) W.tabs k := by
  unfold levelVal setl
  rw [set_n_lt (by omega), set_n_in (by omega) (by omega),
    show 127 + k - 2 - 127 + 2 = k by omega]

theorem levelVal_tail {k : ℕ} (h1 : 176 ≤ k) (h2 : k < 222) :
    levelVal rd W (.n k) = (levelTailVals W).getD (k - 176) 0 := by
  have hlen : (levelTailVals W).length = 46 := rfl
  unfold levelVal setl
  rw [set_n_in h1 (by rw [hlen]; omega)]

end LevelVal

/-! ## The body -/

/-- **`pcs_level`'s body holds at its honest valuation**, at the fold rounds `W.folds` and any
tree, under a call relation that holds of its calls at the words `W`: on a memory defined below
`2^κ`, `11 ≤ κ`, the record's, the shape's and the stream's cells hold the words, the counts are
within their range checks, the window table is at `tabs`, the three capacities are behind their
pointers and the three permutations' runs behind theirs, the query permutation's lane passes the
grind, and `λ`'s inverse is the inverse of `λ` plus its zero flag. -/
theorem level_body_complete {κ : ℕ} (hκ : 11 ≤ κ) {rd : Reader} (hlow : LowDef κ rd)
    {C : CallRel} (W : LevelWords) (tree : FnId) (hfolds : W.folds < 64)
    (lFs : LoadHolds rd W.lv lvFs W.fs0) (lCur : LoadHolds rd W.lv lvCursor W.cur)
    (lClaim : LoadHolds rd W.lv lvClaim W.claim)
    (lLo : LoadHolds rd W.lv lvRootLo (W.r0 * y⁻¹ + W.r1 * y))
    (lHi : LoadHolds rd W.lv lvRootHi W.r2)
    (gQueries : LoadHolds rd W.lv lvQueries W.queries) (gLam : LoadHolds rd W.lv lvLam W.lam)
    (gLamInv : LoadHolds rd W.lv lvLamInv W.lamInv)
    (gScale : LoadHolds rd W.lv lvScale (W.lam * W.lam * W.lam ^ W.q))
    (gOod : LoadHolds rd W.lv lvOod W.ood)
    (nFs : LoadHolds rd W.lv (pcsLv + lvFs) W.q3)
    (nCur : LoadHolds rd W.lv (pcsLv + lvCursor) (W.cur1 * gen ^ 4))
    (nClaim : LoadHolds rd W.lv (pcsLv + lvClaim) (W.claim1 + W.lam * W.y0))
    (nLo : LoadHolds rd W.lv (pcsLv + lvRootLo) W.x0)
    (nHi : LoadHolds rd W.lv (pcsLv + lvRootHi) W.x1)
    (lGrind : LoadHolds rd W.ls lsGrind (gen ^ W.bits))
    (lSqz : LoadHolds rd W.ls lsSqz (gen ^ W.sq)) (lMusel : LoadHolds rd W.ls lsMusel (gen ^ W.mm))
    (lPair : LoadHolds rd W.ls lsPair (gen ^ W.pair)) (lQ : LoadHolds rd W.ls lsQ (gen ^ W.q))
    (lNodes : LoadHolds rd W.ls lsNodes (gen ^ W.nodes)) (lW : LoadHolds rd W.ls lsW W.wsel)
    (lCap : LoadHolds rd W.ls lsCap W.capsel)
    (hbits : W.bits < pcsGrindArms) (hmm : W.mm < pcsMus) (hpair : W.pair < pcsPairs)
    (hsq : W.sq < guest_const% PCS_SQZ_CAP) (hq : W.q < 2 ^ pcsQBits)
    (hnodes : W.nodes < 2 ^ (pcsCapMin + pcsCaps - 1) + 1)
    (sx0 : LoadHolds rd W.cur1 0 W.x0) (sx1 : LoadHolds rd W.cur1 1 W.x1)
    (sy0 : LoadHolds rd W.cur1 2 W.y0) (snn : LoadHolds rd W.cur1 3 W.nn)
    (hx1 : W.x1.limb 2 = 0)
    (hp1 : PtrAt rd W.p1 W.S1) (hq1 : StateAt rd W.q1 W.S2) (hp2 : PtrAt rd W.p2 W.S3)
    (hq2 : StateAt rd W.q2 W.Q) (hp3 : PtrAt rd W.p3 W.S5) (hq3 : StateAt rd W.q3 W.S6)
    (hwt : WinTabs rd W.tabs)
    (hpow : ((powLane W.Q).limb 0).lane.toNat % 2 ^ queryGrind = 0)
    (hinv : 1 = W.lamInv * (W.lam + zeroOf W.lam))
    (hfold : C (foldArms.getD W.bits 0)
      [W.fs0, W.cur, W.claim, W.pt, W.tabs, gen ^ W.folds] [W.p1, W.cur1, W.claim1])
    (hood : C (oodArms.getD W.mm 0) [W.q1, challengeOf W.S2, W.ood] [W.p2])
    (hpos : C (positionsArms.getD W.pair 0)
      [challengeOf W.Q, W.q2, W.queries, W.tabs, gen ^ W.sq] [W.p3])
    (hizC : C fn_idx% «is_zero» [W.lam] [zeroOf W.lam])
    (htree : C tree [W.queries, W.pt, W.tabs, gen ^ W.q, gen ^ W.nodes, W.capsel, W.wsel]
      [W.r0, W.r1, W.r2])
    (hpwC : C fn_idx% «pcs_power» [W.lam, gen ^ W.q] [W.lam ^ W.q]) :
    (osParams 4).map (levelVal rd W) = [W.lv, W.ls, W.pt, W.tabs] ∧
      Stmt.HoldsList C rd (levelVal rd W) (levelBody W.folds tree) False fun rs ↦ rs = [] := by
  set σ := levelVal rd W with hσ
  have H : ∀ k, k < 127 → σ (.n k) = (levelHeadVals rd W).getD k 0 :=
    fun k hk ↦ levelVal_head hk
  have T : ∀ k, 176 ≤ k → k < 222 → σ (.n k) = (levelTailVals W).getD (k - 176) 0 :=
    fun k h1 h2 ↦ levelVal_tail h1 h2
  have h11 : (2 : ℕ) ^ 11 ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ
  have hz62 : σ (.n 62) = 0 ∧ σ (.n (62 + 1)) = 0 :=
    ⟨by rw [H 62 (by omega)]; rfl, by rw [H 63 (by omega)]; rfl⟩
  -- the head: the record's start, the shape's counts, the range checks
  have l4 : LoadHolds rd (σ (.n 0)) lvFs (σ (.n 4)) := by
    rw [H 0 (by omega), H 4 (by omega)]; exact lFs
  have l5 : LoadHolds rd (σ (.n 0)) lvCursor (σ (.n 5)) := by
    rw [H 0 (by omega), H 5 (by omega)]; exact lCur
  have l6 : LoadHolds rd (σ (.n 0)) lvClaim (σ (.n 6)) := by
    rw [H 0 (by omega), H 6 (by omega)]; exact lClaim
  have l7 : LoadHolds rd (σ (.n 1)) lsGrind (σ (.n 7)) := by
    rw [H 1 (by omega), H 7 (by omega)]; exact lGrind
  have l8 : LoadHolds rd (σ (.n 1)) lsSqz (σ (.n 8)) := by
    rw [H 1 (by omega), H 8 (by omega)]; exact lSqz
  have l9 : LoadHolds rd (σ (.n 1)) lsMusel (σ (.n 9)) := by
    rw [H 1 (by omega), H 9 (by omega)]; exact lMusel
  have l10 : LoadHolds rd (σ (.n 1)) lsPair (σ (.n 10)) := by
    rw [H 1 (by omega), H 10 (by omega)]; exact lPair
  have l11 : LoadHolds rd (σ (.n 1)) lsQ (σ (.n 11)) := by
    rw [H 1 (by omega), H 11 (by omega)]; exact lQ
  have l12 : LoadHolds rd (σ (.n 1)) lsNodes (σ (.n 12)) := by
    rw [H 1 (by omega), H 12 (by omega)]; exact lNodes
  have l13 : LoadHolds rd (σ (.n 1)) lsW (σ (.n 13)) := by
    rw [H 1 (by omega), H 13 (by omega)]; exact lW
  have rc1 : RcOk rd σ 7 16 pcsGrindArms :=
    rcOk_of_low hlow (le_trans (by decide) h11) (by decide) hbits
      (by rw [H 7 (by omega)]; rfl) (by rw [H 16 (by omega)]; rfl)
      (by rw [H 17 (by omega)]; rfl) (by rw [H 18 (by omega)]; rfl)
      (by rw [H 19 (by omega)]; rfl)
  have rc2 : RcOk rd σ 9 20 pcsMus :=
    rcOk_of_low hlow (le_trans (by decide) h11) (by decide) hmm
      (by rw [H 9 (by omega)]; rfl) (by rw [H 20 (by omega)]; rfl)
      (by rw [H 21 (by omega)]; rfl) (by rw [H 22 (by omega)]; rfl)
      (by rw [H 23 (by omega)]; rfl)
  have rc3 : RcOk rd σ 10 24 pcsPairs :=
    rcOk_of_low hlow (le_trans (by decide) h11) (by decide) hpair
      (by rw [H 10 (by omega)]; rfl) (by rw [H 24 (by omega)]; rfl)
      (by rw [H 25 (by omega)]; rfl) (by rw [H 26 (by omega)]; rfl)
      (by rw [H 27 (by omega)]; rfl)
  have rc4 : RcOk rd σ 8 28 (guest_const% PCS_SQZ_CAP) :=
    rcOk_of_low hlow (le_trans (by decide) h11) (by decide) hsq
      (by rw [H 8 (by omega)]; rfl) (by rw [H 28 (by omega)]; rfl)
      (by rw [H 29 (by omega)]; rfl) (by rw [H 30 (by omega)]; rfl)
      (by rw [H 31 (by omega)]; rfl)
  have rc5 : RcOk rd σ 11 32 (2 ^ pcsQBits) :=
    rcOk_of_low hlow (le_trans (by decide) h11) (by decide) hq
      (by rw [H 11 (by omega)]; rfl) (by rw [H 32 (by omega)]; rfl)
      (by rw [H 33 (by omega)]; rfl) (by rw [H 34 (by omega)]; rfl)
      (by rw [H 35 (by omega)]; rfl)
  have rc6 : RcOk rd σ 12 36 (2 ^ (pcsCapMin + pcsCaps - 1) + 1) :=
    rcOk_of_low hlow (le_trans (by decide) h11) (by decide) hnodes
      (by rw [H 12 (by omega)]; rfl) (by rw [H 36 (by omega)]; rfl)
      (by rw [H 37 (by omega)]; rfl) (by rw [H 38 (by omega)]; rfl)
      (by rw [H 39 (by omega)]; rfl)
  have c40 : σ (.n 40) = word (2 ^ W.folds) 0 := by rw [H 40 (by omega)]; rfl
  -- the fold rounds
  have hfd : Whir.StmtOk C rd σ (.dispatch (.n 7) foldArms
      [.n 4, .n 5, .n 6, .n 2, .n 3, .n 40] [.n 41, .n 42, .n 43]) :=
    dispatch_of (by rw [length_foldArms]; exact hbits) (by rw [H 7 (by omega)]; rfl) (by
      simp only [List.map_cons, List.map_nil]
      rw [H 4 (by omega), H 5 (by omega), H 6 (by omega), H 2 (by omega), H 3 (by omega),
        H 40 (by omega), H 41 (by omega), H 42 (by omega), H 43 (by omega)]
      show C _ [W.fs0, W.cur, W.claim, W.pt, W.tabs, word (2 ^ W.folds) 0] _
      rw [word_two_pow hfolds]
      exact hfold)
  -- the next root's scalars and their permutation
  have l44 : LoadHolds rd (σ (.n 42)) 0 (σ (.n 44)) := by
    rw [H 42 (by omega), H 44 (by omega)]; exact sx0
  have p44 : FsPackOk σ (.n 44) (44 + 1) dsObserve := fsPackOk_of_vals fun i hi ↦ by
    rw [H (44 + 1 + i) (by omega), H 44 (by omega)]
    interval_cases i <;> rfl
  have l53 : LoadHolds rd (σ (.n 42)) 1 (σ (.n 53)) := by
    rw [H 42 (by omega), H 53 (by omega)]; exact sx1
  have c53 : FsPackCellOk σ (.n 53) (53 + 1) dsObserve :=
    ⟨by rw [H 54 (by omega), H 53 (by omega)]; rfl, by rw [H 55 (by omega)]; rfl⟩
  have e5455 := fsPackCellT_cells c53 (by rw [H 53 (by omega)]; exact hx1)
  have e54 : σ (.n 54) = (Keccak.scalarCells W.x1 dsObserve).1 := by
    have := congrArg Prod.fst e5455
    rw [H 53 (by omega)] at this
    exact this
  have e55 : σ (.n 55) = (Keccak.scalarCells W.x1 dsObserve).2 := by
    have := congrArg Prod.snd e5455
    rw [H 53 (by omega)] at this
    exact this
  have hst1 : StLoadOk rd σ (.n 41) 56 :=
    stLoadOk_of (by rw [H 41 (by omega)]; rfl) hp1 fun j hj ↦ by
      rw [H (56 + j) (by omega)]
      interval_cases j <;> rfl
  have hpad : PadRunOk σ 61 :=
    ⟨by rw [H 61 (by omega)]; rfl, by rw [H 62 (by omega)]; rfl, by rw [H 63 (by omega)]; rfl,
      by rw [H 64 (by omega)]; rfl, by rw [H 65 (by omega)]; rfl⟩
  have hrun1 : RunOf σ (vRun 66 13) W.S2 := runOf_of_cells fun k hk ↦ by
    rw [H (66 + k) (by omega)]
    interval_cases k <;> rfl
  have hin1 : (([.n 50, .n 52, .n 54, .n 55, .n 62, .n 63, .n 64, .n 65] : List V) ++
      vRun 56 5).map σ = rateOf [(W.x0, dsObserve), (W.x1, dsObserve)] ++ capOf W.S1 := by
    rw [rateOf_eq_cells _ (by simp)]
    show [σ (.n 50), σ (.n 52), σ (.n 54), σ (.n 55), σ (.n 62), σ (.n 63), σ (.n 64),
        σ (.n 65), σ (.n 56), σ (.n 57), σ (.n 58), σ (.n 59), σ (.n 60)] =
      [(Keccak.scalarCells W.x0 dsObserve).1, (Keccak.scalarCells W.x0 dsObserve).2,
        (Keccak.scalarCells W.x1 dsObserve).1, (Keccak.scalarCells W.x1 dsObserve).2, 0, 0, 0, 0,
        cellsOfState W.S1 false 8, cellsOfState W.S1 false 9, cellsOfState W.S1 false 10,
        cellsOfState W.S1 false 11, cellsOfState W.S1 false 12]
    rw [e54, e55, H 50 (by omega), H 52 (by omega), H 62 (by omega), H 63 (by omega),
      H 64 (by omega), H 65 (by omega), H 56 (by omega), H 57 (by omega), H 58 (by omega),
      H 59 (by omega), H 60 (by omega)]
    rfl
  have hk1 : (Atom.keccak ((([.n 50, .n 52, .n 54, .n 55, .n 62, .n 63, .n 64, .n 65] :
      List V) ++ vRun 56 5) ++ zeroSlots 62) (vRun 66 13) fsFlags).Holds rd σ :=
    permA_holds_of (by simp) (by simp) hz62 hin1 hrun1
  have hc1 := Tables.runOf_cells01 hrun1
  have hch1 : ChallengeOk σ (.n 66) (.n 67) 79 :=
    challengeOk_of hc1.1 hc1.2 (by rw [H 79 (by omega)]; rfl) (by rw [H 80 (by omega)]; rfl)
      (by rw [H 81 (by omega)]; rfl)
  have haddr1 : (Atom.frameAddr (.n 82) (vRun 66 13)).Holds rd σ :=
    addrT_holds_of (by rw [H 82 (by omega)]; rfl) hq1 hrun1
  -- the out-of-domain point
  have hod : Whir.StmtOk C rd σ (.dispatch (.n 9) oodArms [.n 82, .n 81, .n 14] [.n 83]) :=
    dispatch_of (by simp only [oodArms, List.length_map, List.length_range]; exact hmm)
      (by rw [H 9 (by omega)]; rfl) (by
        simp only [List.map_cons, List.map_nil]
        rw [H 82 (by omega), H 81 (by omega), H 14 (by omega), H 83 (by omega)]
        exact hood)
  -- the out-of-domain value, the nonce and their permutation
  have l84 : LoadHolds rd (σ (.n 42)) 2 (σ (.n 84)) := by
    rw [H 42 (by omega), H 84 (by omega)]; exact sy0
  have p84 : FsPackOk σ (.n 84) (84 + 1) dsObserve := fsPackOk_of_vals fun i hi ↦ by
    rw [H (84 + 1 + i) (by omega), H 84 (by omega)]
    interval_cases i <;> rfl
  have l93 : LoadHolds rd (σ (.n 42)) 3 (σ (.n 93)) := by
    rw [H 42 (by omega), H 93 (by omega)]; exact snn
  have p93 : FsPackOk σ (.n 93) (93 + 1) dsPowNonce := fsPackOk_of_vals fun i hi ↦ by
    rw [H (93 + 1 + i) (by omega), H 93 (by omega)]
    interval_cases i <;> rfl
  have hst2 : StLoadOk rd σ (.n 83) 102 :=
    stLoadOk_of (by rw [H 83 (by omega)]; rfl) hp2 fun j hj ↦ by
      rw [H (102 + j) (by omega)]
      interval_cases j <;> rfl
  have hrun2 : RunOf σ (vRun 107 13) W.Q := runOf_of_cells fun k hk ↦ by
    rw [H (107 + k) (by omega)]
    interval_cases k <;> rfl
  have hin2 : (([.n 90, .n 92, .n 99, .n 101, .n 62, .n 63, .n 64, .n 65] : List V) ++
      vRun 102 5).map σ = rateOf [(W.y0, dsObserve), (W.nn, dsPowNonce)] ++ capOf W.S3 := by
    rw [rateOf_eq_cells _ (by simp)]
    show [σ (.n 90), σ (.n 92), σ (.n 99), σ (.n 101), σ (.n 62), σ (.n 63), σ (.n 64),
        σ (.n 65), σ (.n 102), σ (.n 103), σ (.n 104), σ (.n 105), σ (.n 106)] =
      [(Keccak.scalarCells W.y0 dsObserve).1, (Keccak.scalarCells W.y0 dsObserve).2,
        (Keccak.scalarCells W.nn dsPowNonce).1, (Keccak.scalarCells W.nn dsPowNonce).2, 0, 0, 0, 0,
        cellsOfState W.S3 false 8, cellsOfState W.S3 false 9, cellsOfState W.S3 false 10,
        cellsOfState W.S3 false 11, cellsOfState W.S3 false 12]
    rw [H 90 (by omega), H 92 (by omega), H 99 (by omega), H 101 (by omega), H 62 (by omega),
      H 63 (by omega), H 64 (by omega), H 65 (by omega), H 102 (by omega), H 103 (by omega),
      H 104 (by omega), H 105 (by omega), H 106 (by omega)]
    rfl
  have hk2 : (Atom.keccak ((([.n 90, .n 92, .n 99, .n 101, .n 62, .n 63, .n 64, .n 65] :
      List V) ++ vRun 102 5) ++ zeroSlots 62) (vRun 107 13) fsFlags).Holds rd σ :=
    permA_holds_of (by simp) (by simp) hz62 hin2 hrun2
  have hc2 := Tables.runOf_cells01 hrun2
  have hcl : ChallengeLanesOk σ (.n 107) (.n 108) 120 :=
    challengeLanesOk_of_vals (by rw [H 108 (by omega)]; rfl) fun i hi ↦ by
      rw [H (120 + i) (by omega), H 107 (by omega), H 108 (by omega)]
      interval_cases i <;> rfl
  obtain ⟨h126, h123⟩ := challengeLanesT_values hcl hc2.1 hc2.2
  have h126' : σ (.n 126) = challengeOf W.Q := h126
  have h123' : σ (.n 123) = powLane W.Q := h123
  have haddr2 : (Atom.frameAddr (.n 176) (vRun 107 13)).Holds rd σ :=
    addrT_holds_of (by rw [T 176 (by omega) (by omega)]; rfl) hq2 hrun2
  -- the positions
  have hpd : Whir.StmtOk C rd σ (.dispatch (.n 10) positionsArms
      [.n 126, .n 176, .n 15, .n 3, .n 8] [.n 177]) :=
    dispatch_of (by rw [length_positionsArms]; exact hpair) (by rw [H 10 (by omega)]; rfl) (by
      simp only [List.map_cons, List.map_nil]
      rw [h126', T 176 (by omega) (by omega), H 15 (by omega), H 3 (by omega), H 8 (by omega),
        T 177 (by omega) (by omega)]
      exact hpos)
  -- `λ`
  have hst3 : StLoadOk rd σ (.n 177) 178 :=
    stLoadOk_of (by rw [T 177 (by omega) (by omega)]; rfl) hp3 fun j hj ↦ by
      rw [T (178 + j) (by omega) (by omega)]
      interval_cases j <;> rfl
  have hrun3 : RunOf σ (vRun 183 13) W.S6 := runOf_of_cells fun k hk ↦ by
    rw [T (183 + k) (by omega) (by omega)]
    interval_cases k <;> rfl
  have hin3 : (rateIns 0 [] 62 ++ vRun 178 5).map σ = rateOf [] ++ capOf W.S5 := by
    rw [rateOf_eq_cells _ (by simp)]
    show [σ (.n 62), σ (.n 62), σ (.n 62), σ (.n 62), σ (.n 62), σ (.n 63), σ (.n 64),
        σ (.n 65), σ (.n 178), σ (.n 179), σ (.n 180), σ (.n 181), σ (.n 182)] =
      [0, 0, 0, 0, 0, 0, 0, 0, cellsOfState W.S5 false 8, cellsOfState W.S5 false 9,
        cellsOfState W.S5 false 10, cellsOfState W.S5 false 11, cellsOfState W.S5 false 12]
    rw [H 62 (by omega), H 63 (by omega), H 64 (by omega), H 65 (by omega),
      T 178 (by omega) (by omega), T 179 (by omega) (by omega), T 180 (by omega) (by omega),
      T 181 (by omega) (by omega), T 182 (by omega) (by omega)]
    rfl
  have hk3 : (Atom.keccak ((rateIns 0 [] 62 ++ vRun 178 5) ++ zeroSlots 62) (vRun 183 13)
      fsFlags).Holds rd σ :=
    permA_holds_of (by simp [rateIns]) (by simp) hz62 hin3 hrun3
  have hc3 := Tables.runOf_cells01 hrun3
  have hch3 : ChallengeOk σ (.n 183) (.n 184) 196 :=
    challengeOk_of hc3.1 hc3.2 (by rw [T 196 (by omega) (by omega)]; rfl)
      (by rw [T 197 (by omega) (by omega)]; rfl) (by rw [T 198 (by omega) (by omega)]; rfl)
  have h198 : σ (.n 198) = W.lam := by rw [T 198 (by omega) (by omega)]; rfl
  have h200 : σ (.n 200) = zeroOf W.lam := by rw [T 200 (by omega) (by omega)]; rfl
  have h201 : σ (.n 201) = W.lam + zeroOf W.lam := by rw [T 201 (by omega) (by omega)]; rfl
  have h202 : σ (.n 202) = W.lamInv := by rw [T 202 (by omega) (by omega)]; rfl
  have a1 : σ (.n 199) = word 1 0 := by
    rw [T 199 (by omega) (by omega)]; exact word_one.symm
  have hiz : C fn_idx% «is_zero» [σ (.n 198)] [σ (.n 200)] := by
    rw [h198, h200]; exact hizC
  have a3 : σ (.n 201) = σ (.n 198) + σ (.n 200) := by rw [h201, h198, h200]
  have a4 : σ (.n 199) = σ (.n 202) * σ (.n 201) := by
    rw [a1, word_one, h202, h201]; exact hinv
  -- the tree and the root's pin
  have l203 : LoadHolds rd (σ (.n 1)) lsCap (σ (.n 203)) := by
    rw [H 1 (by omega), T 203 (by omega) (by omega)]; exact lCap
  have htc : C tree [σ (.n 15), σ (.n 2), σ (.n 3), σ (.n 11), σ (.n 12), σ (.n 203), σ (.n 13)]
      [σ (.n 204), σ (.n 205), σ (.n 206)] := by
    rw [H 15 (by omega), H 2 (by omega), H 3 (by omega), H 11 (by omega), H 12 (by omega),
      H 13 (by omega), T 203 (by omega) (by omega), T 204 (by omega) (by omega),
      T 205 (by omega) (by omega), T 206 (by omega) (by omega)]
    exact htree
  have l207 : LoadHolds rd (σ (.n 0)) lvRootLo (σ (.n 207)) := by
    rw [H 0 (by omega), T 207 (by omega) (by omega)]
    show LoadHolds rd W.lv lvRootLo (W.r0 * word 1 0 1 + W.r1 * word 0 1)
    rw [word_y_inv, word_y]
    exact lLo
  have c208 : σ (.n 208) = word 1 0 1 := by rw [T 208 (by omega) (by omega)]; rfl
  have m209 : σ (.n 209) = σ (.n 204) * σ (.n 208) := by
    rw [T 209 (by omega) (by omega), T 204 (by omega) (by omega), T 208 (by omega) (by omega)]
    rfl
  have c210 : σ (.n 210) = word 0 1 := by rw [T 210 (by omega) (by omega)]; rfl
  have m211 : σ (.n 211) = σ (.n 205) * σ (.n 210) := by
    rw [T 211 (by omega) (by omega), T 205 (by omega) (by omega), T 210 (by omega) (by omega)]
    rfl
  have a212 : σ (.n 212) = σ (.n 209) + σ (.n 211) := by
    rw [T 212 (by omega) (by omega), T 209 (by omega) (by omega), T 211 (by omega) (by omega)]
    rfl
  have q1 : σ (.n 207) + σ (.n 212) = 0 := by
    rw [T 207 (by omega) (by omega), T 212 (by omega) (by omega)]
    exact e_add_self _
  have l213 : LoadHolds rd (σ (.n 0)) lvRootHi (σ (.n 213)) := by
    rw [H 0 (by omega), T 213 (by omega) (by omega)]; exact lHi
  have q2 : σ (.n 213) + σ (.n 206) = 0 := by
    rw [T 213 (by omega) (by omega), T 206 (by omega) (by omega)]
    exact e_add_self _
  -- the record's last cells
  have s15 : LoadHolds rd (σ (.n 0)) lvQueries (σ (.n 15)) := by
    rw [H 0 (by omega), H 15 (by omega)]; exact gQueries
  have s198 : LoadHolds rd (σ (.n 0)) lvLam (σ (.n 198)) := by
    rw [H 0 (by omega), h198]; exact gLam
  have s202 : LoadHolds rd (σ (.n 0)) lvLamInv (σ (.n 202)) := by
    rw [H 0 (by omega), h202]; exact gLamInv
  have m214 : σ (.n 214) = σ (.n 198) * σ (.n 198) := by
    rw [T 214 (by omega) (by omega), h198]; rfl
  have hpw : C fn_idx% «pcs_power» [σ (.n 198), σ (.n 11)] [σ (.n 215)] := by
    rw [h198, H 11 (by omega), T 215 (by omega) (by omega)]; exact hpwC
  have m216 : σ (.n 216) = σ (.n 214) * σ (.n 215) := by
    rw [T 216 (by omega) (by omega), T 214 (by omega) (by omega), T 215 (by omega) (by omega)]
    rfl
  have s216 : LoadHolds rd (σ (.n 0)) lvScale (σ (.n 216)) := by
    rw [H 0 (by omega), T 216 (by omega) (by omega)]; exact gScale
  have s14 : LoadHolds rd (σ (.n 0)) lvOod (σ (.n 14)) := by
    rw [H 0 (by omega), H 14 (by omega)]; exact gOod
  -- the next record's start
  have haddr3 : (Atom.frameAddr (.n 217) (vRun 183 13)).Holds rd σ :=
    addrT_holds_of (by rw [T 217 (by omega) (by omega)]; rfl) hq3 hrun3
  have s217 : LoadHolds rd (σ (.n 0)) (pcsLv + lvFs) (σ (.n 217)) := by
    rw [H 0 (by omega), T 217 (by omega) (by omega)]; exact nFs
  have c218 : σ (.n 218) = word 16 0 := by
    rw [T 218 (by omega) (by omega)]
    exact (word_two_pow (a := 4) (by decide)).symm
  have m219 : σ (.n 219) = σ (.n 42) * σ (.n 218) := by
    rw [T 219 (by omega) (by omega), H 42 (by omega), T 218 (by omega) (by omega)]
    rfl
  have s219 : LoadHolds rd (σ (.n 0)) (pcsLv + lvCursor) (σ (.n 219)) := by
    rw [H 0 (by omega), T 219 (by omega) (by omega)]; exact nCur
  have m220 : σ (.n 220) = σ (.n 198) * σ (.n 84) := by
    rw [T 220 (by omega) (by omega), h198, H 84 (by omega)]; rfl
  have a221 : σ (.n 221) = σ (.n 43) + σ (.n 220) := by
    rw [T 221 (by omega) (by omega), H 43 (by omega), T 220 (by omega) (by omega)]
    rfl
  have s221 : LoadHolds rd (σ (.n 0)) (pcsLv + lvClaim) (σ (.n 221)) := by
    rw [H 0 (by omega), T 221 (by omega) (by omega)]; exact nClaim
  have s44 : LoadHolds rd (σ (.n 0)) (pcsLv + lvRootLo) (σ (.n 44)) := by
    rw [H 0 (by omega), H 44 (by omega)]; exact nLo
  have s53 : LoadHolds rd (σ (.n 0)) (pcsLv + lvRootHi) (σ (.n 53)) := by
    rw [H 0 (by omega), H 53 (by omega)]; exact nHi
  -- the body
  refine ⟨?_, ?_⟩
  · show [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3)] = _
    rw [H 0 (by omega), H 1 (by omega), H 2 (by omega), H 3 (by omega)]
    rfl
  rw [levelBody, holdsList_append, holdsList_append]
  simp only [levelHead, holdsList_append, holds_rcT, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
    true_and]
  refine ⟨l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, rc1, rc2, rc3, rc4, rc5, rc6, c40, ?_⟩
  simp only [levelMid, holdsList_append, holds_fsNextT, holds_fsNextCellT, holds_fsNonceT,
    holds_stLoadT, holds_padRunT, holds_challengeT, holds_challengeLanesT, permA, addrT,
    Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
  refine ⟨hfd, ⟨l44, p44⟩, ⟨l53, c53⟩, hst1, hpad, hk1, hch1, haddr1, hod, ⟨l84, p84⟩,
    ⟨l93, p93⟩, hst2, hk2, hcl, ?_⟩
  refine queryGrind_holds hκ hlow (w := .n 123) (tabs := .n 3) h123'
    (by rw [H 3 (by omega)]; rfl) hwt (powLane_isInK _) hpow (fun k h2 hk ↦ levelVal_gc h2 hk)
    ⟨haddr2, hpd, ?_⟩
  simp only [levelTail, holdsList_append, holds_stLoadT, holds_challengeT, permA, addrT,
    Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil, Nat.reduceAdd, Nat.reduceSub]
  exact ⟨hst3, hk3, hch3, a1, hiz, a3, a4, l203, htc, l207, c208, m209, c210, m211, a212, q1,
    l213, q2, s15, s198, s202, m214, hpw, m216, s216, s14, haddr3, s217, c218, m219, s219, m220,
    a221, s221, s44, s53, trivial⟩

/-- **`pcs_level`'s relation holds** of the words `W` at level `i`'s specialization, where its
body holds at the honest valuation under the program's relation (`level_body_complete`, at the
level's fold rounds and tree). -/
theorem pcs_level_complete_of_calls {rd : Reader} (i : ℕ) (W : LevelWords)
    (hfolds : W.folds = levelFold i)
    (h : (osParams 4).map (levelVal rd W) = [W.lv, W.ls, W.pt, W.tabs] ∧
      Stmt.HoldsList (coreProgram.Rel rd) rd (levelVal rd W) (levelBody W.folds (treeFn i)) False
        fun rs ↦ rs = []) :
    coreProgram.Rel rd (levelFn i) [W.lv, W.ls, W.pt, W.tabs] [] := by
  obtain ⟨fn, hfind, hps, hbody⟩ := levelFn_is i
  obtain ⟨hargs, hb⟩ := h
  rw [rel_iff_fnSem hfind]
  refine ⟨levelVal rd W, by rw [hps]; exact hargs, ?_⟩
  rw [hbody, ← hfolds]
  exact hb

/-! ## The level -/

/-- **`pcs_level` is complete**: at level `i` of `2^n` words, a level before the final one, on a
memory defined below `2^κ`, `11 ≤ κ`, holding the level's start `st` at `lv`, its shape at `ls` and
the window table. With `mu` the variables the level leaves:

* the fold rounds' call returns a pointer `p1` to the capacity of `S1`, the cursor `cur1` and the
  claim `claim1`;
* the next root's scalars `x0, x1`, the last word of the second zero, the out-of-domain value `y0`
  and the query nonce `nn` are at `cur1`;
* `q1` holds a run of the root's permutation's state and its capacity; the out-of-domain point,
  that state's challenge then `mu - 1` squeezes, is at `ood`, and `p2` holds a run of the state
  after them and its capacity;
* the query grind passes, and `q2` holds a run of its permutation's state;
* the positions' call, on that state's challenge, returns `p3`, a pointer to the capacity of `S5`;
  the tree's call returns the record's root;
* the record's last cells hold the queries' buffer, `λ`, the inverse of `λ` plus its zero flag,
  the scale and the out-of-domain point's buffer, and the next record's start holds `q3`, a run of
  `λ`'s permutation's state, the cursor past the four words, the claim plus `λ` times the
  out-of-domain value, and the next root's scalars.

Then `pcs_level` returns. -/
theorem pcs_level_complete {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 < levelCount n)
    {κ : ℕ} (hκ : 11 ≤ κ) {rd : Reader} (hlow : LowDef κ rd) {lv ls pt tabs : E}
    {st : LevelStart} (hst : LevelStartAt rd lv st) (hshape : LevelShapeAt rd ls n i)
    (hwt : WinTabs rd tabs) {p1 cur1 claim1 : E}
    (hfold : coreProgram.Rel rd (foldArms.getD (levelFoldGrind n i) 0)
      [st.fs, st.cursor, st.claim, pt, tabs, gen ^ levelFold i] [p1, cur1, claim1])
    {S1 : KeccakState} (hp1 : PtrAt rd p1 S1) {x0 x1 y0 nn : E}
    (hxs : ReadsAt rd cur1 [x0, x1, y0, nn]) (hx1 : x1.limb 2 = 0) {q1 ood p2 : E}
    (hq1 : StateAt rd q1 (rootState S1 x0 x1)) (hq1c : PtrAt rd q1 (rootState S1 x0 x1))
    (hoodR : ReadsAt rd ood (challengeOf (rootState S1 x0 x1) ::
      ((⟨rootState S1 x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).1))
    (hp2s : StateAt rd p2
      ((⟨rootState S1 x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).2.state)
    (hp2 : PtrAt rd p2 ((⟨rootState S1 x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).2.state)
    (hgok : ((⟨((⟨rootState S1 x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).2.state, []⟩ :
      Fs).absorb y0 dsObserve).GrindOk Whir.queryGrindingBits nn)
    {q2 : E} (hq2 : StateAt rd q2 (queryState
      ((⟨rootState S1 x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).2.state y0 nn))
    {queries p3 : E}
    (hpos : coreProgram.Rel rd (positionsArms.getD (levelPair n i) 0)
      [challengeOf (queryState
          ((⟨rootState S1 x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).2.state y0 nn),
        q2, queries, tabs, gen ^ levelSqueezes n i] [p3])
    {S5 : KeccakState} (hp3 : PtrAt rd p3 S5)
    (htree : coreProgram.Rel rd (treeFn i) (queries :: pt :: tabs :: treeShapeArgs n i)
      (digestOdd st.root))
    (gQueries : LoadHolds rd lv lvQueries queries)
    (gLam : LoadHolds rd lv lvLam (challengeOf (lamState S5)))
    (gLamInv : LoadHolds rd lv lvLamInv
      (challengeOf (lamState S5) + zeroOf (challengeOf (lamState S5)))⁻¹)
    (gScale : LoadHolds rd lv lvScale (challengeOf (lamState S5) * challengeOf (lamState S5) *
      challengeOf (lamState S5) ^ levelQueries n i))
    (gOod : LoadHolds rd lv lvOod ood) {q3 : E} (hq3 : StateAt rd q3 (lamState S5))
    (nFs : LoadHolds rd lv (pcsLv + lvFs) q3)
    (nCur : LoadHolds rd lv (pcsLv + lvCursor) (cur1 * gen ^ 4))
    (nClaim : LoadHolds rd lv (pcsLv + lvClaim) (claim1 + challengeOf (lamState S5) * y0))
    (nLo : LoadHolds rd lv (pcsLv + lvRootLo) x0) (nHi : LoadHolds rd lv (pcsLv + lvRootHi) x1) :
    coreProgram.Rel rd (levelFn i) [lv, ls, pt, tabs] [] := by
  -- the level's numbers
  have hin : i < levelCount n := by omega
  obtain ⟨-, hQlt, -, hGlt, hPlt, -, -, -, -, hCmax, -, -, -, -, -, -, hmu⟩ :=
    levelTables h16 h32 hin
  obtain ⟨hmuMin, hmuMax⟩ := hmu hi
  set mu := levelVars n i with hmud
  set S3 := ((⟨rootState S1 x0 x1, []⟩ : Fs).squeezeN (mu - 1)).2.state with hS3
  set lam := challengeOf (lamState S5) with hlam
  have hmm : mu - pcsMuMin < pcsMus := by omega
  have hmu2 : 2 ≤ mu := by
    have : pcsMuMin = 6 := rfl
    omega
  obtain ⟨tFs, tCur, tClaim, tLo, tHi⟩ := hst
  obtain ⟨sQ, -, -, sSqz, sGrind, sPair, sNodes, sW, sCap, sMuAll⟩ := hshape
  obtain ⟨sMusel, -⟩ := sMuAll hi
  obtain ⟨hlo, hhi⟩ := digestOdd_scalars st.root
    (r0 := (digestOdd st.root).getD 0 0) (r1 := (digestOdd st.root).getD 1 0)
    (r2 := (digestOdd st.root).getD 2 0) rfl
  have hnodes : 2 ^ levelCapDepth n i < 2 ^ (pcsCapMin + pcsCaps - 1) + 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show levelCapDepth n i ≤ pcsCapMin + pcsCaps - 1 by omega)
    omega
  -- the callees whose meanings are exact
  have hood : coreProgram.Rel rd (oodArms.getD (mu - pcsMuMin) 0)
      [q1, challengeOf (rootState S1 x0 x1), ood] [p2] := by
    have hlt : mu - pcsMuMin < oodArms.length := by
      simp only [oodArms, List.length_map, List.length_range]
      exact hmm
    have ha : oodArms.getD (mu - pcsMuMin) 0 = spfName mu := by
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [oodArms, List.getElem_map, List.getElem_range]
      rw [Nat.sub_add_cancel hmuMin]
    have hdep : mu ∈ spfDeployed := by
      refine List.mem_map.mpr ⟨mu - 6, List.mem_range.mpr ?_, ?_⟩
      · have : pcsMuMin + pcsMus ≤ 31 := by decide
        have : pcsMuMin = 6 := rfl
        omega
      · show mu - 6 + 6 = mu
        have : pcsMuMin = 6 := rfl
        omega
    obtain ⟨m, hm⟩ : ∃ m, mu - 1 = m + 1 := ⟨mu - 2, by omega⟩
    rw [ha]
    refine (squeeze_point_from_holds mu hdep rd _ _).mpr
      ⟨capOf (rootState S1 x0 x1), hq1c.capAt, ?_, p2, ?_, rfl⟩
    · rw [hm, (sim_ofWords _).squeezeN_succ, ← hm]
      exact hoodR
    · rw [hm, (sim_ofWords _).squeezeN_succ, ← hm]
      exact hp2s
  have hizC : coreProgram.Rel rd fn_idx% «is_zero» [lam] [zeroOf lam] :=
    (is_zero_iff rd _ _).mpr rfl
  have hpwC : coreProgram.Rel rd fn_idx% «pcs_power» [lam, gen ^ levelQueries n i]
      [lam ^ levelQueries n i] :=
    (pcs_power_holds rd _ _).mpr ⟨levelQueries n i, hQlt, rfl, rfl⟩
  have hne : lam + zeroOf lam ≠ 0 := by
    unfold zeroOf
    split
    · rename_i h0
      rw [h0, zero_add]
      exact one_ne_zero
    · rename_i h0
      rw [add_zero]
      exact h0
  have hns : ((⟨S3, []⟩ : Fs).absorb y0 dsObserve).nonceState nn = queryState S3 y0 nn := rfl
  have hpow : ((powLane (queryState S3 y0 nn)).limb 0).lane.toNat % 2 ^ queryGrind = 0 := by
    have h := (grindOk_iff nn).mp hgok
    rw [hns] at h
    exact h
  -- the words
  have key := level_body_complete hκ hlow (C := coreProgram.Rel rd)
    { lv := lv, ls := ls, pt := pt, tabs := tabs, fs0 := st.fs, cur := st.cursor,
      claim := st.claim, folds := levelFold i, bits := levelFoldGrind n i,
      sq := levelSqueezes n i, mm := mu - pcsMuMin, pair := levelPair n i,
      q := levelQueries n i, nodes := 2 ^ levelCapDepth n i,
      wsel := gen ^ (levelWindows n i - 1), capsel := gen ^ (levelCapDepth n i - pcsCapMin),
      ood := ood, queries := queries, p1 := p1, cur1 := cur1, claim1 := claim1, S1 := S1,
      x0 := x0, x1 := x1, q1 := q1, p2 := p2, S3 := S3, y0 := y0, nn := nn, q2 := q2, p3 := p3,
      S5 := S5, lamInv := (lam + zeroOf lam)⁻¹, r0 := (digestOdd st.root).getD 0 0,
      r1 := (digestOdd st.root).getD 1 0, r2 := (digestOdd st.root).getD 2 0, q3 := q3 }
    (treeFn i) (levelFold_lt i) tFs tCur tClaim
    (by rw [hlo]; exact tLo) (by rw [hhi]; exact tHi) gQueries gLam gLamInv gScale gOod nFs nCur
    nClaim nLo nHi sGrind sSqz sMusel sPair sQ sNodes sW sCap hGlt hmm hPlt
    (levelSqueezes_lt h16 h32 hin) hQlt hnodes (hxs 0 (by simp)) (hxs 1 (by simp))
    (hxs 2 (by simp)) (hxs 3 (by simp)) hx1 hp1 hq1 hp2 hq2 hp3 hq3 hwt hpow
    (inv_mul_cancel₀ hne).symm hfold hood hpos hizC htree hpwC
  exact pcs_level_complete_of_calls i _ rfl key

end
end LeanVM.Guest.B1.Pcs
