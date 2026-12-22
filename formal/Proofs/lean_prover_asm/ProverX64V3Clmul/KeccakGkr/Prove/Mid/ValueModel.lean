module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import ProverAsm.Runtime.Reduce
public import ProverAsm.FieldE.Lanes

/-!
# `AtInstance::value`'s reduction: the model's side (x86-64)

`AtInstance::value` (`crates/prover/keccak_gkr/src/open.rs`) is a `fold_reduce` over the
`n / chunk` tasks, `chunk = min(512, n)`: task `i` XORs `eq[t].mul_unreduced(sums[t][0])` for the
`chunk` steps `t` from `i · chunk` into its worker's accumulator, and the accumulators XOR on the
dispatcher. With `F192Unreduced`'s XOR (`uxor`, neutral `uzero`, `commOp_uxor`) the reduction
module's `reduce_deterministic` applies:

- `stepV c t`: step `t`'s product; `taskV c i`: task `i`'s, the XOR of its steps';
- `accM_eq`: the seam's `accM c` (the XOR over the steps `valueSteps c`) is the XOR of the tasks'.

A value of `F192Unreduced` in memory or in registers is six qwords (`qOf`, `ofQ`): `d0`, `d1`,
`d2`, each low qword first (the accumulator's bytes `8` to `56`, `1555`–`1559`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open ProverAsm.Runtime
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced pair pair_lanes)

@[expose] public section

/-! ## XOR on `F192Unreduced` -/

/-- `F192Unreduced`'s XOR (`impl BitXor`). -/
abbrev uxor : F192Unreduced → F192Unreduced → F192Unreduced := F192Unreduced.xor

/-- `F192Unreduced::ZERO`. -/
def uzero : F192Unreduced := ⟨0, 0, 0⟩

theorem uxor_def (a b : F192Unreduced) : uxor a b = ⟨a.d0 ^^^ b.d0, a.d1 ^^^ b.d1, a.d2 ^^^ b.d2⟩ :=
  rfl

/-- **XOR on `F192Unreduced` is associative and commutative, with neutral `uzero`.** -/
theorem commOp_uxor : CommOp uxor uzero where
  assoc a b c := by simp only [uxor_def, BitVec.xor_assoc]
  comm a b := by simp only [uxor_def, BitVec.xor_comm]
  e_op a := by cases a; simp [uxor_def, uzero]

/-! ## Six qwords -/

/-- Qword `j` of `u`: `d0`'s low and high, `d1`'s, `d2`'s. -/
def qOf (u : F192Unreduced) (j : Nat) : BitVec 64 :=
  [u.d0.lane 64 0, u.d0.lane 64 1, u.d1.lane 64 0, u.d1.lane 64 1, u.d2.lane 64 0,
    u.d2.lane 64 1].getD j 0

/-- The `F192Unreduced` of six qwords. -/
def ofQ (q : Nat → BitVec 64) : F192Unreduced := ⟨pair (q 0) (q 1), pair (q 2) (q 3), pair (q 4) (q 5)⟩

theorem ofQ_qOf (u : F192Unreduced) : ofQ (qOf u) = u := by
  cases u
  simp only [ofQ, qOf, List.getD_cons_zero, List.getD_cons_succ, pair_lanes]

theorem ofQ_congr {q q' : Nat → BitVec 64} (h : ∀ j < 6, q j = q' j) : ofQ q = ofQ q' := by
  simp only [ofQ, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide)]

/-- The seam's registers are six qwords. -/
theorem accOf_eq (g : Nat → BitVec 64) : accOf g = ofQ fun j ↦ g (116 + j) := rfl

/-- XOR acts qword by qword. -/
theorem qOf_uxor (a b : F192Unreduced) {j : Nat} (hj : j < 6) :
    qOf (uxor a b) j = qOf a j ^^^ qOf b j := by
  have hl : ∀ (x y : BitVec 128) (i : Nat), (x ^^^ y).lane 64 i = x.lane 64 i ^^^ y.lane 64 i :=
    fun x y i ↦ by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hk, decide_true,
        Bool.true_and]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [qOf, uxor_def, List.getD_cons_zero, List.getD_cons_succ, hl]

theorem qOf_uzero (j : Nat) : qOf uzero j = 0 := by
  rcases j with _ | _ | _ | _ | _ | _ | j <;> simp [qOf, uzero]

/-! ## The steps and the tasks -/

variable [Kraken.Labels]

/-- The chunk, `min(STEP_CHUNK, n)` (`1241`–`1243`). -/
def chunkM (c : Call) : Nat := min 512 (nM c)

/-- The tasks, `n / chunk` (`1249`–`1254`). -/
def tasksM (c : Call) : Nat := nM c / chunkM c

/-- **Step `t`'s product**, `eq[t].mul_unreduced(sums[t][0])`. -/
def stepV (c : Call) (t : Nat) : F192Unreduced :=
  mulUnreduced (ofE ((eqM c).getD t 0)) (ofE ((atM c).sums.getD (2 * t) 0))

/-- **Task `i`'s value**: its `chunk` steps' products XORed. -/
def taskV (c : Call) (i : Nat) : F192Unreduced :=
  fold uxor uzero ((List.range' (i * chunkM c) (chunkM c)).map (stepV c))

omit [Kraken.Labels] in
theorem valueSteps_eq (c : Call) : valueSteps c = tasksM c * chunkM c := rfl

omit [Kraken.Labels] in
/-- A fold over `k` blocks of `w`: the fold of the blocks' folds. -/
theorem fold_blocks {β : Type} {op : β → β → β} {e : β} (h : CommOp op e) (f : Nat → β)
    (w : Nat) : ∀ k, fold op e ((List.range (k * w)).map f) =
      fold op e ((List.range k).map fun i ↦ fold op e ((List.range' (i * w) w).map f))
  | 0 => by simp [fold]
  | k + 1 => by
    rw [show (k + 1) * w = k * w + w by rw [Nat.succ_mul], List.range_add, List.map_append,
      fold_append, fold_blocks h f w k, List.range_succ, List.map_append, fold_append,
      List.map_singleton, List.map_map, fold_eq h _ (List.map _ (List.range w))]
    simp only [fold, List.foldl_cons, List.foldl_nil]
    congr 2
    rw [List.range'_eq_map_range, List.map_map]

omit [Kraken.Labels] in
/-- **The seam's accumulator is the tasks' values XORed.** -/
theorem accM_eq (c : Call) :
    accM c = fold uxor uzero ((List.range (tasksM c)).map (taskV c)) := by
  have h : accM c = fold uxor uzero ((List.range (valueSteps c)).map (stepV c)) := by
    rw [accM, fold, List.foldl_map]; rfl
  rw [h, valueSteps_eq]
  exact fold_blocks commOp_uxor (stepV c) (chunkM c) (tasksM c)

end

end ProverX64V3Clmul.KeccakGkr.Prove
