/-
  Rv64mcFaithful.ProofF.Keccak.Open.ModelC

  **The Model side of `keccak::open`'s inner loop** (`InnerGoal`, labels 1188 to 1801): one position adds
  `scale * weight` into the row (`rowInner_succ`), and the last position of a lane is the lane's whole contribution
  (`rowLane_succ`).

  ## Main results

  * `innerRow_succ`, `innerRow_length`, `rowInner_succ`, `chunk_length_le`, `rowLane_succ`, `chunk_getD`, `chunk_end_le`
  * `clmulLow_comm`, `clmulLow_shr63`, `reverse_shr63`, `shr1_shl1`, `shr1_shl1_shr63`: the words of the inlined product
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Cuts
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel
import Mathlib.Tactic.IntervalCases

namespace Rv64mc.ProofF.Keccak.Open

open LeanVM.Parameters Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared (classMask_0 classMask_1 classMask_2 classMask_3 swapBits bswap reverse_net)

theorem innerRow_succ (sc : E) (ch row : List E) (z : Nat) :
    innerRow sc ch row (z + 1) =
      (innerRow sc ch row z).set z ((innerRow sc ch row z).getD z 0 + sc * ch.getD z 0) := by
  simp only [innerRow, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem innerRow_length (sc : E) (ch row : List E) (z : Nat) : (innerRow sc ch row z).length = row.length := by
  induction z with
  | zero => rfl
  | succ z ih => rw [innerRow_succ, List.length_set, ih]

/-- **One position**: the row after `z + 1` positions is the row after `z` with position `z` plus
`scale * weight`. -/
theorem rowInner_succ (S T W : List E) (first seg lane z : Nat) :
    rowInner S T W first seg lane (z + 1) =
      (rowInner S T W first seg lane z).set z ((rowInner S T W first seg lane z).getD z 0 +
        scaleOf S T first seg lane * ((Model.chunksRust 64 W).getD lane []).getD z 0) :=
  innerRow_succ _ _ _ z

theorem lanesRow_length (S T : List E) (first seg : Nat) (row : List E) (cls : List (List E × Nat)) :
    (lanesRow S T first seg row cls).length = row.length := by
  induction cls generalizing row with
  | nil => rfl
  | cons cl cls ih => rw [lanesRow, List.foldl_cons, ← lanesRow, ih, innerRow_length]

theorem rowSeg_length (S T W : List E) (first seg : Nat) : (rowSeg S T W first seg).length = 64 := by
  induction seg with
  | zero => simp [rowSeg]
  | succ s ih =>
    simp only [rowSeg, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [lanesRow_length, ih]

theorem rowLane_length (S T W : List E) (first seg lane : Nat) : (rowLane S T W first seg lane).length = 64 := by
  rw [rowLane, lanesRow_length, rowSeg_length]

theorem rowInner_length (S T W : List E) (first seg lane z : Nat) :
    (rowInner S T W first seg lane z).length = 64 := by
  rw [rowInner, innerRow_length, rowLane_length]

/-- A chunk of `chunks(64)` has at most `64` elements. -/
theorem chunk_length_le (W : List E) (l : Nat) : ((Model.chunksRust 64 W).getD l []).length ≤ 64 := by
  unfold Model.chunksRust
  rw [List.getD_eq_getElem?_getD]
  rcases h : (List.map (fun i ↦ (W.drop (64 * i)).take 64) (List.range ((W.length + 64 - 1) / 64)))[l]? with
    _ | c
  · simp
  · obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 h
    simp

/-- **A lane's last position is the lane**: the row after the whole of lane `lane` is the row after `lane + 1`
lanes. -/
theorem rowLane_succ (S T W : List E) (first seg lane : Nat) (hl : lane < (Model.chunksRust 64 W).length) :
    rowLane S T W first seg (lane + 1) =
      rowInner S T W first seg lane ((Model.chunksRust 64 W).getD lane []).length := by
  have ht : (Model.chunksRust 64 W).zipIdx.take (lane + 1) =
      (Model.chunksRust 64 W).zipIdx.take lane ++ [((Model.chunksRust 64 W).getD lane [], lane)] := by
    rw [List.take_add_one, List.getElem?_zipIdx, List.getElem?_eq_getElem hl]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rw [rowLane, ht, lanesRow, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.min_eq_right (chunk_length_le W lane)]
  rfl

/-- **A chunk's element is a weight**: position `z` of lane `l` is weight `64 l + z`, which exists. -/
theorem chunk_getD (W : List E) {l z : Nat} (hz : z < ((Model.chunksRust 64 W).getD l []).length) :
    64 * l + z < W.length ∧ ((Model.chunksRust 64 W).getD l []).getD z 0 = W.getD (64 * l + z) 0 := by
  unfold Model.chunksRust at hz ⊢
  rw [List.getD_eq_getElem?_getD] at hz ⊢
  rcases h : (List.map (fun i ↦ (W.drop (64 * i)).take 64) (List.range ((W.length + 64 - 1) / 64)))[l]? with
    _ | c
  · rw [h] at hz; simp at hz
  · rw [h] at hz
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 h
    simp only [List.getElem_map, List.getElem_range, Option.getD_some, List.length_take, List.length_drop] at hz ⊢
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h]
    simp [List.getElem?_take_of_lt (show z < 64 by omega), List.getElem?_drop]

/-- **A lane's chunk ends inside the weights.** -/
theorem chunk_end_le (W : List E) {l : Nat} (hl : l < (Model.chunksRust 64 W).length) :
    64 * l + ((Model.chunksRust 64 W).getD l []).length ≤ W.length := by
  unfold Model.chunksRust at hl ⊢
  simp only [List.length_map, List.length_range] at hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
  simp only [Option.map_some, Option.getD_some, List.length_take, List.length_drop]
  have : 64 * l < W.length := by
    rcases Nat.lt_or_ge (64 * l) W.length with h | h
    · exact h
    · exfalso
      have : (W.length + 64 - 1) / 64 ≤ l := by
        rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; omega
      omega
  omega

/-! ## The product's words -/

theorem clmulLow_comm (a b : BitVec 64) : Model.clmulLow a b = Model.clmulLow b a := by
  simp only [Model.clmulLow]
  ac_rfl

theorem and_shr63 (x : BitVec 64) {m : BitVec 64} (hm : m >>> 63 = 0#64) : (x &&& m) >>> 63 = 0#64 := by
  rw [BitVec.ushiftRight_and_distrib, hm, BitVec.and_zero]

/-- **The top bit of `clmul_low`** is its fourth class's: the code computes it from that class alone. -/
theorem clmulLow_shr63 (a b : BitVec 64) : Model.clmulLow a b >>> 63 =
    (((a &&& 0x8888888888888888#64) * (b &&& 0x1111111111111111#64) ^^^
        (a &&& 0x4444444444444444#64) * (b &&& 0x2222222222222222#64) ^^^
      ((a &&& 0x2222222222222222#64) * (b &&& 0x4444444444444444#64) ^^^
        (a &&& 0x1111111111111111#64) * (b &&& 0x8888888888888888#64))) &&& 0x8888888888888888#64) >>> 63 := by
  simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3, BitVec.ushiftRight_or_distrib,
    and_shr63 _ (show (0x1111111111111111#64 : BitVec 64) >>> 63 = 0#64 by decide),
    and_shr63 _ (show (0x2222222222222222#64 : BitVec 64) >>> 63 = 0#64 by decide),
    and_shr63 _ (show (0x4444444444444444#64 : BitVec 64) >>> 63 = 0#64 by decide), BitVec.zero_or]
  congr 2
  ac_rfl

/-- **The top bit of a reversal** is its third stage's bit 62, as the code computes it. -/
theorem reverse_shr63 (x : BitVec 64) : x.reverse >>> 63 =
    (swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap x)) &&& 0x5555555555555555#64) <<< 1
      >>> 63 := by
  rw [← reverse_net, swapBits, BitVec.ushiftRight_or_distrib,
    and_shr63 _ (show (0x5555555555555555#64 : BitVec 64) >>> 63 = 0#64 by decide), BitVec.zero_or]

/-- A shift right and back clears the low bit. -/
theorem shr1_shl1 (x : BitVec 64) : x >>> 1 <<< 1 = x &&& 0xfffffffffffffffe#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

/-- Clearing the low bit keeps the top one. -/
theorem shr1_shl1_shr63 (x : BitVec 64) : x >>> 1 <<< 1 >>> 63 = x >>> 63 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

end Rv64mc.ProofF.Keccak.Open
