/-
  Rv64mc.Proof.Keccak.OpenW.Model

  `Model.openRust` cut where `open`'s functional proof (`Proof/Keccak/OpenW`) cuts it: the slot's `sumcheck`, then a
  pure value (`run_none`, `run_some`), whose row `Model.openRow` is folded one segment (`openRow_succ`), one lane
  (`rowMid`, `rowMid_succ`) and one weight (`rowIn`, `rowIn_succ`) at a time, as the code's three loops run; each
  piece is the model's own text. The lanes are the weights' chunks of `64` (`chunkOf`); the last lane is the code's
  last (`rowMid_full`). `slotBits_table`: the code computes `slot_bits` from `depth` by a table of comparisons.

  ## Main definitions

  * `laneStep`, `segStep`, `elF`, `chunkOf`, `scaleOf`, `rowMid`, `rowIn`, `slotBitsT`

  ## Main results

  * `run_none`, `run_some`, `openRow_zero`, `openRow_succ`, `openRow_nil`, `rowMid_zero`, `rowMid_succ`, `rowMid_full`,
    `rowIn_zero`, `rowIn_succ`, `length_openRow`, `length_rowMid`, `length_rowIn`, `getD_elF`, `chunkOf_getD`,
    `chunkOf_length`, `slotBits_table`
-/

import Rv64mc.Model.KeccakGkr

namespace Rv64mc.Proof.Keccak.OpenW

open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Model

/-- One weight of a lane: `row[z] += scale * lane[z]`. -/
def elF (σ : E) (cl : List E) (row : List E) (z : ℕ) : List E := row.set z (row.getD z 0 + σ * cl.getD z 0)

/-- One lane of a segment, `openRow`'s inner `foldl` body. -/
def laneStep (S Z : List E) (f s : ℕ) (row : List E) (cl : List E × ℕ) : List E :=
  (List.range (min 64 cl.1.length)).foldl (elF (S.getD s 0 * Z.getD (25 * (f + s) + cl.2) 0) cl.1) row

/-- One segment, `openRow`'s outer `foldl` body. -/
def segStep (S Z W : List E) (f : ℕ) (row : List E) (s : ℕ) : List E :=
  (chunksRust 64 W).zipIdx.foldl (laneStep S Z f s) row

/-- Lane `j` of the weights: its `64` weights from `64 j`. -/
def chunkOf (W : List E) (j : ℕ) : List E := (W.drop (64 * j)).take 64

/-- The scale of lane `j` of segment `s`. -/
def scaleOf (S Z : List E) (f s j : ℕ) : E := S.getD s 0 * Z.getD (25 * (f + s) + j) 0

/-- The row after segment `s`'s first `j` lanes. -/
def rowMid (S Z W : List E) (f s j : ℕ) : List E :=
  ((chunksRust 64 W).zipIdx.take j).foldl (laneStep S Z f s) (openRow S Z W f s)

/-- The row after lane `j`'s first `e` weights, in segment `s`. -/
def rowIn (S Z W : List E) (f s j e : ℕ) : List E :=
  (List.range e).foldl (elF (scaleOf S Z f s j) (chunkOf W j)) (rowMid S Z W f s j)

theorem run_none {sh : KeccakShape} {c : KeccakClaim} {f n : ℕ} {v : E} {t : TState}
    (h : (TM.sumcheck v 3 (List.replicate sh.slotBits none)).run t = none) :
    (openRust sh c f n v).run t = none := by
  simp only [openRust, StateT.run_bind, h]; rfl

theorem run_some {sh : KeccakShape} {c : KeccakClaim} {f n : ℕ} {v v' : E} {slot : List E} {t t' : TState}
    (h : (TM.sumcheck v 3 (List.replicate sh.slotBits none)).run t = some ((slot, v'), t')) :
    (openRust sh c f n v).run t =
      some ((slot, openRow (eqKernelRust (c.point.drop sh.packBits)) (eqKernelRust slot) c.weights f n, v'), t') := by
  simp only [openRust, StateT.run_bind, h]; rfl

theorem openRow_zero (S Z W : List E) (f : ℕ) : openRow S Z W f 0 = List.replicate 64 0 := rfl

theorem openRow_succ (S Z W : List E) (f n : ℕ) :
    openRow S Z W f (n + 1) = segStep S Z W f (openRow S Z W f n) n := by
  simp only [openRow, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

theorem length_chunks (W : List E) : (chunksRust 64 W).length = (W.length + 63) / 64 := by
  simp [chunksRust]

theorem zipIdx_getElem (W : List E) {j : ℕ} (hj : j < (chunksRust 64 W).zipIdx.length) :
    (chunksRust 64 W).zipIdx[j] = (chunkOf W j, j) := by
  simp [List.getElem_zipIdx, chunksRust, chunkOf]

theorem rowMid_zero (S Z W : List E) (f s : ℕ) : rowMid S Z W f s 0 = openRow S Z W f s := by
  simp [rowMid]

theorem rowIn_zero (S Z W : List E) (f s j : ℕ) : rowIn S Z W f s j 0 = rowMid S Z W f s j := by
  simp [rowIn]

theorem rowIn_succ (S Z W : List E) (f s j e : ℕ) :
    rowIn S Z W f s j (e + 1) = elF (scaleOf S Z f s j) (chunkOf W j) (rowIn S Z W f s j e) e := by
  simp only [rowIn, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem chunkOf_length (W : List E) (j : ℕ) : (chunkOf W j).length = min 64 (W.length - 64 * j) := by
  simp [chunkOf]

theorem chunkOf_getD (W : List E) (j e : ℕ) (he : e < 64) : (chunkOf W j).getD e 0 = W.getD (64 * j + e) 0 := by
  simp [chunkOf, List.getD_eq_getElem?_getD, he]

/-- **A lane done**: lane `j`'s weights all added, the row after `j + 1` lanes. -/
theorem rowMid_succ (S Z W : List E) (f s j : ℕ) (hj : j < (W.length + 63) / 64) :
    rowMid S Z W f s (j + 1) = rowIn S Z W f s j (min 64 (W.length - 64 * j)) := by
  have hl : j < (chunksRust 64 W).zipIdx.length := by rw [List.length_zipIdx, length_chunks]; exact hj
  rw [rowMid, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hl, zipIdx_getElem W hl]
  simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, laneStep, rowIn, scaleOf, chunkOf_length]
  rw [show min 64 (min 64 (W.length - 64 * j)) = min 64 (W.length - 64 * j) by omega]
  rfl

/-- **The segment done**: after every lane, the row after segment `s + 1`. -/
theorem rowMid_full (S Z W : List E) (f s j : ℕ) (hj : (W.length + 63) / 64 ≤ j) :
    rowMid S Z W f s j = openRow S Z W f (s + 1) := by
  rw [openRow_succ, rowMid, List.take_of_length_le (by rw [List.length_zipIdx, length_chunks]; exact hj)]; rfl

theorem length_elF (σ : E) (cl row : List E) (z : ℕ) : (elF σ cl row z).length = row.length := by
  simp [elF]

theorem length_foldl_elF (σ : E) (cl : List E) (zs : List ℕ) (row : List E) :
    (zs.foldl (elF σ cl) row).length = row.length := by
  induction zs generalizing row with
  | nil => rfl
  | cons z zs ih => rw [List.foldl_cons, ih, length_elF]

theorem length_laneStep (S Z : List E) (f s : ℕ) (row : List E) (cl : List E × ℕ) :
    (laneStep S Z f s row cl).length = row.length := length_foldl_elF _ _ _ _

theorem length_foldl_laneStep (S Z : List E) (f s : ℕ) (cls : List (List E × ℕ)) (row : List E) :
    (cls.foldl (laneStep S Z f s) row).length = row.length := by
  induction cls generalizing row with
  | nil => rfl
  | cons c cs ih => rw [List.foldl_cons, ih, length_laneStep]

theorem length_openRow (S Z W : List E) (f n : ℕ) : (openRow S Z W f n).length = 64 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [openRow_succ, segStep, length_foldl_laneStep, ih]

theorem length_rowMid (S Z W : List E) (f s j : ℕ) : (rowMid S Z W f s j).length = 64 := by
  rw [rowMid, length_foldl_laneStep, length_openRow]

theorem length_rowIn (S Z W : List E) (f s j e : ℕ) : (rowIn S Z W f s j e).length = 64 := by
  rw [rowIn, length_foldl_elF, length_rowMid]

/-- An entry of a row after one weight. -/
theorem getD_elF (σ : E) (cl row : List E) (z q : ℕ) (hz : z < row.length) :
    (elF σ cl row z).getD q 0 = if q = z then row.getD z 0 + σ * cl.getD z 0 else row.getD q 0 := by
  simp only [elF, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : z = q
  · subst h; simp [hz]
  · simp [h, Ne.symm h]

/-- **No weights, no row**: with the claim's weights empty, the row stays zero. -/
theorem openRow_nil (S Z : List E) (f n : ℕ) : openRow S Z [] f n = List.replicate 64 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [openRow_succ, ih]; rfl

/-- `slot_bits` by `depth` (at most `24`): `log2_ceil(25 segments)`. -/
def slotBitsT : List ℕ := [10, 10, 9, 8, 8, 7, 7, 7, 7, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]

/-- `slot_bits` at a depth, as a function of the depth alone. -/
def slotBitsD (d : ℕ) : ℕ :=
  log2CeilRust (BitVec.ofNat 64 (25 * ((List.range' 1 24).takeWhile fun n ↦ usizeMul n d ≤ 24).length))

theorem slotBits_table (l d : ℕ) (hd : d ≤ 24) : KeccakShape.slotBits ⟨l, d⟩ = slotBitsT.getD d 0 := by
  have h : ∀ d < 25, slotBitsD d = slotBitsT.getD d 0 := by decide
  exact h d (by omega)

end Rv64mc.Proof.Keccak.OpenW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.run_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.run_none

/-- info: 'Rv64mc.Proof.Keccak.OpenW.run_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.run_some

/-- info: 'Rv64mc.Proof.Keccak.OpenW.openRow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.openRow_zero

/-- info: 'Rv64mc.Proof.Keccak.OpenW.openRow_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.openRow_succ

/-- info: 'Rv64mc.Proof.Keccak.OpenW.length_chunks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.length_chunks

/-- info: 'Rv64mc.Proof.Keccak.OpenW.zipIdx_getElem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.zipIdx_getElem

/-- info: 'Rv64mc.Proof.Keccak.OpenW.rowMid_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.rowMid_zero

/-- info: 'Rv64mc.Proof.Keccak.OpenW.rowIn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.rowIn_zero

/-- info: 'Rv64mc.Proof.Keccak.OpenW.rowIn_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.rowIn_succ

/-- info: 'Rv64mc.Proof.Keccak.OpenW.chunkOf_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.chunkOf_length

/-- info: 'Rv64mc.Proof.Keccak.OpenW.chunkOf_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.chunkOf_getD

/-- info: 'Rv64mc.Proof.Keccak.OpenW.rowMid_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.rowMid_succ

/-- info: 'Rv64mc.Proof.Keccak.OpenW.rowMid_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.rowMid_full

/-- info: 'Rv64mc.Proof.Keccak.OpenW.length_elF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.length_elF

/-- info: 'Rv64mc.Proof.Keccak.OpenW.length_foldl_elF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.length_foldl_elF

/-- info: 'Rv64mc.Proof.Keccak.OpenW.length_laneStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.length_laneStep

/--
info: 'Rv64mc.Proof.Keccak.OpenW.length_foldl_laneStep' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.OpenW.length_foldl_laneStep

/-- info: 'Rv64mc.Proof.Keccak.OpenW.length_openRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.length_openRow

/-- info: 'Rv64mc.Proof.Keccak.OpenW.length_rowMid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.length_rowMid

/-- info: 'Rv64mc.Proof.Keccak.OpenW.length_rowIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.length_rowIn

/-- info: 'Rv64mc.Proof.Keccak.OpenW.getD_elF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.getD_elF

/-- info: 'Rv64mc.Proof.Keccak.OpenW.openRow_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.openRow_nil
/-- info: 'Rv64mc.Proof.Keccak.OpenW.slotBits_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.slotBits_table
