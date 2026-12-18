module

public import FieldAsm.X64.Lanes

/-!
# Blocks of 512-bit registers

Each instruction of the eight-lane fragments acts on every 128-bit block of its operands on its own.

So block `j` of a result is the instruction on block `j` of the operands: a 128-bit value, as two quadwords.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- The low lane of block `j`. -/
abbrev laneLo (j : Fin 4) : Fin 8 := ⟨2 * j, by omega⟩

/-- The high lane of block `j`. -/
abbrev laneHi (j : Fin 4) : Fin 8 := ⟨2 * j + 1, by omega⟩

/-- Lane `i` of block `j` is lane `128 / c * j + i` of the whole. -/
theorem lane_lane {w c : Nat} (hc : c ∣ 128) (v : BitVec w) (j i : Nat) (hi : i < 128 / c) :
    (v.lane 128 j).lane c i = v.lane c (128 / c * j + i) := by
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc (by decide)
  have hm : c * (128 / c * j + i) = 128 * j + c * i := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' hc]
  have hci : c * i + c ≤ 128 := by
    have := Nat.mul_le_mul_left c (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ, Nat.mul_div_cancel' hc] at this
    exact this
  ext k hk
  rw [getElem_lane _ _ _ _ hk, getElem_lane _ _ _ _ hk, getLsbD_lane, hm]
  simp [show c * i + k < 128 by omega, Nat.add_assoc]

/-- Block `j` of a vector built lane by lane, for lanes that tile a block. -/
theorem lane_ofLanes {w c : Nat} (hc : c ∣ 128) (f : Nat → BitVec c) (j : Nat) (hj : j < w / 128)
    (hw : w % 128 = 0 := by decide) :
    (BitVec.ofLanes w c f).lane 128 j = BitVec.ofLanes 128 c fun i ↦ f (128 / c * j + i) := by
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc (by decide)
  have h512 : w % c = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hc (Nat.dvd_of_mod_eq_zero hw))
  have h128 : 128 % c = 0 := Nat.mod_eq_zero_of_dvd hc
  have hm : 128 * j = c * (128 / c * j) := by rw [← Nat.mul_assoc, Nat.mul_div_cancel' hc]
  ext i hi
  rw [getElem_lane _ _ _ _ hi, getLsbD_ofLanes f _ hc0 h512, getElem_ofLanes _ _ hi hc0 h128, hm,
    Nat.mul_add_div hc0, Nat.mul_add_mod]
  simp [show c * (128 / c * j) + i < w by omega, BitVec.getLsbD_eq_getElem (Nat.mod_lt _ hc0)]

/-- XOR acts block by block. -/
theorem block_xor {w : Nat} (a b : BitVec w) (j : Nat) : (a ^^^ b).lane 128 j = a.lane 128 j ^^^ b.lane 128 j :=
  BitVec.extractLsb'_xor

/-- `VPCLMULQDQ` acts block by block. -/
theorem block_clmulLanes {w : Nat} (a b : BitVec w) (imm : BitVec 8) (j : Nat) (hj : j < w / 128)
    (hw : w % 128 = 0 := by decide) :
    (BitVec.clmulLanes a b imm).lane 128 j = BitVec.clmulLanes (a.lane 128 j) (b.lane 128 j) imm := by
  simp only [BitVec.clmulLanes]
  rw [lane_ofLanes (by decide) _ _ hj hw]
  refine ofLanes_congr (by decide) rfl fun i hi ↦ ?_
  obtain rfl : i = 0 := by omega
  simp [BitVec.lane]

/-- `VPUNPCKLQDQ` and `VPUNPCKHQDQ` act block by block. -/
theorem block_unpackQwords {w : Nat} (a b : BitVec w) (hi : Bool) (j : Nat) (hj : j < w / 128)
    (hw : w % 128 = 0 := by decide) :
    (BitVec.unpackQwords a b hi).lane 128 j = BitVec.unpackQwords (a.lane 128 j) (b.lane 128 j) hi := by
  simp only [BitVec.unpackQwords]
  rw [lane_ofLanes (by decide) _ _ hj hw]
  refine ofLanes_congr (by decide) rfl fun i hi' ↦ ?_
  have h2 : (128 / 64 * j + i) % 2 = i % 2 := by omega
  cases hi <;> rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [h2, lane_lane (show 64 ∣ 128 by decide)]

/-- A map of each quadword acts block by block. -/
theorem block_mapLanes {w : Nat} (f : BitVec 64 → BitVec 64) (a : BitVec w) (j : Nat) (hj : j < w / 128)
    (hw : w % 128 = 0 := by decide) :
    (a.mapLanes 64 f).lane 128 j = (a.lane 128 j).mapLanes 64 f := by
  simp only [BitVec.mapLanes]
  rw [lane_ofLanes (by decide) _ _ hj hw]
  exact ofLanes_congr (by decide) rfl fun i hi ↦ by rw [lane_lane (by decide) _ _ _ hi]

/-- `VPADDQ` acts block by block. -/
theorem block_addLanes {w : Nat} (a b : BitVec w) (j : Nat) (hj : j < w / 128) (hw : w % 128 = 0 := by decide) :
    (BitVec.ofLanes w 64 fun i ↦ a.lane 64 i + b.lane 64 i).lane 128 j =
      BitVec.ofLanes 128 64 fun i ↦ (a.lane 128 j).lane 64 i + (b.lane 128 j).lane 64 i := by
  rw [lane_ofLanes (by decide) _ _ hj hw]
  exact ofLanes_congr (by decide) rfl fun i hi ↦ by
    rw [lane_lane (by decide) _ _ _ hi, lane_lane (by decide) _ _ _ hi]

/-- `VPSHUFB` acts block by block. -/
theorem block_shuffleBytes {w : Nat} (a m : BitVec w) (j : Nat) (hj : j < w / 128)
    (hw : w % 128 = 0 := by decide) :
    (a.shuffleBytes m).lane 128 j = (a.lane 128 j).shuffleBytes (m.lane 128 j) := by
  simp only [BitVec.shuffleBytes]
  rw [lane_ofLanes (by decide) _ _ hj hw]
  refine ofLanes_congr (by decide) rfl fun i hi ↦ ?_
  have hq : (128 / 8 * j + i) / 16 = j := by omega
  simp only [hq, lane_lane (show 8 ∣ 128 by decide) _ _ _ hi, show i / 16 = 0 by omega]
  split
  · rfl
  · rw [Nat.mul_zero, Nat.zero_add, lane_lane (show 8 ∣ 128 by decide) a j
      ((m.lane 8 (128 / 8 * j + i)).toNat % 16) (Nat.mod_lt _ (by decide))]

/-- `plane f` built lane by lane. -/
theorem plane_eq_ofLanes (f : Fin 8 → K) :
    plane f = BitVec.ofLanes 512 64 fun i ↦ if h : i < 8 then bits (f ⟨i, h⟩) else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : i / 64 < 8 := by omega
  rw [getLsbD_ofLanes _ _ (by decide) rfl]
  simp only [plane, BitVec.getLsbD_append, hi, hk, decide_true, Bool.true_and, dite_true]
  have key (k : Nat) (hk' : k < 8) (h : i / 64 = k) : (⟨i / 64, hk⟩ : Fin 8) = ⟨k, hk'⟩ := Fin.ext h
  rcases (by omega : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 ∨ i / 64 = 4 ∨ i / 64 = 5 ∨
      i / 64 = 6 ∨ i / 64 = 7) with h | h | h | h | h | h | h | h <;>
    rw [key _ (by decide) h] <;>
    (repeat rw [ite_eq_right (by omega)]) <;>
    (try rw [ite_eq_left (by omega)]) <;>
    exact congrArg (BitVec.getLsbD _) (by omega)

/-- Block `j` of `plane f` holds lanes `2j` and `2j + 1`. -/
theorem block_plane (f : Fin 8 → K) (j : Fin 4) :
    (plane f).lane 128 j = q2 (bits (f (laneHi j))) (bits (f (laneLo j))) := by
  rw [plane_eq_ofLanes, lane_ofLanes (by decide) _ _ j.isLt, ofLanes_q2]
  simp [show 2 * j.val + 1 < 8 by omega, show 2 * j.val < 8 by omega]

/-- The spill table fills every block. -/
theorem block_spill8 (j : Nat) (hj : j < 4) : spill8.lane 128 j = spill := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide

/-- Two 512-bit values with the same blocks are equal. -/
theorem eq_of_blocks {v w : BitVec 512} (h : ∀ j : Fin 4, v.lane 128 j = w.lane 128 j) : v = w := by
  ext i hi
  have hb := congrArg (fun x ↦ x.getLsbD (i % 128)) (h ⟨i / 128, by omega⟩)
  simp only [getLsbD_lane] at hb
  have he : 128 * (i / 128) + i % 128 = i := Nat.div_add_mod i 128
  simpa [he, Nat.mod_lt i (show 0 < 128 by decide), BitVec.getLsbD_eq_getElem hi] using hb

/-- A 512-bit value is `plane f` when each block holds its two lanes. -/
theorem eq_plane (v : BitVec 512) (f : Fin 8 → K)
    (h : ∀ j : Fin 4, v.lane 128 j = q2 (bits (f (laneHi j))) (bits (f (laneLo j)))) :
    v = plane f :=
  eq_of_blocks fun j ↦ (h j).trans (block_plane f j).symm

/-- Block `j` of `evens f` is lane `2j` of `f`. -/
theorem block_evens (f : Fin 8 → BitVec 128) (j : Fin 4) : (evens f).lane 128 j = f (laneLo j) := by
  obtain ⟨j, hj⟩ := j
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [evens, BitVec.lane] <;> (repeat rw [BitVec.extractLsb'_append_eq_of_le (by decide)]) <;>
    first | exact BitVec.extractLsb'_append_eq_right | simp [laneLo]

/-- Block `j` of `odds f` is lane `2j + 1` of `f`. -/
theorem block_odds (f : Fin 8 → BitVec 128) (j : Fin 4) : (odds f).lane 128 j = f (laneHi j) := by
  obtain ⟨j, hj⟩ := j
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [odds, BitVec.lane] <;> (repeat rw [BitVec.extractLsb'_append_eq_of_le (by decide)]) <;>
    first | exact BitVec.extractLsb'_append_eq_right | simp [laneHi]

/-- `vshufi64x2`: block `j` is the block of `a` (low half) or `b` (high half) its two immediate bits pick. -/
theorem block_shuffleBlocks (a b : BitVec 512) (imm : BitVec 8) (j : Nat) (hj : j < 4) :
    (BitVec.shuffleBlocks a b imm).lane 128 j =
      (if j < 2 then a else b).lane 128 ((imm.toNat >>> (2 * j)) % 4) := by
  simp only [BitVec.shuffleBlocks]
  rw [lane_ofLanes (by decide) _ _ hj]
  ext i hi
  rw [getElem_ofLanes _ _ hi (by decide) rfl]
  simp [show i / 128 = 0 by omega, show i % 128 = i by omega]

/-- Block `j` of `plane (reduce8 e o)` holds block `j` of `e` and of `o`, reduced. -/
theorem block_reduce8 (e o : BitVec 512) (j : Fin 4) :
    (plane (reduce8 e o)).lane 128 j = q2 (bits (reduceK (o.lane 128 j))) (bits (reduceK (e.lane 128 j))) := by
  rw [block_plane]
  simp [reduce8, BitVec.lane, show (2 * j.val + 1) % 2 = 1 by omega, show (2 * j.val + 1) / 2 = j.val by omega]

/-- The sum of the four blocks. -/
theorem blockSum_def (v : BitVec 512) :
    blockSum v = v.lane 128 3 ^^^ v.lane 128 2 ^^^ v.lane 128 1 ^^^ v.lane 128 0 := rfl

/-- A block is its two quadwords. -/
theorem block_eq_q2 {w : Nat} (v : BitVec w) (j : Nat) :
    v.lane 128 j = q2 (v.lane 64 (2 * j + 1)) (v.lane 64 (2 * j)) := by
  rw [show 2 * j + 1 = 128 / 64 * j + 1 by omega, show 2 * j = 128 / 64 * j + 0 by omega,
    ← lane_lane (by decide) v j 1 (by decide), ← lane_lane (by decide) v j 0 (by decide)]
  exact (q2_high_low _).symm

/-- The block sum is additive. -/
theorem blockSum_xor (a b : BitVec 512) : blockSum (a ^^^ b) = blockSum a ^^^ blockSum b := by
  simp only [blockSum_def, block_xor]
  ac_rfl

/-- The block sum of the even and the odd lanes is the sum of all eight. -/
theorem blockSum_evens_odds (f : Fin 8 → BitVec 128) :
    blockSum (evens f ^^^ odds f) = f 0 ^^^ f 1 ^^^ f 2 ^^^ f 3 ^^^ f 4 ^^^ f 5 ^^^ f 6 ^^^ f 7 := by
  simp only [blockSum_def, block_xor, show (3 : Nat) = (3 : Fin 4) from rfl, show (2 : Nat) = (2 : Fin 4) from rfl,
    show (1 : Nat) = (1 : Fin 4) from rfl, show (0 : Nat) = (0 : Fin 4) from rfl, block_evens, block_odds]
  show f 6 ^^^ f 7 ^^^ (f 4 ^^^ f 5) ^^^ (f 2 ^^^ f 3) ^^^ (f 0 ^^^ f 1) = _
  ac_rfl

/-- Adding the even and the odd lanes of `f` to the sums adds `f i`, reduced, to lane `i`. -/
theorem reduce8_xor_evens_odds (e o : BitVec 512) (f : Fin 8 → BitVec 128) (i : Fin 8) :
    reduce8 (e ^^^ evens f) (o ^^^ odds f) i = reduce8 e o i + reduceK (f i) := by
  have hj : i.val / 2 < 4 := by omega
  by_cases h : i.val % 2 = 0
  · have he : (evens f).lane 128 (i.val / 2) = f i :=
      (block_evens f ⟨_, hj⟩).trans (congrArg f (Fin.ext (show 2 * (i.val / 2) = i.val by omega)))
    simp only [reduce8, h, ite_true]
    exact (congrArg reduceK (block_xor e (evens f) _)).trans (by rw [reduceK_xor, ← BitVec.lane, he])
  · have ho : (odds f).lane 128 (i.val / 2) = f i :=
      (block_odds f ⟨_, hj⟩).trans (congrArg f (Fin.ext (show 2 * (i.val / 2) + 1 = i.val by omega)))
    simp only [reduce8, h, ite_false]
    exact (congrArg reduceK (block_xor o (odds f) _)).trans (by rw [reduceK_xor, ← BitVec.lane, ho])

end FieldAsm.X64
