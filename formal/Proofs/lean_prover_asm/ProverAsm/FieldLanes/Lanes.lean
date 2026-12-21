module

public import Kraken.X64.SIMD

/-!
# The lanes of Kraken's vector values

Kraken's vector semantics builds a value lane by lane (`BitVec.ofLanes`) and reads lane `i` of `c`
bits as `BitVec.lane c i`. This module reads back the lanes of the operations `x4.rs` uses:

- a value built from lanes (`lane_ofLanes`), so the lanes of `vpxor` (`lane_xor`), of a shift of
  each qword (`lane_mapLanes`) and of `vpunpcklqdq`/`vpunpckhqdq` (`lane_unpack`);
- `vpclmulqdq` (`BitVec.clmulQwords`): block `j` of 128 bits is the carry-less product of the
  qwords that bits 0 and 4 of the immediate pick in block `j` of each operand
  (`clmulQwords_lane`), and per immediate (`clmulQwords_lane_00`, `_01`, `_10`, `_11`);
- `vpshufb` (`BitVec.shuffleBytes`) byte by byte (`lane_shuffleBytes`).
-/

namespace ProverAsm.FieldLanes

@[expose] public section

/-! ## Bits and lanes -/

theorem getLsbD_lane {w : Nat} (x : BitVec w) (c i k : Nat) :
    (x.lane c i).getLsbD k = (decide (k < c) && x.getLsbD (c * i + k)) := by
  simp [BitVec.lane]

/-- A bit is a bit of the lane of `c` bits that holds it. -/
theorem getLsbD_eq_lane {w c : Nat} (x : BitVec w) (p : Nat) (hc : 0 < c) :
    x.getLsbD p = (x.lane c (p / c)).getLsbD (p % c) := by
  rw [getLsbD_lane, Nat.div_add_mod, decide_eq_true (Nat.mod_lt p hc), Bool.true_and]

/-- Two values of `w` bits are equal when their lanes of `c` bits are, `c` dividing `w`. -/
theorem eq_of_lane_eq {w c : Nat} (hc : 0 < c) {x y : BitVec w}
    (h : ∀ i, c * i < w → x.lane c i = y.lane c i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  rw [getLsbD_eq_lane x p hc, getLsbD_eq_lane y p hc,
    h (p / c) (Nat.lt_of_le_of_lt (Nat.mul_div_le p c) hp)]

theorem lane_xor {w : Nat} (x y : BitVec w) (c i : Nat) :
    (x ^^^ y).lane c i = x.lane c i ^^^ y.lane c i :=
  BitVec.extractLsb'_xor

@[simp] theorem lane_zero_bv {w : Nat} (c i : Nat) : (0#w).lane c i = 0#c := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  simp [getLsbD_lane]

/-- Qword `t` of block `j` of 128 bits is qword `2 j + t`. -/
theorem lane_lane_128 {w : Nat} (x : BitVec w) (j t : Nat) (ht : t < 2) :
    (x.lane 128 j).lane 64 t = x.lane 64 (2 * j + t) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_lane, hk, decide_true, Bool.true_and,
    show 64 * t + k < 128 by omega, show 128 * j + (64 * t + k) = 64 * (2 * j + t) + k by omega]

/-! ## Values built from lanes -/

theorem Tuple.get_ofFn {α : Type} : ∀ {n : Nat} (f : Fin n → α) (i : Fin n),
    Tuple.get (Tuple.ofFn f) i = f i
  | 0, _, i => i.elim0
  | 1, f, i => by
    rw [Subsingleton.elim i 0]
    rfl
  | _ + 2, _, ⟨0, _⟩ => rfl
  | n + 2, f, ⟨i + 1, h⟩ =>
    Tuple.get_ofFn (n := n + 1) (fun i ↦ f i.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem Lanes.get_ofFn (laneW : LaneWidth) (simdW : AvxWidth)
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) (h : laneW.bits < simdW.bits)
    (i : Fin (simdW.bits / laneW.bits)) : (Lanes.ofFn laneW simdW f h).get i = f i := by
  cases laneW <;> cases simdW <;>
    first
    | exact absurd h (by decide)
    | exact Tuple.get_ofFn f i

private theorem pos_bits (laneW : LaneWidth) : 0 < laneW.bits := by
  cases laneW <;> decide

/-- Bit `n` of a value built from lanes is a bit of lane `n / c`. -/
theorem getLsbD_ofLanes (simdW : AvxWidth) (laneW : LaneWidth)
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) (h : laneW.bits ≤ simdW.bits)
    {n : Nat} (hn : n < simdW.bits) (hq : n / laneW.bits < simdW.bits / laneW.bits) :
    (BitVec.ofLanes simdW laneW f h).getLsbD n = (f ⟨n / laneW.bits, hq⟩).getLsbD (n % laneW.bits) := by
  have hm := LaneWidth.bits_mul_div laneW simdW h
  rw [BitVec.ofLanes, BitVec.getLsbD_cast, BitVec.getLsbD_flattenList]
  simp only [List.length_reverse, List.length_map, List.length_finRange, hm, hn, decide_true,
    Bool.true_and]
  have hpos : 0 < simdW.bits / laneW.bits := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  rw [List.getElem?_reverse (by
    simp only [List.length_map, List.length_finRange]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpos Nat.one_pos))]
  simp only [List.length_map, List.length_finRange]
  rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt hq)]
  simp [hq]

/-- Lane `i` of a value built from lanes. -/
theorem lane_ofLanes (simdW : AvxWidth) (laneW : LaneWidth)
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) (h : laneW.bits ≤ simdW.bits)
    (i : Nat) (hi : i < simdW.bits / laneW.bits) :
    (BitVec.ofLanes simdW laneW f h).lane laneW.bits i = f ⟨i, hi⟩ := by
  have hc := pos_bits laneW
  have hm := LaneWidth.bits_mul_div laneW simdW h
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hdiv : (laneW.bits * i + k) / laneW.bits = i := by
    rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod : (laneW.bits * i + k) % laneW.bits = k := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have hn : laneW.bits * i + k < simdW.bits := by
    have : laneW.bits * (i + 1) ≤ laneW.bits * (simdW.bits / laneW.bits) :=
      Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  rw [getLsbD_lane, decide_eq_true hk, Bool.true_and,
    getLsbD_ofLanes simdW laneW f h hn (by rw [hdiv]; exact hi)]
  simp only [hdiv, hmod]

/-- Qword `i` of a map of the qwords. -/
theorem lane_mapLanes (f : BitVec 64 → BitVec 64) (a : BitVec 256) (i : Nat) (hi : i < 4) :
    (BitVec.mapLanes (simdW := .W256) .W64 f a).lane 64 i = f (a.lane 64 i) := by
  rw [BitVec.mapLanes, Lanes.toBitVec, lane_ofLanes .W256 .W64 _ _ i hi, Lanes.map,
    Lanes.get_ofFn, BitVec.toLanes, Lanes.get_ofFn]
  rfl

/-- Qword `i` of `vpunpcklqdq` (`high = false`) or `vpunpckhqdq` (`high = true`): in each block
of 128 bits, the block's low (or high) qword of `a`, then that of `b`. -/
theorem lane_unpack (high : Bool) (a b : BitVec 256) (i : Nat) (hi : i < 4) :
    (BitVec.unpack (w := .W256) .W64 high a b).lane 64 i =
      (if i % 2 = 0 then a else b).lane 64 (2 * (i / 2) + if high then 1 else 0) := by
  rw [BitVec.unpack, lane_ofLanes .W256 .W64 _ _ i hi]
  simp only [LaneWidth.bits, Nat.reduceDiv, Nat.mul_one]
  rw [show i % 2 / 2 = 0 by omega, Nat.add_zero]
  by_cases h : i % 2 = 0 <;> simp [h]

/-! ## `vpclmulqdq` -/

/-- **`vpclmulqdq`'s lane form**: block `j` of the result is the carry-less product of qword
`2 j + imm[0]` of `a` and qword `2 j + imm[4]` of `b`. -/
theorem clmulQwords_lane {w : AvxWidth} (a b : BitVec w.bits) (imm : BitVec 8) (j : Nat)
    (hj : j < w.bits / 128) :
    (BitVec.clmulQwords a b imm).lane 128 j =
      BitVec.clmul (a.lane 64 (2 * j + (imm.getLsbD 0).toNat))
        (b.lane 64 (2 * j + (imm.getLsbD 4).toNat)) := by
  rw [BitVec.clmulQwords, lane_ofLanes w .W128 _ _ j hj]
  simp only [BitVec.toBitVec64x2, BitVec.toLanes, Lanes.ofFn, Tuple.ofFn]
  have hlo (x : BitVec w.bits) : (x.lane 128 j).extractLsb' (64 * 0) 64 = x.lane 64 (2 * j) :=
    lane_lane_128 x j 0 (by decide)
  have hhi (x : BitVec w.bits) : (x.lane 128 j).extractLsb' (64 * 1) 64 = x.lane 64 (2 * j + 1) :=
    lane_lane_128 x j 1 (by decide)
  cases imm.getLsbD 0 <;> cases imm.getLsbD 4 <;>
    simp only [Fin.val_zero, Fin.val_one, Fin.isValue, Fin.succ_zero_eq_one, hlo, hhi,
      Bool.toNat_false, Bool.toNat_true, Nat.add_zero, Bool.false_eq_true, ite_true, ite_false]

/-- Immediate `0x00`: the low qwords of each block. -/
theorem clmulQwords_lane_00 {w : AvxWidth} (a b : BitVec w.bits) (j : Nat) (hj : j < w.bits / 128) :
    (BitVec.clmulQwords a b 0x00#8).lane 128 j =
      BitVec.clmul (a.lane 64 (2 * j)) (b.lane 64 (2 * j)) := by
  rw [clmulQwords_lane a b _ j hj]
  rfl

/-- Immediate `0x01`: the high qword of `a`'s block by the low qword of `b`'s. -/
theorem clmulQwords_lane_01 {w : AvxWidth} (a b : BitVec w.bits) (j : Nat) (hj : j < w.bits / 128) :
    (BitVec.clmulQwords a b 0x01#8).lane 128 j =
      BitVec.clmul (a.lane 64 (2 * j + 1)) (b.lane 64 (2 * j)) := by
  rw [clmulQwords_lane a b _ j hj]
  rfl

/-- Immediate `0x10`: the low qword of `a`'s block by the high qword of `b`'s. -/
theorem clmulQwords_lane_10 {w : AvxWidth} (a b : BitVec w.bits) (j : Nat) (hj : j < w.bits / 128) :
    (BitVec.clmulQwords a b 0x10#8).lane 128 j =
      BitVec.clmul (a.lane 64 (2 * j)) (b.lane 64 (2 * j + 1)) := by
  rw [clmulQwords_lane a b _ j hj]
  rfl

/-- Immediate `0x11`: the high qwords of each block. -/
theorem clmulQwords_lane_11 {w : AvxWidth} (a b : BitVec w.bits) (j : Nat) (hj : j < w.bits / 128) :
    (BitVec.clmulQwords a b 0x11#8).lane 128 j =
      BitVec.clmul (a.lane 64 (2 * j + 1)) (b.lane 64 (2 * j + 1)) := by
  rw [clmulQwords_lane a b _ j hj]
  rfl

/-! ## `vpshufb` -/

/-- Byte `b` of `vpshufb`: zero when the index byte's top bit is set, else the byte of `a`'s
block that the index's low four bits pick. -/
theorem lane_shuffleBytes (a m : BitVec 256) (b : Nat) (hb : b < 32) :
    (BitVec.shuffleBytes (w := .W256) a m).lane 8 b =
      if (m.lane 8 b).msb then 0#8 else a.lane 8 (16 * (b / 16) + (m.lane 8 b).toNat % 16) := by
  rw [BitVec.shuffleBytes, lane_ofLanes .W256 .W8 _ _ b hb]

end

end ProverAsm.FieldLanes
