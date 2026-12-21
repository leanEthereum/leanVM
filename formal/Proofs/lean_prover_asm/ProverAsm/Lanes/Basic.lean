module

public import Kraken.X64.SIMD

/-!
# Kraken's vector values, lane by lane

Kraken's vector semantics builds a result from its lanes (`BitVec.ofLanes`) and reads an operand's
lanes (`BitVec.lane`, `BitVec.toLanes`). These lemmas read one lane, or one bit, of a result:

- of a value built from lanes (`lane_ofLanes`, `getLsbD_ofLanes`);
- of `xor` (`lane_xor`), of zero (`lane_zero_bv`), of a lane of a wider lane (`lane_lane`,
  `lane_lane_128`);
- of a map of the lanes (`lane_mapLanes`: `psllq`, `psrlq` by an immediate), of a lane-wise
  operation (`lane_packedBinOp`), of `punpck{l,h}qdq` (`lane_unpack`) and of `pshufb`
  (`lane_shuffleBytes`);

and a value is fixed by its lanes (`eq_of_lane_eq`).
-/

namespace ProverAsm.Lanes

@[expose] public section

/-! ## Tuples, lists and bits -/

/-- Component `i` of the tuple built from `f` is `f i`. -/
theorem Tuple.get_ofFn {α : Type} : ∀ {n : Nat} (f : Fin n → α) (i : Fin n),
    Tuple.get (Tuple.ofFn f) i = f i
  | 0, _, i => i.elim0
  | 1, f, i => by rw [Fin.fin_one_eq_zero i]; rfl
  | _ + 2, _, ⟨0, _⟩ => rfl
  | n + 2, f, ⟨i + 1, h⟩ =>
    Tuple.get_ofFn (n := n + 1) (fun j ↦ f j.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Lane `i` of the lanes built from `f` is `f i`. -/
theorem Lanes.get_ofFn (laneW : LaneWidth) (simdW : AvxWidth)
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) (h : laneW.bits < simdW.bits)
    (i : Fin (simdW.bits / laneW.bits)) : (Lanes.ofFn laneW simdW f h).get i = f i := by
  cases laneW <;> cases simdW <;> first | exact Tuple.get_ofFn f i | exact absurd h (by decide)

theorem LaneWidth.bits_pos (laneW : LaneWidth) : 0 < laneW.bits := by
  cases laneW <;> decide

theorem getLsbD_lane {w : Nat} (v : BitVec w) (c i k : Nat) :
    (v.lane c i).getLsbD k = (decide (k < c) && v.getLsbD (c * i + k)) := by
  simp [BitVec.lane]

/-- A bit is a bit of the lane of `c` bits that holds it. -/
theorem getLsbD_eq_lane {w c : Nat} (x : BitVec w) (p : Nat) (hc : 0 < c) :
    x.getLsbD p = (x.lane c (p / c)).getLsbD (p % c) := by
  rw [getLsbD_lane, Nat.div_add_mod, decide_eq_true (Nat.mod_lt p hc), Bool.true_and]

/-- Entry `n - 1 - q` of the reversed lanes is lane `q`. -/
theorem getElem?_reverse_map_finRange {α : Type} {n : Nat} (f : Fin n → α) (q : Nat) (hq : q < n) :
    ((List.finRange n).map f).reverse[n - 1 - q]? = some (f ⟨q, hq⟩) := by
  rw [List.getElem?_reverse (by simp only [List.length_map, List.length_finRange]; omega)]
  simp only [List.length_map, List.length_finRange, show n - 1 - (n - 1 - q) = q by omega]
  rw [List.getElem?_eq_getElem (by simp only [List.length_map, List.length_finRange]; exact hq),
    List.getElem_map, List.getElem_finRange]
  rfl

/-- Bit `i` of lanes flattened, the last lane highest, is bit `i % w` of lane `i / w`. -/
theorem getLsbD_flattenList_finRange {w n : Nat} (f : Fin n → BitVec w) {i : Nat}
    (hi : i < w * n) :
    (BitVec.flattenList ((List.finRange n).map f).reverse).getLsbD i =
      (f ⟨i / w, Nat.div_lt_of_lt_mul hi⟩).getLsbD (i % w) := by
  rw [BitVec.getLsbD_flattenList]
  simp only [List.length_reverse, List.length_map, List.length_finRange, hi, decide_true,
    Bool.true_and]
  rw [getElem?_reverse_map_finRange f _ (Nat.div_lt_of_lt_mul hi), Option.getD_some]

/-! ## Lanes -/

theorem lane_xor {w : Nat} (a b : BitVec w) (c i : Nat) :
    (a ^^^ b).lane c i = a.lane c i ^^^ b.lane c i :=
  BitVec.extractLsb'_xor

@[simp] theorem lane_zero_bv {w : Nat} (c i : Nat) : (0#w).lane c i = 0#c := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  simp [getLsbD_lane]

/-- A lane of a lane of `d · m` bits is a lane of the word. -/
theorem lane_lane {w : Nat} (v : BitVec w) (d m i j : Nat) (hj : j < m) :
    (v.lane (d * m) i).lane d j = v.lane d (m * i + j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have : d * j + k < d * m := by
    have := Nat.mul_le_mul_left d (show j + 1 ≤ m by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  simp only [getLsbD_lane, hk, this, decide_true, Bool.true_and]
  congr 1
  rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Qword `t` of block `j` of 128 bits is qword `2 j + t`. -/
theorem lane_lane_128 {w : Nat} (x : BitVec w) (j t : Nat) (ht : t < 2) :
    (x.lane 128 j).lane 64 t = x.lane 64 (2 * j + t) :=
  lane_lane x 64 2 j t ht

/-- A word of `d · m` bits is fixed by its `m` lanes of `d` bits. -/
theorem eq_of_lane_eq (d m : Nat) {x y : BitVec (d * m)} (h : ∀ j < m, x.lane d j = y.lane d j) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have hj : k / d < m := (Nat.div_lt_iff_lt_mul hd).2 (by rw [Nat.mul_comm]; exact hk)
  have := congrArg (fun v ↦ v.getLsbD (k % d)) (h (k / d) hj)
  simp only [getLsbD_lane, Nat.mod_lt k hd, decide_true, Bool.true_and,
    Nat.div_add_mod] at this
  exact this

/-! ## Values built from lanes -/

/-- Bit `i` of a vector built from lanes is bit `i % laneW` of lane `i / laneW`. -/
theorem getLsbD_ofLanes {simdW : AvxWidth} {laneW : LaneWidth}
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) (h : laneW.bits ≤ simdW.bits)
    {i : Nat} (hi : i < simdW.bits) :
    (BitVec.ofLanes simdW laneW f h).getLsbD i =
      (f ⟨i / laneW.bits, Nat.div_lt_of_lt_mul
        ((LaneWidth.bits_mul_div laneW simdW h).symm ▸ hi)⟩).getLsbD (i % laneW.bits) := by
  rw [BitVec.ofLanes, BitVec.getLsbD_cast,
    getLsbD_flattenList_finRange f ((LaneWidth.bits_mul_div laneW simdW h).symm ▸ hi)]

/-- Lane `i` of the word built from the lanes `f` is `f i`. -/
theorem lane_ofLanes (simdW : AvxWidth) (laneW : LaneWidth)
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) (h : laneW.bits ≤ simdW.bits)
    (i : Nat) (hi : i < simdW.bits / laneW.bits) :
    (BitVec.ofLanes simdW laneW f h).lane laneW.bits i = f ⟨i, hi⟩ := by
  have hc := LaneWidth.bits_pos laneW
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hlen : ((List.finRange (simdW.bits / laneW.bits)).map f).length =
      simdW.bits / laneW.bits := by simp
  have hidx : (laneW.bits * i + k) / laneW.bits = i := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hk,
      Nat.zero_add]
  have hmod : (laneW.bits * i + k) % laneW.bits = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  have hlt : laneW.bits * i + k < laneW.bits * (simdW.bits / laneW.bits) := by
    have := Nat.mul_le_mul_left laneW.bits (show i + 1 ≤ simdW.bits / laneW.bits by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  simp only [getLsbD_lane, hk, decide_true, Bool.true_and, BitVec.ofLanes, BitVec.getLsbD_cast,
    BitVec.getLsbD_flattenList, List.length_reverse, hlen, hidx, hmod, hlt]
  rw [List.getElem?_reverse (by rw [hlen]; omega), hlen,
    show simdW.bits / laneW.bits - 1 - (simdW.bits / laneW.bits - 1 - i) = i by omega]
  simp [hi]

/-- Lane `i` of a lane-wise map is the map of lane `i`. -/
theorem lane_mapLanes {simdW : AvxWidth} (laneW : LaneWidth)
    (f : BitVec laneW.bits → BitVec laneW.bits) (a : BitVec simdW.bits)
    (h : laneW.bits < simdW.bits) (i : Nat) (hi : i < simdW.bits / laneW.bits) :
    (a.mapLanes laneW f h).lane laneW.bits i = f (a.lane laneW.bits i) := by
  rw [BitVec.mapLanes, Lanes.toBitVec, lane_ofLanes _ _ _ _ i hi, Lanes.map, Lanes.get_ofFn,
    BitVec.toLanes, Lanes.get_ofFn]
  rfl

/-- Lane `i` of a lane-wise operation is the operation on lanes `i`. -/
theorem lane_packedBinOp {simdW : AvxWidth} (laneW : LaneWidth)
    (op : BitVec laneW.bits → BitVec laneW.bits → BitVec laneW.bits) (a b : BitVec simdW.bits)
    (h : laneW.bits < simdW.bits) (i : Nat) (hi : i < simdW.bits / laneW.bits) :
    (BitVec.packedBinOp laneW op a b h).lane laneW.bits i =
      op (a.lane laneW.bits i) (b.lane laneW.bits i) := by
  rw [BitVec.packedBinOp, Lanes.toBitVec, lane_ofLanes _ _ _ _ i hi, Lanes.zipWith,
    Lanes.get_ofFn, BitVec.toLanes, BitVec.toLanes, Lanes.get_ofFn, Lanes.get_ofFn]
  rfl

/-- Qword `i` of `punpck{l,h}qdq a, b`: within each 128-bit block, the even qword from `a`, the
odd one from `b`, both the block's low qword (`high = false`) or its high one. -/
theorem lane_unpack {w : AvxWidth} (high : Bool) (a b : BitVec w.bits) (h : 64 ≤ w.bits) (i : Nat)
    (hi : i < w.bits / 64) :
    (BitVec.unpack .W64 high a b h).lane 64 i =
      (if i % 2 = 0 then a else b).lane 64 (2 * (i / 2) + if high then 1 else 0) := by
  rw [BitVec.unpack, lane_ofLanes w .W64 _ _ i hi]
  simp only [LaneWidth.bits, beq_iff_eq, show 64 / 64 = 1 from rfl, Nat.mul_one,
    show i % 2 / 2 = 0 by omega, Nat.add_zero]

/-- Byte `j` of `pshufb a, m`: zero if index byte `j` has its top bit set, else the byte of `a`'s
128-bit block that its low four bits pick. -/
theorem lane_shuffleBytes {w : AvxWidth} (a m : BitVec w.bits) (j : Nat) (hj : j < w.bits / 8) :
    (BitVec.shuffleBytes a m).lane 8 j =
      if (m.lane 8 j).msb then 0#8 else a.lane 8 (16 * (j / 16) + (m.lane 8 j).toNat % 16) := by
  rw [BitVec.shuffleBytes, lane_ofLanes w .W8 _ _ j hj]

end

end ProverAsm.Lanes
