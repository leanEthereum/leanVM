module

public import Kraken.X64.SIMD

/-!
# An `xmm` value as its two qwords

Kraken's vector semantics (`Kraken.X64.SIMD`) builds a register's value from its lanes
(`BitVec.ofLanes`) and reads it back by lanes (`BitVec.toLanes`, `BitVec.lane`). On a 128-bit
register cut into qwords, every operation that `gf2_64x3.rs`'s scalar kernels use is a function
of the two qwords: this module states each one on `pair lo hi`, the value with qwords `lo` and `hi`
(`mapLanes_pair`, `unpack_lo_pair`, `unpack_hi_pair`, `clmulQwords_pair`, `xor_pair`), with
`pair_lanes` to bring any value to that form.
-/

namespace ProverAsm.FieldE

@[expose] public section

/-! ## Tuples and lanes -/

/-- Component `i` of the tuple of `f` is `f i`. -/
theorem Tuple.get_ofFn {α : Type} : ∀ {n : Nat} (f : Fin n → α) (i : Fin n),
    Tuple.get (Tuple.ofFn f) i = f i
  | 0, _, i => i.elim0
  | 1, f, i => by rw [Fin.fin_one_eq_zero i]; rfl
  | _ + 2, _, ⟨0, _⟩ => rfl
  | n + 2, f, ⟨i + 1, h⟩ =>
    Tuple.get_ofFn (n := n + 1) (fun j ↦ f j.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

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

/-- Bit `i` of a vector built from lanes is bit `i % laneW` of lane `i / laneW`. -/
theorem getLsbD_ofLanes {simdW : AvxWidth} {laneW : LaneWidth}
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) (h : laneW.bits ≤ simdW.bits)
    {i : Nat} (hi : i < simdW.bits) :
    (BitVec.ofLanes simdW laneW f h).getLsbD i =
      (f ⟨i / laneW.bits, Nat.div_lt_of_lt_mul
        ((LaneWidth.bits_mul_div laneW simdW h).symm ▸ hi)⟩).getLsbD (i % laneW.bits) := by
  rw [BitVec.ofLanes, BitVec.getLsbD_cast,
    getLsbD_flattenList_finRange f ((LaneWidth.bits_mul_div laneW simdW h).symm ▸ hi)]

/-! ## `pair` -/

/-- The `xmm` value with low qword `lo` and high qword `hi` (the Rust's `pair(lo, hi)`,
`_mm_set_epi64x(hi, lo)`). -/
def pair (lo hi : BitVec 64) : BitVec 128 := hi ++ lo

/-- Bits `0` to `63` of a pair are `lo`'s, the next `hi`'s. -/
theorem getLsbD_pair (lo hi : BitVec 64) (i : Nat) :
    (pair lo hi).getLsbD i = if i < 64 then lo.getLsbD i else hi.getLsbD (i - 64) :=
  BitVec.getLsbD_append

/-- The low qword of a pair. -/
@[simp] theorem lane_pair_zero (lo hi : BitVec 64) : (pair lo hi).lane 64 0 = lo :=
  BitVec.extractLsb'_append_eq_right

/-- The high qword of a pair. -/
@[simp] theorem lane_pair_one (lo hi : BitVec 64) : (pair lo hi).lane 64 1 = hi :=
  BitVec.extractLsb'_append_eq_left

/-- Every value is the pair of its qwords. -/
theorem pair_lanes (x : BitVec 128) : pair (x.lane 64 0) (x.lane 64 1) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_pair]
  split
  · simp only [BitVec.lane, BitVec.getLsbD_extractLsb', Nat.mul_zero, Nat.zero_add, *,
      decide_true, Bool.true_and]
  · simp only [BitVec.lane, BitVec.getLsbD_extractLsb', show 64 * 1 + (i - 64) = i by omega,
      show i - 64 < 64 by omega, decide_true, Bool.true_and]

/-- `pxor` acts qword by qword. -/
theorem xor_pair (a b c d : BitVec 64) : pair a b ^^^ pair c d = pair (a ^^^ c) (b ^^^ d) :=
  BitVec.xor_append

/-- A qword moved to an `xmm` register (`_mm_cvtsi64_si128`, `vmovq`) is zero-extended. -/
theorem setWidth_eq_pair (x : BitVec 64) : x.setWidth 128 = pair x 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_pair, BitVec.getLsbD_setWidth]
  split
  · simp [hi]
  · simp [BitVec.getLsbD_of_ge x i (by omega)]

/-- A vector of two qwords. -/
theorem ofLanes_W64 (f : Fin (AvxWidth.W128.bits / LaneWidth.W64.bits) → BitVec LaneWidth.W64.bits)
    (h : LaneWidth.W64.bits ≤ AvxWidth.W128.bits) :
    BitVec.ofLanes .W128 .W64 f h = pair (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 128 := hi
  rw [getLsbD_ofLanes f h hi, getLsbD_pair]
  split
  · simp only [LaneWidth.bits, show i / 64 = 0 by omega, Nat.mod_eq_of_lt ‹i < 64›]
  · simp only [LaneWidth.bits, show i / 64 = 1 by omega, show i % 64 = i - 64 by omega]

/-- A vector of one 128-bit lane. -/
theorem ofLanes_W128
    (f : Fin (AvxWidth.W128.bits / LaneWidth.W128.bits) → BitVec LaneWidth.W128.bits)
    (h : LaneWidth.W128.bits ≤ AvxWidth.W128.bits) :
    BitVec.ofLanes .W128 .W128 f h = f ⟨0, by decide⟩ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 128 := hi
  rw [getLsbD_ofLanes f h hi]
  simp only [LaneWidth.bits, show i / 128 = 0 by omega, Nat.mod_eq_of_lt hi]

/-- Qword `i` of a register's qwords is `lane 64 i`. -/
theorem toLanes_W64_get (x : BitVec 128) (h : LaneWidth.W64.bits < AvxWidth.W128.bits)
    (i : Fin (AvxWidth.W128.bits / LaneWidth.W64.bits)) :
    (x.toLanes (simdW := .W128) .W64 h).get i = x.lane 64 i :=
  Tuple.get_ofFn (α := BitVec 64) (n := 2) (fun j ↦ x.extractLsb' (64 * j) 64) i

/-- Lane `i` of lanes built from `g` is `g i`. -/
theorem Lanes.get_ofFn_W64 (g : Fin (AvxWidth.W128.bits / LaneWidth.W64.bits) → BitVec 64)
    (h : LaneWidth.W64.bits < AvxWidth.W128.bits)
    (i : Fin (AvxWidth.W128.bits / LaneWidth.W64.bits)) :
    (Lanes.ofFn .W64 .W128 g h).get i = g i :=
  Tuple.get_ofFn g i

/-- The two qwords of a register, as Kraken reads them. -/
theorem toBitVec64x2_eq (x : BitVec 128) : x.toBitVec64x2 = (x.lane 64 0, x.lane 64 1) := rfl

/-! ## The operations on pairs -/

/-- A lane-wise map (`psrlq`, `psllq` by an immediate) maps each qword. -/
theorem mapLanes_pair (f : BitVec 64 → BitVec 64) (lo hi : BitVec 64)
    (h : LaneWidth.W64.bits < AvxWidth.W128.bits) :
    BitVec.mapLanes (simdW := .W128) .W64 f (pair lo hi) h = pair (f lo) (f hi) := by
  rw [BitVec.mapLanes, Lanes.toBitVec, ofLanes_W64]
  simp only [Lanes.map, Lanes.get_ofFn_W64, toLanes_W64_get, lane_pair_zero,
    lane_pair_one]

/-- `punpcklqdq` (`_mm_unpacklo_epi64`): the low qwords of `a` and `b`. -/
theorem unpack_lo_pair (a b : BitVec 128) :
    BitVec.unpack (w := .W128) .W64 false a b = pair (a.lane 64 0) (b.lane 64 0) := by
  simp only [BitVec.unpack]
  rw [ofLanes_W64]
  rfl

/-- `punpckhqdq` (`_mm_unpackhi_epi64`): the high qwords of `a` and `b`. -/
theorem unpack_hi_pair (a b : BitVec 128) :
    BitVec.unpack (w := .W128) .W64 true a b = pair (a.lane 64 1) (b.lane 64 1) := by
  simp only [BitVec.unpack]
  rw [ofLanes_W64]
  rfl

/-- `pclmulqdq`: the carry-less product of the qwords that bits `0` and `4` of the immediate
pick. -/
theorem clmulQwords_pair (x0 x1 y0 y1 : BitVec 64) (imm : BitVec 8) :
    BitVec.clmulQwords (w := .W128) (pair x0 x1) (pair y0 y1) imm =
      BitVec.clmul (if imm.getLsbD 0 then x1 else x0) (if imm.getLsbD 4 then y1 else y0) := by
  rw [BitVec.clmulQwords, ofLanes_W128]
  have hx : (pair x0 x1).lane 128 0 = pair x0 x1 := BitVec.extractLsb'_eq_self
  have hy : (pair y0 y1).lane 128 0 = pair y0 y1 := BitVec.extractLsb'_eq_self
  simp only [hx, hy, toBitVec64x2_eq, lane_pair_zero, lane_pair_one]

end

end ProverAsm.FieldE
