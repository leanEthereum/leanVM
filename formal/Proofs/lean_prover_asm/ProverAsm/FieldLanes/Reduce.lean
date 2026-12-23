module

public import ProverAsm.FieldLanes64.Mul

/-!
# The four-lane reduction of `gf2_64x3.rs`, lane by lane

`x86_64::reduce_lanes256` (`gf2_64x3.rs:861`) and `x86_64::reduce_halves256` (`gf2_64x3.rs:881`)
are `ProverAsm.FieldLanes64`'s `reduceLanes` and `reduceHalves` on a `ymm` value. Read lane by lane:

- `reduceLanes256_lane`: qword `i` of `reduce_lanes256(lo, hi)` is the statement's `K.reduce` of
  the qwords `i`;
- `reduceHalves256_lane`: qword `i` of `reduce_halves256(even, odd)` is `gf2_64.rs`'s `reduce` of
  lane `i`'s 128-bit product, block `i / 2` of `even` for an even lane, of `odd` for an odd one.
-/

namespace ProverAsm.FieldLanes

open LeanVM.Parameters ProverAsm.Lanes

@[expose] public section

/-- **`reduce_lanes256` is the statement's `K.reduce`, lane by lane.** -/
theorem reduceLanes256_lane (lo hi : BitVec 256) (i : Nat) (hi4 : i < 4) :
    (FieldLanes64.reduceLanes (w := .W256) lo hi).lane 64 i =
      (K.reduce (UInt64.ofBitVec (hi.lane 64 i)) (UInt64.ofBitVec (lo.lane 64 i))).toBitVec := by
  rw [FieldLanes64.lane_reduceLanes (w := .W256) _ _ i hi4, FieldLanes64.reduceLane_eq,
    ProverAsm.Field.reduceHalves_eq]

/-- **`reduce_halves256` is `reduce` of each lane's product**: qword `i` is `gf2_64.rs`'s `reduce`
of block `i / 2` of `even` for an even lane, of `odd` for an odd one. -/
theorem reduceHalves256_lane (even odd : BitVec 256) (i : Nat) (hi4 : i < 4) :
    (FieldLanes64.reduceHalves (w := .W256) even odd).lane 64 i =
      ProverAsm.Field.reduce ((if i % 2 = 0 then even else odd).lane 128 (i / 2)) := by
  rw [FieldLanes64.reduceHalves, reduceLanes256_lane _ _ i hi4,
    lane_unpack (w := .W256) _ _ _ _ i hi4, lane_unpack (w := .W256) _ _ _ _ i hi4,
    ProverAsm.Field.reduce_eq, ← ProverAsm.Field.lane_one, ← ProverAsm.Field.lane_zero,
    lane_lane_128 _ _ 0 (by decide), lane_lane_128 _ _ 1 (by decide)]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

end

end ProverAsm.FieldLanes
