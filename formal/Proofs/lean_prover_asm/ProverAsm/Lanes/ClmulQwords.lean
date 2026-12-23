module

public import ProverAsm.Lanes.Basic

/-!
# `pclmulqdq` and `vpclmulqdq` by immediate

Kraken's `BitVec.clmulQwords a b imm` (`pclmulqdq`, `vpclmulqdq`) gives, in each 128-bit block,
the carry-less product of the qword of `a` that `imm`'s bit `0` picks and the qword of `b` that its
bit `4` picks (`lane_clmulQwords`). For the four immediates `0x00`, `0x01`, `0x10`, `0x11`:

- block `j` of a value of any width (`clmulQwords_lane_00`, `_01`, `_10`, `_11`);
- the whole `xmm` (`W128`) and `ymm` (`W256`) value as `BitVec.clmul` of qwords
  (`clmulQwords_w128_*`, `clmulQwords_w256_*`), a `ymm` result the high block's product above the
  low block's.
-/

namespace ProverAsm.Lanes

@[expose] public section

/-- **Block `blk` of `clmulQwords`** is the product of the picked qwords of the block. -/
theorem lane_clmulQwords {w : AvxWidth} (a b : BitVec w.bits) (imm : BitVec 8) (blk : Nat)
    (hblk : blk < w.bits / 128) :
    (a.clmulQwords b imm).lane 128 blk =
      BitVec.clmul (a.lane 64 (2 * blk + if imm.getLsbD 0 then 1 else 0))
        (b.lane 64 (2 * blk + if imm.getLsbD 4 then 1 else 0)) := by
  rw [BitVec.clmulQwords, lane_ofLanes w .W128 _ _ blk hblk]
  simp only [BitVec.toBitVec64x2, BitVec.toLanes, Lanes.ofFn, Tuple.ofFn]
  have hq : ∀ (v : BitVec w.bits) (j : Nat), j < 2 →
      (v.lane 128 blk).extractLsb' (64 * j) 64 = v.lane 64 (2 * blk + j) :=
    fun v j hj ↦ lane_lane v 64 2 blk j hj
  cases imm.getLsbD 0 <;> cases imm.getLsbD 4 <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] <;> congr 1 <;> exact hq _ _ (by decide)

/-! ## Block by block -/

/-- Immediate `0x00`: the low qwords of each block. -/
theorem clmulQwords_lane_00 {w : AvxWidth} (a b : BitVec w.bits) (j : Nat) (hj : j < w.bits / 128) :
    (BitVec.clmulQwords a b 0x00#8).lane 128 j =
      BitVec.clmul (a.lane 64 (2 * j)) (b.lane 64 (2 * j)) := by
  rw [lane_clmulQwords a b _ j hj]
  rfl

/-- Immediate `0x01`: the high qword of `a`'s block by the low qword of `b`'s. -/
theorem clmulQwords_lane_01 {w : AvxWidth} (a b : BitVec w.bits) (j : Nat) (hj : j < w.bits / 128) :
    (BitVec.clmulQwords a b 0x01#8).lane 128 j =
      BitVec.clmul (a.lane 64 (2 * j + 1)) (b.lane 64 (2 * j)) := by
  rw [lane_clmulQwords a b _ j hj]
  rfl

/-- Immediate `0x10`: the low qword of `a`'s block by the high qword of `b`'s. -/
theorem clmulQwords_lane_10 {w : AvxWidth} (a b : BitVec w.bits) (j : Nat) (hj : j < w.bits / 128) :
    (BitVec.clmulQwords a b 0x10#8).lane 128 j =
      BitVec.clmul (a.lane 64 (2 * j)) (b.lane 64 (2 * j + 1)) := by
  rw [lane_clmulQwords a b _ j hj]
  rfl

/-- Immediate `0x11`: the high qwords of each block. -/
theorem clmulQwords_lane_11 {w : AvxWidth} (a b : BitVec w.bits) (j : Nat) (hj : j < w.bits / 128) :
    (BitVec.clmulQwords a b 0x11#8).lane 128 j =
      BitVec.clmul (a.lane 64 (2 * j + 1)) (b.lane 64 (2 * j + 1)) := by
  rw [lane_clmulQwords a b _ j hj]
  rfl

/-! ## Whole `xmm` and `ymm` values -/

/-- A 128-bit word is its own block `0`. -/
theorem lane_128_zero (v : BitVec 128) : v.lane 128 0 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_lane, hk, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]

theorem lane_append_zero (x y : BitVec 128) : (x ++ y).lane 128 0 = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_lane, hk, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
    BitVec.getLsbD_append, ite_true]

theorem lane_append_one (x y : BitVec 128) : (x ++ y).lane 128 1 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_lane, hk, decide_true, Bool.true_and, Nat.mul_one, BitVec.getLsbD_append]
  simp only [show ¬ 128 + k < 128 by omega, ite_false, Nat.add_sub_cancel_left]

/-- On `xmm`, the product of the picked qwords. -/
theorem clmulQwords_w128 (a b : BitVec 128) (imm : BitVec 8) :
    BitVec.clmulQwords (w := .W128) a b imm =
      BitVec.clmul (a.lane 64 (if imm.getLsbD 0 then 1 else 0))
        (b.lane 64 (if imm.getLsbD 4 then 1 else 0)) := by
  have h := lane_clmulQwords (w := .W128) a b imm 0 (by decide)
  rw [lane_128_zero] at h
  simpa using h

/-- On `ymm`, the high block's product above the low block's. -/
theorem clmulQwords_w256 (a b : BitVec 256) (imm : BitVec 8) :
    BitVec.clmulQwords (w := .W256) a b imm =
      BitVec.clmul (a.lane 64 (2 + if imm.getLsbD 0 then 1 else 0))
          (b.lane 64 (2 + if imm.getLsbD 4 then 1 else 0)) ++
        BitVec.clmul (a.lane 64 (if imm.getLsbD 0 then 1 else 0))
          (b.lane 64 (if imm.getLsbD 4 then 1 else 0)) := by
  apply eq_of_lane_eq 128 2
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rw [lane_append_zero, lane_clmulQwords (w := .W256) a b imm 0 (by decide)]
    simp
  · rw [lane_append_one, lane_clmulQwords (w := .W256) a b imm 1 (by decide)]

theorem clmulQwords_w128_00 (a b : BitVec 128) :
    BitVec.clmulQwords (w := .W128) a b 0x00#8 = BitVec.clmul (a.lane 64 0) (b.lane 64 0) := by
  rw [clmulQwords_w128]; rfl

theorem clmulQwords_w128_01 (a b : BitVec 128) :
    BitVec.clmulQwords (w := .W128) a b 0x01#8 = BitVec.clmul (a.lane 64 1) (b.lane 64 0) := by
  rw [clmulQwords_w128]; rfl

theorem clmulQwords_w128_10 (a b : BitVec 128) :
    BitVec.clmulQwords (w := .W128) a b 0x10#8 = BitVec.clmul (a.lane 64 0) (b.lane 64 1) := by
  rw [clmulQwords_w128]; rfl

theorem clmulQwords_w128_11 (a b : BitVec 128) :
    BitVec.clmulQwords (w := .W128) a b 0x11#8 = BitVec.clmul (a.lane 64 1) (b.lane 64 1) := by
  rw [clmulQwords_w128]; rfl

theorem clmulQwords_w256_00 (a b : BitVec 256) :
    BitVec.clmulQwords (w := .W256) a b 0x00#8 =
      BitVec.clmul (a.lane 64 2) (b.lane 64 2) ++ BitVec.clmul (a.lane 64 0) (b.lane 64 0) := by
  rw [clmulQwords_w256]; rfl

theorem clmulQwords_w256_01 (a b : BitVec 256) :
    BitVec.clmulQwords (w := .W256) a b 0x01#8 =
      BitVec.clmul (a.lane 64 3) (b.lane 64 2) ++ BitVec.clmul (a.lane 64 1) (b.lane 64 0) := by
  rw [clmulQwords_w256]; rfl

theorem clmulQwords_w256_10 (a b : BitVec 256) :
    BitVec.clmulQwords (w := .W256) a b 0x10#8 =
      BitVec.clmul (a.lane 64 2) (b.lane 64 3) ++ BitVec.clmul (a.lane 64 0) (b.lane 64 1) := by
  rw [clmulQwords_w256]; rfl

theorem clmulQwords_w256_11 (a b : BitVec 256) :
    BitVec.clmulQwords (w := .W256) a b 0x11#8 =
      BitVec.clmul (a.lane 64 3) (b.lane 64 3) ++ BitVec.clmul (a.lane 64 1) (b.lane 64 1) := by
  rw [clmulQwords_w256]; rfl

end

end ProverAsm.Lanes
