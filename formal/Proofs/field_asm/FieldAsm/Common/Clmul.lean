module

public import Bridge.FieldAsm.Statement.X64
public import Fast.Field

/-!
# The carry-less product and the reduction

Kraken's `BitVec.clmul` is `fast`'s `clmulWide`, so it inherits its algebra.

`K.reduce` on bit vectors is `reduceBV`, and a `K` product's lane is the carry-less product reduced.
-/

@[expose] public section

namespace FieldAsm

open LeanVM.Parameters LeanVM.Fast.Field FieldAsm.Statement.X64

/-- `clmulWide` as the fold `BitVec.clmul` runs. -/
private theorem clmulWide_eq_foldl (n : Nat) (a : BitVec 64) (b acc : BitVec 128) :
    clmulWide n a b acc =
      (List.range n).foldl (fun acc i => if a.getLsbD i then acc ^^^ (b <<< i) else acc) acc := by
  induction n generalizing a b acc with
  | zero => rfl
  | succ n ih =>
    rw [clmulWide, ih, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [BitVec.getLsbD_ushiftRight, BitVec.shiftLeft_zero]
    congr 1
    funext acc i
    rw [Nat.add_comm, ← BitVec.shiftLeft_add, Nat.add_comm 1 i]

/-- `wide 0 b` is `b` zero-extended. -/
private theorem wide_zero_left (b : UInt64) : wide 0 b = b.toBitVec.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_wide]
  by_cases h : i < 64
  · simp [h, hi]
  · simp [h, BitVec.getLsbD_of_ge b.toBitVec i (by omega)]

/-- Kraken's carry-less product is `fast`'s. -/
private theorem clmul_eq_clmulWide (a b : BitVec 64) :
    BitVec.clmul a b = clmulWide 64 a (b.zeroExtend 128) 0 := by
  rw [clmulWide_eq_foldl]; rfl

/-- Kraken's carry-less product is `fast`'s, on machine words. -/
private theorem clmul_eq_clmulWide_wide (a b : UInt64) :
    BitVec.clmul a.toBitVec b.toBitVec = clmulWide 64 a.toBitVec (wide 0 b) 0 := by
  rw [clmul_eq_clmulWide, wide_zero_left]

/-- The carry-less product is additive on the right. -/
theorem clmul_xor_right (a b b' : BitVec 64) :
    BitVec.clmul a (b ^^^ b') = BitVec.clmul a b ^^^ BitVec.clmul a b' := by
  simp only [clmul_eq_clmulWide, BitVec.setWidth_xor, clmulWide_xor_right]

/-- The carry-less product commutes. -/
private theorem clmul_comm (a b : BitVec 64) : BitVec.clmul a b = BitVec.clmul b a := by
  have h := clmulWide_comm (UInt64.ofBitVec a) (UInt64.ofBitVec b) 64
    (BitVec.eq_of_getLsbD_eq fun i _ => by simp)
  rw [← clmul_eq_clmulWide_wide, ← clmul_eq_clmulWide_wide] at h
  exact h

/-- The carry-less product is additive on the left. -/
theorem clmul_xor_left (a a' b : BitVec 64) :
    BitVec.clmul (a ^^^ a') b = BitVec.clmul a b ^^^ BitVec.clmul a' b := by
  rw [clmul_comm, clmul_xor_right, clmul_comm b, clmul_comm b]

/-- The low quadword of a XOR. -/
theorem low_xor (v w : BitVec 128) : low (v ^^^ w) = low v ^^^ low w := BitVec.setWidth_xor

/-- The high quadword of a 128-bit word. -/
def high (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64

/-- The high quadword of a XOR. -/
theorem high_xor (v w : BitVec 128) : high (v ^^^ w) = high v ^^^ high w := by
  ext i hi; simp [high]

/-- `K.reduce` on bit vectors. -/
def reduceBV (hi lo : BitVec 64) : BitVec 64 :=
  let tail (h : BitVec 64) := h ^^^ h <<< 1 ^^^ h <<< 3 ^^^ h <<< 4
  lo ^^^ tail hi ^^^ tail (hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60)

/-- `K.reduce` is `reduceBV` on the bits. -/
private theorem toBitVec_reduce (h l : UInt64) : (K.reduce h l).toBitVec = reduceBV h.toBitVec l.toBitVec := by
  simp [K.reduce, K.tailLow, K.tailHigh, reduceBV]

/-- The reduction is additive. -/
theorem reduceBV_xor (h l h' l' : BitVec 64) :
    reduceBV (h ^^^ h') (l ^^^ l') = reduceBV h l ^^^ reduceBV h' l' := by
  simp only [reduceBV, BitVec.shiftLeft_xor_distrib, BitVec.ushiftRight_xor_distrib]
  ac_rfl

/-- A `K` product's lane: the carry-less product of the lanes, reduced. -/
theorem lane_mul (a b : K) :
    (a * b).lane.toBitVec =
      reduceBV (high (BitVec.clmul a.lane.toBitVec b.lane.toBitVec))
        (low (BitVec.clmul a.lane.toBitVec b.lane.toBitVec)) := by
  have hp := wide_clmul 64 a.lane 0 b.lane 0 0
  rw [wide_zero, ← clmul_eq_clmulWide_wide] at hp
  rw [← hp]
  show (K.reduce _ _).toBitVec = _
  rw [toBitVec_reduce]
  congr 1
  · ext i hi
    simp [high, getLsbD_wide, show ¬ 64 + i < 64 by omega]
    exact (BitVec.getLsbD_eq_getElem hi).symm
  · ext i hi; simp [low, getLsbD_wide, hi]

/-- `E`'s `c0`, from `Spec`. -/
theorem mul_c0 (x y : E) : (x * y).c0 = x.c0 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) := rfl

/-- `E`'s `c1`, from `Spec`. -/
theorem mul_c1 (x y : E) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) + x.c2 * y.c2 := rfl

/-- `E`'s `c2`, from `Spec`. -/
theorem mul_c2 (x y : E) : (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2 := rfl

/-- `K`'s sum on lanes. -/
theorem lane_add (a b : K) : (a + b).lane = a.lane ^^^ b.lane := rfl

/-- The carry-less product by zero. -/
private theorem clmul_zero_right (a : BitVec 64) : BitVec.clmul a 0 = 0 := by
  simpa [clmul_eq_clmulWide] using clmulWide_zero_right 64 a

/-- A `K` product by zero has lane zero. -/
theorem lane_mul_zero (a : K) : (a * 0).lane.toBitVec = 0#64 := by
  rw [lane_mul, show (0 : K).lane.toBitVec = 0 from rfl, clmul_zero_right]
  simp [reduceBV, high, low]

/-- `K`'s product commutes, on lanes. -/
theorem lane_mul_comm (a b : K) : (a * b).lane.toBitVec = (b * a).lane.toBitVec := by
  rw [lane_mul, lane_mul, clmul_comm]

/-- XOR cancels on the left. -/
theorem xor_xor_cancel_left {w : Nat} (a b : BitVec w) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Kraken's carry-less product of two `K` elements' bits is the contract's `clmulK`. -/
theorem clmul_bits (a b : K) : BitVec.clmul (bits a) (bits b) = clmulK a b := by
  have hp := wide_clmul 64 a.lane 0 b.lane 0 0
  rw [wide_zero, ← clmul_eq_clmulWide_wide] at hp
  exact hp.symm

/-- The bits of `reduceK v`. -/
theorem bits_reduceK (v : BitVec 128) : bits (reduceK v) = reduceBV (high v) (low v) := by
  simp only [bits, reduceK, toBitVec_reduce, high, low]

/-- Two `K` elements with the same bits are equal. -/
theorem eq_of_bits {a b : K} (h : bits a = bits b) : a = b := by
  cases a; cases b; congr; exact UInt64.toBitVec_inj.1 h

/-- `K`'s product is the carry-less product reduced. -/
theorem reduceK_clmulK (a b : K) : reduceK (clmulK a b) = a * b :=
  eq_of_bits (by rw [bits_reduceK, ← clmul_bits]; exact (lane_mul a b).symm)

/-- The bits of a sum. -/
theorem bits_add (a b : K) : bits (a + b) = bits a ^^^ bits b := by
  simp only [bits, lane_add, UInt64.toBitVec_xor]

/-- The reduction is additive. -/
theorem reduceK_xor (v w : BitVec 128) : reduceK (v ^^^ w) = reduceK v + reduceK w :=
  eq_of_bits (by rw [bits_add, bits_reduceK, bits_reduceK, bits_reduceK, high_xor, low_xor, reduceBV_xor])

/-- Coefficient `k` of `x * y`, before the reductions of `K`, reduces to coefficient `k` of `x * y`. -/
theorem reduceK_unreducedE (k : Fin 3) (x y : E) : reduceK (unreducedE k x y) = (x * y).limb k := by
  match k with
  | 0 | 1 | 2 =>
    simp only [unreducedE, E.limb, reduceK_xor, reduceK_clmulK, mul_c0, mul_c1, mul_c2, ite_true, ite_false,
      Fin.reduceEq]
    all_goals exact eq_of_bits (by simp only [bits_add]; ac_rfl)

end FieldAsm
