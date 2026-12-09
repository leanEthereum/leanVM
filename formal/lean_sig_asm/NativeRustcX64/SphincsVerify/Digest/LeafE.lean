module

public import NativeRustcX64.SphincsVerify.Digest.LoopExec
public import NativeRustcX64.SphincsVerify.Digest.LeafLemmas
import Mathlib.Tactic.IntervalCases

/-!
# The bit loop's leaf, turns `24 .. 27` (x86-64)

Turn `c` of `b41` stores leaf `c`: the ten bits `10 c .. 10 c + 9` of `the digest` (the bytes `z k`),
most significant first (`leaf_<c>`, `leaf_E`). Each turn by itself: the executor's value
in bit-level normal form, the loads resolved, the `add`s of disjoint bits as `or`s, the bit
`i` of both sides as a boolean formula in `i`, then each `i < 64`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustcX64.Sym

public section

/-- Turn `24`'s leaf. -/
theorem leaf_24 [Labels] (env : Env) (z : Nat → BitVec 8)
    (hx : env.regs .r15 = BitVec.ofNat 64 (10 * 24))
    (hb : ∀ k < 35, env.load 0 k 1 = BitVec.setWidth 64 (z k)) :
    leafSym.eval env =
      bitsVal fun j ↦ (BitVec.setWidth 64 (z ((10 * 24 + j) / 8)) >>> (7 - (10 * 24 + j) % 8)) &&& 1 := by
  simp only [leafSym, run_b41, List.headD_cons]
  sym_simp
  rw [hx]
  simp only [bitsVal, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  simp only [shiftCount, shiftMask, low, ext, Width.bits, BitVec.replaceLow, BitVec.setWidth_eq,
    add_self', BitVec.drop, Nat.zero_add, BitVec.zeroExtend_eq_setWidth]
  simp (disch := decide) only [hb, BitVec.reduceSetWidth, BitVec.reduceToNat,
    BitVec.reduceExtractLsb', BitVec.reduceHShiftLeft,
    Nat.reduceAnd, Nat.reduceSub, setWidth8_app,
    BitVec.setWidth_setWidth_of_le, BitVec.setWidth_setWidth, BitVec.setWidth_eq]
  simp only [mul2, mul4, add_bit_shl1, add_lea4]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ite_one_zero, zero_app]
  simp
  interval_cases i <;> simp

/-- Turn `25`'s leaf. -/
theorem leaf_25 [Labels] (env : Env) (z : Nat → BitVec 8)
    (hx : env.regs .r15 = BitVec.ofNat 64 (10 * 25))
    (hb : ∀ k < 35, env.load 0 k 1 = BitVec.setWidth 64 (z k)) :
    leafSym.eval env =
      bitsVal fun j ↦ (BitVec.setWidth 64 (z ((10 * 25 + j) / 8)) >>> (7 - (10 * 25 + j) % 8)) &&& 1 := by
  simp only [leafSym, run_b41, List.headD_cons]
  sym_simp
  rw [hx]
  simp only [bitsVal, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  simp only [shiftCount, shiftMask, low, ext, Width.bits, BitVec.replaceLow, BitVec.setWidth_eq,
    add_self', BitVec.drop, Nat.zero_add, BitVec.zeroExtend_eq_setWidth]
  simp (disch := decide) only [hb, BitVec.reduceSetWidth, BitVec.reduceToNat,
    BitVec.reduceExtractLsb', BitVec.reduceHShiftLeft,
    Nat.reduceAnd, Nat.reduceSub, setWidth8_app,
    BitVec.setWidth_setWidth_of_le, BitVec.setWidth_setWidth, BitVec.setWidth_eq]
  simp only [mul2, mul4, add_bit_shl1, add_lea4]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ite_one_zero, zero_app]
  simp
  interval_cases i <;> simp

/-- Turn `26`'s leaf. -/
theorem leaf_26 [Labels] (env : Env) (z : Nat → BitVec 8)
    (hx : env.regs .r15 = BitVec.ofNat 64 (10 * 26))
    (hb : ∀ k < 35, env.load 0 k 1 = BitVec.setWidth 64 (z k)) :
    leafSym.eval env =
      bitsVal fun j ↦ (BitVec.setWidth 64 (z ((10 * 26 + j) / 8)) >>> (7 - (10 * 26 + j) % 8)) &&& 1 := by
  simp only [leafSym, run_b41, List.headD_cons]
  sym_simp
  rw [hx]
  simp only [bitsVal, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  simp only [shiftCount, shiftMask, low, ext, Width.bits, BitVec.replaceLow, BitVec.setWidth_eq,
    add_self', BitVec.drop, Nat.zero_add, BitVec.zeroExtend_eq_setWidth]
  simp (disch := decide) only [hb, BitVec.reduceSetWidth, BitVec.reduceToNat,
    BitVec.reduceExtractLsb', BitVec.reduceHShiftLeft,
    Nat.reduceAnd, Nat.reduceSub, setWidth8_app,
    BitVec.setWidth_setWidth_of_le, BitVec.setWidth_setWidth, BitVec.setWidth_eq]
  simp only [mul2, mul4, add_bit_shl1, add_lea4]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ite_one_zero, zero_app]
  simp
  interval_cases i <;> simp

/-- Turn `27`'s leaf. -/
theorem leaf_27 [Labels] (env : Env) (z : Nat → BitVec 8)
    (hx : env.regs .r15 = BitVec.ofNat 64 (10 * 27))
    (hb : ∀ k < 35, env.load 0 k 1 = BitVec.setWidth 64 (z k)) :
    leafSym.eval env =
      bitsVal fun j ↦ (BitVec.setWidth 64 (z ((10 * 27 + j) / 8)) >>> (7 - (10 * 27 + j) % 8)) &&& 1 := by
  simp only [leafSym, run_b41, List.headD_cons]
  sym_simp
  rw [hx]
  simp only [bitsVal, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  simp only [shiftCount, shiftMask, low, ext, Width.bits, BitVec.replaceLow, BitVec.setWidth_eq,
    add_self', BitVec.drop, Nat.zero_add, BitVec.zeroExtend_eq_setWidth]
  simp (disch := decide) only [hb, BitVec.reduceSetWidth, BitVec.reduceToNat,
    BitVec.reduceExtractLsb', BitVec.reduceHShiftLeft,
    Nat.reduceAnd, Nat.reduceSub, setWidth8_app,
    BitVec.setWidth_setWidth_of_le, BitVec.setWidth_setWidth, BitVec.setWidth_eq]
  simp only [mul2, mul4, add_bit_shl1, add_lea4]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ite_one_zero, zero_app]
  simp
  interval_cases i <;> simp

/-- **Turns `24 .. 27`'s leaf.** -/
theorem leaf_E [Labels] (env : Env) (z : Nat → BitVec 8) {c : Nat} (hc1 : 24 ≤ c)
    (hc2 : c < 28) (hx : env.regs .r15 = BitVec.ofNat 64 (10 * c))
    (hb : ∀ k < 35, env.load 0 k 1 = BitVec.setWidth 64 (z k)) :
    leafSym.eval env =
      bitsVal fun j ↦ (BitVec.setWidth 64 (z ((10 * c + j) / 8)) >>> (7 - (10 * c + j) % 8)) &&& 1 := by
  obtain rfl | rfl | rfl | rfl : c = 24 ∨ c = 25 ∨ c = 26 ∨ c = 27 := by
    omega
  · exact leaf_24 env z hx hb
  · exact leaf_25 env z hx hb
  · exact leaf_26 env z hx hb
  · exact leaf_27 env z hx hb

end

end NativeRustcX64.SphincsVerifyProof.Digest
