module

public import NativeRustcX64.SphincsVerify.Digest.LoopExec
public import NativeRustcX64.SphincsVerify.Digest.LeafLemmas
public import NativeRustc.Sphincs.Model
import Mathlib.Tactic.IntervalCases

/-!
# The bit loop's leaf is `digest_fields`' (x86-64)

Turn `c < 17` of `b31` stores leaf `c` of `digest_fields` of `H`, the bytes region 0 holds
(`leaf_eval`): `leafOf H c`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym

@[expose] public section

/-- Leaf `i` of `digest_fields` of `H`. -/
def leafOf (H : List UInt8) (i : Nat) : Nat :=
  (List.range 10).foldl (fun v j ↦ v <<< 1 ||| digestBit H (10 * i + j)) 0

end

public section

/-- `digest_fields`' bit, by division. -/
theorem digestBit_eq' (d : List UInt8) (p : Nat) :
    digestBit d p = (d.getD (p / 8) 0).toNat / 2 ^ (7 - p % 8) % 2 := by
  have hs : (7 - p % 8) < 8 := by omega
  simp only [digestBit, UInt8.toNat_and, UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (1 : UInt8).toNat = 1 from rfl, Nat.and_one_is_mod]
  congr 3
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem ofNat_shiftLeft_one (v : Nat) :
    BitVec.ofNat 64 (v <<< 1) = BitVec.ofNat 64 v <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- `bitsVal` of bits given as numbers is the number they make. -/
theorem ofNat_bitsVal (f : Nat → Nat) :
    BitVec.ofNat 64 ((List.range 10).foldl (fun v j ↦ v <<< 1 ||| f j) 0) =
      bitsVal fun j ↦ BitVec.ofNat 64 (f j) := by
  simp only [bitsVal, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, BitVec.ofNat_or, ofNat_shiftLeft_one]
  rfl

theorem bitsVal_congr {b b' : Nat → BitVec 64} (h : ∀ j < 10, b j = b' j) :
    bitsVal b = bitsVal b' := by
  unfold bitsVal
  exact List.foldl_ext _ _ _ fun v j hj ↦ by rw [h j (List.mem_range.mp hj)]

/-- A byte's bit, as the loop extracts it. -/
theorem bit_eq (x : UInt8) (s : Nat) :
    (BitVec.setWidth 64 x.toBitVec >>> s) &&& 1 = BitVec.ofNat 64 (x.toNat / 2 ^ s % 2) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.toNat_lt
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, UInt8.toNat_toBitVec]
  rw [show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have : x.toNat / 2 ^ s % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega)]
  omega

/-- The statement of turn `c` (`leaf_<c>`). -/
local macro "leaf_turn_stmt" c:num : term =>
  `(∀ (env : Env) (z : Nat → BitVec 8), env.regs .r13 = BitVec.ofNat 64 (10 * $c) →
    (∀ k < 32, env.load 0 k 1 = BitVec.setWidth 64 (z k)) →
      leafSym.eval env = bitsVal fun j ↦
        (BitVec.setWidth 64 (z ((10 * $c + j) / 8)) >>> (7 - (10 * $c + j) % 8)) &&& 1)

/-- Turn `c` by itself: the executor's value in bit-level normal form, the loads resolved, the
`add`s of disjoint bits as `or`s, the bit `i` of both sides as a boolean formula in `i`, then each
`i < 64`. -/
local macro "leaf_turn" : tactic =>
  `(tactic| (
    intro env z hx hb
    simp only [leafSym, run_b31, List.headD_cons]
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
    interval_cases i <;> simp))

theorem leaf_0 [Kraken.Labels] : leaf_turn_stmt 0 := by leaf_turn

theorem leaf_1 [Kraken.Labels] : leaf_turn_stmt 1 := by leaf_turn

theorem leaf_2 [Kraken.Labels] : leaf_turn_stmt 2 := by leaf_turn

theorem leaf_3 [Kraken.Labels] : leaf_turn_stmt 3 := by leaf_turn

theorem leaf_4 [Kraken.Labels] : leaf_turn_stmt 4 := by leaf_turn

theorem leaf_5 [Kraken.Labels] : leaf_turn_stmt 5 := by leaf_turn

theorem leaf_6 [Kraken.Labels] : leaf_turn_stmt 6 := by leaf_turn

theorem leaf_7 [Kraken.Labels] : leaf_turn_stmt 7 := by leaf_turn

theorem leaf_8 [Kraken.Labels] : leaf_turn_stmt 8 := by leaf_turn

theorem leaf_9 [Kraken.Labels] : leaf_turn_stmt 9 := by leaf_turn

theorem leaf_10 [Kraken.Labels] : leaf_turn_stmt 10 := by leaf_turn

theorem leaf_11 [Kraken.Labels] : leaf_turn_stmt 11 := by leaf_turn

theorem leaf_12 [Kraken.Labels] : leaf_turn_stmt 12 := by leaf_turn

theorem leaf_13 [Kraken.Labels] : leaf_turn_stmt 13 := by leaf_turn

theorem leaf_14 [Kraken.Labels] : leaf_turn_stmt 14 := by leaf_turn

theorem leaf_15 [Kraken.Labels] : leaf_turn_stmt 15 := by leaf_turn

theorem leaf_16 [Kraken.Labels] : leaf_turn_stmt 16 := by leaf_turn

/-- **Turn `c` of the loop stores the bits `10 c .. 10 c + 9` of the digest `z`**, most significant
first. -/
theorem leaf_bits [Kraken.Labels] (env : Env) (z : Nat → BitVec 8) {c : Nat} (hc : c < 17)
    (hx : env.regs .r13 = BitVec.ofNat 64 (10 * c))
    (hb : ∀ k < 32, env.load 0 k 1 = BitVec.setWidth 64 (z k)) :
    leafSym.eval env =
      bitsVal fun j ↦ (BitVec.setWidth 64 (z ((10 * c + j) / 8)) >>> (7 - (10 * c + j) % 8)) &&& 1 := by
  interval_cases c
  · exact leaf_0 env z hx hb
  · exact leaf_1 env z hx hb
  · exact leaf_2 env z hx hb
  · exact leaf_3 env z hx hb
  · exact leaf_4 env z hx hb
  · exact leaf_5 env z hx hb
  · exact leaf_6 env z hx hb
  · exact leaf_7 env z hx hb
  · exact leaf_8 env z hx hb
  · exact leaf_9 env z hx hb
  · exact leaf_10 env z hx hb
  · exact leaf_11 env z hx hb
  · exact leaf_12 env z hx hb
  · exact leaf_13 env z hx hb
  · exact leaf_14 env z hx hb
  · exact leaf_15 env z hx hb
  · exact leaf_16 env z hx hb

/-- **Turn `c` of the loop stores leaf `c`** of `digest_fields` of `H`. -/
theorem leaf_eval [Kraken.Labels] (env : Env) (H : List UInt8) {c : Nat} (hc : c < 17)
    (hx : env.regs .r13 = BitVec.ofNat 64 (10 * c))
    (hb : ∀ k < 32, env.load 0 k 1 = BitVec.setWidth 64 (H.getD k 0).toBitVec) :
    leafSym.eval env = BitVec.ofNat 64 (leafOf H c) := by
  rw [leaf_bits env (fun k ↦ (H.getD k 0).toBitVec) hc hx hb, leafOf, ofNat_bitsVal]
  apply bitsVal_congr
  intro j _
  rw [digestBit_eq', bit_eq]

end

end NativeRustcX64.SphincsVerifyProof.Digest
