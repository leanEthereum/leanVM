module

public import FieldAsm.X64.Run

/-!
# The `E` product

`e_mul_avx512.s` and `e_mul_avx.s` compute `x * y` in `E`.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement.X64

/-- Closes a limb: both sides become sums of `K` products' lanes, which cancel in pairs. -/
scoped syntax "field_limb" (ppSpace ident)? : tactic

scoped macro_rules
  | `(tactic| field_limb $c:ident) => `(tactic| (simp only [$c:ident]; field_limb))
  | `(tactic| field_limb) => `(tactic| (
    simp only [clmul_xor_left, clmul_xor_right, high_xor, low_xor, reduceBV_xor, ← lane_mul, ofK, lane_add,
      UInt64.toBitVec_xor, lane_mul_zero, BitVec.xor_zero, BitVec.zero_xor, lane_mul_comm]
    try (ac_nf; simp only [xor_xor_cancel_left, BitVec.xor_self, BitVec.xor_zero])))

/-- Evaluates the registers a run of `field_step` left, from the inputs `hs`. -/
scoped macro "field_eval" " [" hs:ident,* "]" : tactic => `(tactic| (
  simp only [xmm, get_setAvxReg, reduceCtorEq, ite_false, ite_true, BitVec.reduceExtractLsb', shuffleDwords_swap,
    q2_xor, clmulLanes_lo, clmulLanes_hi, clmulLanes_hl, ternaryLogic_xor3, unpackQwords_lo, unpackQwords_hi,
    mapLanes_q2, shuffle_spill, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT, low_q2,
    $[$hs:ident],*]))

/-- Proves an `E` fragment's limbs once its inputs `hs` are known: runs it and closes each limb. -/
scoped macro "field_e_close" code:ident hs:ident* : tactic => `(tactic| (
  simp only [Runs, $code:ident]
  repeat field_step
  refine wp_nil ⟨?_, ?_, by field_keeps⟩
  all_goals simp only [xmm, pair_eq_q2, bits] at $[$hs]* ⊢
  · field_eval [$[$hs],*]
    rw [spill_fold_eq_reduceBV, spill_fold_eq_reduceBV]
    congr 1
    · field_limb mul_c1
    · field_limb mul_c0
  · field_eval [$[$hs],*]
    rw [spill_fold_eq_reduceBV]
    field_limb mul_c2))

/-- Proves `EMul` of a fragment that runs to its end. -/
scoped macro "field_e_mul" code:ident : tactic => `(tactic| (
  intro _ x y s h0 h1 h2 h3 h4
  field_e_close $code h0 h1 h2 h3 h4))

/-- `e_mul_avx512.s` computes the `E` product. -/
theorem e_mul_avx512 : EMul Code.X64.eMulAvx512 eMulWrites := by
  field_e_mul Code.X64.eMulAvx512

/-- `e_mul_avx.s` computes the `E` product. -/
theorem e_mul_avx : EMul Code.X64.eMulAvx eMulWrites := by
  field_e_mul Code.X64.eMulAvx

end FieldAsm.X64
