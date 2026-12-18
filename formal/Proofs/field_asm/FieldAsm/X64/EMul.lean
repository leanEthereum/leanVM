module

public import FieldAsm.X64.Run

/-!
# The `E` product

`e_mul_avx512.s` and `e_mul_avx.s` compute `x * y` in `E`.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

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
