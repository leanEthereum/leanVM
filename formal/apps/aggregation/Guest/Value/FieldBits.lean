/-
  Guest.Value.FieldBits

  `E` has characteristic two.
-/

module

public import Spec.Common.Field
public import Common.FieldBits
import Mathlib.Algebra.CharP.Two

/-!
# Characteristic two

`E` has characteristic two (`e_add_eq_zero_iff`); the words' products by powers of `x` are
`Common.FieldBits`' (`ofBits_two_pow_mul`, `g_pow_eq_ofBits`), which this module exports. Apart
from `Value/Tower.lean`, which imports this module, so that the guest's memory-layer certificates,
which read these facts, do not import the verifier's statement.
-/

namespace LeanVM.Guest.Value

open Common.Parameters

@[expose] public section

/-- In `E`, `a + b = 0` exactly when `a = b`. -/
theorem e_add_eq_zero_iff {a b : E} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

end
end LeanVM.Guest.Value
