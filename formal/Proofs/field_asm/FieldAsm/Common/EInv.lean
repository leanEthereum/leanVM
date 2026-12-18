module

public import FieldAsm.Common.Frobenius

/-!
# The `E` inverse as the fragments compute it

With `s = σ(x)` and `m = s * σ(s)`, the fragments compute `m * ofK ((x * m).c0)⁻¹`, which is `Spec`'s `x⁻¹`.
-/

@[expose] public section

namespace FieldAsm

open LeanVM.Parameters

/-- Zero plus a `K` element is that element. -/
theorem zero_add_K (a : K) : 0 + a = a := by
  show K.ofLane (0 ^^^ a.lane) = a
  rw [UInt64.zero_xor]

/-- A `K` element plus zero is that element. -/
theorem add_zero_K (a : K) : a + 0 = a := by
  show K.ofLane (a.lane ^^^ 0) = a
  rw [UInt64.xor_zero]

/-- The product by an element of `K` scales each limb. -/
theorem mul_ofK (m : E) (k : K) : m * ofK k = ⟨m.c0 * k, m.c1 * k, m.c2 * k⟩ := by
  show E.mul m ⟨k, 0, 0⟩ = _
  simp only [E.mul, mul_zero_K, zero_add_K, add_zero_K]

/-- `x⁻¹` is `m * ofK ((x * m).c0)⁻¹`, `m` the product of `x`'s two conjugates. -/
theorem inv_eq_mul_ofK (x : E) :
    x⁻¹ = (E.frobenius x * E.frobenius (E.frobenius x)) *
      ofK (x * (E.frobenius x * E.frobenius (E.frobenius x))).c0⁻¹ := by
  rw [mul_ofK]
  rfl

end FieldAsm
