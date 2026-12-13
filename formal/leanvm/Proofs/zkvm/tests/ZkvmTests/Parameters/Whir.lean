import Zkvm.Parameters.CleanField
import Pcs.Parameters.Whir
import Zkvm.Facts.Verifier

-- tests/LeanVMTests/Parameters/CleanField.lean
section

/-!
# Tests: Clean's field interface, and what a plain file can decide

A classic test for kernel evaluation. Guards on `instFiniteFieldK`; the check that instance
search for `Field K` still finds `Common.FieldLaws`' structure now that Clean's `FiniteField.toField` is
in scope; and kernel checks of `E` arithmetic that only a plain file can run.
-/

namespace LeanVMTests.Parameters

open LeanVM.Parameters Common.Parameters

/-! ## Clean's interface -/

#guard FiniteField.val (K.ofBits 0x2a : K) = 42
#guard (FiniteField.fromNat 42 : K) = K.ofBits 0x2a

/-- The size Clean sees is `2^64`. -/
example : FiniteField.size K = 2 ^ 64 := rfl

/-- With Clean's `FiniteField.toField` in scope, instance search still finds `Common.FieldLaws`' field. -/
example : (inferInstance : Field K) = Common.Parameters.instFieldK := rfl

/-- `fromNat` inverts `val`, through the interface's own lemma. -/
example (x : K) : FiniteField.fromNat (FiniteField.val x) = x := FiniteField.fromNat_val x

/-! ## Kernel reduction in a plain file -/

/-- `y^2 = x·y + 1` computes in the kernel to the word with limbs `(1, g)`; in a `module` the
same `decide` is stuck on CompPoly's `Ext.ofFn`. -/
example : y ^ 2 = E.ofLimbs 1 g := by decide +kernel

/-- The predicate decides on words built through `ofK` and `y`. -/
example : IsInK (ofK (K.ofBits 5)) ∧ ¬ IsInK y := by
  decide +kernel

end LeanVMTests.Parameters

end

-- tests/ZkvmTests/Parameters/Whir.lean
section

/-!
# WHIR parameter tests

The ladder against the deployed verifier's (`WHIR_QUERIES` and `derive_config`,
`crates/verifier/src/whir.rs`): the smallest stack at rate 1/2, `(28, 4)`, and the largest at
rate 1/16; the window's four edges rejected; the table's shape; and a nearby false statement, the
rate exponent of level 1 under a wrong domain reduction.
-/

namespace LeanVMTests.Parameters.Whir

open Pcs.Parameters.Whir

/-- `(55, 32, 23, 18, 15, 14)` at `μ = 28`, rate 1/16: six levels, the exponent rising by three
once and then by one per level, and two variables remain. -/
example : ladder 28 4 =
    some [⟨6, 4, 55⟩, ⟨4, 7, 32⟩, ⟨4, 10, 23⟩, ⟨4, 13, 18⟩, ⟨4, 16, 15⟩, ⟨4, 19, 14⟩] := by
  decide

/-- `(230, 60, 42)` at `μ = 16`, the smallest stack, rate 1/2: level 0 folds six variables at
rate exponent 1, level 1 four at exponent `1 + 6 - 3 = 4`; six variables after level 1 are more
than five, so a third level folds four more, and two remain. -/
example : ladder 16 1 = some [⟨6, 1, 230⟩, ⟨4, 4, 60⟩, ⟨4, 7, 42⟩] := by decide

/-- `(55, 32, 23, 18, 16, 14)` at `μ = 30`, the largest stack, rate 1/16: six levels, and four
variables remain. -/
example : ladder 30 4 =
    some [⟨6, 4, 55⟩, ⟨4, 7, 32⟩, ⟨4, 10, 23⟩, ⟨4, 13, 18⟩, ⟨4, 16, 16⟩, ⟨4, 19, 14⟩] := by
  decide

/-! ## Outside the window -/

example : ladder 15 1 = none := by decide
example : ladder 31 1 = none := by decide
example : ladder 16 0 = none := by decide
example : ladder 16 5 = none := by decide

/-! ## The table -/

/-- Four rates, fifteen stack sizes. -/
example : queryTable.length = 4 ∧ ∀ row ∈ queryTable, row.length = 15 := by decide

/-! ## A nearby false statement -/

/-- With the initial domain reduction applied as the subsequent one (one bit), level 1 would sit
at exponent `1 + 6 - 1 = 6`; with no reduction at all, at `7`. The pinned ladder has `4`. -/
example : ladder 16 1 ≠ some [⟨6, 1, 230⟩, ⟨4, 6, 60⟩, ⟨4, 9, 42⟩] ∧
    ladder 16 1 ≠ some [⟨6, 1, 230⟩, ⟨4, 7, 60⟩, ⟨4, 11, 42⟩] := by decide

end LeanVMTests.Parameters.Whir

end
