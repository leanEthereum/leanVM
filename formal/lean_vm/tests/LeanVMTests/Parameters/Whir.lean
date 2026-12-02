import LeanVM.Parameters.Whir

/-!
# WHIR parameter tests

The ladder against the deployed verifier's (`WHIR_QUERIES` and `derive_config`,
`crates/verifier/src/whir.rs`): the smallest stack at rate 1/2, `(28, 4)`, and the largest at
rate 1/16; the window's four edges rejected; the table's shape; and a nearby false statement, the
rate exponent of level 1 under a wrong domain reduction.
-/

namespace LeanVMTests.Parameters.Whir

open LeanVM.Parameters.Whir

/-- `(60, 33, 24, 20, 18, 17)` at `μ = 28`, rate 1/16: six levels, the exponent rising by three
once and then by one per level, and two variables remain. -/
example : ladder 28 4 =
    some [⟨6, 4, 60⟩, ⟨4, 7, 33⟩, ⟨4, 10, 24⟩, ⟨4, 13, 20⟩, ⟨4, 16, 18⟩, ⟨4, 19, 17⟩] := by
  decide

/-- `(236, 61, 43)` at `μ = 16`, the smallest stack, rate 1/2: level 0 folds six variables at
rate exponent 1, level 1 four at exponent `1 + 6 - 3 = 4`; six variables after level 1 are more
than five, so a third level folds four more, and two remain. -/
example : ladder 16 1 = some [⟨6, 1, 236⟩, ⟨4, 4, 61⟩, ⟨4, 7, 43⟩] := by decide

/-- `(60, 34, 25, 20, 19, 18)` at `μ = 30`, the largest stack, rate 1/16: six levels, and four
variables remain. -/
example : ladder 30 4 =
    some [⟨6, 4, 60⟩, ⟨4, 7, 34⟩, ⟨4, 10, 25⟩, ⟨4, 13, 20⟩, ⟨4, 16, 19⟩, ⟨4, 19, 18⟩] := by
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
example : ladder 16 1 ≠ some [⟨6, 1, 236⟩, ⟨4, 6, 61⟩, ⟨4, 9, 43⟩] ∧
    ladder 16 1 ≠ some [⟨6, 1, 236⟩, ⟨4, 7, 61⟩, ⟨4, 11, 43⟩] := by decide

end LeanVMTests.Parameters.Whir
