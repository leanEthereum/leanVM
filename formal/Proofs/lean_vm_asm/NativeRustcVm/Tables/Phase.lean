module

public import NativeVm.Math.Tables.Model

/-!
# The table sumcheck as `table_phase` runs it

`ξ`'s three powers (`size_powers`), the forms'; the phase samples `ξ`, then runs the table
sumcheck on those powers (`tablePhase_run`).
-/

namespace NativeRustcVm.Tables

open NativeVm.Model
open LeanVM.Protocol.Verifier (nTrees)

public section

theorem foldl_powers (b : EW) (n : Nat) (acc : Array EW × EW) :
    ((List.range n).foldl (fun (acc : Array EW × EW) _ ↦ (acc.1.push acc.2, acc.2 * b)) acc).1.size =
      acc.1.size + n := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append]; simp [ih]; omega

theorem size_powers (b : EW) (n : Nat) : (powers b n).size = n := by
  have := foldl_powers b n (#[], 1)
  simpa [powers] using this

theorem bitLength_three : LeanVM.bitLength 3 = 2 := by decide +kernel

/-- **`tablePhase`**: sample `ξ`, then run the table sumcheck on its powers. -/
theorem tablePhase_run (L : LayoutW) (bus : BusResultW) (s : TState) :
    (tablePhase L bus).run s =
      (tableSumcheck L.tableLogHeights bus.forms (powers s.sponge.squeeze.1 3) bus.point
        (dot (powers s.sponge.squeeze.1 3) bus.totals)).run
        { s with sponge := s.sponge.squeeze.2 } := by
  rw [NativeVm.Math.Tables.tablePhase_eq]
  rfl

end

end NativeRustcVm.Tables
