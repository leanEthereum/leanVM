module

public import NativeVm.Math.Tables.Model

/-!
# Phase 4 as `table_phase` runs it

`ξ`'s five powers (`size_powers`), the first two the constraints', the last three the forms';
the phase samples `ξ`, then runs the table sumcheck on those powers (`tablePhase_run`).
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

theorem nConstraints_eq : (tablesW.map (·.nConstraints)).sum = 2 := by decide +kernel

theorem extract_drop {P : Array EW} (h : P.size = 5) : (P.toList.drop 2).toArray = P.extract 2 5 := by
  apply Array.toList_inj.mp
  simp [Array.toList_extract, List.extract, ← h]

theorem extract_take {P : Array EW} : (P.toList.take 2).toArray = P.extract 0 2 := by
  apply Array.toList_inj.mp
  simp [Array.toList_extract, List.extract]

/-- **Phase 4**: sample `ξ`, then run the table sumcheck on its powers. -/
theorem tablePhase_run (L : LayoutW) (bus : BusResultW) (s : TState) :
    (tablePhase L bus).run s =
      (tableSumcheck L.tableLogHeights bus.forms ((powers s.sponge.squeeze.1 5).extract 0 2)
        ((powers s.sponge.squeeze.1 5).extract 2 5) bus.point
        (dot ((powers s.sponge.squeeze.1 5).extract 2 5) bus.totals)).run
        { s with sponge := s.sponge.squeeze.2 } := by
  rw [NativeVm.Math.Tables.tablePhase_eq]
  rfl

end

end NativeRustcVm.Tables
