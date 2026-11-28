/-
  LeanVM.Protocol.EndToEnd.Complete.FlushesCount

  The verifier's count columns are the leanISA instance's.
-/

module

public import LeanVM.Protocol.EndToEnd.Complete.FlushesC
public import LeanVM.Protocol.LeanIsa
import LeanVM.Protocol.Verifier

/-!
# The count columns

`refCountColumns`, apart from the comparison of the flushes (`Flushes.lean`), whose kernel
evaluations the guest's `verify_tables` proofs, which read the count columns, need not wait for.
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Parameters LeanVM.Arithmetization LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa CompPoly CPoly

@[expose] public section

/-- **The verifier's count columns are the instance's**, in order. -/
theorem refCountColumns : ∀ t : Fin 6,
    (tables.getD t default).countColumns = (LeanIsa.counts (opIdx t)).map (·.val)
  | 0 => by
    rw [show (LeanIsa.counts (opIdx 0)).map (·.val) = [9, 10, 11, 12] by decide +kernel]
    simp [Table.countColumns, tables, arithColumns]
  | 1 => by
    rw [show (LeanIsa.counts (opIdx 1)).map (·.val) = [9, 10, 11, 12] by decide +kernel]
    simp [Table.countColumns, tables, arithColumns]
  | 2 => by
    rw [show (LeanIsa.counts (opIdx 2)).map (·.val) = [5, 6] by decide +kernel]
    simp [Table.countColumns, tables, setColumns]
  | 3 => by
    rw [show (LeanIsa.counts (opIdx 3)).map (·.val) = [10, 11, 12, 13] by decide +kernel]
    simp [Table.countColumns, tables, derefColumns]
  | 4 => by
    rw [show (LeanIsa.counts (opIdx 4)).map (·.val) = [8, 9, 10, 11] by decide +kernel]
    simp [Table.countColumns, tables, jumpColumns]
  | 5 => by
    rw [show (LeanIsa.counts (opIdx 5)).map (·.val) = (List.range 27).map (65 + ·) by
      decide +kernel]
    simp [Table.countColumns, tables, keccakColumns, laneNames, decimalNumeral, List.range_succ]

end
end LeanVM.Protocol.EndToEnd.Complete
