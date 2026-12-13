/-
  Zkvm.EndToEnd.Complete.FlushesCount

  The verifier's count columns are the leanISA instance's.
-/

module

import Zkvm.EndToEnd.Complete.FlushesC
public import Zkvm.Piop.LeanIsa
import Zkvm.Verifier
public import Theory.Pcs.Scheme

/-!
# The count columns

`refCountColumns`, apart from the comparison of the flushes (`Flushes.lean`), whose kernel
evaluations the guest's `verify_tables` proofs, which read the count columns, need not wait for.
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Parameters LeanVM.Arithmetization LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa CompPoly CPoly

@[expose] public section

/-- The instance's count columns as numbers (`LeanIsa.opcodeOk`). -/
theorem counts_eq (t : Fin 6) : (LeanIsa.counts (opIdx t)).map (·.val) = countCols t :=
  (opcodeOk t).2.2.2.2.2.2.1

/-- **The verifier's count columns are the instance's**, in order. -/
theorem refCountColumns : ∀ t : Fin 6,
    (tables.getD t default).countColumns = (LeanIsa.counts (opIdx t)).map (·.val)
  | 0 => by
    rw [counts_eq 0]
    simp [countCols, Table.countColumns, tables, arithColumns]
  | 1 => by
    rw [counts_eq 1]
    simp [countCols, Table.countColumns, tables, arithColumns]
  | 2 => by
    rw [counts_eq 2]
    simp [countCols, Table.countColumns, tables, setColumns]
  | 3 => by
    rw [counts_eq 3]
    simp [countCols, Table.countColumns, tables, derefColumns]
  | 4 => by
    rw [counts_eq 4]
    simp [countCols, Table.countColumns, tables, jumpColumns]
  | 5 => by
    -- `String.startsWith` does not reduce here: test the prefix on the characters.
    have h (s : String) : s.startsWith "cnt" = "cnt".toList.isPrefixOf s.toList := by
      rw [Bool.eq_iff_iff, String.startsWith_string_iff, List.isPrefixOf_iff_prefix]
    rw [counts_eq 5]
    simp only [Table.countColumns, h]
    decide +kernel

end
end LeanVM.Protocol.EndToEnd.Complete
