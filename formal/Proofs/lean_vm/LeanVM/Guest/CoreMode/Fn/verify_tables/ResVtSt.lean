/-
  LeanVM.Guest.CoreMode.Fn.verify_tables.ResVtSt

  `verify_tables`' reads past its table sumcheck's last record's cursor (`vtStC`), sound at the
  honest frames: they lie inside its stream.
-/

module

public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.CoreMode.Fam.FamDefs
import LeanVM.Guest.CoreMode.Fam.PRef

/-!
# `verify_tables`' index

`vt_idx`: `verify_tables`' stable name at its index.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1
open LeanVM.Guest.Res (topAtoms)
open LeanVM.Protocol.Verifier (gen)

public section



end

end LeanVM.Guest.EndExec
