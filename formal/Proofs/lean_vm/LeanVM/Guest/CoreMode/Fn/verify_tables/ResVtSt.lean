/-
  LeanVM.Guest.CoreMode.Fn.verify_tables.ResVtSt

  `verify_tables`' reads past its table sumcheck's last record's cursor (`vtStC`), sound at the
  honest frames: they lie inside its stream.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B2C.Defs
import LeanVM.Guest.CoreMode.Fam.FamDefs
import LeanVM.Guest.CoreMode.Fam.RefDefs

/-!
# `verify_tables`' index

`vt_idx`: `verify_tables`' stable name at its index.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1
open LeanVM.Guest.B2C (idxOf fsN cellJ)
open LeanVM.Guest.Bridge (FnAl)
open LeanVM.Guest.Res (topAtoms)
open LeanVM.Protocol.Verifier (gen)

public section

theorem vt_idx : idxOf fn_idx% «verify_tables» = some (fn_idx% «verify_tables») := by
  decide +kernel

section

variable {A : FnId → FnAl} {r : Ref} {K : Mode.Cert} {i : ℕ} {e : Bridge.Ent} {j : ℕ}

end

end

end LeanVM.Guest.EndExec
