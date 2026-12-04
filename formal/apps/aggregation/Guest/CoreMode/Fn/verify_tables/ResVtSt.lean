/-
  Guest.CoreMode.Fn.verify_tables.ResVtSt

  `verify_tables`' reads past its table sumcheck's last record's cursor (`vtStC`), sound at the
  honest frames: they lie inside its stream.
-/

module

public import Guest.CoreMode.Fn.verify_tables.ResVt
public import Guest.Data.NameStrings

/-!
# `verify_tables`' index

`vt_idx`: `verify_tables`' stable name at its index.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions
open LeanVM.Guest.BytecodeLevel (idxOf fsN cellJ)
open LeanVM.Guest.Bridge (FnAl)
open LeanVM.Guest.Res (topAtoms)
open Common.Parameters
open Common.Parameters (gen)
open LeanVM.Prover.Exec

public section

theorem vt_idx : idxOf fn_idx% «verify_tables» = some (fn_idx% «verify_tables») := by
  decide +kernel

section

variable {A : FnId → FnAl} {r : Ref} {K : Mode.Cert} {i : ℕ} {e : Bridge.Ent} {j : ℕ}

end

end

end LeanVM.Guest.EndExec
