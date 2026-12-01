/-
  LeanVM.Guest.CoreMode.Fn.aggregate_claims.Data

  `aggregate_claims`' own routing data (`CoreMode/FnReg.lean`): the exponent bound of its count of children `n_children_g`, which `main` range checks (`CoreMode.carryExpB`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Core.Renumber
public import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«aggregate_claims»

namespace LeanVM.Guest.CoreMode.Own.aggregate_claims

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- **Its carried exponent bound**: `n_children_g = g^e`, `e < 17`, every call site passing a value its caller range
checks so (`main`). -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «aggregate_claims», param% aggregate_claims "n_children_g", 0, 17)]

end

end LeanVM.Guest.CoreMode.Own.aggregate_claims
