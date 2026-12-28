/-
  LeanVM.Guest.CoreMode.Fn.aggregate_claims.Data

  `aggregate_claims`' own routing data (`CoreMode/FnReg.lean`): the exponent bound of its count of children
  `n_children_g`, which `main` range checks against `g^32`, carried down from its callers (`CoreMode.carryExpB`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Program.AggregationNode
public import LeanVM.Core

/-!
# `aggregate_claims`: its routing data

One exponent bound, of its count of children, and the fact it gives.
-/

namespace LeanVM.Guest.CoreMode.Own.aggregate_claims

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **Its carried exponent bound**: callee, parameter, lower and upper bound, every call site passing a value its
caller range checks against `g^32` (`main`). -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «aggregate_claims», param% aggregate_claims "n_children_g", 0, 33)]

/-- **Its exponent fact**, the carried bound's upper one. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  [(fn_idx% «aggregate_claims», param% aggregate_claims "n_children_g", none, 33)]

end

end LeanVM.Guest.CoreMode.Own.aggregate_claims
