/-
  LeanVM.Guest.CoreMode.Fn.check_opening_terminal.Data

  `check_opening_terminal`'s own routing data (`CoreMode/FnReg.lean`): its exponent and dimension
  facts, which `verify_sub` hands it (`Res.TermFront`), and its caller.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.B1.Tables.InterfaceP
public import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Program.InnerProofVerification
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts

namespace LeanVM.Guest.Res

open LeanVM.Core LeanVM.Guest LeanVM.Guest.B1

@[expose] public section

/-- The pooled claims' `kappa_base` sources and adjustments, bus claims first. -/
def claimPairs : List (ℕ × ℕ) :=
  (List.range Tables.nPooled).map fun j ↦ (Tables.claimKappaSrc.getD j 0, Tables.claimKappaAdj j)

/-- The bus claims' pairs: their points prefixes of the bus point. -/
def busPairs : List (ℕ × ℕ) := claimPairs.take Tables.nBusClaims

/-- The tables' claims' pairs: their points prefixes of the tables' point. -/
def tabPairs : List (ℕ × ℕ) := claimPairs.drop Tables.nBusClaims

end

end LeanVM.Guest.Res

namespace LeanVM.Guest.CoreMode.Own.check_opening_terminal

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **Its exponent facts from what `verify_sub` hands it**: `tau_keccak_g`, `kappa_base`'s words
(`[1, g^log_mem, g^τ_0, …]`) and `gmv = g^sl`, `sl ≤ 30` (`Res.TermFront`). -/
def frontFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  [(fn_idx% «check_opening_terminal», param% check_opening_terminal "tau_keccak_g", none, 31),
    (fn_idx% «check_opening_terminal», param% check_opening_terminal "kappa_base", some 0, 1)] ++
  ((List.range (guest_const% N_TABLES + 1)).map fun k ↦
    (fn_idx% «check_opening_terminal», param% check_opening_terminal "kappa_base", some (k + 1), 31)) ++
  [(fn_idx% «check_opening_terminal», param% check_opening_terminal "gmv", none, 31)]

/-- **Its carried exponent bound**: callee, parameter, lower and upper bound, every call site passing a value its
caller range checks against `g^30` (`verify_sub`). -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «check_opening_terminal», param% check_opening_terminal "g_log_mem", 0, 31)]

/-- **Its exponent facts**: those from `verify_sub`'s front, and the carried bound's upper one. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  frontFacts ++ [(fn_idx% «check_opening_terminal», param% check_opening_terminal "g_log_mem", none, 31)]

/-- **Its dimension facts**: the pooled claims' `kappa_base` sources and adjustments, the bus's against `g_bus_mu`, the
tables' against `g_zc_n` (`Res.busPairs`, `Res.tabPairs`). -/
def dimFacts : List (FnId × ℕ × ℕ × List (ℕ × ℕ)) :=
  [(fn_idx% «check_opening_terminal», param% check_opening_terminal "kappa_base",
      param% check_opening_terminal "g_bus_mu", Res.busPairs),
    (fn_idx% «check_opening_terminal», param% check_opening_terminal "kappa_base",
      param% check_opening_terminal "g_zc_n", Res.tabPairs)]

/-- **Its caller** (`Res.callersG`): `verify_sub`. -/
def stCallers : List (FnId × FnId) := [(fn_idx% «check_opening_terminal», fn_idx% «verify_sub»)]

end

end LeanVM.Guest.CoreMode.Own.check_opening_terminal
