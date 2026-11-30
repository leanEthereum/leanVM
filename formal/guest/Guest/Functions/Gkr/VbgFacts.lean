/-
  Guest.Functions.Gkr.VbgFacts

  `verify_bus_gkr`'s kernel facts: its callees pure, its range check's reads, its body flat, without
  addresses or loops, its `ite`s and calls as `vbgFlat` (`VbgBuf`) asks, beside its completeness.
-/

module

public import Guest.Functions.Gkr.VbgOdd
public import Guest.Functions.Gkr.GlCLayers
public import Guest.Functions.Tables.FlatLift
public import Guest.Functions.ForwardEval.PureIn
import Guest.ValRef
import Guest.Data.ValNames.«verify_bus_gkr»
public import Guest.Data.NameStrings

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

/-! ## Kernel facts -/

/-- `verify_bus_gkr`'s callees, directly or not. -/
def vbgKidS : List FnId :=
  [glcLsN 0, glcLsN 1, glcLsLN 0, glcLsLN 1] ++
    ((List.range 4).flatMap fun r ↦ [glcLastN r 0, glcLastN r 1]) ++
    ((List.range 4).flatMap fun p ↦ [glName p 0, glName p 1, glLoopName p 0, glLoopName p 1]) ++
    [fn_idx% «verify_bus_gkr_loop0»]

theorem vbg_kids_pure : coreProgram.PureIn vbgKidS := pureIn_of_pureInB (by decide +kernel)

/-- The range check's reads. -/
def vbgAux (i : ℕ) : Bool := i == val% «verify_bus_gkr» "s3#2" || i == val% «verify_bus_gkr» "s3#3"

theorem vbg_aux : ∀ i ∈ auxIdx vbgEvL, vbgAux i = true :=
  List.all_eq_true.mp (show (auxIdx vbgEvL).all vbgAux = true by decide +kernel)

theorem vbg_dead : vbgEvL.all (deadS vbgAux) = true := by decide +kernel

theorem vbg_flat : vbgPre.all Stmt.flat = true := by decide +kernel

theorem vbg_addrs : vbgPre.filterMap Main.Stmt.addrS = [] := by decide +kernel

theorem vbg_not_loop : coreProgram.loop fn_idx% «verify_bus_gkr» = false := by decide +kernel

theorem vbg_iteOk : vbgPre.all iteOk = true := by decide +kernel

theorem vbg_callOk : vbgPre.all (callOk vbgKidS) = true := by decide +kernel

end
end LeanVM.Guest.Functions.Tables
