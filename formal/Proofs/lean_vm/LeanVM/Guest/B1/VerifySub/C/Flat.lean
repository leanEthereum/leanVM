/-
  LeanVM.Guest.B1.VerifySub.C.Flat

  `verify_sub`'s body for its completeness: kernel facts of its statements and its evaluation list.
-/

module

import LeanVM.Guest.KernelLit
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Fwd.FlatIte
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.B1.VerifySub.Template
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# `verify_sub`, flat

`vsCPre`: `verify_sub`'s statements before its final `ret []` (`vsT_splitPre`). They are flat
(`vs_cflat`: atoms, calls, `callIf`s and one fused `match` of calls, no `ite`), place three addresses
of frame runs (`vs_caddrs`), and `verify_sub` is no loop. `vsEvL`: the evaluation list (each
`assertNe` read as the product it checks); the checker accepts it from the `6` parameters
(`vs_chk'`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Tables

@[expose] public section

/-- `verify_sub`'s statements before its `ret`. -/
def vsCPre : List Stmt := vsT.dropLast

open LeanVM.Guest.KernelLit in
kernel_rfl vsT_splitPre : vsT = vsCPre ⧺ [.ret []]

theorem vs_cflat : vsCPre.all Stmt.flat = true := by decide +kernel

/-- `verify_sub`'s three `frameAddr`s: the sponge states it hands `squeeze_point_from`, `verify_bus_gkr` and
`open_stacked`, each a run of the `KECCAK` outputs it points at. -/
theorem vs_caddrs : vsCPre.filterMap Main.Stmt.addrS = [(.n v% "fs0@1~1", .n v% "ood_run"),
    (.n v% "fs0@2~4", .n v% "beta_run"), (.n v% "sumcheck_target~1", .n v% "lambda_run")] := by
  decide +kernel

theorem vs_not_loop : coreProgram.loop fn_idx% «verify_sub» = false := by decide +kernel

/-- **`verify_sub`'s evaluation list.** -/
def vsEvL : List Stmt := (flatIte vsCPre).map fixNe

end
end LeanVM.Guest.B1.VerifySub
