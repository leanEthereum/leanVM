/-
  Guest.Functions.VerifySub.Completeness.Flat

  `verify_sub`'s body for its completeness: kernel facts of its statements and its evaluation list.
-/

module

import Guest.KernelLit
import Guest.StmtsAppend
public import Guest.Data.NameStrings
public import Guest.Functions.ForwardEval.FlatIte
public import Guest.Functions.Tables.FlatAt
public import Guest.Functions.VerifySub.Template

/-!
# `verify_sub`, flat

`vsCPre`: `verify_sub`'s statements before its final `ret []` (`vsT_splitPre`). They are flat
(`vs_cflat`: atoms, calls, `callIf`s and one fused `match` of calls, no `ite`), place three addresses
of frame runs (`vs_caddrs`), and `verify_sub` is no loop. `vsEvL`: the evaluation list (each
`assertNe` read as the product it checks); the checker accepts it from the `6` parameters
(`vs_chk'`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Functions.ForwardEval LeanVM.Guest.Functions.Tables

@[expose] public section

/-- `verify_sub`'s statements before its `ret`. -/
def vsCPre : List Stmt := vsT.dropLast

open LeanVM.Guest.KernelLit in
kernel_rfl vsT_splitPre : vsT = vsCPre ⧺ [.ret []]

theorem vs_cflat : vsCPre.all Stmt.flat = true := by decide +kernel

/-- `verify_sub`'s three `frameAddr`s: the sponge states it hands `squeeze_point_from`, `verify_bus_gkr` and
`open_stacked`, each a run of the `KECCAK` outputs it points at. -/
theorem vs_caddrs : vsCPre.filterMap Main.Stmt.addrS = [(.n 370, .n 302), (.n 602, .n 589), (.n 2043, .n 1471)] := by
  decide +kernel

theorem vs_not_loop : coreProgram.loop fn_idx% «verify_sub» = false := by decide +kernel

/-- **`verify_sub`'s evaluation list.** -/
def vsEvL : List Stmt := (flatIte vsCPre).map fixNe

end
end LeanVM.Guest.Functions.VerifySub
