/-
  Guest.Count.VbgMax

  `verify_bus_gkr`'s largest bound at the deployed frame sizes, written out by the kernel (`vbgMaxV`) through the
  lookups by index: beside its words interface (`Count/Fn/verify_bus_gkr`), which the counts read first;
  `VsMax` ties the two (`vbgWordsMax_eq`).
-/

module

public import Guest.CoreRef
public import Guest.Count.Fast
public import Guest.Functions.Gkr.VbgWords
public import Guest.Functions.Gkr.GlsWords
public import Guest.KernelLit
public import Guest.Data.NameStrings

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- `verify_bus_gkr`'s largest bound, at the lookups by index. -/
kernel_lit vbgMaxV : ℕ := Functions.Tables.vbgMaxOf fsFast
  (Functions.Tables.glsKL fsFast fun p o => wSKFast (Functions.Tables.glLoopName p o) - fsFast (Functions.Tables.glLoopName p o))
  (wSKFast (fn_idx% verify_bus_gkr_loop0) - fsFast (fn_idx% verify_bus_gkr_loop0))

end
end LeanVM.Guest.Count
