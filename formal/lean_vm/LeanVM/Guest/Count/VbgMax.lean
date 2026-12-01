/-
  LeanVM.Guest.Count.VbgMax

  `verify_bus_gkr`'s largest bound at the deployed frame sizes, written out by the kernel (`vbgMaxV`) through the
  lookups by index: beside its words interface (`Count/Fn/verify_bus_gkr`), which the counts read first;
  `VsMax` ties the two (`vbgWordsMax_eq`).
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Count.Fast
public import LeanVM.Guest.B1.Gkr.VbgWords
public import LeanVM.Guest.B1.Gkr.GlsWords
public import LeanVM.Compiler.KernelLit
public import LeanVM.Guest.Data.NameStrings

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- `verify_bus_gkr`'s largest bound, at the lookups by index. -/
kernel_lit vbgMaxV : ℕ := B1.Tables.vbgMaxOf fsFast
  (B1.Tables.glsKL fsFast fun p o => wSKFast (B1.Tables.glLoopName p o) - fsFast (B1.Tables.glLoopName p o))
  (wSKFast (fn_idx% verify_bus_gkr_loop0) - fsFast (fn_idx% verify_bus_gkr_loop0))

end
end LeanVM.Guest.Count
