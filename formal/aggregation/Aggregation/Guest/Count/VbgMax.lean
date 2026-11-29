/-
  Aggregation.Guest.Count.VbgMax

  `verify_bus_gkr`'s largest bound at the deployed frame sizes, written out by the kernel (`vbgMaxV`) through the
  lookups by index: beside its words interface (`Count/Fn/verify_bus_gkr`), which the counts read first;
  `VsMax` ties the two (`vbgWordsMax_eq`).
-/

module

public import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Count.Fast
public import Aggregation.Guest.B1.Gkr.VbgWords
public import Aggregation.Guest.B1.Gkr.GlsWords
public import Aggregation.Guest.KernelLit
public import Aggregation.Guest.Data.NameStrings

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- `verify_bus_gkr`'s largest bound, at the lookups by index. -/
kernel_lit vbgMaxV : ℕ := B1.Tables.vbgMaxOf fsFast
  (B1.Tables.glsKL fsFast fun p o => wSKFast (B1.Tables.glLoopName p o) - fsFast (B1.Tables.glLoopName p o))
  (wSKFast (fn_idx% verify_bus_gkr_loop0) - fsFast (fn_idx% verify_bus_gkr_loop0))

end
end LeanVM.Guest.Count
