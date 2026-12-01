/-
  LeanVM.Guest.Count.VtMax

  `verify_tables`' largest bound at the deployed frame sizes, written out by the kernel (`vtMaxV`) through the search
  tree's lookups: beside its words and weights interface (`Count/Fn/verify_tables`), which the counts read first;
  `VsMax` ties the two (`vtWordsMax_eq`).
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Count.Fast
public import LeanVM.Guest.B1.Tables.VtWords
public import LeanVM.Compiler.KernelLit
public import LeanVM.Guest.Data.NameStrings

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- `verify_tables`' largest bound, at the lookups by index. -/
kernel_lit vtMaxV : ℕ := B1.Tables.vtMaxOf fsFast wSBFast
  (fsFast fn_idx% «shared_selector_tables» + (fsFast (fn_idx% shared_selector_tables_loop0) +
    15 * (wSKFast (fn_idx% shared_selector_tables_loop0) - fsFast (fn_idx% shared_selector_tables_loop0))) +
    max (max (wSBFast fn_idx% «sel_partial_nibble__L0») (wSBFast fn_idx% «sel_partial_nibble__L1»))
      (max (wSBFast fn_idx% «sel_partial_nibble__L2») (wSBFast fn_idx% «sel_partial_nibble__L3»)))
  (wSKFast (fn_idx% verify_tables_loop0) - fsFast (fn_idx% verify_tables_loop0))

end
end LeanVM.Guest.Count
