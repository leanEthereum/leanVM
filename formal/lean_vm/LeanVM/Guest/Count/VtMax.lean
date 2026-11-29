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
public import LeanVM.Guest.KernelLit

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- `verify_tables`' largest bound, at the search tree's lookups. -/
kernel_lit vtMaxV : ℕ := B1.Tables.vtMaxOf fsFast wSBFast
  (fsFast "shared_selector_tables" + (fsFast (name% shared_selector_tables_loop0) +
    15 * (wSKFast (name% shared_selector_tables_loop0) - fsFast (name% shared_selector_tables_loop0))) +
    max (max (wSBFast "sel_partial_nibble__L0") (wSBFast "sel_partial_nibble__L1"))
      (max (wSBFast "sel_partial_nibble__L2") (wSBFast "sel_partial_nibble__L3")))
  (wSKFast (name% verify_tables_loop0) - fsFast (name% verify_tables_loop0))

end
end LeanVM.Guest.Count
