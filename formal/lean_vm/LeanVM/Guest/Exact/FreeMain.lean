/-
  LeanVM.Guest.Exact.FreeMain

  `main`'s callees without computed hints in their subtrees, by the kernel.
-/

module

public import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings

/-!
# `main`'s free callees

`exponent_tables`, `claim_list_digest`, `da_verify`, `main_loop0` and `main_loop1` pass `exactFree`, so every
valid tree of one is exact on every reader. `statement_digest` (`pack_pair`) and `main` (`top_limb`) hint limbs pinned
only through their `KECCAK` cells: `statement_digest_exactOk` (`B1/Digest/StatementExact`), `main_exactAt`
(`B1/Main/MainExact`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

@[expose] public section

theorem exponent_tables_exactFree : ExactFreeG fn_idx% «exponent_tables» :=
  exactFreeG_of (j := idx% «exponent_tables») (by decide +kernel)

theorem claim_list_digest_exactFree : ExactFreeG fn_idx% «claim_list_digest» :=
  exactFreeG_of (j := idx% «claim_list_digest») (by decide +kernel)

theorem da_verify_exactFree : ExactFreeG fn_idx% «da_verify» :=
  exactFreeG_of (j := idx% «da_verify») (by decide +kernel)

theorem main_loop0_exactFree : ExactFreeG fn_idx% «main_loop0» :=
  exactFreeG_of (j := idx% «main_loop0») (by decide +kernel)

theorem main_loop1_exactFree : ExactFreeG fn_idx% «main_loop1» :=
  exactFreeG_of (j := idx% «main_loop1») (by decide +kernel)

end
end LeanVM.Guest.Memory
