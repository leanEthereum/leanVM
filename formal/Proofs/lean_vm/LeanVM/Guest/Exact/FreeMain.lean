/-
  LeanVM.Guest.Exact.FreeMain

  `main`'s callees whose subtrees' computed hints are pinned, and `main`'s own body, by the kernel.
-/

module

public import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings

/-!
# `main`'s free callees

`exponent_tables`, `statement_digest`, `claim_list_digest` at each entry size, `da_verify`, `main_loop0`,
`main_loop1` and `main_loop2` pass `exactFree`, so every valid tree of one is exact on every reader: the limbs `statement_digest` hints (`pack_pair`) are
read by a `KECCAK` (`pinsPairTop`, `pinsPairLow`). `main`'s own computed hints pass `pinsAll` (`main_pinned`: its
`top_limb`, `pinsTop`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Core

@[expose] public section

theorem exponent_tables_exactFree : ExactFreeG fn_idx% «exponent_tables» :=
  exactFreeG_of (j := idx% «exponent_tables») (by decide +kernel)

theorem statement_digest_exactFree : ExactFreeG fn_idx% «statement_digest» :=
  exactFreeG_of (j := idx% «statement_digest») (by decide +kernel)

theorem claim_list_digest_exactFree : ∀ W ∈ B1.Digest.listFnsAll, ExactFreeG W.digest :=
  B1.Digest.forall_listFnsAll (exactFreeG_of (j := idx% «claim_list_digest__L5») (by decide +kernel))
    (exactFreeG_of (j := idx% «claim_list_digest__L3») (by decide +kernel))

theorem da_verify_exactFree : ExactFreeG fn_idx% «da_verify» :=
  exactFreeG_of (j := idx% «da_verify») (by decide +kernel)

theorem main_loop0_exactFree : ExactFreeG fn_idx% «main_loop0» :=
  exactFreeG_of (j := idx% «main_loop0») (by decide +kernel)

theorem main_loop1_exactFree : ExactFreeG fn_idx% «main_loop1» :=
  exactFreeG_of (j := idx% «main_loop1») (by decide +kernel)

theorem main_loop2_exactFree : ExactFreeG fn_idx% «main_loop2» :=
  exactFreeG_of (j := idx% «main_loop2») (by decide +kernel)

/-- `main`'s own computed hints pass `pinsAll`. -/
theorem main_pinned : Stmt.blockPinOk isComputed pinsAll [] (fn% «main»).body = true := by
  decide +kernel

end
end LeanVM.Guest.Memory
