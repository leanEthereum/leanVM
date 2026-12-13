/-
  Guest.Functions.Main.MainNoWit

  `main`'s callees with no witness hint in their subtree, `exponent_tables` and `statement_digest`, by the kernel.
-/

module

import Guest.Functions.Common.NoWitMute
public import Guest.CoreRef
public import Guest.Data.NameStrings
public import Guest.Memory.NoWitness

/-!
# `main`'s callees without witness hints

`exponent_tables_noWit`, `statement_digest_noWit`: `NoWitG` of each, so each valid tree of them pops `[]`.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Guest.Memory

@[expose] public section

theorem exponent_tables_noWit : NoWitG fn_idx% «exponent_tables» :=
  noWitG_of_callee (j := idx% «main») (by decide +kernel)

theorem statement_digest_noWit : NoWitG fn_idx% «statement_digest» :=
  noWitG_of_callee (j := idx% «main») (by decide +kernel)

end
end LeanVM.Guest.Functions.Main
