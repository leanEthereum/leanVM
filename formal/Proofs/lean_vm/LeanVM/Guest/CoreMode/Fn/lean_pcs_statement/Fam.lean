/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_statement.Fam

  `lean_pcs_statement`'s own residual family (`CoreMode/FnReg.lean`): its read of the last lane, in the
  last strand of the lanes at `hl`, not empty.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_statement»
public import LeanVM.Guest.CoreMode.Defs
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_statement

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- **The read of the last lane**, at `hl·ksel^5·g^4`, the cell of index `e(ksel)` of the last strand of
the lanes at `hl`, whose run `[0, e(ksel) + 1)` is not empty: `g^0 < ksel·g`. -/
def laneLt : CRes :=
  .lt (.num 0) (.mono ⟨[(val% «lean_pcs_statement» "ksel", 1)], 1⟩)

/-- **The last lane's strand not empty** (`laneLt`), under any branch conditions or none. -/
def laneFam : CRes → Bool
  | .under _ r => decide (r = laneLt)
  | r => decide (r = laneLt)

/-- **Its family**: the read of the last lane (`laneFam`). -/
def fams : List (FnId × (Fn → CRes → Bool)) := [(fn_idx% «lean_pcs_statement», fun _ ↦ laneFam)]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_statement
