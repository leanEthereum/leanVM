/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_statement.Fam

  `lean_pcs_statement`'s own residual family (`CoreMode/FnReg.lean`): its read of the last lane, a cell
  of the last strand of the lanes at `hl`.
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

/-- **The read of the last lane**: the cell `[hl]·[lane_g]` one of the run
`⟨[hl]·g^4, 5, 0, e(ksel) + 1⟩`, the last strand of the lanes at `hl`. At `k` claims `lane_g` is
`g^(5 k - 1)` and `ksel` is `g^(k - 1)`. -/
def laneSub : CRes :=
  .sub ⟨[(val% «lean_pcs_statement» "hl", 1), (val% «lean_pcs_statement» "lane_g", 1)], 0⟩
    ⟨⟨[(val% «lean_pcs_statement» "hl", 1)], 4⟩, 5, .num 0,
        .mono ⟨[(val% «lean_pcs_statement» "ksel", 1)], 1⟩⟩

/-- **The read of the last lane in the last strand** (`laneSub`), under any branch conditions or
none. -/
def laneFam : CRes → Bool
  | .under _ r => decide (r = laneSub)
  | r => decide (r = laneSub)

/-- **Its family**: the read of the last lane (`laneFam`). -/
def fams : List (FnId × (Fn → CRes → Bool)) := [(fn_idx% «lean_pcs_statement», fun _ ↦ laneFam)]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_statement
