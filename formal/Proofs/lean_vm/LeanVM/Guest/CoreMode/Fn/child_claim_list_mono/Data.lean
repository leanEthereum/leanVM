/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Data

  `child_claim_list_mono`'s own routing data (`CoreMode/FnReg.lean`): its frame loops, at each entry
  size.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono__L5_loop0»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono__L5_loop1»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono__L3_loop0»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono__L3_loop1»
public import LeanVM.Guest.Core

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- The frame loops' entry value: the record's table entry (`rec[g^(KECCAK_STATE + 1)]`), at every
entry size. -/
def cmEnt : ℕ := val% «child_claim_list_mono__L5_loop0» «child_claim_list_mono__L5_loop1»
  «child_claim_list_mono__L3_loop0» «child_claim_list_mono__L3_loop1» "s1.i7:mono_frame.s1#1"

/-- The frame loops' first gap value, at every entry size. -/
def cmGap : ℕ := val% «child_claim_list_mono__L5_loop0» «child_claim_list_mono__L5_loop1»
  «child_claim_list_mono__L3_loop0» «child_claim_list_mono__L3_loop1» "gap@1"

/-- The gaps' stride at `CLAIM_CELLS` cells an entry: entry `i`'s gap is value
`cmGap + cmStride5·i`. -/
def cmStride5 : ℕ :=
    val% «child_claim_list_mono__L5_loop0» «child_claim_list_mono__L5_loop1» "gap@2" - cmGap

/-- The gaps' stride at `PCS_CELLS` cells an entry. -/
def cmStride3 : ℕ :=
    val% «child_claim_list_mono__L3_loop0» «child_claim_list_mono__L3_loop1» "gap@2" - cmGap

/-- The gaps' stride at `nc` cells an entry, a compiled size. -/
def cmStride (nc : ℕ) : ℕ := bif nc == guest_const% PCS_CELLS then cmStride3 else cmStride5

/-- **Its frame loops** (`CoreMode.cmK`): at each entry size, the big frames' loop (`CLAIM_BIG`
entries a frame) and the groups' (`CLAIM_GROUP`), with the entry's cells `C`; entry `jj`'s cells
from `[cmEnt]·Π_{i ≤ jj}[cmGap + stride·i]^C`; its frame's cells `2` (the entries) and `5` (`limit`)
their first two ghost slots (`CoreMode.cmGl`). -/
def cmLoops : List (FnId × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [(fn_idx% «child_claim_list_mono__L5_loop0», guest_const% CLAIM_BIG,
      guest_const% CLAIM_CELLS, cmEnt, cmGap,
      cmStride5, [2, 5]),
    (fn_idx% «child_claim_list_mono__L5_loop1», guest_const% CLAIM_GROUP,
        guest_const% CLAIM_CELLS, cmEnt, cmGap,
      cmStride5, [2, 5]),
    (fn_idx% «child_claim_list_mono__L3_loop0», guest_const% CLAIM_BIG,
        guest_const% PCS_CELLS, cmEnt, cmGap,
      cmStride3, [2, 5]),
    (fn_idx% «child_claim_list_mono__L3_loop1», guest_const% CLAIM_GROUP,
        guest_const% PCS_CELLS, cmEnt, cmGap,
      cmStride3, [2, 5])]

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono
