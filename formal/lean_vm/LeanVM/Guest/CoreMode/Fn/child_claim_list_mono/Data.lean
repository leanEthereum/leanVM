/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Data

  `child_claim_list_mono`'s own routing data (`CoreMode/FnReg.lean`): its frame loops.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono_loop0
import LeanVM.Guest.Data.ValNames.child_claim_list_mono_loop1
public import LeanVM.Guest.Core

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- The frame loops' entry value: the record's table entry (`rec[g^(KECCAK_STATE + 1)]`). -/
def cmEnt : ℕ := val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» "s1.i7:mono_frame.s1#1"

/-- The frame loops' first gap value. -/
def cmGap : ℕ := val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» "gap@1"

/-- The gaps' stride: claim `i`'s gap is value `cmGap + cmStride·i`. -/
def cmStride : ℕ := val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» "gap@2" - cmGap

/-- **Its frame loops** (`CoreMode.cmK`): the big frames' loop (`CLAIM_BIG` claims a frame) and the groups'
(`CLAIM_GROUP`); claim `jj`'s entry `[cmEnt]·Π_{i ≤ jj}[cmGap + cmStride·i]^CLAIM_CELLS`;
its frame's cells `2` (the entries) and `5` (`limit`) their first two ghost slots (`CoreMode.cmGl`). -/
def cmLoops : List (FnId × ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [(fn_idx% «child_claim_list_mono_loop0», guest_const% CLAIM_BIG, cmEnt, cmGap, cmStride, [2, 5]),
    (fn_idx% «child_claim_list_mono_loop1», guest_const% CLAIM_GROUP, cmEnt, cmGap, cmStride, [2, 5])]

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono
