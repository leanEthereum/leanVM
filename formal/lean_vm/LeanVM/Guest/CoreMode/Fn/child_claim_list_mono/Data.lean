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
import LeanVM.Guest.Data.ValNames.child_claim_list_mono_loop2
public import LeanVM.Guest.Core

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- The frame loops' entry value: the record's table entry (`s2#1`). -/
def cmEnt : ℕ := val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» «child_claim_list_mono_loop2» "s2#1"

/-- The frame loops' first gap value. -/
def cmGap : ℕ := val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» «child_claim_list_mono_loop2»
  "s2.i2:mono_frame.s1.i0:child_claims_mono.s0.u0.s0#0"

/-- **Its frame loops** (`CoreMode.cmK`): the big frames' loop (`CLAIM_BIG` claims a frame) and the groups' two
(`CLAIM_GROUP`); claim `jj`'s entry `[cmEnt]·Π_{i ≤ jj}[cmGap + 7i]^CLAIM_CELLS`, each iteration's gap seven values on;
its frame's cells `2` (the entries) and `5` (`limit`) their first two ghost slots (`CoreMode.cmGl`). -/
def cmLoops : List (FnId × ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [(fn_idx% «child_claim_list_mono_loop1», guest_const% CLAIM_BIG, cmEnt, cmGap, 7, [2, 5]),
    (fn_idx% «child_claim_list_mono_loop0», guest_const% CLAIM_GROUP, cmEnt, cmGap, 7, [2, 5]),
    (fn_idx% «child_claim_list_mono_loop2», guest_const% CLAIM_GROUP, cmEnt, cmGap, 7, [2, 5])]

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono
