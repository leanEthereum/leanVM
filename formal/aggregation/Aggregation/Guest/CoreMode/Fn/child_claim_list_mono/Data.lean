/-
  Aggregation.Guest.CoreMode.Fn.child_claim_list_mono.Data

  `child_claim_list_mono`'s own routing data (`CoreMode/FnReg.lean`): its frame loops.
-/

module

public meta import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.Renumber
public import Aggregation.Guest.GuestConst
import Aggregation.Guest.Data.Consts
import Aggregation.Guest.ValRef
import Aggregation.Guest.Data.ValNames.child_claim_list_mono_loop0
import Aggregation.Guest.Data.ValNames.child_claim_list_mono_loop1

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its frame loops** (`CoreMode.cmK`): their claims a frame, `CLAIM_BIG` and `CLAIM_GROUP`; claim `jj`'s entry
`[s4#1]·Π_{i ≤ jj}[gap@1 + 10i]^4`, each iteration's gap ten values on; its frame's cells `2` (the entries) and `5`
(`limit`) their first two ghost slots (`CoreMode.cmGl`). -/
def cmLoops : List (FnId × ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [(fn_idx% «child_claim_list_mono_loop0», guest_const% CLAIM_BIG,
      val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» "s4#1",
      val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» "gap@1", 10, [2, 5]),
    (fn_idx% «child_claim_list_mono_loop1», guest_const% CLAIM_GROUP,
      val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» "s4#1",
      val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» "gap@1", 10, [2, 5])]

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono
