/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Data

  `child_claim_list_mono`'s own routing data (`CoreMode/FnReg.lean`): its frame loops.
-/

module

public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Program.AggregationNode
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.CmReads
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono_loop0
import LeanVM.Guest.Data.ValNames.child_claim_list_mono_loop1
public import LeanVM.Core

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- The frame loops' slot value: the walk's slot in the record (`rec[g^KECCAK_STATE]`). -/
def cmSlot : ℕ := val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» "slot0"

/-- The frame loops' first gap value. -/
def cmGap : ℕ := val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» "gap@1"

/-- The gaps' stride: claim `i`'s gap is value `cmGap + cmStride·i`. -/
def cmStride : ℕ := val% «child_claim_list_mono_loop0» «child_claim_list_mono_loop1» "gap@2" - cmGap

/-- **Its frame loops** (`CoreMode.cmK`): the big frames' loop (`CLAIM_BIG` claims a frame) and the groups'
(`CLAIM_GROUP`); claim `jj`'s slot `[cmSlot]·Π_{i ≤ jj}[cmGap + cmStride·i]·g^(SLOT_CELLS jj)`;
its frame's cells `2` (the entries) and `4` (`limit`) their two ghost slots. -/
def cmLoops : List (FnId × CmReads × List ℕ) :=
  [(fn_idx% «child_claim_list_mono_loop0», .walk (guest_const% CLAIM_BIG) cmSlot cmGap cmStride, [2, 4]),
    (fn_idx% «child_claim_list_mono_loop1», .walk (guest_const% CLAIM_GROUP) cmSlot cmGap cmStride, [2, 4])]

/-- **Its count of slots' exponent bound**, carried from `main`'s product of two addresses. -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «child_claim_list_mono», param% child_claim_list_mono "limit_g", 0, 8589934592)]

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono
