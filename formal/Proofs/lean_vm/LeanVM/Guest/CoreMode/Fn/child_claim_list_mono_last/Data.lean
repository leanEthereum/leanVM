/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono_last.Data

  `child_claim_list_mono_last`'s own routing data (`CoreMode/FnReg.lean`): its nonzero divisor, its ghost family's
  specializations.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Core.Renumber
public import LeanVM.Guest.B1.Digest.MonoDefs
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L1»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L16»

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **Its divisor, nonzero** (`CoreMode.coreNzs`): `child_claim_list_mono_last__L0`'s parameter `entries_ptr`. -/
def nzs : List (FnId × V) :=
  [(fn_idx% «child_claim_list_mono_last__L0», .n (valf% «child_claim_list_mono_last» "entries_ptr"))]

/-- The walk's slot of a specialization with claims, read from its record (`rec[g^KECCAK_STATE]`). -/
def mlSlot0 : ℕ := val% «child_claim_list_mono_last__L1» «child_claim_list_mono_last__L16» "slot0"

/-- The first gap value of a specialization with claims (every one's, named in `L1` and `L16`). -/
def mlGap : ℕ := val% «child_claim_list_mono_last__L1» «child_claim_list_mono_last__L16»
  "gap@1"

/-- The gaps' stride: claim `i`'s gap is value `mlGap + mlStride·i`. -/
def mlStride : ℕ := val% «child_claim_list_mono_last__L16» "gap@2" - mlGap

/-- **Its ghost family's reads** (`CoreMode.mlSub`): claim `jj`'s slot
`[mlSlot0]·Π_{i ≤ jj}[mlGap + mlStride·i]·g^(SLOT_CELLS jj)`, below the exponent of `limit_g`; and its links:
its caller's parameter `0` (the entries) its one ghost slot, after its four parameters, its caller's parameter `2`
its parameter `limit_g`. -/
def mlShape : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  (mlSlot0, mlGap, mlStride, valf% «child_claim_list_mono_last» "limit_g",
    [(0, 4, 0), (2, valf% «child_claim_list_mono_last» "limit_g", 0)])

/-- **Its ghost family's specializations** (`CoreMode.mlK`): `child_claim_list_mono_last__L{k}`, `1 ≤ k < 17`, at
`k` of `mlNames`. -/
def mlLoops : List (FnId × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (List.range 16).map (fun j ↦ (B1.Digest.mlNames.getD (j + 1) 0, j + 1, mlShape))

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last
