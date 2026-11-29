/-
  Aggregation.Guest.CoreMode.Fn.da_verify.Fam

  `da_verify`'s own residual families (`CoreMode/FnReg.lean`): its blob count and gap.
-/

module

public import Aggregation.Guest.CoreMode.CoreRes
public meta import Aggregation.Guest.CoreRef
public import Aggregation.Guest.GuestConst
import Aggregation.Guest.Data.Consts
import Aggregation.Guest.ValRef
import Aggregation.Guest.Data.ValNames.«da_verify»
public import Aggregation.Guest.Data.NameStrings

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **`da_verify`'s blob count and gap** (`EndExec.daV_inst`): its value `n_blob_g`, the blob count `g^n`, below `m`,
`DA_MAX_ROWS < m`, and its value `gap_g`, the gap, below `m`, `DA_MAX_ROWS ≤ m`, under branch conditions
(`EndExec.daVerifyGap_inst`). -/
def daVerifyGap (fn : Fn) : CRes → Bool
  | .lt a (.num m) => decide (m < capE) && fn.id == fn_idx% «da_verify» &&
      ((decide (a = .val (val% «da_verify» "n_blob_g")) && decide (guest_const% DA_MAX_ROWS < m)) ||
        (decide (a = .val (val% «da_verify» "gap_g")) && decide (guest_const% DA_MAX_ROWS ≤ m)))
  | .under _ r => daVerifyGap fn r
  | _ => false

end

end LeanVM.Guest.CoreMode

namespace LeanVM.Guest.CoreMode.Own.da_verify

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its family** (`daVerifyGap`). -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) := [(fn_idx% «da_verify», daVerifyGap)]

end

end LeanVM.Guest.CoreMode.Own.da_verify
