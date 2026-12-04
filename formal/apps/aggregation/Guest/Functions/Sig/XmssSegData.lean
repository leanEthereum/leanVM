/-
  Guest.Functions.Sig.XmssSegData

  `main_loop2` (`Fn.«main_loop2».core`) in the guest's core IR is `l2Pre`, the leanXMSS check
  `xSeg`, then `l2Post`.
-/

module

public import Guest.Pack.main_loop2.Core
public import Guest.Functions.Sig.XmssSegT
import Guest.KernelLit

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **`main_loop2`'s body**: the check `xSeg` between `l2Pre` and `l2Post` (`kernel_rfl`). -/
kernel_rfl loop2_split : (Fn.«main_loop2».core).body = l2Pre ++ (xSeg ++ l2Post)

end
end LeanVM.Guest.Functions.Sig
