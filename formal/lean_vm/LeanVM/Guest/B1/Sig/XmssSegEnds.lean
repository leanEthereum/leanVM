/-
  LeanVM.Guest.B1.Sig.XmssSegEnds

  The end and the root of leanXMSS's check in `main_loop2`, evaluated.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop2»

/-!
# The check's end

`xPath_snd`: the check ends at `xEnd` with its root at `xRoot` (by kernel evaluation). The two are
named once, in `XmssSegT.lean`, so a renumbering of `main_loop2` changes their values there and
nothing that cites them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

theorem xPath_snd : (xPath (val% «main_loop2» "rho")).2 = (xEnd, .n xRoot) := by decide +kernel

end
end LeanVM.Guest.B1.Sig
