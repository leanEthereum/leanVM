/-
  LeanVM.Guest.B1.Sig.XmssNbDefs

  The first value past `verify_lean_xmss` in `main_loop2`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
public import LeanVM.Guest.B1.Sig.Frame
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2

namespace LeanVM.Guest.B1.Sig

@[expose] public section

/-- The first value past the check: the counter's step. -/
def xEndV : ℕ := val% «main_loop2» "s5#0"

end
end LeanVM.Guest.B1.Sig
