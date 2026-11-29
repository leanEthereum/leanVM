/-
  Aggregation.Guest.B1.Sig.SphincsData

  `verify_sig_lean_sphincs` in the guest's core IR is the template `sBody`.
-/

module

public import Aggregation.Guest.Pack.verify_sig_lean_sphincs.Core
public import Aggregation.Guest.B1.Sig.SphincsT
import Aggregation.Guest.KernelLit

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **`verify_sig_lean_sphincs`'s body is the template** (`kernel_rfl`). -/
kernel_rfl sBody_eq : (Fn.«verify_sig_lean_sphincs».core).body = sBody

end
end LeanVM.Guest.B1.Sig
