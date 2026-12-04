/-
  Guest.Functions.Sig.SphincsData

  `verify_sig_lean_sphincs` in the guest's core IR is the template `sBody`.
-/

module

public import Guest.Pack.verify_sig_lean_sphincs.Core
public import Guest.Functions.Sig.SphincsT
import Guest.KernelLit

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **`verify_sig_lean_sphincs`'s body is the template** (`kernel_rfl`). -/
kernel_rfl sBody_eq : (Fn.«verify_sig_lean_sphincs».core).body = sBody

end
end LeanVM.Guest.Functions.Sig
