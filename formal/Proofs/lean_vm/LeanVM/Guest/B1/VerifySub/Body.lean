/-
  LeanVM.Guest.B1.VerifySub.Body

  `verify_sub`'s body is the template `vsT`, by kernel evaluation.
-/

module

public import LeanVM.Guest.B1.VerifySub.Template
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
import LeanVM.Guest.KernelLit
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Core LeanVM.Guest.B1

@[expose] public section

open LeanVM.Guest.KernelLit in
kernel_rfl vs_body : (fn% «verify_sub»).body = vsT

theorem vs_params : (fn% «verify_sub»).params = [.n v% "pi_0", .n v% "pi_1", .n v% "iv_0", .n v% "iv_1",
    .n v% "g_squares", .n v% "defer_out"] := rfl

theorem find_vs : coreProgram.find? fn_idx% «verify_sub» = some fn% «verify_sub» :=
  coreProgram_find?_at (j := idx% «verify_sub») rfl

end
end LeanVM.Guest.B1.VerifySub
