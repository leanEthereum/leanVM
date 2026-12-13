/-
  Guest.Functions.VerifySub.Body

  `verify_sub`'s body is the template `vsT`, by kernel evaluation.
-/

module

public import Guest.Functions.VerifySub.Template
import Guest.Functions.Common.Find
import Guest.ValRef
import Guest.Data.ValNames.verify_sub
import Guest.KernelLit
public import Guest.Data.NameStrings
public import Guest.CoreData

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Guest.Core LeanVM.Guest.Functions

@[expose] public section

open LeanVM.Guest.KernelLit in
kernel_rfl vs_body : (fn% «verify_sub»).body = vsT

theorem vs_params : (fn% «verify_sub»).params = [.n (val% «verify_sub» "pi_0"), .n (val% «verify_sub» "pi_1"), .n (val% «verify_sub» "iv_0"), .n (val% «verify_sub» "iv_1"), .n (val% «verify_sub» "g_squares"), .n (val% «verify_sub» "defer_out")] := rfl

theorem find_vs : coreProgram.find? fn_idx% «verify_sub» = some fn% «verify_sub» :=
  coreProgram_find?_at (j := idx% «verify_sub») rfl

end
end LeanVM.Guest.Functions.VerifySub
