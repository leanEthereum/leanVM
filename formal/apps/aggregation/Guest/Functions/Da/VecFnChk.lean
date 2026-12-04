/-
  Guest.Functions.Da.VecFnChk

  `da_vector`'s body, checked by kernel evaluation.
-/

module

public import Guest.Functions.Da.VecFn

namespace LeanVM.Guest.Functions.Da

@[expose] public section

set_option maxRecDepth 100000 in
theorem vec_ok : vecOk = true := by decide +kernel

end
end LeanVM.Guest.Functions.Da
