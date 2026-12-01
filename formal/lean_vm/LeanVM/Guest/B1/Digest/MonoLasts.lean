/-
  LeanVM.Guest.B1.Digest.MonoLasts

  The bodies of `child_claim_list_mono_last__L{k}`, `k ≤ 16`, checked by the kernel one at a time.
-/

module

public import LeanVM.Guest.B1.Digest.MonoDefs
import LeanVM.Guest.B1.Common.Find

-- The linter whnfs the type of every binder, which unfolds the big statements here.
set_option linter.constructorNameAsVariable false

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest.Core

@[expose] public section

theorem ml_all : ∀ k < 17, mlOk k (coreProgram.getD (idx% «child_claim_list_mono_last__L0» + k)
    default) = true := by
  have h : (List.range 17).all (fun k => mlOkK k (coreProgram.getD (idx% «child_claim_list_mono_last__L0» + k)
      default)) = true := by decide +kernel
  intro k hk
  rw [mlOk_eq]
  exact List.all_eq_true.mp h k (List.mem_range.mpr hk)

theorem ml_idx : ∀ k < 17, coreProgram.find? (mlNames.getD k 0) = some
    (coreProgram.getD (idx% «child_claim_list_mono_last__L0» + k) default) :=
  find_run (by decide +kernel)

end
end LeanVM.Guest.B1.Digest
