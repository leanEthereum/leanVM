/-
  Guest.Functions.Digest.MonoLasts

  The bodies of `child_claim_list_mono_last__L{k}`, `k ≤ 16`, checked by the kernel one at a time.
-/

module

public import Guest.Functions.Digest.MonoDefs
import Guest.Functions.Common.Find

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Guest.Core

@[expose] public section

theorem ml_all : ∀ k < 17, mlOk k (coreProgram.getD (idx% «child_claim_list_mono_last__L0» + k)
    default) = true := by
  intro k hk
  interval_cases k <;> decide +kernel

theorem ml_idx : ∀ k < 17, coreProgram.find? (mlNames.getD k 0) = some
    (coreProgram.getD (idx% «child_claim_list_mono_last__L0» + k) default) :=
  find_run (by decide +kernel)

end
end LeanVM.Guest.Functions.Digest
