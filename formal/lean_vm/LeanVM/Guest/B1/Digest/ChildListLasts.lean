/-
  LeanVM.Guest.B1.Digest.ChildListLasts

  The bodies of `child_claim_list_last__L{k}`, `k ≤ 16`, checked in one kernel evaluation.
-/

module

public import LeanVM.Guest.B1.Digest.ChildListDefs

-- The linter whnfs the type of every binder, which unfolds the big statements here.
set_option linter.constructorNameAsVariable false

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest.Core

@[expose] public section

theorem ccl_all : ∀ k < 17, cclOk k (coreProgram.getD (idx% «child_claim_list_last__L0» + k)
    default) = true := by
  have h : (List.range 17).all (fun k => cclOkK k (coreProgram.getD (idx% «child_claim_list_last__L0» + k)
      default)) = true := by decide +kernel
  intro k hk
  rw [cclOk_eq]
  exact List.all_eq_true.mp h k (List.mem_range.mpr hk)

end
end LeanVM.Guest.B1.Digest
