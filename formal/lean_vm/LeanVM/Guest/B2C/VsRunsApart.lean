/-
  LeanVM.Guest.B2C.VsRunsApart

  The deployed certificate places `verify_sub`'s three frame runs apart (`VerifySub.VsRunsApart cert`).
-/

module

public import LeanVM.Guest.B2C.Defs
public import LeanVM.Guest.B1.VerifySub.CompleteA

/-!
# `verify_sub`'s frame runs, apart

The certificate's cells of `.n 302`, `.n 589` and `.n 1471`, read off the deployed data by the kernel. A module of
its own, so the placed proofs never import the certificates.
-/

namespace LeanVM.Guest.B2C

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **The deployed certificate places `verify_sub`'s three runs of thirteen cells apart.** -/
theorem vsRunsApart : B1.VerifySub.VsRunsApart cert := by
  unfold B1.VerifySub.VsRunsApart
  decide +kernel

end
end LeanVM.Guest.B2C
