import LeanVM.Prover.Fast.Prover
import Spec.LeanVmGuestProver
import Security.LeanVmGuestCompleteness

/-!
# The guest's statement and prover, compiled with the fast forms

The definitions of the guest's statement, batching and witness generation (`Spec/LeanVmGuest.lean`,
`Spec/LeanVmGuestBatching.lean`, `Spec/LeanVmGuestProver.lean`, LeanDA's, `Spec/LeanDa.lean`, and
theirs in `Security/`) that reach a fast form or a copy, copied (`Copy.lean`), callee-first, after
the prover's (`Prover.lean`): `guest-run --prove` calls `guestProve` and runs its copy.
-/

fast_copy_modules_complete Spec Security
