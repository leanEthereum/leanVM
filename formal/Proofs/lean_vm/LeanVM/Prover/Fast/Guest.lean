import LeanVM.Prover.Fast.Prover
import Spec.Guest.Prover
import Security.GuestCompleteness

/-!
# The guest's statement and prover, compiled with the fast forms

The definitions of the guest's statement, batching and witness generation (`Spec/Guest/Node.lean`,
`Spec/Guest/Batching.lean`, `Spec/Guest/Prover.lean`, LeanDA's, `Spec/Schemes/LeanDa.lean`, and
theirs in `Security/`) that reach a fast form or a copy, copied (`Copy.lean`), callee-first, after
the prover's (`Prover.lean`): `guest-run --prove` calls `guestProve` and runs its copy.
-/

fast_copy_modules_complete Spec Security
