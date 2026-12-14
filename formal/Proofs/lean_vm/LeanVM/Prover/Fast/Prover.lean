import LeanVM.Prover.Fast.Verifier
import Spec.Prover.Prove
import Spec.Prover.Execute

/-!
# The statement's prover, compiled with `E`'s word-level arithmetic

The prover's and the executor's definitions (`Spec/Prover/`) that multiply in `E`, reach a fast form, or call one
that does, copied (`Copy.lean`), callee-first, after the verifier's (`Verifier.lean`).

`leanvm-prove` imports this module: its call of `LeanVM.Prover.prove` compiles as
`LeanVM.Prover.prove.fast`, which is `prove` (`prove.fast_eq`, by `rfl`).
-/

fast_copy_modules_complete Spec Security
