import Spec.Prover.Prove
import Spec.Prover.Witness
import Spec.Verifier.RingSwitch
import Fast.FieldCopy
import Fast.Copy

/-!
# The specification's prover and verifier, compiled with the fast forms

Every definition of `Spec/Prover` and `Spec/Verifier` that reaches a fast form is copied here once
(`Fast/Copy.lean`), so the models' checks share one copy: a check imports this module and copies
only its own model's modules, whose copies call these.
-/

fast_copy_modules_complete Spec.Prover Spec.Verifier
