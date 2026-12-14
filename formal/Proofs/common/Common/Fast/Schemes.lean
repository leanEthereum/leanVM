import Fast.Copy
import Common.Fast.Arith
import Fast.Keccak
import Spec.LeanXmss
import Spec.LeanSphincs

/-!
# The signature schemes, compiled with the fast forms

The signature schemes' verifiers (`Spec/HashSignatures.lean`, `Spec/LeanXmss.lean`,
`Spec/LeanSphincs.lean`) are compiled with `K`'s bit-by-bit product and the round written as loops.
Here every definition of theirs that reaches one of those and has no copy yet (the fields' and
Keccak's are `Fast.FieldCopy`'s) is copied (`Copy.lean`), callee-first, and compiles with the fast
forms (`Field.lean`, `Keccak.lean`) and `E`'s product on machine words (`Arith.lean`): an executable that
imports this module runs the copies.
-/

fast_copy_modules_complete Spec
