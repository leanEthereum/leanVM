import Fast.Copy
import Common.Fast.Arith
import Fast.Keccak
import Security.LeanXmss
import Security.LeanSphincs

/-!
# The fields and the signature schemes, compiled with the fast forms

The statement's fields (`Spec/Field.lean`), Keccak-256 and the signature schemes
(`Spec/HashSignatures.lean`, `Spec/LeanXmss.lean`, `Spec/LeanSphincs.lean` and their games'
definitions in `Security/`) are compiled with `K`'s bit-by-bit product and the round written as
loops. Here every definition of theirs that reaches one of those is copied (`Copy.lean`),
callee-first, and compiles with the fast forms (`Field.lean`, `Keccak.lean`): an executable that
imports this module runs the copies.
-/

fast_copy_modules_complete Spec Security
