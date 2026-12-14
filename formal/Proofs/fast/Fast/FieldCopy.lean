module

public import Spec.Field
public import Fast.Field
public import Fast.Keccak
import Fast.Copy

/-!
# The fields and Keccak-256, compiled with the fast forms

The statement's fields (`Spec/Field.lean`) are compiled with `K`'s bit-by-bit product, and an
instance's code is inlined where it is used: `x * y` in `K` or `E` compiles to the statement's code
wherever it is written. Here every definition of `Spec/Field.lean` and `Spec/Keccak.lean` that
reaches a fast form (`Field.lean`, `Keccak.lean`) is copied (`Copy.lean`), the instances among them,
so a module that computes in the fields imports this one.
-/

@[expose] public section

fast_copy_modules_complete Spec.Field Spec.FieldK Spec.Keccak
