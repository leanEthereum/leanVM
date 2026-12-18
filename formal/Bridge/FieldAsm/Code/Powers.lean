module

meta import Bridge.FieldAsm.IngestWords

/-!
# The `K` inverse's tables

The words of `crates/field/powers.bin`, which `crates/field` reads with `include_bytes!` into `POWERS`.
-/

namespace FieldAsm.Code

@[expose] public section

/-- The three tables of the `K` inverse, 256 words each, in `powers.bin`'s order. -/
def powers : List Nat := field_words "powers"

end

end FieldAsm.Code
