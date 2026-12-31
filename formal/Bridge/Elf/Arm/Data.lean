module

public import Kraken.AArch64.Syntax

/-!
# The bytes of a data label of an ingested program

`dataAt l P`: the bytes of the `.byteArray` directives after the label `l` in `P`, up to the next
non-byte directive. `tableAt l P`: the same bytes, `[]` if `P` has no label `l`, so that a statement
can name a program's table without an `Option`; `tableAt_of_dataAt` gives it from `dataAt`.
-/

namespace NativeRustcArm

@[expose] public section

/-- The bytes of the `.byteArray` directives at the head of `ds`. -/
def collect : List Directive → List UInt8
  | .byteArray b :: ds => b.data.toList ++ collect ds
  | _ => []

/-- The bytes after the first label `l` of `P`. -/
def dataAt (l : Label) : List Directive → Option (List UInt8)
  | [] => none
  | .label l' :: ds => if l' = l then some (collect ds) else dataAt l ds
  | _ :: ds => dataAt l ds

/-- The bytes the program `ds` holds at its data label `l` (`dataAt`), `[]` if it has no such label. -/
def tableAt (l : Label) (ds : List Directive) : List UInt8 := (dataAt l ds).getD []

theorem tableAt_of_dataAt {l : Label} {ds : List Directive} {bs : List UInt8}
    (h : dataAt l ds = some bs) : tableAt l ds = bs := by simp [tableAt, h]

end

end NativeRustcArm
