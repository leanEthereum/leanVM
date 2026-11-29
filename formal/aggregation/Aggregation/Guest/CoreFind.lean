/-
  Aggregation.Guest.CoreFind

  Finding a function of a core program by its index, for any program: `Finds P f fn`, the hypothesis a
  proof about one function takes in place of the guest's data.
-/

module

public import Aggregation.Guest.Core

/-!
# Functions found by index

A proof about one core function `fn` states it for every program that finds `fn` at its index
(`Finds P f fn`), so it imports the core module holding that function (its pack,
`Guest/Pack/P<k>/Core.lean`, or its own, `Guest/Pack/<key>/Core.lean`) and no other data; the
glue (`CoreData.lean` and the instantiations beside the proofs) gives the instance for the guest's
`coreProgram`.
-/

namespace LeanVM.Guest

open Core

@[expose] public section

/-- **The program `P` finds `fn` at the index `f`.** -/
class Finds (P : Program) (f : FnId) (fn : Fn) : Prop where
  find : P.find? f = some fn

end
end LeanVM.Guest
