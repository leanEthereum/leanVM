/-
  LeanVM.Guest.Memory.Plain

  The atoms that neither allocate nor place a run.
-/

module

public import LeanVM.Guest.Core

/-!
# Plain atoms

`Atom.plain`: an atom that is neither a `HeapBuf` hint nor a `frameAddr`, so it adds nothing to
its instance's buffers and runs. A module of its own, read by the flat bodies' placed forms
(`B1/Tables/FlatAt.lean`) and by the opening's walk (`B1/Opening/WalkMatch.lean`).
-/

namespace LeanVM.Guest.Core

@[expose] public section

/-- An atom that neither allocates nor places a run. -/
def Atom.plain : Atom → Bool
  | .hint (.alloc ..) => false
  | .hint (.allocDyn ..) => false
  | .frameAddr .. => false
  | _ => true

end
end LeanVM.Guest.Core
