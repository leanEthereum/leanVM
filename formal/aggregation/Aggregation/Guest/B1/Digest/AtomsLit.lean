/-
  Aggregation.Guest.B1.Digest.AtomsLit

  `loop_atoms% s`: the atoms of the loop helper of stable name `s`, as a list literal.
-/

module

public meta import Aggregation.Guest.Ref.Elab
public meta import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Core

/-!
# A loop helper's atoms, as a literal

A loop helper's body is its atoms, its conditional call and `ret []` (`splitLoop`). The kernel
reaches its atoms through the core data's appended chunks and `splitLoop`, a step of a structural
recursion each, again in every declaration that reads them. `loop_atoms% s` writes them out at
elaboration, as one list of the core data's own atom terms, read off the definition (the generated
lists, appends and the definitions they name, `Ref.Elab.decList`). Nothing here is trusted: a
module states `loopAtoms (coreProgram.getD (idx% s) default)` equal to it once, by `kernel_rfl`,
and its windows read the literal.
-/

public meta section

namespace LeanVM.Guest.B1.Digest

open Lean Elab Term Meta LeanVM.Guest.Core

/-- The atoms of the loop helper of stable name `s`: its body but the last two statements. -/
def loopAtomsE (s : Ident) : TermElabM Expr := do
  let .const c _ ← CoreRef.valueOf `F s | throwErrorAt s "{s.getId} is not a generated function"
  let some v := (← getEnv).find? c |>.bind (·.value?) | throwErrorAt s "no value of {c}"
  let (``Fn.mk, #[_, _, b]) := v.getAppFnArgs | throwErrorAt s "{c} is not a `Fn.mk`"
  let es ← Ref.Elab.decList pure b
  unless es.length ≥ 2 do throwErrorAt s "{c}: not a loop helper"
  let as ← (es.take (es.length - 2)).mapM fun e => match e.getAppFnArgs with
    | (``Stmt.atom, #[a]) => pure a
    | _ => throwErrorAt s "{c}: not an atom: {e}"
  return Ref.Elab.listE (mkConst ``Atom) as

/-- `loop_atoms% s`: the atoms of the loop helper of stable name `s`, a list literal. -/
elab:max "loop_atoms% " s:ident : term => loopAtomsE s

end LeanVM.Guest.B1.Digest
