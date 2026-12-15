/-
  LeanVM.Guest.KernelVal

  `kernel_val`: a value the kernel computes, written into a definition with no claim about it, for a
  check that states what it needs of the value and evaluates it there.
-/

module

public meta import LeanVM.Guest.KernelLit

/-!
# Values written out for a later check

`kernel_lit x : T := e` adds `def x : T := v` and the theorem `x_eq : e = x`, which the kernel checks
by evaluating `e` in a declaration of its own. Where a later check evaluates `e` anyway, with other
work that shares that evaluation, the theorem would evaluate it once more: `kernel_val x : T := e`
adds the definition alone, `v` the kernel's normal form of `e` (`KernelLit.nf`), and the check states
`e = x` itself (`B1/Sig/PlacedZeroK/L0.lean`: a step of a pass with the check of the same chunk).
Nothing here is trusted: a definition claims nothing, and a wrong `v` fails the check that states it.
-/

public meta section

namespace LeanVM.Guest.KernelVal

open Lean Elab Command

/-- `kernel_val x : T := e` adds `def x : T := v`, `v` the kernel's normal form of `e` (constructors and
literals), and no theorem. -/
syntax (name := kernelVal) (docComment)? "kernel_val " ident " : " term " := " term : command

@[command_elab kernelVal] def elabKernelVal : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[2].getId
  let (ty, v) ← liftTermElabM do
    let ty ← Term.elabType stx[4]
    let e ← Term.elabTermEnsuringType stx[6] ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let e ← instantiateMVars e
    if ty.hasMVar || e.hasMVar then throwError "kernel_val: the term or its type is not known"
    pure (ty, ← (KernelLit.nf e).run' {})
  -- the value is exported: checks in other modules read it
  liftCoreM <| addDecl (forceExpose := true) (.defnDecl (mkDefinitionValEx name [] ty v .abbrev .safe []))
  if let some doc := stx[0].getOptional? then
    liftTermElabM <| addDocString name (mkNullNode #[]) ⟨doc⟩

end LeanVM.Guest.KernelVal
