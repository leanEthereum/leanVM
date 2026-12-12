/-
  LeanVM.Guest.KernelLit

  `kernel_lit`: a value the kernel computes once, written into a definition, and the kernel's
  check that it is the value of the term it was computed from; `kernel_rfl`: an equation by `rfl`
  that only the kernel checks.
-/

module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic
public import Lean.Expr

/-!
# Values computed once by the kernel

The kernel shares no evaluation between declarations: two `decide +kernel` checks that start from
the same costly term evaluate it twice. `kernel_lit x : T := e` evaluates `e` once and adds

* `def x : T := v`, `v` the kernel's normal form of `e`: constructors and literals only;
* `theorem x_eq : e = x`, by `rfl`,

and the kernel checks both, the theorem by evaluating `e` and comparing it with `v`. A check that
starts from `x` (rewritten by `x_eq`) reads `v` instead of evaluating `e`.

The normal form is found here, outside the kernel's checks, by the kernel's weak head normal form
(`Kernel.whnf`) on the fields of each constructor in turn, each subterm once. Nothing here is
trusted: a wrong `v` fails the kernel's check of `x_eq`.
-/

public meta section

namespace LeanVM.Guest.KernelLit

open Lean Elab Command

/-- Which fields of constructor `c` hold data, to be normalized: not proofs, not types. -/
def dataFields (c : ConstructorVal) : MetaM (Array Bool) :=
  Meta.forallTelescopeReducing c.type fun xs _ ↦ do
    let mut m := #[]
    for h : k in [c.numParams:xs.size] do
      m := m.push (!(← Meta.isProp (← Meta.inferType xs[k])) && !(← Meta.isType xs[k]))
    return m

/-- The state of `nf`: the normal forms found, and each constructor's data fields. -/
structure NfState where
  done : Std.HashMap Expr Expr := {}
  ctors : Std.HashMap Name (Array Bool) := {}

/-- The data fields of constructor `c`. -/
def fieldsOf (ci : ConstructorVal) : StateT NfState MetaM (Array Bool) := do
  match (← get).ctors.get? ci.name with
  | some m => return m
  | none =>
    let m ← dataFields ci
    modify fun s ↦ { s with ctors := s.ctors.insert ci.name m }
    return m

/-- The kernel's normal form of `e`: a literal, or a constructor applied to its parameters and
fields, its data fields in normal form. A constructor application is kept and its fields
normalized; anything else is first put in weak head normal form by the kernel. -/
partial def nf (e : Expr) : StateT NfState MetaM Expr := do
  if let some r := (← get).done.get? e then return r
  let env ← getEnv
  let ctorOf (w : Expr) : Option ConstructorVal := match w.getAppFn with
    | .const c _ => match env.find? c with
      | some (.ctorInfo ci) => if w.getAppNumArgs == ci.numParams + ci.numFields then some ci else none
      | _ => none
    | _ => none
  -- the subterms already normalized are replaced by their normal forms first, so that a term
  -- naming another (`index segs`, `segs` normalized) reads its normal form, not evaluating it again
  let w ← if e.isLit || (ctorOf e).isSome then pure e
    else
      let done := (← get).done
      match Kernel.whnf env {} (e.replace fun x ↦ done.get? x) with
      | .ok w => pure w
      | .error _ => throwError "kernel_lit: the kernel's weak head normal form failed"
  let r ← if w.isLit then pure w
    else match ctorOf w with
      | some ci =>
        let mask ← fieldsOf ci
        let args := w.getAppArgs
        let mut out := #[]
        for h : k in [0:args.size] do
          out := out.push (← if k < ci.numParams || !(mask[k - ci.numParams]?.getD false) then
            pure args[k] else nf args[k])
        pure (mkAppN w.getAppFn out)
      | none => throwError "kernel_lit: no constructor at the head of a weak head normal form"
  modify fun s ↦ { s with done := s.done.insert e r }
  return r

/-- `kernel_lit x : T := e` adds `def x : T := v`, `v` the kernel's normal form of `e` (constructors
and literals), and `theorem x_eq : e = x`, by `rfl`; the kernel checks both. `kernel_lit compiled x`
also compiles `x`, for compiled code that reads it. -/
syntax (name := kernelLit) (docComment)? "kernel_lit " (&"compiled ")? ident " : " term " := " term :
  command

@[command_elab kernelLit] def elabKernelLit : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[3].getId
  let (ty, e, u, v) ← liftTermElabM do
    let ty ← Term.elabType stx[5]
    let e ← Term.elabTermEnsuringType stx[7] ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let e ← instantiateMVars e
    if ty.hasMVar || e.hasMVar then throwError "kernel_lit: the term or its type is not known"
    let u ← Meta.getLevel ty
    let v ← (nf e).run' {}
    pure (ty, e, u, v)
  -- the value is exported: checks in other modules read it
  liftCoreM <| addDecl (forceExpose := true)
    (.defnDecl (mkDefinitionValEx name [] ty v .abbrev .safe []))
  if !stx[2].isNone then liftCoreM <| compileDecls #[name]
  if let some doc := stx[0].getOptional? then
    liftTermElabM <| addDocString name (mkNullNode #[]) ⟨doc⟩
  let c := mkConst name
  liftCoreM <| addDecl
    (.thmDecl ⟨⟨name.appendAfter "_eq", [], mkApp3 (mkConst ``Eq [u]) ty e c⟩,
      mkApp2 (mkConst ``Eq.refl [u]) ty c, []⟩)

/-- `kernel_rfl x : a = b` adds `theorem x : a = b` by `rfl` (`private kernel_rfl`, a private one),
checked by the kernel alone: the elaborator's unifier walks a long list one recursive call per
element (`coreOf j`, `certOf j` far into the guest's functions), where the kernel does not.
`kernel_rfl x : a = b using h` proves it as `h rfl` instead, `h` a lemma whose conclusion is the
statement and whose last hypothesis an equation the kernel checks by `rfl`: `h` reads `a` in a
faster form (an entry of a list by index, from a trie, `Bridge.fnOf_of_idx`).
`kernel_rfl x : a = b on_copies` checks `a` against `b` with each definition that has a
`kernel_copy` copy read as the copy (`onCopies`); each template `b` is made of must have one. -/
syntax (name := kernelRfl) (docComment)? ("private ")? "kernel_rfl " ident " : " term
  ((" using " ident) <|> " on_copies")? : command

/-- `h rfl : ty`, `h`'s arguments but the last found by matching its conclusion with `ty`
(reducibly: a mismatch fails, never evaluates), the last `Eq.refl` of its equation's left side. -/
def usingRfl (h : Syntax) (ty : Expr) : Term.TermElabM Expr := do
  let hc ← Meta.mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo h)
  let (xs, _, concl) ← Meta.forallMetaTelescopeReducing (← Meta.inferType hc)
  unless ← Meta.withReducible (Meta.isDefEq concl ty) do
    throwError "kernel_rfl: the conclusion of {hc} is not the statement"
  let some x := xs.back? | throwError "kernel_rfl: {hc} has no hypothesis"
  let some (β, a, _) := (← instantiateMVars (← Meta.inferType x)).eq? |
    throwError "kernel_rfl: the last hypothesis of {hc} is not an equation"
  x.mvarId!.assign (mkApp2 (mkConst ``Eq.refl [← Meta.getLevel β]) β a)
  let v ← instantiateMVars (mkAppN hc xs)
  if v.hasMVar then throwError "kernel_rfl: the arguments of {hc} are not all known"
  return v

/-- The templates of `b`: its head constant, or those of the operands of `++`. -/
partial def templates (b : Expr) : List Name :=
  if b.isAppOfArity ``HAppend.hAppend 6 then templates b.appFn!.appArg! ++ templates b.appArg!
  else b.getAppFn.constName?.toList

/-- A proof of `a = b` whose check by the kernel compares `a` with `b'`, `b` with each definition
`c` that has a `kernel_copy` copy (`c.kc`, `c.kc_eq : @c.kc = @c`) read as `c.kc`: the congruence
of `fun x₁ … xₖ ↦ b[cᵢ := xᵢ]` with the copies' equations, of type `b' = b` up to β, which the
kernel checks against `a = b`. Fails when a template of `b` (`templates`) has no copy. -/
def onCopies (ty : Expr) : MetaM Expr := do
  let some (_, _, b) := ty.eq? | throwError "kernel_rfl: not an equality"
  let env ← getEnv
  let hasCopy c := env.contains (c.str "kc") && env.contains (c.str "kc_eq")
  let qs := b.getUsedConstants.filter hasCopy
  let missing := (templates b).filter (!hasCopy ·)
  if qs.isEmpty then throwError "kernel_rfl: no definition in{indentExpr b}\nhas a copy"
  unless missing.isEmpty do
    throwError "kernel_rfl: the templates {missing} of{indentExpr b}\nhave no copy"
  let decls ← qs.mapM fun q ↦ do
    let some qi := env.find? q | unreachable!
    let ls := ((b.find? (·.isConstOf q)).map Expr.constLevels!).getD []
    return (q, qi.instantiateTypeLevelParams ls, ls)
  Meta.withLocalDeclsDND (decls.map fun (q, t, _) ↦ (q.eraseMacroScopes, t)) fun xs ↦ do
    let body := b.replace fun t ↦ match t with
      | .const m _ => (qs.findIdx? (· == m)).map (xs[·]!)
      | _ => none
    let mut pf ← Meta.mkEqRefl (← Meta.mkLambdaFVars xs body)
    for (q, _, ls) in decls do
      pf ← Meta.mkCongr pf (.const (q.str "kc_eq") ls)
    instantiateMVars pf

@[command_elab kernelRfl] def elabKernelRfl : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[3].getId
  let env ← getEnv
  let name := if stx[1].isNone then name else mkPrivateName env name
  let (ty, v) : Expr × Expr ← liftTermElabM do
    let ty ← Term.elabType stx[5]
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    if ty.hasMVar then throwError "kernel_rfl: the statement is not known"
    if ty.hasSorry then throwAbortCommand
    let some (α, a, _) := ty.eq? | throwError "kernel_rfl: not an equality"
    match stx[6].getOptional? with
    | some m => match m.getArgs with
      | #[_, h] => pure (ty, ← usingRfl h ty)
      | _ => pure (ty, ← onCopies ty)
    | none => pure (ty, mkApp2 (mkConst ``Eq.refl [← Meta.getLevel α]) α a)
  liftCoreM <| addDecl (.thmDecl ⟨⟨name, [], ty⟩, v, []⟩)
  if let some doc := stx[0].getOptional? then
    liftTermElabM <| addDocString name (mkNullNode #[]) ⟨doc⟩

end LeanVM.Guest.KernelLit
