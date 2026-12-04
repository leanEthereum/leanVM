/-
  LeanVM.Guest.KernelCopy

  `kernel_copy`, the command: copies of definitions with the steps the kernel would unfold on the way to
  a recursor written as the recursor, each copy definitionally its original.
-/

module

public meta import Lean.Elab.Command

/-!
# `kernel_copy`, the command

The kernel evaluates a decided check by unfolding, and each unfolding instantiates the unfolded body.
A `match` reaches its recursor through its matcher, a sparse `casesOn` (which lists every
constructor's case with its type) and the recursor; `bif`, `&&`, `||` and `!` through `cond`, `and`,
`or`, `not` and their matchers; a projection function through its body; and `{ st with f := v }`
rebuilds the state with each field it keeps as a projection of the old one, which a later read walks
back through every state since the field was written.

`kernel_copy r₁ … within p₁ … keep k₁ … unfold u₁ … matches_kept m₁ … rebuild s₁ …` copies each
definition the roots `rᵢ` reach whose name starts with a prefix `pᵢ` (but the `kᵢ`), as `d.kc`, its value
with: the matchers and sparse `casesOn`s (but those of the `mᵢ`), the `casesOn`s, `cond`, `and`, `or`, `not`
and the `uᵢ` unfolded, the results beta-reduced; the projection functions as projections; a structure `sᵢ`
built from fields of one value, some of them kept, as that value's recursor binding all its fields at once;
and references to copied definitions to their copies. A matcher is kept when unfolding it would make the kernel's
lazy evaluation of a long walk recurse deeper, each statement's state being demanded by the next. Each copy is
definitionally its original; the kernel checks each root's equation `rᵢ.kc_eq : @rᵢ.kc = @rᵢ` when it is added.
-/

public meta section

namespace LeanVM.Guest.KernelCopy

open Lean Elab Command

/-- What `kernel_copy` does: the definitions copied (under `pre`, but `kept`), those unfolded where used (`extra`,
besides the matchers, sparse `casesOn`s, `casesOn`s, `cond`, `and`, `or`, `not`), the definitions whose own matchers
are kept (`matchKept`), and the structures rebuilt by their recursors (`structs`). -/
structure Cfg where
  pre : Array Name
  kept : NameSet
  extra : NameSet
  matchKept : NameSet
  structs : NameSet
  /-- Replacements: a definition `c`, a faster one `c'`, and `h : @c' = @c`. -/
  repl : Array (Name × Name × Name) := #[]

/-- A definition unfolded where it is used. -/
def inlined (env : Environment) (c : Cfg) (n : Name) : Bool :=
  c.extra.contains n || isCasesOnRecursor env n || n == ``cond || n == ``and || n == ``or || n == ``not ||
    ((Meta.isMatcherCore env n ||
      (match n with
       | .str _ s => s.startsWith "_sparseCasesOn"
       | _ => false)) && !c.matchKept.contains n.getPrefix)

/-- `e` with the definitions `inlined` gives unfolded, its beta-redexes reduced and the projection functions as
projections. A definition is unfolded at its whole application, before its arguments (`pre`), so that its value is
applied to them: a redex left in the copy is reduced again at each evaluation, its body instantiated. -/
partial def unfoldSteps (c : Cfg) (e : Expr) : CoreM Expr := do
  let env ← getEnv
  Core.transform e (pre := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    let .const n us := e.getAppFn | return .continue
    if inlined env c n then
      if let some (.defnInfo d) := env.find? n then
        return .visit ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs)
    return .continue) (post := fun e => do
    let .const n _ := e.getAppFn | return .done e
    if let some info := env.getProjectionFnInfo? n then
      if !info.fromClass && e.getAppNumArgs > info.numParams then
        if let some (.ctorInfo c) := env.find? info.ctorName then
          let args := e.getAppArgs
          return .visit (mkAppN (.proj c.induct info.i args[info.numParams]!) args[info.numParams + 1:])
    return .done e)

/-- A structure built by its constructor from projections of one value `x`: `x`'s recursor, its fields bound. -/
def recOf (structs : NameSet) (e : Expr) : CoreM (Option Expr) := do
  let .const cn _ := e.getAppFn | return none
  let some (.ctorInfo c) := (← getEnv).find? cn | return none
  unless structs.contains c.induct && c.numParams == 0 do return none
  let args := e.getAppArgs
  let n := c.numFields
  unless args.size == n do return none
  let pick : Expr → Option Expr := fun a => match a with
    | .proj s _ y => if s == c.induct then some y else none
    | _ => none
  let some x := args.findSome? pick | return none
  let fvs := (Array.range n).map fun j => mkFVar ⟨Name.mkNum `_kernel_copy j⟩
  let xl := x.liftLooseBVars 0 n
  let args' := args.map fun a => (a.liftLooseBVars 0 n).replace fun t => match t with
    | .proj s j y => if s == c.induct && y == xl then some fvs[j]! else none
    | _ => none
  let body := (mkAppN (.const cn []) args').abstract fvs
  let mut tys := #[]
  let mut ty := c.type
  for _ in [0:n] do
    let .forallE nm d b bi := ty | return none
    if d.hasLooseBVars then return none
    tys := tys.push (nm, d, bi)
    ty := b
  let minor := tys.foldr (fun (nm, d, _) b ↦ Expr.lam nm d b .default) body
  let motive := Expr.lam `_ (.const c.induct []) (.const c.induct []) .default
  return some (mkAppN (.const (c.induct ++ `rec) [Level.one]) #[motive, minor, x])

/-- `e` with its structures rebuilt from one value by that value's recursor (`recOf`). -/
def recSteps (structs : NameSet) (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => do
    match ← recOf structs e with
    | some r => return .done r
    | none => return .done e)

/-- The copy's name. -/
def copyName (n : Name) : Name := Name.str n "kc"

/-- Whether `n` is copied: a definition under a prefix, not kept, not unfolded where used. -/
def copied (env : Environment) (c : Cfg) (n : Name) : Bool :=
  !c.kept.contains n && !c.repl.any (·.2.1 == n) && !inlined env c n && c.pre.any (·.isPrefixOf n) &&
    (match env.find? n with
     | some (.defnInfo d) => !(d.hints matches .opaque)
     | _ => false)

/-- **`kernel_copy`**: the copies of the definitions the roots reach, and the roots' equations. -/
def run (roots : Array Name) (c : Cfg) : CoreM Unit := do
  let env ← getEnv
  let mut vals : Std.HashMap Name Expr := {}
  let mut order : Array Name := #[]
  let mut seen : NameSet := {}
  -- depth-first, a definition after the ones it uses
  let mut stack : Array (Name × Bool) := roots.reverse.map (·, false)
  while stack.size > 0 do
    let (n, post) := stack.back!
    stack := stack.pop
    if post then
      order := order.push n
      continue
    if seen.contains n then continue
    seen := seen.insert n
    let some (.defnInfo d) := env.find? n | throwError "kernel_copy: `{n}` is not a definition"
    let v₀ := d.value.replace fun t => match t with
      | .const m us => (c.repl.find? (·.1 == m)).map fun r ↦ .const r.2.1 us
      | _ => none
    let v ← recSteps c.structs (← unfoldSteps c v₀)
    vals := vals.insert n v
    stack := stack.push (n, true)
    for m in v.getUsedConstants do
      if copied env c m && !seen.contains m then
        stack := stack.push (m, false)
  let ren := fun (e : Expr) ↦ e.replace fun t => match t with
    | .const m us => if seen.contains m then some (.const (copyName m) us) else none
    | _ => none
  -- the copies only propositionally equal to their originals: their name, the equation's name and the original
  let mut prop : Std.HashMap Name (Name × Name) := {}
  for (o, r, h) in c.repl do
    prop := prop.insert r (h, o)
  for n in order do
    let some (.defnInfo d) := env.find? n | unreachable!
    let v := ren vals[n]!
    addDecl (.defnDecl { d with name := copyName n, value := v, safety := .safe }) (forceExpose := true)
    let qs := v.getUsedConstants.filter prop.contains
    if qs.isEmpty then continue
    -- `v` is `M q₁ … qₖ` for the copies `qᵢ` equal to their originals `oᵢ`; `M o₁ … oₖ` is the original's value
    let pf ← Meta.MetaM.run' do
      let decls ← qs.mapM fun q ↦ do
        let some qi := (← getEnv).find? q | unreachable!
        return (q, qi.type)
      Meta.withLocalDeclsDND (decls.map fun (q, t) ↦ (q.eraseMacroScopes, t)) fun xs ↦ do
        let body := v.replace fun t => match t with
          | .const m _ => (qs.findIdx? (· == m)).map fun i ↦ xs[i]!
          | _ => none
        let M ← Meta.mkLambdaFVars xs body
        let mut pf ← Meta.mkEqRefl M
        for q in qs do
          pf ← Meta.mkCongr pf (.const (prop[q]!).1 [])
        instantiateMVars pf
    let lvl ← Meta.MetaM.run' (Meta.getLevel d.type)
    let us := d.levelParams.map Level.param
    let tv : TheoremVal :=
      { name := Name.str n "kc_eq"
        levelParams := d.levelParams
        type := mkApp3 (.const ``Eq [lvl]) d.type (.const (copyName n) us) (.const n us)
        value := pf }
    addDecl (.thmDecl tv)
    prop := prop.insert (copyName n) (Name.str n "kc_eq", n)
  for r in roots do
    if prop.contains (copyName r) then continue
    let some ci := (← getEnv).find? r | unreachable!
    let us := ci.levelParams.map Level.param
    let ty := ci.type
    let lvl ← Meta.MetaM.run' (Meta.getLevel ty)
    let stmt := mkApp3 (.const ``Eq [lvl]) ty (.const (copyName r) us) (.const r us)
    let tv : TheoremVal :=
      { name := Name.str r "kc_eq"
        levelParams := ci.levelParams
        type := stmt
        value := mkApp2 (.const ``Eq.refl [lvl]) ty (.const (copyName r) us) }
    addDecl (.thmDecl tv)

syntax (name := kernelCopy) "kernel_copy " ident+ " within " ident+ (" keep " ident+)? (" unfold " ident+)?
  (" matches_kept " ident+)? (" rebuild " ident+)? (" replace " ident+)? : command

@[command_elab kernelCopy] def elabKernelCopy : CommandElab := fun stx => do
  let names (i : Nat) : CommandElabM NameSet := do
    if stx[i].isNone then return {}
    let ns ← stx[i][1].getArgs.mapM fun s => liftCoreM (realizeGlobalConstNoOverload s)
    return .ofList ns.toList
  let roots ← stx[1].getArgs.mapM fun s => liftCoreM (realizeGlobalConstNoOverload s)
  let kept ← names 4
  let extra ← names 5
  let matchKept ← names 6
  let structs ← names 7
  -- each replacement by its equation `@c' = @c`
  let hs : Array Syntax := if stx[8].isNone then #[] else stx[8][1].getArgs
  let repl ← hs.mapM fun h ↦ liftCoreM do
    let hn ← realizeGlobalConstNoOverload h
    let some (.thmInfo t) := (← getEnv).find? hn | throwError "kernel_copy: `{hn}` is not a theorem"
    let some (_, .const c' _, .const c _) := t.type.eq? | throwError "kernel_copy: `{hn}` is not `@c' = @c`"
    return (c, c', hn)
  let cfg : Cfg :=
    { pre := stx[3].getArgs.map (·.getId)
      kept := kept
      extra := extra
      matchKept := matchKept
      structs := structs
      repl := repl }
  liftCoreM <| run roots cfg

end LeanVM.Guest.KernelCopy
