module

public import LeanVM.Ram.Compiler.Price
public meta import LeanVM.Ram.Compiler.Price

/-!
# The translation

`translate` (and `translateS`, threading a dictionary) turns a Lean expression into code, a price
and a proof of its run; `compileFn` compiles one function and emits its declarations.
-/

public meta section

namespace LeanVM.Ram.Compiler

open Lean Meta Elab
open LeanVM.Ram.Lang (MachineValue MachineProgram MachineEncoding Term Includes)

/-- The unfolding equation of `f`: a specialization's own (`f.ram_unfold`), else Lean's. -/
def unfoldEqnFor? (f : Name) : MetaM (Option Name) := do
  if (← getEnv).contains (f ++ `ram_unfold) then return some (f ++ `ram_unfold)
  getUnfoldEqnFor? f

/-- Whether `x` reads a dictionary outside the values of the environment that are not
dictionaries: a closure capturing such a value (a `let` before it) holds the value, not the
dictionary. -/
def touchesDictOutside (ctx : Ctx) (x : Expr) : MetaM Bool := do
  unless ← touchesDict x do return false
  let held ← ctx.vals.filterMapM fun en ↦ do
    let .enc y := en | return none
    if !y.hasFVar || !(← touchesDict y) || (← dictOf? y).isSome then return none
    return some y
  if held.isEmpty then return true
  touchesDict (x.replace fun s ↦ if held.contains s then some (mkConst ``Unit.unit) else none)

/-- Whether an argument of `e` holds a closure over the dictionary: a function (a `fun` or a
partial application) mentioning it outside the values of the environment, not a branch of a
match or an `if`. -/
partial def closesOverDict (ctx : Ctx) (e : Expr) : MetaM Bool := do
  let found ← IO.mkRef false
  let rec go (x : Expr) : MetaM Unit := do
    if (← found.get) || x.hasLooseBVars || ctx.holds x || !(← touchesDictOutside ctx x) then
      return
    match x with
    | .lam .. => found.set true
    | .app .. =>
      if (← whnfR (← inferType x)).isForall then found.set true; return
      let env ← getEnv
      let elim := match x.getAppFn with
        | .const f _ => isCasesOnRecursor env f || (Meta.isMatcherCore env f) ||
            f == ``ite || f == ``dite || f == ``cond || f == ``Bool.rec
        | _ => false
      for y in x.getAppArgs do
        unless elim && y.isLambda do go y
    | .letE _ _ v _ _ => go v
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => pure ()
  for a in e.getAppArgs do go a
  found.get

/-- **A recursive callee specialized at a closure reading the dictionary.** In the call `e` of
the recursive `f`, the function arguments that mention the dictionary `d` (`fun x ↦ h d x`, `h`
reading it) are fixed in a new definition `f.ramSpecD<k>`, of `d` and of `f`'s other arguments
that are not closed types or instances. Its unfolding equation `f.ramSpecD<k>.ram_unfold` is
`f`'s, its recursive calls at the same closures replaced by calls of it, so it compiles as a
function of the dictionary threading it; the call becomes `f.ramSpecD<k> d …` (definitionally
`e`). None when no function argument mentions `d`. The new definition has no universe
parameters: `f` is taken at the call's universe levels, so a call at universe variables (a
universe-polymorphic caller) is not specialized, none. -/
def specializeDict? (ctx : Ctx) (d e : Expr) : MetaM (Option Expr) := do
  let .const f lvls := e.getAppFn | return none
  -- a call at universe variables (a universe-polymorphic caller) is not specialized
  if lvls.any (·.hasParam) then return none
  let args := e.getAppArgs
  let fixedAt ← args.mapM fun a ↦ do
    if !(← touchesDictOutside ctx a) then return false
    return (← whnfR (← inferType a)).isForall
  unless fixedAt.any id do return none
  -- a closure that captures more than the dictionary is not specialized: the call compiles as
  -- any other
  if (args.zip fixedAt).any fun (a, fx) ↦ fx && a.hasAnyFVar (· != d.fvarId!) then return none
  let some eqn ← unfoldEqnFor? f | return none
  let info ← getConstInfo f
  let bis ← forallTelescopeReducing (info.type.instantiateLevelParams info.levelParams lvls)
    fun xs _ ↦ xs.mapM fun x ↦ x.fvarId!.getBinderInfo
  -- the closed types, type formers, instances and proofs stay fixed too
  let fixedAt ← (args.zip fixedAt).mapIdxM fun j (a, fx) ↦ do
    if fx then return true
    if a.hasFVar then return false
    let ty ← inferType a
    return (bis[j]?.map (·.isInstImplicit)).getD false || (← isTypeFormerType ty) || (← isProp ty)
  withLocalDeclD `d (mkConst ``Dict) fun dl ↦ do
  let rec withParams (j : Nat) (xs : Array Expr) (k : Array Expr → MetaM Expr) : MetaM Expr := do
    if h : j < args.size then
      if fixedAt[j]! then withParams (j + 1) xs k
      else withLocalDeclD ((`x).appendIndexAfter j) (← inferType args[j]) fun x ↦
        withParams (j + 1) (xs.push x) k
    else k xs
  withParams 0 #[] fun xs ↦ do
    -- `f`'s arguments: the fixed ones (at `dl`), then the parameters in order
    let mut gArgs := #[]
    let mut i := 0
    for h : j in [0:args.size] do
      if fixedAt[j]! then
        let a := args[j].replace fun y ↦ if y == d then some dl else none
        let others := (← getLCtx).foldl (init := false) fun acc decl ↦
          acc || (decl.fvarId != dl.fvarId! && a.containsFVar decl.fvarId &&
            !xs.contains (mkFVar decl.fvarId))
        if others then throwError "specialize {f}: a closure mentions more than the dictionary"
        gArgs := gArgs.push a
      else
        gArgs := gArgs.push xs[i]!
        i := i + 1
    let body := mkAppN (mkConst f lvls) gArgs
    let val ← mkLambdaFVars (#[dl] ++ xs) body
    let ty ← inferType val
    -- the same specialization made before, else a new one
    let base := f.str "ramSpecD"
    let env ← getEnv
    let mut k := 0
    let mut found : Option Name := none
    while env.contains (base.appendIndexAfter k) do
      if let some (.defnInfo di) := env.find? (base.appendIndexAfter k) then
        if di.value == val then found := some (base.appendIndexAfter k)
      k := k + 1
    let spec ← match found with
      | some n => pure n
      | none => do
        let n := base.appendIndexAfter k
        addExposedDef n ty val
        -- its unfolding: `f`'s, the recursive calls at the same fixed arguments its own
        let pf := mkAppN (mkConst eqn lvls) gArgs
        let some (_, _, rhs) := (← inferType pf).eq? | throwError "{eqn} is not an equation"
        let rhs' := rhs.replace fun sub ↦
          if sub.isAppOfArity f args.size then
            let sa := sub.getAppArgs
            let same := (Array.range args.size).all fun j ↦ !fixedAt[j]! || sa[j]! == gArgs[j]!
            if same then
              some (mkAppN (mkConst n) (#[dl] ++ (Array.range args.size).filterMap fun j ↦
                if fixedAt[j]! then none else some sa[j]!))
            else none
          else none
        let lhs := mkAppN (mkConst n) (#[dl] ++ xs)
        let stmt ← mkEq lhs rhs'
        let eqTy ← mkForallFVars (#[dl] ++ xs) stmt
        let prf ← mkLambdaFVars (#[dl] ++ xs) (← mkExpectedTypeHint pf stmt)
        addDecl <| .thmDecl
          { name := n ++ `ram_unfold, levelParams := [], type := eqTy, value := prf }
        pure n
    return mkAppN (mkConst spec) (#[d] ++ (Array.range args.size).filterMap fun j ↦
      if fixedAt[j]! then none else some args[j]!)

mutual

/-- **The translation** of `e`: its code, its price, and a proof of
`Runs P env code (encodeValue e) price`. -/
partial def translate (ctx : Ctx) (e : Expr) : MetaM (Expr × Expr × Expr) := do
  let e ← instantiateMVars e
  let e := e.consumeMData.headBeta
  let encE ← mkAppM ``MachineEncoding.encodeValue #[e]
  -- a `let` applied: the application inside its body (definitionally equal)
  if let .letE n ty v b nd := e.getAppFn then
    if e.getAppNumArgs > 0 then
      let e' := Expr.letE n ty v (mkAppN b (e.getAppArgs.map (·.liftLooseBVars 0 1))) nd
      let (t, c, p) ← translate ctx e'
      return (t, c, ← mkExpectedTypeHint p (runsAt ctx t encE c))
  -- a variable of the environment
  for h : i in [0:ctx.vals.size] do
    if let .enc x := ctx.vals[i] then
      if x == e then
        let hget ← mkEqRefl (← mkAppM ``Option.some #[encE])
        return ← parts
          (← mkAppOptM ``Rule.var #[ctx.P, ctx.env, none, none, mkNatLit i, e, hget])
  -- a constant `ram_literal` names: its encoding, a literal of the program
  if let .const c _ := e then
    if let some h := (literalExt.getState (← getEnv)).find? c then
      if h.isAnonymous then
        return ← parts (← mkAppOptM ``Runs.val #[ctx.P, ctx.env, encE])
      let some (_, _, v) := (← inferType (mkConst h)).eq? | throwError "{h}: not an equation"
      let p ← mkAppOptM ``Runs.val #[ctx.P, ctx.env, v]
      let t ← mkAppM ``LeanVM.Ram.Lang.Term.literal #[v]
      let motive ← withLocalDeclD `z (mkConst ``MachineValue) fun z ↦
        mkLambdaFVars #[z] (runsAt ctx t z (mkNatLit 0))
      return ← parts (← mkEqMPR (← mkCongrArg motive (mkConst h)) p)
  -- a natural number literal
  if let some n ← natLit? e then
    return ← parts (← mkAppOptM ``Rule.natLit #[ctx.P, ctx.env, mkNatLit n])
  -- a literal of `K`, `UInt64` or `UInt8`: the natural number it encodes as, evaluated
  if e.isAppOfArity ``OfNat.ofNat 3 && !e.hasFVar then
    let ty ← inferType e
    let lit (rule : Name) (num : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
      let r ← withTransparency .all <| reduce num
      let n := match r.rawNatLit? with
        | some k => mkNatLit k
        | none => match r.nat? with
          | some k => mkNatLit k
          | none => num
      let hn ← mkExpectedTypeHint (← mkEqRefl n) (← mkEq num n)
      some <$> parts (← mkAppOptM rule #[ctx.P, ctx.env, e, n, hn])
    let r? ← if ← isDefEq ty (mkConst ``LeanVM.Parameters.K) then
        lit ``Rule.kLit
          (← mkAppM ``UInt64.toNat #[← mkAppM ``LeanVM.Parameters.K.lane #[e]])
      else if ← isDefEq ty (mkConst ``UInt64) then
        lit ``Rule.wordLit (← mkAppM ``UInt64.toNat #[e])
      else if ← isDefEq ty (mkConst ``UInt8) then
        lit ``Rule.u8Lit (← mkAppM ``UInt8.toNat #[e])
      else pure none
    if let some r := r? then return r
  -- a sum or difference of two numerals of words (`64 - n` in EthLib's `rotl` at a numeral `n`):
  -- its value, a literal
  let numeral (x : Expr) : Bool :=
    x.isAppOfArity ``OfNat.ofNat 3 && (x.getArg! 1).rawNatLit?.isSome
  if (e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``HAdd.hAdd 6) && !e.hasFVar &&
      !e.hasMVar && numeral (e.getArg! 4) && numeral (e.getArg! 5) then
    if ← isDefEq (← inferType e) (mkConst ``UInt64) then
      let num ← mkAppM ``UInt64.toNat #[e]
      let r ← withTransparency .all <| reduce num
      if let some k := r.rawNatLit? <|> r.nat? then
        let n := mkNatLit k
        let hn ← mkExpectedTypeHint (← mkEqRefl n) (← mkEq num n)
        return ← parts (← mkAppOptM ``Rule.wordLit #[ctx.P, ctx.env, e, n, hn])
  -- `let`: the body with the value itself, read from the environment where it occurs
  if let .letE _ ty v b _ := e then
    -- a function, a type, a proof, an instance: substituted
    if (← whnf ty).isForall || (← isProp ty) || (← isType v) || (← isClass? ty).isSome then
      return ← translate ctx (b.instantiate1 v)
    let (tv, _, pv) ← translate ctx v
    let ctx' ← ctx.push v
    let eb := b.instantiate1 v
    let (tb, cb, pb) ← translate ctx' eb
    if tb.hasFVar then throwError "translate: the code of a `let` body depends on its variable"
    let pb ← mkExpectedTypeHint pb
      (runsAt ctx' tb (← mkAppM ``MachineEncoding.encodeValue #[eb]) cb)
    let r ← mkAppM ``Runs.letIn #[pv, pb]
    let (t, c, _) ← parts r
    -- stated at `e` through the equation `eb = e` (`rfl`, a `zeta`): the kernel compares the two
    -- values themselves, never through their encodings, whose unfolding would evaluate the body
    let heq ← mkExpectedTypeHint (← mkEqRefl eb) (← mkEq eb e)
    let motive ← withLocalDeclD `z (← inferType e) fun z ↦ do
      mkLambdaFVars #[z] (runsAt ctx t (← mkAppM ``MachineEncoding.encodeValue #[z]) c)
    return (t, c, ← mkEqMP (← mkCongrArg motive heq) r)
  -- a function of a finite domain held as data (not a closure of the environment), at an index
  if let .app g i := e then
    let isClosure := ctx.vals.any fun en ↦ match en with
      | .fn f .. => f == g.getAppFn
      | _ => false
    let gf := g.getAppFn
    let projApplied ← match gf with
      | .const c _ => do
        match ← getProjectionFnInfo? c with
        | some info => pure (g.getAppNumArgs == info.numParams + 1)
        | none => pure false
      | _ => pure false
    let isData := gf.isFVar || g.isProj || projApplied
    if !g.isLambda && !isClosure && isData then
      let gty ← whnf (← inferType g)
      if let .forallE _ dom _ _ := gty then
        if (← whnf dom).isAppOf ``Fin && !gty.bindingBody!.hasLooseBVars then
          let (_, _, pg) ← translate ctx g
          let (_, _, pi) ← translate ctx i
          return ← parts (← mkAppM ``Rule.finFunApp #[pg, pi])
  -- an application of a closure of the environment
  if let .fvar _ := e.getAppFn then
    for h : i in [0:ctx.vals.size] do
      if let .fn f v _ hf arity := ctx.vals[i] then
        if f == e.getAppFn && e.getAppNumArgs == arity then
          let args := e.getAppArgs
          let (_, _, _, pl) ← translateList ctx (args.toList.map .inl)
          let hget ← mkEqRefl (← mkAppM ``Option.some #[v])
          let pv ← mkAppOptM ``Rule.rawVar #[ctx.P, ctx.env, mkNatLit i, v, hget]
          return ← parts (← mkAppM ``Rule.applyClosure #[pv, pl, mkAppN hf args])
  -- a call of the function being compiled, or of a compiled function
  if let some self := ctx.self then
    if e.getAppFn == self.term.getAppFn &&
        e.getAppNumArgs == self.term.getAppNumArgs + self.args.size then
      if ← (self.term.getAppArgs.zip (e.getAppArgs.extract 0 self.term.getAppNumArgs)).allM
          fun (a, b) ↦ isDefEq a b then
        let (t, c, p, _) ← translateSelfCall ctx self e
        return (t, c, p)
  -- a non-recursive function given a lambda calling the function being compiled (a `bind` of
  -- `Option`): unfolded, the lambda applied in place, not called
  let inlined ← givenSelfLambda ctx e
  if !inlined then
    if let some (cf, args) ← findCompiled? e then
      return ← translateCall ctx cf args
  -- a constructor, a `casesOn`, a projection of a type encoded as constructors
  if let .const f _ := e.getAppFn then
    let env ← getEnv
    if let some (.ctorInfo ci) := env.find? f then
      if e.getAppNumArgs == ci.numParams + ci.numFields then
        if let some r ← translateCtor ctx ci e then return r
    if isCasesOnRecursor env f then
      if let some (t, c, p, _) ← translateCases { ctx with dict := none } f e then
        return (t, c, p)
      if let some e' ← iotaCtor? e then
        let (t, c, p) ← translate ctx (← unfoldMatchers e'.headBeta)
        return (t, c, ← mkExpectedTypeHint p (runsAt ctx t encE c))
    if isSparseCasesOn env f then
      if let some (t, c, p, _) ← translateSparse { ctx with dict := none } f e then
        return (t, c, p)
    if let some pinfo ← getProjectionFnInfo? f then
      if e.getAppNumArgs == pinfo.numParams + 1 then
        if let some r ← translateProj ctx pinfo.ctorName pinfo.i (e.getArg! pinfo.numParams) e
        then return r
  -- a method of an instance: the instance's field
  if let .proj _ i s := e.getAppFn then
    let s' ← whnf s
    if let .const c _ := s'.getAppFn then
      if let some (.ctorInfo ci) := (← getEnv).find? c then
        let field := s'.getArg! (ci.numParams + i)
        return ← translate ctx (mkAppN field e.getAppArgs).headBeta
  if let .proj _ i s := e then
    let s' ← whnfCore s
    if let .const c _ := s'.getAppFn then
      if let some (.ctorInfo ci) := (← getEnv).find? c then
        if s'.getAppNumArgs == ci.numParams + ci.numFields then
          return ← translate ctx (s'.getArg! (ci.numParams + i))
  if let .proj sName i s := e then
    let env ← getEnv
    if (getStructureInfo? env sName).isSome then
      let ctorName := (getStructureCtor env sName).name
      if let some r ← translateProj ctx ctorName i s e then return r
  -- a `match`: its `casesOn`
  if let .const f _ := e.getAppFn then
    if (← Meta.isMatcher f) then
      match ← delta? e (· == f) with
      | some e' =>
        let (t, c, p) ← translate ctx (← Core.betaReduce e')
        return (t, c, ← mkExpectedTypeHint p (runsAt ctx t encE c))
      | none => throwError "translate: cannot unfold the match {e}"
  -- a product in `K`: a call of its compiled body (`Rule.kMulCall`), once it is compiled
  if let some r ← translateKMul ctx e then return r
  -- a rule
  let fn := e.getAppFn
  if let .const f _ := fn then
    for (key, rule) in rules do
      if key == f then
        if let some r ← tryRule ctx rule e then return r
    -- a rewrite
    for (key, rw) in ← allRewrites do
      if key == f then
        if let some r ← tryRewrite ctx rw e then return r
    -- `decide p`, `p` a definition: decided as its unfolding
    if f == ``Decidable.decide && e.getAppNumArgs == 2 then
      if let some r ← decideUnfolded ctx e then return r
    -- a recursive definition: compiled on demand, then called
    if !inlined && (← compileOnDemand ctx f e).isSome then
      if let some (cf', args) ← findCompiled? e then
        return ← translateCall ctx cf' args
    -- a definition: unfolded (the run stated at `e`, definitionally equal), its compound
    -- arguments used more than once bound by `let`s
    if let some e' ← unfoldApp? e then
      trace[ram.compile] "unfold {f} depth {e'.approxDepth}"
      let (t, c, p) ← try translate ctx (← unfoldMatchers e'.headBeta)
        catch ex => throwError "{ex.toMessageData}\n  in the unfolding of {f}"
      return (t, c, ← mkExpectedTypeHint p (runsAt ctx t encE c))
  -- a function of a finite domain as data: the array of its values
  if e.isLambda then
    if let .forallE _ dom _ _ ← whnfR (← inferType e) then
      if (← whnfR dom).isAppOfArity ``Fin 1 then
        let (_, _, p) ← translate ctx (← mkAppM ``Array.ofFn #[e])
        return ← parts (← mkAppM ``Rule.finFunOfArray #[p])
  throwError "translate: no rule for {e} (head {e.getAppFn})"

/-- Whether `e` applies a non-recursive definition to a lambda calling the function being
compiled. -/
partial def givenSelfLambda (ctx : Ctx) (e : Expr) : MetaM Bool := do
  let some self := ctx.self | return false
  let .const f _ := e.getAppFn | return false
  unless e.getAppArgs.any fun a ↦
      a.isLambda && (a.find? (·.getAppFn == self.term.getAppFn)).isSome do
    return false
  return !(← isRecursive f)

/-- A product in `K`, `a * b`: a call of the product's compiled body (`Rule.kMulFn`, compiled by
`ram_compile`) at a constant price (`Rule.kMulCall`); `none` before it is compiled (its own body,
by `Rule.kMul`), or if `e` is no product in `K`. -/
partial def translateKMul (ctx : Ctx) (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  unless e.isAppOfArity ``HMul.hMul 6 do return none
  let kTy := mkConst ``LeanVM.Parameters.K
  unless ← isDefEq (← inferType e) kTy do return none
  let some cands := (compiledExt.getState (← getEnv)).find? ``Rule.kMulFn | return none
  let some cf := cands[0]? | return none
  let a := e.getArg! 4
  let b := e.getArg! 5
  unless (← isDefEq (← inferType a) kTy) && (← isDefEq (← inferType b) kTy) do return none
  unless ← withTransparency .instances (isDefEq (← mkAppM ``HMul.hMul #[a, b]) e) do return none
  let (_, _, pa) ← translate ctx a
  let (_, _, pb) ← translate ctx b
  let hInc ← ctx.premise cf.deps
  let body := mkConst cf.body
  let hbody ← mkExpectedTypeHint (← mkEqRefl body)
    (← mkEq body (mkConst ``Rule.kMulBody))
  let (t, c, pf) ← parts (← mkAppOptM ``Rule.kMulCall
    #[ctx.P, ctx.env, none, none, a, b, none, none, ← idxExpr cf.index cf.body, body, hInc, hbody,
      pa, pb])
  return some (t, c, ← mkExpectedTypeHint pf
    (runsAt ctx t (← mkAppM ``MachineEncoding.encodeValue #[e]) c))

/-- Unify a rule's value `encodeValue pat` with `encodeValue e`: argument by argument when `pat`
and `e` have the same head constant (so that a `casesOn` is not unfolded first, structure eta
turning it into projections), as a whole otherwise. -/
partial def matchValue (v target : Expr) : MetaM Bool := do
  unless v.isAppOfArity ``MachineEncoding.encodeValue 3 &&
      target.isAppOfArity ``MachineEncoding.encodeValue 3 do return ← isDefEq v target
  unless ← isDefEq (v.getArg! 0) (target.getArg! 0) do return false
  unless ← isDefEq (v.getArg! 1) (target.getArg! 1) do return false
  let pat ← instantiateMVars (v.getArg! 2)
  let e := target.getArg! 2
  if pat.getAppFn.isConst && pat.getAppFn.constName? == e.getAppFn.constName? &&
      pat.getAppNumArgs == e.getAppNumArgs then
    for (a, b) in pat.getAppArgs.zip e.getAppArgs do
      -- a pattern variable: assigned (its type checked as Lean does)
      if (← instantiateMVars a).isMVar then
        unless ← isDefEq a b do return false
        continue
      unless ← withTransparency .instances (isDefEq a b) do
        -- a type, a predicate, a proof or an instance: equal after unfolding
        let bty ← inferType b
        -- a proposition decides the computation: data
        let isPropB ← isProp b
        let data := isPropB || (!(← isType b) && !(← isProp bty) && (← isClass? bty).isNone &&
          !(← isTypeFormerType bty))
        unless !data && (← isDefEq a b) do return false
    return true
  withTransparency .instances (isDefEq pat e)

/-- `e` translated through the equation `rw : lhs = rhs` whose `lhs` unifies with `e`. -/
partial def tryRewrite (ctx : Ctx) (rw : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let s ← saveState
  let info ← getConstInfo rw
  let lvls ← info.levelParams.mapM fun _ ↦ mkFreshLevelMVar
  let (args, _, concl) ←
    forallMetaTelescopeReducing (info.type.instantiateLevelParams info.levelParams lvls)
  let some (_, lhs, rhs) := concl.eq? | throwError "{rw} is not an equation"
  -- a `decide` rewrite matches on its proposition (not through the `Decidable` instances)
  if lhs.isAppOfArity ``Decidable.decide 2 && e.isAppOfArity ``Decidable.decide 2 then
    unless ← isDefEq (lhs.getArg! 0) (e.getArg! 0) do
      s.restore
      return none
  -- the types first: a value of another type is not unfolded against the rule (a power of `K`
  -- whose exponent is a table's entry, against `2 ^ k`)
  unless ← isDefEq (← inferType lhs) (← inferType e) do
    s.restore
    return none
  unless ← isDefEq lhs e do
    s.restore
    return none
  -- instance arguments not fixed by unification
  for a in args do
    unless (← a.mvarId!.isAssigned) do
      let aty ← instantiateMVars (← inferType a)
      if (← isClass? aty).isSome then
        a.mvarId!.assign (← synthInstance aty)
  let eqPf ← instantiateMVars (mkAppN (mkConst rw lvls) args)
  if eqPf.hasMVar then
    s.restore
    return none
  let rhs ← instantiateMVars rhs
  let (t, c, pf) ← translate ctx rhs
  let motive ← withLocalDeclD `z (← inferType e) fun z ↦ do
    mkLambdaFVars #[z] (runsAt ctx t (← mkAppM ``MachineEncoding.encodeValue #[z]) c)
  return some (t, c, ← mkEqMPR (← mkCongrArg motive eqPf) pf)

/-- `decide p` for `p` a definition (not a projection): `decide` of its unfolding, at the
instance found for it, equal by `decide_eq_decide`. -/
partial def decideUnfolded (ctx : Ctx) (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let p := e.appFn!.appArg!
  let .const pn _ := p.getAppFn | return none
  let some (.defnInfo _) := (← getEnv).find? pn | return none
  if (← isProjectionFn pn) || (← isInstance pn) then return none
  let some p' ← unfoldDefinition? p | return none
  let p' := p'.headBeta
  let some inst' ← synthInstance? (mkApp (mkConst ``Decidable) p') | return none
  let e' := mkApp2 (mkConst ``Decidable.decide) p' inst'
  let iff ← mkExpectedTypeHint (← mkAppM ``Iff.refl #[p]) (← mkAppM ``Iff #[p, p'])
  let eqPf ← mkAppM ``Iff.mpr
    #[← mkAppOptM ``decide_eq_decide #[p, p', e.appArg!, inst'], iff]
  let (t, c, pf) ← translate ctx e'
  let motive ← withLocalDeclD `z (← inferType e) fun z ↦ do
    mkLambdaFVars #[z] (runsAt ctx t (← mkAppM ``MachineEncoding.encodeValue #[z]) c)
  return some (t, c, ← mkEqMPR (← mkCongrArg motive eqPf) pf)

/-- Which of the fields `fs` hold data (not proofs). -/
partial def dataMask (fs : Array Expr) : MetaM (Array Bool) :=
  fs.mapM fun f ↦ do return !(← isProp (← inferType f))

/-- The list `[encodeValue x₀, …]` of the data fields. -/
partial def encList (xs : Array Expr) : MetaM Expr := do
  xs.foldrM (fun x l ↦ do mkAppM ``List.cons #[← mkAppM ``MachineEncoding.encodeValue #[x], l])
    (← mkAppOptM ``List.nil #[mkConst ``MachineValue])

/-- Whether `encodeValue x`, `x` a constructor applied to `fields`, is `.constructor j` of its
data fields' encodings (the type's encoding is the constructors', not one of its own such as
`E`'s limbs). -/
partial def encodesAsCtor (x : Expr) (j : Nat) (fields : Array Expr) : MetaM Bool := do
  try
    let v ← whnfD (← mkAppM ``MachineEncoding.encodeValue #[x])
    unless v.isAppOfArity ``MachineValue.constructor 2 do return false
    let tag ← whnfD (← instantiateMVars v.appFn!.appArg!)
    unless tag.nat? == some j || tag.rawNatLit? == some j do return false
    let dataFs := (fields.zip (← dataMask fields)).filterMap fun (f, m) ↦
      if m then some f else none
    isDefEq v.appArg! (← encList dataFs)
  catch _ => return false

/-- A constructor application: `.constructor j` of its data fields. -/
partial def translateCtor (ctx : Ctx) (ci : ConstructorVal) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let fields := e.getAppArgs.extract ci.numParams e.getAppNumArgs
  unless ← encodesAsCtor e ci.cidx fields do return none
  let mask ← dataMask fields
  let dataFs := (fields.zip mask).filterMap fun (f, m) ↦ if m then some f else none
  let k := mkNatLit ci.cidx
  let pf ← if dataFs.isEmpty then mkAppOptM ``Runs.tag #[ctx.P, ctx.env, k] else do
    let (ts, vs, c, pl) ← translateList ctx (dataFs.toList.map .inl)
    let hts ← mkAppM ``List.cons_ne_nil #[ts.appFn!.appArg!, ts.appArg!]
    pure (mkAppN (mkConst ``Runs.ctor) #[ctx.P, ctx.env, k, ts, vs, c, hts, pl])
  let (t, c, pf) ← parts pf
  return some (t, c, ← mkExpectedTypeHint pf
    (runsAt ctx t (← mkAppM ``MachineEncoding.encodeValue #[e]) c))

/-- A projection: `.field k` of the structure's code, `k` the field's position among the data
fields. -/
partial def translateProj (ctx : Ctx) (ctorName : Name) (i : Nat) (s e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let sTy ← whnf (← inferType s)
  let .const sTyName lvls := sTy.getAppFn | return none
  let ci ← getConstInfoCtor ctorName
  unless sTyName == ci.induct do return none
  let params := sTy.getAppArgs
  let ctorTy ← instantiateForall (← instantiateTypeLevelParams ci.toConstantVal lvls) params
  let fieldsOf ← forallTelescopeReducing ctorTy fun fs _ ↦ dataMask fs
  unless fieldsOf[i]?.getD false do return none
  -- the data fields of `s`, as projections
  let structName := sTy.getAppFn.constName!
  let mut projs := #[]
  let mut k := 0
  for j in [0:fieldsOf.size] do
    if fieldsOf[j]! then
      if j == i then k := projs.size
      projs := projs.push (Expr.proj structName j s)
  let allProjs := (List.range fieldsOf.size).toArray.map fun j ↦ Expr.proj structName j s
  unless ← encodesAsCtor (mkAppN (mkAppN (mkConst ctorName lvls) params) allProjs) 0 allProjs do
    return none
  let (t, c, p) ← translate ctx s
  let fs ← encList projs
  let hCtor ← mkExpectedTypeHint p
    (runsAt ctx t (mkApp2 (mkConst ``MachineValue.constructor) (mkNatLit 0) fs) c)
  let v ← mkAppM ``MachineEncoding.encodeValue #[e]
  let hi ← mkEqRefl (← mkAppM ``Option.some #[v])
  some <$> parts (mkAppN (mkConst ``Runs.field)
    #[ctx.P, ctx.env, mkNatLit k, mkNatLit 0, t, fs, v, c, hCtor, hi])

/-- A case split on `major` (of an inductive type encoded as constructors, without indices), its
result not depending on the value: `.case` of the branches (each its constructor's data fields'
count as its arity), each run with the constructor's data fields in front. `bodyOf j fields` is
branch `j`'s Lean expression, `valOf x` the split's value at `x`. The price is
`c + casesOn x (cⱼ + Price.fields nⱼ) + Price.case` (`Price.fields 0` left out).

In a function of a dictionary (`ctx.dict`), the dictionary is threaded: from the scrutinee's into
each branch (a `Dict × β` rebinding it to its first field), the split's after it the value's own
when every branch's is (`dictOf?`), the scrutinee's when no branch changes it, else the `casesOn`
of the branches'. The last component is that dictionary. -/
partial def translateCasesCore (ctx : Ctx) (major : Expr)
    (bodyOf : Nat → Array Expr → MetaM Expr) (valOf : Expr → MetaM Expr) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Option Expr)) := do
  let majTy ← whnf (← inferType major)
  let .const indName lvls := majTy.getAppFn | return none
  let indVal ← getConstInfoInduct indName
  unless indVal.numIndices == 0 do return none
  let params := majTy.getAppArgs
  let nc := indVal.ctors.length
  let casesOn := mkCasesOnName indName
  let (t0, c0, p0, d₁?) ← translateM ctx major
  let rebind ← if d₁?.isSome && indName == ``Prod then
      pure ((← whnfR params[0]!).isConstOf ``Dict)
    else pure false
  if let some d₁ := d₁? then
    if rebind then
      unless ← sameDict d₁ (← mkAppM ``Prod.fst #[major]) do
        throwError "translate: {major} does not hold the current dictionary {d₁}"
  -- `Runs P env t v c`, or `RunsS P env d t v d' c` given the dictionaries
  let judg (env t v c : Expr) (ds : Option (Expr × Expr)) : Expr := match ds with
    | some (d, d') => mkAppN (mkConst ``RunsS) #[ctx.P, env, d, t, v, d', c]
    | none => mkAppN (mkConst ``Runs) #[ctx.P, env, t, v, c]
  -- the branches: code, price, proof and dictionary, abstracted over the fields and
  -- `major = C fields`
  let mut alts : Array Expr := #[]
  let mut costLams : Array Expr := #[]
  let mut pfLams : Array Expr := #[]
  let mut dictLams : Array Expr := #[]
  let mut arities : Array Nat := #[]
  let mut carried := true
  let mut kept := !rebind
  for ctorName in indVal.ctors, j in [0:nc] do
    let ctorTy ← instantiateForall (← inferType (mkConst ctorName lvls)) params
    let r ← forallTelescopeReducing ctorTy fun fields _ ↦ do
      let ctorApp := mkAppN (mkAppN (mkConst ctorName lvls) params) fields
      unless ← encodesAsCtor ctorApp j fields do return none
      let mask ← dataMask fields
      let dataFs := (fields.zip mask).filterMap fun (f, m) ↦ if m then some f else none
      withLocalDeclD `hx (← mkEq major ctorApp) fun hx ↦ do
        let mut ctx' := ctx
        for f in dataFs.reverse do ctx' ← ctx'.push f
        let dIn := if rebind then fields[0]? else d₁?
        let body ← Core.betaReduce (← bodyOf j fields)
        let (tj, cj, pj, dj?) ← translateM { ctx' with dict := dIn } body
        if tj.hasFVar then throwError "translate: code depends on a field: {tj}"
        if cj.containsFVar hx.fvarId! then throwError "translate: a price depends on a match"
        let cj' ← if dataFs.isEmpty then pure cj else
          mkAdd cj (mkApp (mkConst ``Price.fields) (mkNatLit dataFs.size))
        let dj ← dj?.mapM fun dj ↦ do
          if dj.containsFVar hx.fvarId! then throwError "translate: a dictionary depends on a match"
          let own ← match ← dictOf? body with
            | some δ => sameDict dj δ
            | none => pure false
          return (← mkLambdaFVars fields dj, own, some dj == dIn)
        return some (tj, ← mkLambdaFVars fields cj', ← mkLambdaFVars (fields.push hx) pj,
          dataFs.size, dj)
    let some (tj, cj, pj, ar, dj) := r | return none
    alts := alts.push tj
    arities := arities.push ar
    costLams := costLams.push cj
    pfLams := pfLams.push pj
    if let some (dl, own, same) := dj then
      dictLams := dictLams.push dl
      carried := carried && own
      kept := kept && same
  let altsE ← alts.foldrM (fun a l ↦ mkAppM ``List.cons #[a, l])
    (← mkAppOptM ``List.nil #[mkConst ``LeanVM.Ram.Lang.Term])
  let aritiesE ← arities.foldrM (fun a l ↦ mkAppM ``List.cons #[mkNatLit a, l])
    (← mkAppOptM ``List.nil #[mkConst ``Nat])
  let code := mkApp3 (mkConst ``LeanVM.Ram.Lang.Term.case) t0 altsE aritiesE
  let constMotive (ty : Expr) : MetaM Expr := do
    withLocalDeclD `x (← inferType major) fun y ↦ mkLambdaFVars #[y] ty
  let costOf (x : Expr) : MetaM Expr := do
    let cases := mkAppN (mkConst casesOn (Level.one :: lvls))
      (params ++ #[← constMotive (mkConst ``Nat), x] ++ costLams)
    mkAdd (← mkAdd c0 cases) (mkConst ``Price.case)
  let encOf (x : Expr) : MetaM Expr := do mkAppM ``MachineEncoding.encodeValue #[← valOf x]
  -- the dictionaries before and after the split at `x`
  let dictsAt (x : Expr) : MetaM (Option (Expr × Expr)) := do
    let (some d, some d₁) := (ctx.dict, d₁?) | return none
    if carried then return (d, ·) <$> (← dictOf? (← valOf x))
    if kept then return some (d, d₁)
    return some (d, mkAppN (mkConst casesOn (Level.one :: lvls))
      (params ++ #[← constMotive (mkConst ``Dict), x] ++ dictLams))
  -- the proof, by cases on the value
  let pmotive ← withLocalDeclD `x (← inferType major) fun x ↦ do
    mkLambdaFVars #[x]
      (← mkArrow (← mkEq major x) (judg ctx.env code (← encOf x) (← costOf x) (← dictsAt x)))
  let mut minorPfs : Array Expr := #[]
  for ctorName in indVal.ctors, j in [0:nc] do
    let ctorTy ← instantiateForall (← inferType (mkConst ctorName lvls)) params
    let mp ← forallTelescopeReducing ctorTy fun fields _ ↦ do
      let ctorApp := mkAppN (mkAppN (mkConst ctorName lvls) params) fields
      let mask ← dataMask fields
      let dataFs := (fields.zip mask).filterMap fun (f, m) ↦ if m then some f else none
      withLocalDeclD `hx (← mkEq major ctorApp) fun hx ↦ do
        let fs ← encList dataFs
        -- the scrutinee's run at `C fields`, ending with the branch's dictionary
        let dIn? := if rebind then fields[0]? else d₁?
        let dsIn := match ctx.dict, dIn? with
          | some d, some dIn => some (d, dIn)
          | _, _ => none
        let rmotive ← withLocalDeclD `z (← inferType major) fun z ↦ do
          let ds ← match ctx.dict, d₁? with
            | some d, some d₁ =>
              pure (some (d, ← if rebind then mkAppM ``Prod.fst #[z] else pure d₁))
            | _, _ => pure none
          mkLambdaFVars #[z] (judg ctx.env t0 (← mkAppM ``MachineEncoding.encodeValue #[z]) c0 ds)
        let ctorV := mkApp2 (mkConst ``MachineValue.constructor) (mkNatLit j) fs
        let h0 ← mkExpectedTypeHint (← mkEqNDRec rmotive p0 hx) (judg ctx.env t0 ctorV c0 dsIn)
        let ha ← mkEqRefl (← mkAppM ``Option.some #[alts[j]!])
        let har ← mkEqRefl (← mkAppM ``Option.some #[mkNatLit dataFs.size])
        let pj := pfLams[j]!.beta (fields.push hx)
        let env' ← mkAppM ``HAppend.hAppend #[fs, ctx.env]
        let m := mkNatLit dataFs.size
        let hm ← mkExpectedTypeHint (← mkEqRefl m) (← mkEq (← mkAppM ``List.length #[fs]) m)
        let pf ← match runsSParts? (← inferType pj), dsIn with
          | some (_, _, _, _, w, dj, cj), some (d, dIn) =>
            if dataFs.isEmpty then
              pure (mkAppN (mkConst ``case0S) #[ctx.P, ctx.env, d, dIn, dj, t0, alts[j]!, altsE,
                aritiesE, mkNatLit j, w, c0, cj, h0, ha, har, pj])
            else
              let pj ← mkExpectedTypeHint pj
                (mkAppN (mkConst ``RunsS) #[ctx.P, env', dIn, alts[j]!, w, dj, cj])
              pure (mkAppN (mkConst ``caseAtS) #[ctx.P, ctx.env, d, dIn, dj, t0, alts[j]!, altsE,
                aritiesE, mkNatLit j, fs, w, c0, cj, m, h0, ha, har, pj, hm])
          | _, _ =>
            let some (_, _, _, w, cj) := runsParts? (← inferType pj) | throwError "not a run"
            if dataFs.isEmpty then
              pure (mkAppN (mkConst ``case0) #[ctx.P, ctx.env, t0, alts[j]!, altsE, aritiesE,
                mkNatLit j, w, c0, cj, h0, ha, har, pj])
            else
              let pj ← mkExpectedTypeHint pj
                (mkAppN (mkConst ``Runs) #[ctx.P, env', alts[j]!, w, cj])
              pure (mkAppN (mkConst ``caseAt) #[ctx.P, ctx.env, t0, alts[j]!, altsE, aritiesE,
                mkNatLit j, fs, w, c0, cj, m, h0, ha, har, pj, hm])
        mkLambdaFVars (fields.push hx) pf
    minorPfs := minorPfs.push mp
  let pf := mkApp (mkAppN (mkConst casesOn (Level.zero :: lvls))
    (params ++ #[pmotive, major] ++ minorPfs)) (← mkEqRefl major)
  let cost ← costOf major
  let ds ← dictsAt major
  return some (code, cost, ← mkExpectedTypeHint pf
    (judg ctx.env code (← mkAppM ``MachineEncoding.encodeValue #[e]) cost ds), ds.map (·.2))

/-- A `casesOn` with a constant motive. -/
partial def translateCases (ctx : Ctx) (casesOn : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Option Expr)) := do
  let indVal ← getConstInfoInduct casesOn.getPrefix
  let np := indVal.numParams
  let nc := indVal.ctors.length
  let args := e.getAppArgs
  unless indVal.numIndices == 0 && args.size == np + 2 + nc do return none
  let motive ← Core.betaReduce args[np]!
  let constMotive ← lambdaTelescope motive fun xs b ↦
    pure !(b.hasAnyFVar (xs.contains <| .fvar ·))
  unless constMotive do return none
  let major := args[np + 1]!
  let minors := args.extract (np + 2) (np + 2 + nc)
  translateCasesCore ctx major (fun j fields ↦ pure (mkAppN minors[j]! fields))
    (fun x ↦ pure (mkAppN e.getAppFn (args.set! (np + 1) x))) e

/-- A sparse `casesOn` (arms for some constructors, a catch-all with a proof that the value is
none of them), as a full case split: the catch-all at each other constructor, its proof by
`decide`. -/
partial def translateSparse (ctx : Ctx) (f : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Option Expr)) := do
  let some info ← getSparseCasesOnInfo f | return none
  let args := e.getAppArgs
  unless args.size == info.arity do return none
  let major := args[info.majorPos]!
  let indVal ← getConstInfoInduct info.indName
  let np := indVal.numParams
  let motive ← Core.betaReduce args[np]!
  let constMotive ← lambdaTelescope motive fun xs b ↦
    pure !(b.hasAnyFVar (xs.contains <| .fvar ·))
  unless constMotive do return none
  let nArms := info.insterestingCtors.size
  -- the catch-all's hypothesis names the value: every occurrence of `major` is replaced
  let at_ (x : Expr) : Array Expr :=
    args.map fun a ↦ a.replace fun s ↦ if s == major then some x else none
  let bodyOf (j : Nat) (fields : Array Expr) : MetaM Expr := do
    let ctorName := indVal.ctors[j]!
    let majTy ← whnf (← inferType major)
    let ctorApp := mkAppN (mkAppN (mkConst ctorName majTy.getAppFn.constLevels!)
      majTy.getAppArgs) fields
    let argsC := at_ ctorApp
    let arms := argsC.extract (info.majorPos + 1) (info.majorPos + 1 + nArms)
    let catchAll := argsC[info.majorPos + 1 + nArms]!
    match info.insterestingCtors.idxOf? ctorName with
    | some k => pure (mkAppN arms[k]! fields)
    | none =>
      let hTy ← whnfR (← inferType catchAll)
      let .forallE _ hyp _ _ := hTy | throwError "sparse casesOn: unexpected catch-all {hTy}"
      let hyp' ← deltaExpand hyp (· == ``Nat.hasNotBit)
      let pf ← mkExpectedTypeHint (← mkDecideProof hyp') hyp
      pure (mkApp catchAll pf)
  translateCasesCore ctx major bodyOf (fun x ↦ pure (mkAppN e.getAppFn (at_ x))) e

/-- Whether the non-recursive definition `f` (applied in `e` to all its parameters) is compiled to
a function of its own rather than unfolded: a large body (more than `outlineSize` nodes), not an
instance, a projection, a matcher or a reducible definition. -/
partial def shouldOutline (f : Name) (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let some (.defnInfo info) := env.find? f | return false
  if (← isInstance f) || (← getProjectionFnInfo? f).isSome || (← Meta.isMatcher f) then
    return false
  if (← getReducibilityStatus f) == .reducible then return false
  let arity ← forallTelescopeReducing info.type fun xs _ ↦ pure xs.size
  unless e.getAppNumArgs == arity do return false
  return info.value.approxDepth.toNat > 0 && exprSize info.value > outlineSize
where
  outlineSize : Nat := 40
  exprSize (e : Expr) : Nat := Id.run do
    let mut n := 0
    let mut stack := [e]
    while !stack.isEmpty && n ≤ outlineSize do
      match stack with
      | [] => break
      | x :: rest =>
        stack := rest
        n := n + 1
        match x with
        | .app f a => stack := f :: a :: stack
        | .lam _ t b _ | .forallE _ t b _ => stack := t :: b :: stack
        | .letE _ t v b _ => stack := t :: v :: b :: stack
        | .mdata _ b => stack := b :: stack
        | .proj _ _ b => stack := b :: stack
        | _ => pure ()
    return n

/-- Whether `f`'s unfolding mentions `f`. -/
partial def isRecursive (f : Name) : MetaM Bool := do
  let some eqn ← unfoldEqnFor? f | return false
  let ty := (← getConstInfo eqn).type
  return (ty.getForallBody.eq?.map fun (_, _, r) ↦ r.containsConst (· == f)).getD false

/-- Compile the recursive `f` of the call `e`: at its types and instances fixed up to its last
instance argument (its types otherwise parameters), with the first measure among the sizes of
its encoded parameters (a natural number itself) that its recursive calls decrease. -/
partial def compileOnDemand (ctx : Ctx) (f : Name) (e : Expr) : MetaM (Option CompiledFn) := do
  let recursive ← isRecursive f
  unless recursive || (← shouldOutline f e) do return none
  let info ← getConstInfo f
  let args := e.getAppArgs
  -- the static prefix: up to the last instance argument, or closed argument of a type without
  -- an encoding (a context of functions, fixed at compile time)
  let bis ← forallTelescopeReducing info.type fun xs _ ↦
    xs.mapM fun x ↦ x.fvarId!.getBinderInfo
  let mut lastStatic := 0
  for h : j in [0:args.size] do
    let a := args[j]
    let isInst := (bis[j]?.map (·.isInstImplicit)).getD false
    let typeFormer ← isTypeFormerType (← inferType a)
    -- a type (of sort `Type`) is a parameter of the compiled function (its encoding an instance
    -- hypothesis), so that one function serves every type; other type formers are fixed
    let isType := (← whnf (← inferType a)).isSort && !(← isProp a)
    if typeFormer && !isType && !a.hasFVar then lastStatic := j + 1
    let noEnc ← if a.hasFVar || typeFormer || (← isProp (← inferType a)) then pure false
      else do
      let ty ← inferType a
      if (← whnf ty).isForall then pure false
      else
        try pure (← synthInstance? (← mkAppM ``MachineEncoding #[ty])).isNone
        catch _ => pure true
    if isInst || noEnc then lastStatic := j + 1
  let static := args.extract 0 lastStatic
  if static.any (·.hasFVar) then
    -- an outlined definition whose instances mention its arguments: unfolded instead
    unless recursive do return none
    throwError "compile {f}: its types or instances are not closed"
  return some (← compileChain f (mkAppN e.getAppFn static) recursive ctx.reserved)

/-- Compile `term` (`f` at its static arguments) as `f`'s next chain (`chainName`), at the next
free index past `reserved`: a recursive `f` with the first measure its recursive calls decrease
(the registered one, else the sizes of its encoded parameters). -/
partial def compileChain (f : Name) (term : Expr) (recursive : Bool) (reserved : Array Nat) :
    MetaM CompiledFn := do
  let ty ← inferType term
  let static := term.getAppArgs
  let measures ← forallTelescopeReducing ty fun xs _ ↦ do
    let mut out := #[]
    for x in xs do
      if (← paramKind (← inferType x)) == .enc then
        let xty ← whnfR (← inferType x)
        let m ← if ← isDefEq xty (mkConst ``Nat) then pure x
          else if xty.isAppOf ``List then mkAppM ``List.length #[x]
          else if xty.isAppOf ``Array then mkAppM ``Array.size #[x]
          else mkAppM ``SizeOf.sizeOf #[x]
        out := out.push (← mkLambdaFVars xs m)
    return out
  -- a registered measure first
  let measures ← match (measureExt.getState (← getEnv)).find? f with
    | some mReg => do
      let m ← forallTelescopeReducing ty fun xs _ ↦ do
        mkLambdaFVars xs (← Core.betaReduce (mkAppN mReg (static ++ xs)))
      pure (#[m] ++ measures)
    | none => pure measures
  let name ← chainName f
  unless recursive do
    let idx ← nextIndex reserved
    return ← withLCtx {} {} (compileFn name term idx none reserved)
  let mut errs : Array MessageData := #[]
  for m in measures do
    let st ← saveState
    try
      let idx ← nextIndex reserved
      return ← withLCtx {} {} (compileFn name term idx (some m) reserved)
    catch ex =>
      st.restore
      errs := errs.push ex.toMessageData
  throwError "compile {f}: no measure its recursive calls decrease: {errs}"

/-- The code and price a run's proof states. -/
partial def parts (pf : Expr) : MetaM (Expr × Expr × Expr) := do
  let ty ← instantiateMVars (← inferType pf)
  let some (_, _, t, _, cost) := runsParts? ty | throwError "not a run: {ty}"
  return (t, cost, pf)

/-- The translations of the arguments (an encoded value, or a closure: its code, value and proof
already built), as a run of the list: the codes, the values, the price, the proof. -/
partial def translateList (ctx : Ctx) (es : List (Expr ⊕ (Expr × Expr × Expr × Expr))) :
    MetaM (Expr × Expr × Expr × Expr) := do
  match es with
  | [] =>
    let ts ← mkAppOptM ``List.nil #[mkConst ``LeanVM.Ram.Lang.Term]
    let vs ← mkAppOptM ``List.nil #[mkConst ``MachineValue]
    return (ts, vs, mkNatLit 0, ← mkAppOptM ``RunsList.nil #[ctx.P, ctx.env])
  | a :: es =>
    let (t, v, c, p) ← match a with
      | .inl e => do
        let (t, c, p) ← translate ctx e
        pure (t, ← mkAppM ``MachineEncoding.encodeValue #[e], c, p)
      | .inr r => pure r
    let (ts, vs, cs, ps) ← translateList ctx es
    let pf ← mkAppOptM ``RunsList.cons #[ctx.P, ctx.env, t, ts, v, vs, c, cs, p, ps]
    return (← mkAppM ``List.cons #[t, ts], ← mkAppM ``List.cons #[v, vs], ← mkAdd c cs, pf)

/-- The price of a compiled function at `args` (its parameters' values), `pfn i` the price of
its function parameter `i`. -/
partial def priceCall (cf : CompiledFn) (args : Array Expr) (pfn : Nat → MetaM Expr) :
    MetaM Expr := do
  let mut out := #[]
  for a in cf.priceArgs do
    match a with
    | .param i => out := out.push args[i]!
    | .pfn i => out := out.push (← pfn i)
    | .inst i => out := out.push (← synthInstance (← mkAppM ``MachineEncoding #[args[i]!]))
  return mkAppN (mkConst cf.price) out

/-- A function argument as a closure: a closure of the environment passed on, or a lambda (its
free variables captured) compiled to a function of its own. Returns the code, the value, the
price, the run's proof, the closure's price function and the hypothesis
`∀ a…, RunsApp P v [encodeValue a…] (encodeValue (f a…)) (pf a…)`. -/
partial def closureOf (ctx : Ctx) (f : Expr) (arity : Nat) :
    MetaM (Expr × Expr × Expr × Expr × Expr × Expr) := do
  -- a closure of the environment
  for h : i in [0:ctx.vals.size] do
    if let .fn g v pf hf _ := ctx.vals[i] then
      if g == f then
        let hget ← mkEqRefl (← mkAppM ``Option.some #[v])
        let (t, c, pv) ←
          parts (← mkAppOptM ``Rule.rawVar #[ctx.P, ctx.env, mkNatLit i, v, hget])
        return (t, v, c, pv, pf, hf)
  -- a lambda: lifted
  let fty ← inferType f
  forallBoundedTelescope fty arity fun ps _ ↦ do
    let body ← Core.betaReduce (mkAppN f ps)
    -- values bound by `let` (in the environment by value) that the lambda uses: captured, so
    -- that the lambda reads them instead of recomputing them; abstracted as parameters (the
    -- larger first, a value inside another replaced with it)
    let mut cands : Array Expr := #[]
    for en in ctx.vals do
      if let .enc x := en then
        if !x.isFVar && !x.hasLooseBVars && (← natLit? x).isNone && !cands.contains x &&
            (body.find? (· == x)).isSome then
          cands := cands.push x
    -- a partial application's data arguments are evaluated once, when the closure is made
    unless f.isLambda do
      for a in f.getAppArgs do
        if a.isFVar || a.hasLooseBVars || cands.contains a || (← natLit? a).isSome then continue
        let aty ← inferType a
        if (← isProp aty) || (← isType a) || (← whnf aty).isForall ||
            (← isClass? aty).isSome then
          continue
        let some _ ←
            (try synthInstance? (← mkAppM ``MachineEncoding #[aty]) catch _ => pure none)
          | continue
        cands := cands.push a
    -- kept when abstracting it leaves the lambda well typed (a value may occur in types)
    -- (one only inside a larger value kept is not)
    let mut used : Array Expr := #[]
    let mut rest := body
    for x in cands.qsort fun a b ↦ a.approxDepth > b.approxDepth do
      unless (rest.find? (· == x)).isSome do continue
      let ok ← withLocalDeclD `c (← inferType x) fun y ↦ do
        let b := body.replace fun s ↦ if s == x then some y else none
        isTypeCorrect (← mkLambdaFVars (#[y] ++ ps) b)
      if ok then
        used := used.push x
        rest := rest.replace fun s ↦ if s == x then some (mkConst ``Unit.unit) else none
    let letVals := used
    let letDecls ← letVals.mapIdxM fun i x ↦ do
      pure (Name.mkSimple s!"cap{i}", ← inferType x)
    withLocalDeclsDND letDecls fun ys ↦ do
    let body' := (letVals.zip ys).foldl (fun b (x, y) ↦
      b.replace fun s ↦ if s == x then some y else none) body
    -- the values captured, the lambda does not touch a dictionary (no closure holds one)
    if ← touchesDict body' then
      throwError "closure: {f} touches a dictionary (no closure holds one)"
    -- a recursive call in a value bound by `let` is captured, not called
    if let some self := ctx.self then
      if (body'.find? fun s ↦ s.getAppFn == self.term.getAppFn).isSome then
        throwError "closure: a lambda calling the function being compiled is not supported yet"
    -- with the variables their types mention (a memory's size `κ`)
    let fvs0 := (← body'.collectFVars.run {}).2.fvarIds ++ ps.map (·.fvarId!)
    let tys ← fvs0.mapM fun x ↦ x.getType
    let fvs := (← (mkAppN body' tys).collectFVars.run {}).2.fvarIds.filter fun x ↦
      !ps.contains (.fvar x) && !ys.contains (.fvar x)
    let caps := (ctx.vals.filter fun en ↦ match en with
      | .enc x => x.isFVar && fvs.contains x.fvarId!
      | .fn g .. => g.isFVar && fvs.contains g.fvarId!) ++ letVals.map Entry.enc
    let capFvs : Array Expr := (caps.extract 0 (caps.size - letVals.size)).map (fun en ↦
      match en with
      | .enc x => x
      | .fn g .. => g) ++ ys
    for x in fvs do
      unless capFvs.contains (.fvar x) || ctx.types.contains (.fvar x) do
        throwError "closure: free variable {Expr.fvar x} of {f} is not in the environment"
    let lam ← instantiateMVars (← mkLambdaFVars (ctx.types ++ capFvs ++ ps) body')
    let nt := ctx.types.size
    let encAt := (caps.zipIdx.filterMap fun (en, j) ↦ match en with
        | .enc _ => some (nt + j)
        | .fn .. => none) ++ (Array.range ps.size).map (nt + caps.size + ·)
    -- the same lambda compiled before: reused
    let reg := compiledExt.getState (← getEnv)
    let prior := reg.foldl (fun acc _ fs ↦ acc <|> fs.find? (·.lam? == some lam)) none
    let cf ← match prior with
      | some cf => pure cf
      | none => do
        let k ← ctx.lams.modifyGet fun n ↦ (n, n + 1)
        let name := ctx.base.str s!"lam{k}"
        let idx ← nextIndex ctx.reserved
        withLCtx {} {} (compileFn name lam idx none ctx.reserved encAt)
    -- the closure: function `cf.index` with the captures' values
    let mut capArgs : Array (Expr ⊕ (Expr × Expr × Expr × Expr)) := #[]
    for en in caps do
      match en with
      | .enc x => capArgs := capArgs.push (.inl x)
      | .fn g _ _ _ arity =>
        let (t, v, c, p, _, _) ← closureOf ctx g arity
        capArgs := capArgs.push (.inr (t, v, c, p))
    let (ts, us, c, pl) ← translateList ctx capArgs.toList
    let j ← idxExpr cf.index cf.body
    let (t, cost, pf) ←
      parts (mkAppN (mkConst ``Runs.closure) #[ctx.P, ctx.env, j, ts, us, c, pl])
    let v ← mkAppM ``MachineValue.closure #[j, us]
    -- the price and the hypothesis, from the lifted function's spec
    let hInc ← ctx.premise cf.deps
    let lamArgs := ctx.types ++ (caps.map fun en ↦ match en with
      | .enc x => x
      | .fn g .. => g)
    let capPfn (i : Nat) : MetaM Expr := do
      match caps[i - nt]? with
      | some (.fn _ _ pg _ _) => pure pg
      | _ => throwError "closure: no price for parameter {i}"
    let mut specArgs := #[ctx.P, hInc]
    for ty in ctx.types do
      specArgs := specArgs ++ #[ty, ← synthInstance (← mkAppM ``MachineEncoding #[ty])]
    for en in caps do
      match en with
      | .enc x => specArgs := specArgs.push x
      | .fn g v pg hf _ => specArgs := specArgs ++ #[g, v, pg, hf]
    let nCap := mkNatLit us.listLit?.get!.2.length
    let mkFor (qs : Array Expr) : MetaM (Expr × Expr) := do
      let spec := mkAppN (mkConst cf.spec) (specArgs ++ qs)
      let pr ← priceCall cf (lamArgs ++ qs) capPfn
      let vs ← encList qs
      let w ← mkAppM ``MachineEncoding.encodeValue #[← Core.betaReduce (mkAppN f qs)]
      let spec ← mkExpectedTypeHint spec (mkAppN (mkConst ``RunsBody)
        #[ctx.P, j, ← mkAppM ``HAppend.hAppend #[us, vs], w, pr])
      let hb ← mkAppOptM ``RunsApp.of_body #[ctx.P, j, us, vs, w, pr, spec]
      return (← mkAdd pr (mkApp (mkConst ``Price.capture) nCap), hb)
    -- a parameter's type may name the earlier parameters (a dependent function)
    let (pfn, hf) ← withLocalDeclsD (← ps.mapM fun p ↦ do
        pure ((← p.fvarId!.getUserName), fun prev ↦ do
          return (← inferType p).replaceFVars (ps.extract 0 prev.size) prev)) fun qs ↦ do
      let (pr, hb) ← mkFor qs
      return (← mkLambdaFVars qs pr, ← mkLambdaFVars qs hb)
    let hfTy ← runsAppType ctx.P f v pfn fty
    return (t, v, cost, pf, pfn, ← mkExpectedTypeHint hf hfTy)

/-- A call of a compiled function: its spec at the arguments, the premise `Includes P deps`
left to the end. -/
partial def translateCall (ctx : Ctx) (cf : CompiledFn) (args : Array Expr) :
    MetaM (Expr × Expr × Expr) := do
  let mut items : Array (Expr ⊕ (Expr × Expr × Expr × Expr)) := #[]
  let mut specArgs : Array Expr := #[]
  for (a, k) in args.zip cf.params do
    match k with
    | .enc | .fixed =>
      items := items.push (.inl a)
      specArgs := specArgs.push a
    | .fn arity =>
      let (t, v, c, p, pf, hf) ← closureOf ctx a arity
      items := items.push (.inr (t, v, c, p))
      specArgs := specArgs ++ #[a, v, pf, hf]
    | .type => specArgs := specArgs ++ #[a, ← synthInstance (← mkAppM ``MachineEncoding #[a])]
    | .proof => specArgs := specArgs.push a
    | .dict => throwError "translate: a call of {cf.head} outside a function of a dictionary"
  let (_, _, _, pl) ← translateList ctx items.toList
  let hInc ← ctx.premise cf.deps
  let spec := mkAppN (mkConst cf.spec) (#[ctx.P, hInc] ++ specArgs)
  parts (← mkAppM ``Rule.call #[pl, spec])

/-- A call of a compiled function of a dictionary: the arguments threading it, ending with the
one passed, then its spec. -/
partial def translateCallS (ctx : Ctx) (cf : CompiledFn) (args : Array Expr) :
    MetaM (Expr × Expr × Expr × Expr) := do
  let mut items : Array (Expr ⊕ (Expr × Expr × Expr × Expr)) := #[]
  let mut specArgs : Array Expr := #[]
  let mut dArg : Option Expr := none
  for (a, k) in args.zip cf.params do
    match k with
    | .enc | .fixed | .dict =>
      items := items.push (.inl a)
      specArgs := specArgs.push a
      if k == .dict then dArg := some a
    | .fn arity =>
      let (t, v, c, p, pf, hf) ← closureOf ctx a arity
      items := items.push (.inr (t, v, c, p))
      specArgs := specArgs ++ #[a, v, pf, hf]
    | .type => specArgs := specArgs ++ #[a, ← synthInstance (← mkAppM ``MachineEncoding #[a])]
    | .proof => specArgs := specArgs.push a
  let (_, _, _, pl, d₁) ← translateListS ctx items.toList
  let some da := dArg | throwError "translateCallS: {cf.head} takes no dictionary"
  unless ← sameDict d₁ da do
    throwError "translate: the call of {mkConst cf.head} is not on the current dictionary {d₁}"
  let hInc ← ctx.premise cf.deps
  let spec := mkAppN (mkConst cf.spec) (#[ctx.P, hInc] ++ specArgs)
  partsS (← mkAppM ``RunsS.call #[pl, spec])

/-- `translateList` threading the dictionary: the codes, the values, the price, the proof, and
the dictionary after. -/
partial def translateListS (ctx : Ctx) (es : List (Expr ⊕ (Expr × Expr × Expr × Expr))) :
    MetaM (Expr × Expr × Expr × Expr × Expr) := do
  let some d := ctx.dict | throwError "translateListS: no dictionary"
  match es with
  | [] =>
    let ts ← mkAppOptM ``List.nil #[mkConst ``LeanVM.Ram.Lang.Term]
    let vs ← mkAppOptM ``List.nil #[mkConst ``MachineValue]
    return (ts, vs, mkNatLit 0, ← mkAppOptM ``RunsListS.nil #[ctx.P, ctx.env, d], d)
  | a :: es =>
    let (t, v, c, p, d₁) ← match a with
      | .inl e => do
        let (t, c, p, d₁) ← translateS ctx e
        pure (t, ← mkAppM ``MachineEncoding.encodeValue #[e], c, p, d₁)
      | .inr (t, v, c, p) =>
        pure (t, v, c, ← mkAppOptM ``Runs.toS #[ctx.P, ctx.env, d, none, none, none, p], d)
    let (ts, vs, cs, ps, d₂) ← translateListS { ctx with dict := some d₁ } es
    let pf ← mkAppOptM ``RunsListS.cons
      #[ctx.P, ctx.env, d, d₁, d₂, t, ts, v, vs, c, cs, p, ps]
    return (← mkAppM ``List.cons #[t, ts], ← mkAppM ``List.cons #[v, vs], ← mkAdd c cs, pf, d₂)

/-- A recursive call: the induction hypothesis at the arguments, the decrease by a tactic, the
price `if m y < m x then pr y else 0` (the guard true here). The function arguments must be the
function's own. In a function of a dictionary, the arguments thread it, ending with the one
passed; the last component is the dictionary after. -/
partial def translateSelfCall (ctx : Ctx) (self : SelfInfo) (e : Expr) :
    MetaM (Expr × Expr × Expr × Option Expr) := do
  let args := e.getAppArgs.extract self.term.getAppNumArgs e.getAppNumArgs
  let mut items : Array (Expr ⊕ (Expr × Expr × Expr × Expr)) := #[]
  let mut encArgs : Array Expr := #[]
  let mut dArg : Option Expr := none
  for ((a, x), k) in (args.zip self.args).zip self.kinds do
    match k with
    | .enc | .dict =>
      items := items.push (.inl a)
      encArgs := encArgs.push a
      if k == .dict then dArg := some a
    | .fn arity =>
      unless a == x do throwError "a recursive call changes the function argument {x}"
      let (t, v, c, p, _, _) ← closureOf ctx a arity
      items := items.push (.inr (t, v, c, p))
    | .type =>
      unless a == x do throwError "a recursive call changes the type argument {x}"
    | .proof => throwError "a recursive function with a proof parameter {x}: not supported"
    | .fixed =>
      unless a == x do throwError "a recursive call changes the fixed argument {x}"
      items := items.push (.inl a)
  let y ← mkTuple encArgs
  let dec ← cleanTuples
    (← mkAppM ``LT.lt #[self.measure.beta #[y], self.measure.beta #[self.x]])
  let decPf ← proveByTactic dec
  let pr := mkApp self.price y
  let inst ← synthInstance (mkApp (mkConst ``Decidable) dec)
  let guarded := mkAppN (mkConst ``ite [1]) #[mkConst ``Nat, dec, inst, pr, mkNatLit 0]
  let hif := mkAppN (mkConst ``if_pos [1]) #[dec, inst, decPf, mkConst ``Nat, pr, mkNatLit 0]
  let ihY := mkAppN self.ih #[y, decPf]
  -- the body's run at the guarded price
  let guard (ofEq : Name) (judg : Name) (n : Nat) : MetaM Expr := do
    let hb ← mkAppM ofEq #[ihY, ← mkEqSymm hif]
    let hbTy ← inferType hb
    unless hbTy.isAppOfArity judg n do throwError "not a body's run: {hbTy}"
    mkExpectedTypeHint hb
      (← cleanTuples (mkAppN (mkConst judg) ((hbTy.getAppArgs.extract 0 (n - 1)).push guarded)))
  match dArg with
  | none =>
    let (_, _, _, pl) ← translateList ctx items.toList
    let (t, c, p) ← parts (← mkAppM ``Rule.call #[pl, ← guard ``RunsBody.of_eq ``RunsBody 5])
    return (t, c, p, none)
  | some da =>
    let (_, _, _, pl, d₁) ← translateListS ctx items.toList
    unless ← sameDict d₁ da do
      throwError "translate: {e} is not on the current dictionary {d₁}"
    let (t, c, p, d') ←
      partsS (← mkAppM ``RunsS.call #[pl, ← guard ``RunsBodyS.of_eq ``RunsBodyS 7])
    return (t, c, p, some d')

/-- The rule `rule` applied to `e`, if its conclusion's value unifies with `encodeValue e` and its
premises are solved. -/
partial def tryRule (ctx : Ctx) (rule : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let s ← saveState
  let info ← getConstInfo rule
  let lvls ← info.levelParams.mapM fun _ ↦ mkFreshLevelMVar
  let ty := info.type.instantiateLevelParams info.levelParams lvls
  -- not reducing: a run is a `∀` of its own
  let (args, _, concl) ← forallMetaTelescope ty
  let some (P, env, t, v, c) := runsParts? concl | throwError "rule {rule} does not conclude a run"
  let target ← mkAppM ``MachineEncoding.encodeValue #[e]
  unless (← isDefEq P ctx.P) && (← isDefEq env ctx.env) && (← matchValue v target) do
    s.restore
    return none
  -- instances whose class is known now, before the premises read them
  for a in args do
    unless (← a.mvarId!.isAssigned) do
      let aty ← instantiateMVars (← inferType a)
      if !aty.hasMVar && (← isClass? aty).isSome then
        a.mvarId!.assign (← synthInstance aty)
  for a in args do
    if (← a.mvarId!.isAssigned) then continue
    let aty ← instantiateMVars (← inferType a)
    if (← isProp aty) then
      unless ← solvePremise ctx a.mvarId! aty do
        s.restore
        return none
  for a in args do
    unless (← a.mvarId!.isAssigned) do
      let aty ← instantiateMVars (← inferType a)
      if (← isClass? aty).isSome then
        a.mvarId!.assign (← synthInstance aty)
  let pf ← instantiateMVars (mkAppN (mkConst rule lvls) args)
  let t ← instantiateMVars t
  let c ← instantiateMVars c
  -- the callees' `Includes` premises stay open until the end; nothing else may
  if t.hasMVar || c.hasMVar then
    s.restore
    throwError "translate: rule {rule} left the code or the price open: {t}, {c}"
  return some (t, c, pf)

/-- The context of a premise's environment `env`: the context's, with values in front. -/
partial def premiseCtx (ctx : Ctx) (env : Expr) : MetaM Ctx := do
  let mut ctx' := ctx
  let mut e ← instantiateMVars env
  let mut front : Array Expr := #[]
  let base ← instantiateMVars ctx.env
  while e.isAppOfArity ``List.cons 3 do
    if e == base then break
    let hd := e.appFn!.appArg!
    match encArg? hd with
    | some y => front := front.push y
    | none => throwError "an environment entry is not an encoding: {hd}"
    e := e.appArg!
  for y in front.reverse do
    ctx' ← ctx'.push y
  return ctx'

/-- A premise of a rule: a run (under binders and hypotheses), solved by translating its value;
anything else by `rfl`. -/
partial def solvePremise (ctx : Ctx) (g : MVarId) (ty : Expr) : MetaM Bool := do
  forallTelescope ty fun xs body ↦ do
    if let some (_, env, d₀, t, v, d₁, c) := runsSParts? body then
      let some x := encArg? v | throwError "a premise's value is not an encoding: {v}"
      let ctx' ← premiseCtx ctx env
      let (t', c', p', d') ← translateS { ctx' with dict := some (← instantiateMVars d₀) }
        (← instantiateMVars x)
      if t'.hasFVar then throwError "translate: code depends on a bound variable: {t'}"
      unless ← isDefEq t t' do throwError "premise: code mismatch {t} vs {t'}"
      unless ← isDefEq c c' do throwError "premise: price mismatch {c} vs {c'}"
      unless ← sameDict d₁ d' do return false
      g.assign (← mkLambdaFVars xs p')
      return true
    match runsParts? body with
    | some (_, env, t, v, c) =>
      let some x := encArg? v | throwError "a premise's value is not an encoding: {v}"
      let ctx' ← premiseCtx ctx env
      let (t', c', p') ← translate ctx' (← instantiateMVars x)
      if t'.hasFVar then throwError "translate: code depends on a bound variable: {t'}"
      unless ← isDefEq t t' do throwError "premise: code mismatch {t} vs {t'}"
      unless ← isDefEq c c' do throwError "premise: price mismatch {c} vs {c'}"
      g.assign (← mkLambdaFVars xs p')
      return true
    | none =>
      let some (_, a, _) := body.eq? | return false
      try
        g.assign (← mkLambdaFVars xs (← mkEqRefl a))
        return true
      catch _ => return false

/-- `translateS` in a function of a dictionary, `translate` otherwise (no dictionary after). -/
partial def translateM (ctx : Ctx) (e : Expr) : MetaM (Expr × Expr × Expr × Option Expr) := do
  if ctx.dict.isSome then
    let (t, c, p, d') ← translateS ctx e
    return (t, c, p, some d')
  let (t, c, p) ← translate ctx e
  return (t, c, p, none)

/-- **The translation threading the dictionary**, in a function of a dictionary: code, price, a
proof of `RunsS P env d t (encodeValue e) d' c` from the context's dictionary `d`, and `d'`. A value
of the environment, or one that does not touch a dictionary, by `translate` (`Runs.toS`); a `let`,
a call of a function of a dictionary, a match (a `casesOn` on a constructor reduced), a rule of
`rulesS`, a definition taking a dictionary (compiled or unfolded), a method of an instance (its
field) threading it; any other expression with a part that touches it (`hoistable?`) with that
part bound first. -/
partial def translateS (ctx : Ctx) (e : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let some d := ctx.dict | throwError "translateS: no dictionary"
  let e := (← instantiateMVars e).consumeMData.headBeta
  if ctx.holds e || !(← touchesDict e) then
    let (t, c, p) ← translate ctx e
    return (t, c, ← mkAppOptM ``Runs.toS #[ctx.P, ctx.env, d, none, none, none, p], d)
  -- the run stated at `e` (definitionally equal)
  let restate (r : Expr × Expr × Expr × Expr) : MetaM (Expr × Expr × Expr × Expr) := do
    let (t, c, p, d') := r
    return (t, c, ← mkExpectedTypeHint p (mkAppN (mkConst ``RunsS)
      #[ctx.P, ctx.env, d, t, ← mkAppM ``MachineEncoding.encodeValue #[e], d', c]), d')
  -- `let`: the value, then the body with the value in front
  if let .letE _ ty v b _ := e then
    if (← whnf ty).isForall || (← isProp ty) || (← isType v) || (← isClass? ty).isSome then
      return ← restate (← translateS ctx (b.instantiate1 v))
    return ← bindS ctx v (b.instantiate1 v) e
  -- a call of the function being compiled, or of a compiled function of a dictionary
  if let some self := ctx.self then
    if e.getAppFn == self.term.getAppFn &&
        e.getAppNumArgs == self.term.getAppNumArgs + self.args.size then
      if let (t, c, p, some d') ← translateSelfCall ctx self e then return (t, c, p, d')
  let inlined ← givenSelfLambda ctx e
  -- a call whose dictionary argument is computed here (a branch, a `let`, a call): bound first
  let dictArgFirst (cf : CompiledFn) (args : Array Expr) :
      MetaM (Option (Expr × Expr × Expr × Expr)) := do
    let some j := cf.params.idxOf? .dict | return none
    let some a := args[j]? | return none
    if a.isFVar || ctx.holds a then return none
    trace[ram.compile] "dictionary argument {a}"
    let some s ← hoistable? ctx a true | return none
    return some (← bindS ctx s e e)
  if let some (cf, args) ← findCompiled? e then
    if cf.params.contains .dict && !inlined then
      if let some r ← dictArgFirst cf args then return r
      return ← translateCallS ctx cf args
  if let .const f _ := e.getAppFn then
    let env ← getEnv
    if ← Meta.isMatcher f then
      if let some e' ← delta? e (· == f) then
        return ← restate (← translateS ctx (← Core.betaReduce e'))
    if isCasesOnRecursor env f then
      if let some (t, c, p, some d') ← translateCases ctx f e then return (t, c, p, d')
      if let some e' ← iotaCtor? e then
        return ← restate (← translateS ctx (← unfoldMatchers e'.headBeta))
    if isSparseCasesOn env f then
      if let some (t, c, p, some d') ← translateSparse ctx f e then return (t, c, p, d')
    -- `Nat.casesOn` runs its scrutinee's code twice: one touching the dictionary bound first
    if f == ``Nat.casesOn && e.getAppNumArgs ≥ 2 then
      let n := e.getArg! 1
      if !n.hasLooseBVars && !ctx.holds n && (← touchesDict n) then return ← bindS ctx n e e
    let pair := (← dictOf? e).any (· != e)
    for (key, rule, ruleP) in rulesS do
      if key == f then
        if let some r ← tryRuleS ctx (if pair then ruleP else rule) e then return r
    if f == ``Dict.get || f == ``Dict.set then
      -- the dictionary read or written computed here: bound first
      if let some s ← hoistable? ctx e false then return ← bindS ctx s e e
      throwError "translate: {e} is not on the current dictionary {d}"
    -- a callee given a closure reading the dictionary: a recursive one specialized at it, a
    -- non-recursive one unfolded, the closure applied in place (`isRecursive` only then)
    if ← closesOverDict ctx e then
      if ← isRecursive f then
        if let some e' ← specializeDict? ctx d e then
          return ← restate (← translateS ctx e')
      else
        trace[ram.compile] "unfold at a closure of the dictionary: {f}"
        if let some e' ← unfoldApp? e then
          return ← restate (← translateS ctx (← unfoldMatchers e'.headBeta))
    -- a definition taking a dictionary: compiled (recursive or large), or unfolded
    if ← takesDict e then
      if !inlined && (← compileOnDemand ctx f e).isSome then
        if let some (cf, args) ← findCompiled? e then
          if let some r ← dictArgFirst cf args then return r
          return ← translateCallS ctx cf args
      if let some e' ← unfoldApp? e then
        return ← restate (← translateS ctx (← unfoldMatchers e'.headBeta))
  -- a method of an instance (a projection of a constructor): the constructor's field, threading
  -- the dictionary
  if let .proj _ i s := e.getAppFn then
    let s' ← whnf s
    if let .const c _ := s'.getAppFn then
      if let some (.ctorInfo ci) := (← getEnv).find? c then
        let field := s'.getArg! (ci.numParams + i)
        return ← restate
          (← translateS ctx (← unfoldMatchers (mkAppN field e.getAppArgs).headBeta))
  -- a part touching the dictionary, bound first
  if let some s ← hoistable? ctx e false then return ← bindS ctx s e e
  let (t, c, p) ← translate ctx e
  return (t, c, ← mkAppOptM ``Runs.toS #[ctx.P, ctx.env, d, none, none, none, p], d)

/-- `s`, then `body` with `s`'s value in front of the environment, stated at `e` (definitionally
`body`): a `let`, or a part of an expression bound before it. -/
partial def bindS (ctx : Ctx) (s body e : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let (_, _, ps, d₁) ← translateS ctx s
  let ctx' := { (← ctx.push s) with dict := some d₁ }
  let (tb, cb, pb, d₂) ← translateS ctx' body
  if tb.hasFVar then throwError "translate: the code of a `let` body depends on its variable"
  let pb ← mkExpectedTypeHint pb (mkAppN (mkConst ``RunsS)
    #[ctx.P, ctx'.env, d₁, tb, ← mkAppM ``MachineEncoding.encodeValue #[e], d₂, cb])
  partsS (← mkAppM ``RunsS.letIn #[ps, pb])

/-- The first part of `e` (`e` itself if `here`) to bind before it: closed, touching a dictionary,
and a read, a write or a call (taking a dictionary), a match or a `let`; the outermost first, then
left to right, none in a value of the environment. -/
partial def hoistable? (ctx : Ctx) (e : Expr) (here : Bool) : MetaM (Option Expr) := do
  if ctx.holds e then return none
  if !e.hasLooseBVars then
    if ← isProof e then return none
  if here && !e.hasLooseBVars && (← touchesDict e) then
    if e.isLet || (← isBranch e) || (e.isApp && (← takesDict e)) then return some e
  match e with
  | .app .. =>
    for a in e.getAppArgs do
      if let some s ← hoistable? ctx a true then return some s
    return none
  | .lam _ _ b _ | .forallE _ _ b _ | .mdata _ b | .proj _ _ b => hoistable? ctx b true
  | .letE _ _ v b _ => return (← hoistable? ctx v true) <|> (← hoistable? ctx b true)
  | _ => return none

/-- The code, price, proof and final dictionary of a run threading the dictionary. -/
partial def partsS (pf : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let ty ← instantiateMVars (← inferType pf)
  let some (_, _, _, t, _, d', c) := runsSParts? ty | throwError "not a run: {ty}"
  return (t, c, pf, d')

/-- `tryRule` for a rule threading the dictionary: its conclusion's first dictionary the
context's, each premise translated from the dictionary the previous one left (a stale dictionary
does not unify). -/
partial def tryRuleS (ctx : Ctx) (rule : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let some d := ctx.dict | return none
  let s ← saveState
  let info ← getConstInfo rule
  let lvls ← info.levelParams.mapM fun _ ↦ mkFreshLevelMVar
  let (args, _, concl) ←
    forallMetaTelescope (info.type.instantiateLevelParams info.levelParams lvls)
  let some (P, env, d₀, _, v, _, _) := runsSParts? concl | return none
  let target ← mkAppM ``MachineEncoding.encodeValue #[e]
  unless (← isDefEq P ctx.P) && (← isDefEq env ctx.env) &&
      (← sameDict d₀ d) && (← matchValue v target) do
    s.restore
    return none
  for a in args do
    unless (← a.mvarId!.isAssigned) do
      let aty ← instantiateMVars (← inferType a)
      if !aty.hasMVar && (← isClass? aty).isSome then
        a.mvarId!.assign (← synthInstance aty)
  for a in args do
    if (← a.mvarId!.isAssigned) then continue
    let aty ← instantiateMVars (← inferType a)
    if (← isProp aty) then
      unless ← solvePremise ctx a.mvarId! aty do
        s.restore
        return none
  for a in args do
    unless (← a.mvarId!.isAssigned) do
      let aty ← instantiateMVars (← inferType a)
      if (← isClass? aty).isSome then
        a.mvarId!.assign (← synthInstance aty)
  let pf ← instantiateMVars (mkAppN (mkConst rule lvls) args)
  let (t, c, pf, d') ← partsS pf
  if t.hasMVar || c.hasMVar || d'.hasMVar then
    s.restore
    throwError "translate: rule {rule} left the code, the price or the dictionary open"
  -- branches leaving the same dictionary: that dictionary
  if d'.isAppOfArity ``ite 5 && d'.getArg! 3 == d'.getArg! 4 then
    let a := d'.getArg! 3
    let h ← mkAppOptM ``ite_self #[none, d'.getArg! 1, d'.getArg! 2, a]
    return some (t, c, ← mkAppM ``RunsS.of_dict #[pf, h], a)
  if d'.isAppOfArity ``Nat.casesOn 4 then
    if let .lam _ _ b _ := d'.getArg! 3 then
      if !b.hasLooseBVars && b == d'.getArg! 2 then
        return some (t, c, ← mkAppM ``RunsS.of_dict #[pf,
          ← mkAppM ``natCasesOn_self #[d'.getArg! 1, b]], b)
  if d'.isAppOfArity ``dite 5 then
    if let (.lam _ _ a _, .lam _ _ b _) := (d'.getArg! 3, d'.getArg! 4) then
      if !a.hasLooseBVars && a == b then
        let h ← mkAppOptM ``dite_self #[d'.getArg! 1, d'.getArg! 2, a]
        return some (t, c, ← mkAppM ``RunsS.of_dict #[pf, h], a)
  if d'.isAppOfArity ``cond 4 && d'.getArg! 2 == d'.getArg! 3 then
    let a := d'.getArg! 2
    let h ← mkAppOptM ``Bool.cond_self #[none, d'.getArg! 1, a]
    return some (t, c, ← mkAppM ``RunsS.of_dict #[pf, h], a)
  return some (t, c, pf, d')

/-- **Compile** the function `term` (closed) to the body of function `idx`: add `name.costIdx`,
`name.costBody`, `name.costDeps` (exposed: usable without `import all`), `name.price`,
`name.price_eq`, the branch equations `name.price_<constructor>` (`branchEqs`) and `name.costSpec`,
and register it. A recursive term needs `measure?`, a function of its encoded parameters (as a
tuple) that its recursive calls decrease. The parameters at `encAt` (a lifted lambda's encoded
captures and its own parameters, passed as values) are encoded, functions included. -/
partial def compileFn (name : Name) (term : Expr) (idx : Nat) (measure? : Option Expr)
    (reserved : Array Nat := #[]) (encAt : Array Nat := #[]) : MetaM CompiledFn := do
  let term ← instantiateMVars term
  let ty ← inferType term
  forallTelescopeReducing ty fun xs _ ↦ do
  withLocalDeclD `P (mkConst ``MachineProgram) fun P ↦ do
    let kinds0 ← xs.mapIdxM fun i x ↦ do
      let k ← paramKind (← inferType x)
      if encAt.contains i then
        if let .fn _ := k then return ParamKind.enc
      return k
    -- an encoded parameter a later parameter's type mentions stays fixed in recursive calls
    let kinds ← (xs.zip kinds0).mapIdxM fun i (x, k) ↦ do
      if k != .enc then return k
      let later := xs.extract (i + 1) xs.size
      if ← later.anyM fun y ↦ do return (← inferType y).containsFVar x.fvarId! then
        return ParamKind.fixed
      return k
    let fnInfo := (xs.zip kinds).filterMap fun (x, k) ↦ match k with
      | .fn _ => some x
      | _ => none
    let typeXs := (xs.zip kinds).filterMap fun (x, k) ↦ if k == .type then some x else none
    withEncInsts typeXs #[] fun insts ↦ do
    withFnHyps P fnInfo #[] fun fnHyps ↦ do
    let pending ← IO.mkRef #[]
    let lams ← IO.mkRef 0
    let lhs ← Core.betaReduce (mkAppN term xs)
    let (rhs, eqPf) ← if term.isLambda then
        -- a lifted lambda: its body as it is
        let r' ← unfoldMatchers lhs
        pure (r', ← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs r'))
      else
        let head := lhs.getAppFn
        let some headName := head.constName? | throwError "compile: {lhs} has no head constant"
        let lvls := head.constLevels!
        match ← unfoldEqnFor? headName with
        | some eqn =>
          let pf := mkAppN (mkConst eqn lvls) lhs.getAppArgs
          let some (_, l, r) := (← inferType pf).eq? | throwError "{eqn} is not an equation"
          let r' ← unfoldMatchers r
          pure (r', ← mkExpectedTypeHint pf (← mkEq l r'))
        | none =>
          let some r ← delta? lhs (· == headName) | throwError "cannot unfold {headName}"
          let r' ← unfoldMatchers r.headBeta
          pure (r', ← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs r'))
    let idxName := name.str "costIdx"
    addExposedDef idxName (mkConst ``Nat) (mkNatLit idx)
    let idxE := mkConst idxName
    let env0 ← mkAppOptM ``List.nil #[mkConst ``MachineValue]
    let mut ctx : Ctx := { P := P, env := env0, vals := #[], pending := pending, base := name,
                           lams := lams, reserved := reserved.push idx, types := typeXs,
                           baseLCtx := ← getLCtx, baseInsts := ← getLocalInstances }
    for (x, k) in (xs.zip kinds).reverse do
      match k with
      | .enc | .fixed => ctx ← ctx.push x
      | .fn arity =>
        let some (_, v, pf, hf) := fnHyps.find? (·.1 == x) | throwError "no closure for {x}"
        ctx ← ctx.pushFn x v pf hf arity
      | .dict => ctx := { ← ctx.pushDict x with dict := some x }
      | .type | .proof => pure ()
    -- the parameters recursive calls change: the encoded ones and the dictionary
    let encXs := (xs.zip kinds).filterMap fun (x, k) ↦
      if k == .enc || k == .dict then some x else none
    let dictXs := (xs.zip kinds).filterMap fun (x, k) ↦ if k == .dict then some x else none
    if dictXs.size > 1 then throwError "compile {name}: more than one dictionary"
    let tupleTy ← mkTupleType (← encXs.mapM fun x ↦ inferType x)
    -- the environment and the value as functions of the tuple of the encoded parameters
    let argsF ← withLocalDeclD `y tupleTy fun y ↦ do
      let comps ← tupleComponents y encXs.size
      let mut l ← mkAppOptM ``List.nil #[mkConst ``MachineValue]
      let mut j := encXs.size
      for (x, k) in (xs.zip kinds).reverse do
        match k with
        | .enc =>
          j := j - 1
          l ← mkAppM ``List.cons #[← mkAppM ``MachineEncoding.encodeValue #[comps[j]!], l]
        | .fixed => l ← mkAppM ``List.cons #[← mkAppM ``MachineEncoding.encodeValue #[x], l]
        | .fn _ =>
          let some (_, v, _, _) := fnHyps.find? (·.1 == x) | throwError "no closure for {x}"
          l ← mkAppM ``List.cons #[v, l]
        | .dict =>
          j := j - 1
          l ← mkAppM ``List.cons #[mkConst ``dictToken, l]
        | .type | .proof => pure ()
      mkLambdaFVars #[y] l
    -- every parameter, the encoded ones and the dictionary from the tuple `y`
    let argsAt (y : Expr) : MetaM (Array Expr) := do
      let comps ← tupleComponents y encXs.size
      let mut j := 0
      let mut args := #[]
      for (x, k) in xs.zip kinds do
        if k == .enc || k == .dict then
          args := args.push comps[j]!
          j := j + 1
        else args := args.push x
      return args
    let valF ← withLocalDeclD `y tupleTy fun y ↦ do
      mkLambdaFVars #[y] (← mkAppM ``MachineEncoding.encodeValue
        #[← Core.betaReduce (mkAppN term (← argsAt y))])
    -- the dictionary after a run whose result is `v`, `d` before: `v`'s own, or `d`
    let dictAfter (d v : Expr) : MetaM Expr := return (← dictOf? v).getD d
    -- in a function of a dictionary, the dictionaries before and after as functions of `y`
    let dictsF ← dictXs[0]?.mapM fun dx ↦ do
      let j := encXs.idxOf dx
      let dF ← withLocalDeclD `y tupleTy fun y ↦ do
        mkLambdaFVars #[y] (← tupleComponents y encXs.size)[j]!
      let outF ← withLocalDeclD `y tupleTy fun y ↦ do
        let args ← argsAt y
        mkLambdaFVars #[y] (← dictAfter args[xs.idxOf dx]! (← Core.betaReduce (mkAppN term args)))
      return (dF, outF)
    -- the run of function `idx` at `y` (its arguments' tuple) at price `pr`
    let bodyRun (y pr : Expr) : MetaM Expr := do
      let args ← Core.betaReduce (argsF.beta #[y])
      return match dictsF with
        | some (dF, outF) => mkAppN (mkConst ``RunsBodyS)
          #[P, idxE, dF.beta #[y], args, valF.beta #[y], outF.beta #[y], pr]
        | none => mkAppN (mkConst ``RunsBody) #[P, idxE, args, valF.beta #[y], pr]
    let x ← mkTuple encXs
    let mf? ← measure?.mapM fun m ↦ withLocalDeclD `y tupleTy fun y ↦ do
      mkLambdaFVars #[y] (← Core.betaReduce (m.beta (← argsAt y)))
    -- the price's binders: each parameter, a function's price after it, a type's encoding if
    -- the price mentions it
    let priceBinders (body : Expr) : MetaM (Array Expr × Array PriceArg) := do
      let mut bs := #[]
      let mut pa := #[]
      for (x, k) in xs.zip kinds, i in [0:xs.size] do
        match k with
        | .fn _ =>
          let some (_, _, pf, _) := fnHyps.find? (·.1 == x) | throwError "no closure for {x}"
          bs := bs ++ #[x, pf]
          pa := pa ++ #[.param i, .pfn i]
        | .type =>
          bs := bs.push x
          pa := pa.push (.param i)
          let some (_, inst) := insts.find? (·.1 == x) | throwError "no instance for {x}"
          if body.containsFVar inst.fvarId! then
            bs := bs.push inst
            pa := pa.push (.inst i)
        | _ =>
          bs := bs.push x
          pa := pa.push (.param i)
      return (bs, pa)
    let priceName := name.str "price"
    -- the run of the body, under the induction hypothesis when recursive (its price `pr`)
    let body (ih? : Option (Expr × Expr)) :
        MetaM (Expr × Expr × Expr × Array (Nat × Name) × Option Expr) := do
      let ctx := match ih?, mf? with
        | some (pr, ih), some mf =>
          { ctx with self := some { term, ih, measure := mf, price := pr, x, args := xs, kinds } }
        | _, _ => ctx
      trace[ram.compile] "compile {name} start"
      let (t, c, pf, d'?) ← translateM ctx rhs
      -- the dictionary after: the result's, or the one before
      if let (some d, some d') := (ctx.dict, d'?) then
        let want ← dictAfter d rhs
        unless ← sameDict d' want do
          throwError "compile {name}: the dictionary after the body is {d'}, not {want} (a \
            stale dictionary, or a change the result does not hold)"
      let t ← instantiateMVars t
      if t.hasFVar || t.hasMVar then throwError "the code is not closed: {t}"
      let bodyName := name.str "costBody"
      addExposedDef bodyName (mkConst ``LeanVM.Ram.Lang.Term) t
      let deps := mergeDeps (idx, bodyName) ((← pending.get).map (·.2))
      let depsE ← depsExpr deps
      let depsTy ← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``LeanVM.Ram.Lang.Term]]
      addExposedDef (name.str "costDeps") depsTy depsE
      -- the body's run, from `hP : Includes P deps`
      let hb ← withLocalDeclD `hP (mkAppN (mkConst ``Includes) #[P, depsE]) fun hP ↦ do
        solvePending (← pending.get) P hP depsE
        let mem ← memProof (← mkAppM ``Prod.mk #[idxE, mkConst bodyName]) depsE
        let hget ← mkAppM ``Includes.get #[hP, mem]
        let motive ← withLocalDeclD `z (← inferType lhs) fun z ↦ do
          let v ← mkAppM ``MachineEncoding.encodeValue #[z]
          let run ← match ctx.dict with
            | some d => do
              pure (mkAppN (mkConst ``RunsS) #[P, ctx.env, d, mkConst bodyName, v,
                ← dictAfter d z, c])
            | none => pure (mkAppN (mkConst ``Runs) #[P, ctx.env, mkConst bodyName, v, c])
          mkLambdaFVars #[z] run
        let pf' ← mkEqMPR (← mkCongrArg motive eqPf) pf
        let intro := if d'?.isSome then ``RunsBodyS.intro else ``RunsBody.intro
        mkLambdaFVars #[hP] (← mkAppM intro #[hget, pf'])
      let total ← mkAdd (← instantiateMVars c) (mkConst ``Price.body)
      return (hb, total, mkConst (name.str "costDeps"), deps, d'?)
    -- the spec's binders: `P`, `hP`, each parameter (a function with its closure, price and
    -- hypothesis, a type with its encoding)
    let specBinders (hP : Expr) : MetaM (Array Expr) := do
      let mut bs := #[P, hP]
      for (x, k) in xs.zip kinds do
        match k with
        | .enc | .fixed | .proof | .dict => bs := bs.push x
        | .fn _ =>
          let some (_, v, pf, hf) := fnHyps.find? (·.1 == x) | throwError "no closure for {x}"
          bs := bs ++ #[x, v, pf, hf]
        | .type =>
          let some (_, inst) := insts.find? (·.1 == x) | throwError "no instance for {x}"
          bs := bs ++ #[x, inst]
      return bs
    let finishSpec (specTy specVal : Expr) : MetaM Unit := do
      addDecl <| .thmDecl
        { name := name.str "costSpec", levelParams := [], type := ← instantiateMVars specTy,
          value := ← instantiateMVars specVal }
    let (pa, deps) ← match mf? with
      | none =>
        let (hb, total, depsC, deps, d'?) ← body none
        let r ← foldPrice total
        let (bs, pa) ← priceBinders r.expr
        let pty ← mkForallFVars bs (mkConst ``Nat)
        let pval ← mkLambdaFVars bs r.expr
        if pval.hasFVar then throwError "the price depends on more than the arguments: {pval}"
        addPriceDef priceName pty pval
        let priceX := mkAppN (mkConst priceName) bs
        -- the recurrence: the definition itself
        let eqTy ← mkForallFVars bs (← mkEq priceX r.expr)
        addDecl <| .thmDecl
          { name := name.str "price_eq", levelParams := [], type := ← instantiateMVars eqTy,
            value := ← mkLambdaFVars bs (← mkEqRefl priceX) }
        branchEqs name bs encXs priceX r.expr (mkAppN (mkConst (name.str "price_eq")) bs)
        withLocalDeclD `hP (mkAppN (mkConst ``Includes) #[P, depsC]) fun hP ↦ do
          let bs' ← specBinders hP
          let run := hb.beta #[hP]
          let hc ← mkExpectedTypeHint (← foldProof total r) (← mkEq total priceX)
          let v ← mkAppM ``MachineEncoding.encodeValue #[lhs]
          let (specBody, ofEq) ← match d'?, dictXs[0]? with
            | some _, some d =>
              pure (mkAppN (mkConst ``RunsBodyS) #[P, idxE, d, ctx.env, v, ← dictAfter d lhs,
                priceX], ``RunsBodyS.of_eq)
            | _, _ => pure (mkAppN (mkConst ``RunsBody) #[P, idxE, ctx.env, v, priceX],
                ``RunsBody.of_eq)
          finishSpec (← mkForallFVars bs' specBody)
            (← mkLambdaFVars bs' (← mkExpectedTypeHint (← mkAppM ofEq #[run, hc]) specBody))
        pure (pa, deps)
      | some mf =>
        -- the run under `pr`, `ih`
        let ihTy (pr : Expr) : MetaM Expr := withLocalDeclD `y tupleTy fun y ↦ do
          let lt ← mkAppM ``LT.lt #[mf.beta #[y], mf.beta #[x]]
          mkForallFVars #[y] (← mkArrow lt (← bodyRun y (pr.beta #[y])))
        withLocalDeclD `pr (← mkArrow tupleTy (mkConst ``Nat)) fun pr ↦ do
        withLocalDeclD `ih (← ihTy pr) fun ih ↦ do
        let (hb, total, depsC, deps, _) ← body (some (pr, ih))
        let r ← foldPrice total
        let (bs, pa) ← priceBinders r.expr
        let outer := bs.filter fun b ↦ !encXs.contains b
        -- `F y pr' := price[x := y, pr z := if h : m z < m y then pr' z h else 0]`
        let wf ← mkAppOptM ``WellFoundedRelation.wf #[none, ← mkAppM ``invImage #[mf.eta,
          mkConst ``Nat.lt_wfRel]]
        -- well-founded through `Classical.choice`: the kernel never unfolds the recursion, so it
        -- never computes a price (a closed call's, when it checks a caller's equations)
        let wf ← mkAppM ``Classical.choice #[← mkAppM ``Nonempty.intro #[wf]]
        let rel := (← inferType wf).appArg!
        let F ← withLocalDeclD `y tupleTy fun y ↦ do
          let comps ← tupleComponents y encXs.size
          let prTy ← withLocalDeclD `z tupleTy fun z ↦ do
            mkForallFVars #[z] (← mkArrow (mkApp2 rel z y) (mkConst ``Nat))
          withLocalDeclD `pr prTy fun pr' ↦ do
            let e := (r.expr.replaceFVars encXs comps).replace fun s ↦
              if s.isAppOfArity ``ite 5 && (s.getArg! 3).isApp && (s.getArg! 3).appFn! == pr then
                let a := s.getAppArgs
                some (mkAppN (mkConst ``dite [1]) #[a[0]!, a[1]!, a[2]!,
                  .lam `h a[1]! (mkApp2 pr' (a[3]!.appArg!.liftLooseBVars 0 1) (.bvar 0)) .default,
                  .lam `h (mkNot a[1]!) a[4]! .default])
              else none
            mkLambdaFVars #[y, pr'] e
        let fix ← mkAppOptM ``WellFounded.fix
          #[tupleTy, ← withLocalDeclD `y tupleTy fun y ↦ mkLambdaFVars #[y] (mkConst ``Nat),
            rel, wf, F]
        let pval ← if encXs.size == 1 && bs.back? == encXs[0]? then mkLambdaFVars outer fix
          else mkLambdaFVars bs (mkApp fix x)
        if pval.hasFVar then throwError "the price depends on more than the arguments: {pval}"
        addPriceDef priceName (← mkForallFVars bs (mkConst ``Nat)) pval
        setReducibilityStatus priceName .irreducible
        let priceX := mkAppN (mkConst priceName) bs
        -- the price of the tuple `y`
        let priceF ← withLocalDeclD `y tupleTy fun y ↦ do
          mkLambdaFVars #[y] (mkAppN (mkConst priceName)
            (← bs.mapM fun b ↦ do
              match encXs.idxOf? b with
              | some j => return (← tupleComponents y encXs.size)[j]!
              | none => return b))
        -- the recurrence, by `fix_eq`
        let rhs ← cleanTuples (r.expr.replaceFVar pr priceF)
        let eqTy ← mkEq priceX rhs
        let fixEq ← mkAppM ``WellFounded.fix_eq #[wf, F, x]
        addDecl <| .thmDecl
          { name := name.str "price_eq", levelParams := [],
            type := ← instantiateMVars (← mkForallFVars bs eqTy),
            value := ← instantiateMVars
              (← mkLambdaFVars bs (← mkExpectedTypeHint fixEq eqTy)) }
        let eqAt := mkAppN (mkConst (name.str "price_eq")) bs
        branchEqs name bs encXs priceX rhs eqAt
        -- the spec, by induction on the measure
        withLocalDeclD `hP (mkAppN (mkConst ``Includes) #[P, depsC]) fun hP ↦ do
          let bs' ← specBinders hP
          let step ← withLocalDeclD `x tupleTy fun x' ↦ do
            let comps ← tupleComponents x' encXs.size
            let ihTy' ← withLocalDeclD `y tupleTy fun y ↦ do
              let lt ← mkAppM ``LT.lt #[mf.beta #[y], mf.beta #[x']]
              mkForallFVars #[y] (← mkArrow lt (← bodyRun y (priceF.beta #[y])))
            withLocalDeclD `ih ihTy' fun ih' ↦ do
              let sub (e : Expr) : Expr :=
                (e.replaceFVars encXs comps).replaceFVar pr priceF |>.replaceFVar ih ih'
              let run := sub (hb.beta #[hP])
              let hc ← mkEqTrans (sub (← foldProof total r)) (← mkEqSymm (sub eqAt))
              let ofEq := if dictsF.isSome then ``RunsBodyS.of_eq else ``RunsBody.of_eq
              mkLambdaFVars #[x', ih'] (← mkExpectedTypeHint (← mkAppM ofEq #[run, hc])
                (← bodyRun x' (priceF.beta #[x'])))
          let specT ← match dictsF with
            | some (dF, outF) =>
              mkAppM ``RunsBodyS.induction #[mf, dF, argsF, valF, outF, priceF, step]
            | none => mkAppM ``RunsBody.induction #[mf, argsF, valF, priceF, step]
          let specBody ← cleanTuples (← inferType (mkApp specT x))
          finishSpec (← mkForallFVars bs' specBody)
            (← mkLambdaFVars bs' (← mkExpectedTypeHint (mkApp specT x) specBody))
        pure (pa, deps)
    let headC := if term.isLambda then name else term.getAppFn.constName!
    let entry : CompiledFn :=
      { head := headC, static := term.getAppArgs, params := kinds, index := idx,
        body := name.str "costBody", price := priceName, priceArgs := pa,
        spec := name.str "costSpec", deps, lam? := if term.isLambda then some term else none }
    modifyEnv (compiledExt.addEntry · entry)
    trace[ram.compile] m!"{name}: function {idx}"
    return entry

/-- Local `MachineEncoding` instances for the type parameters `ts`. -/
partial def withEncInsts {α : Type} (ts : Array Expr) (acc : Array (Expr × Expr))
    (k : Array (Expr × Expr) → MetaM α) : MetaM α := do
  if h : acc.size < ts.size then
    let t := ts[acc.size]
    withLocalDecl `inst .instImplicit (← mkAppM ``MachineEncoding #[t]) fun i ↦
      withEncInsts ts (acc.push (t, i)) k
  else k acc

/-- Local closures `gv`, prices `pg` and hypotheses `hg` for the function parameters `fs`. -/
partial def withFnHyps {α : Type} (P : Expr) (fs : Array Expr)
    (acc : Array (Expr × Expr × Expr × Expr))
    (k : Array (Expr × Expr × Expr × Expr) → MetaM α) :
    MetaM α := do
  if h : acc.size < fs.size then
    let f := fs[acc.size]
    let n ← f.fvarId!.getUserName
    withLocalDeclD (n.appendAfter "v") (mkConst ``MachineValue) fun v ↦ do
    withLocalDeclD (n.appendBefore "p") (← priceType (← inferType f)) fun pf ↦ do
      let hty ← runsAppType P f v pf (← inferType f)
      withLocalDeclD (n.appendBefore "h") hty fun hf ↦
        withFnHyps P fs (acc.push (f, v, pf, hf)) k
  else k acc

end

end LeanVM.Ram.Compiler
