module

public meta import Lean.Elab.Tactic

/-!
# The price links' tactics

The tactics the links of `Ram/Price/` share (`Extractor/LinkKit.lean` and `Decoder/LinkKit.lean`
document them): `kit_omega`, `bound_ops`, `bound_by`, `gen_closed`, `cases_opts`, `ops3`, and the
decoder's `dl_ops`, `gen_apps`, `bound_with`. They walk goals and hypotheses at every call, so this
module imports nothing but Lean and is compiled to a native library that the build loads
(`precompileModules`, `lakefile.toml`): the interpreter does not run them. They name the lemmas
they apply unhygienically (`mkIdent`), resolved where they run.
-/

/-- `kit_omega [h, …]`: `omega` with the constructs' values at `A = 3` (`kit_atoms`) and the
equations `h, …` (conjunctions), each equation only where the goal or a hypothesis reads its left
side. -/
syntax "kit_omega" (" [" term,* "]")? : tactic

namespace LeanVM.Ram.Price.Ext

open Lean Meta Elab Tactic

/-- The type and the sides of `a ≤ b`. -/
meta def leOf? (e : Expr) : Option (Expr × Expr × Expr) := do
  let (t, _, a, b) ← e.app4? ``LE.le
  return (t, a, b)

/-- The conjuncts of `p : t`, with their statements. -/
meta partial def conjuncts (p t : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
  match t.and? with
  | some (a, b) =>
    conjuncts (mkApp3 (mkConst ``And.right) a b p) b
      (conjuncts (mkApp3 (mkConst ``And.left) a b p) a acc)
  | none => acc.push (p, t)

/-- `kit_omega`'s run on the facts `hs`. -/
meta def kitOmega (hs : Array Term) : TacticM Unit := withMainContext do
  let mut facts := #[]
  for h in #[(mkIdent `LeanVM.Ram.Price.Ext.kit_atoms : Term)] ++ hs do
    let e ← instantiateMVars (← Term.elabTerm h none)
    facts := conjuncts e (← instantiateMVars (← inferType e)) facts
  let heads := facts.filterMap fun (_, t) ↦ t.eq?.bind fun (_, lhs, _) ↦ lhs.getAppFn.constName?
  -- the terms an equation may name: `ring_nf` may have rewritten their numerals' instances
  let terms ← IO.mkRef (#[] : Array Expr)
  let mut read := #[← getMainTarget]
  for d in ← getLCtx do
    unless d.isImplementationDetail do read := read.push d.type
  for r in read do
    (← instantiateMVars r).forEach fun e ↦ do
      if let some c := e.getAppFn.constName? then
        if heads.contains c && !e.hasLooseBVars then terms.modify (·.push e)
  let terms ← terms.get
  let mut g ← getMainGoal
  for (p, t) in facts do
    let mut used := true
    if let some (_, lhs, _) := t.eq? then
      used := terms.contains lhs
      unless used do
        used ← terms.anyM fun e ↦ do
          if e.getAppFn == lhs.getAppFn && e.getAppNumArgs == lhs.getAppNumArgs then
            withTransparency .instances (isDefEq e lhs)
          else pure false
    if used then g := (← (← g.assert `h t p).intro1P).2
  replaceMainGoal [g]
  evalTactic (← `(tactic| omega))

elab_rules : tactic
  | `(tactic| kit_omega) => kitOmega #[]
  | `(tactic| kit_omega [$hs,*]) => kitOmega hs.getElems

public section

open Simp in
/-- `a * k` as `k * a` for a numeral `k` and `a` not one: `omega` reads a numeral factor in
time linear in it on the right only. -/
simproc mulNumeralLeft ((_ : Nat) * (_ : Nat)) := fun e ↦ do
  let_expr HMul.hMul _ _ _ _ a b := e | return .continue
  unless b.nat?.isSome && a.nat?.isNone do return .continue
  let e' ← mkAppM ``HMul.hMul #[b, a]
  let pf ← mkAppM ``Nat.mul_comm #[a, b]
  return .done { expr := e', proof? := some pf }

end

/-- The subterms of `e` with no bound variable whose head is the constant `c`. -/
meta partial def appsOf (c : Name) (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.getAppFn.isConstOf c && !e.hasLooseBVars && !acc.contains e
    then acc.push e else acc
  match e with
  | .app f a => appsOf c a (appsOf c f acc)
  | .lam _ t b _ | .forallE _ t b _ => appsOf c b (appsOf c t acc)
  | .letE _ t v b _ => appsOf c b (appsOf c v (appsOf c t acc))
  | .mdata _ b | .proj _ _ b => appsOf c b acc
  | _ => acc

/-- The scalar primitives `op o a b` of `e` with no bound variable. -/
meta def opsOf (e : Expr) : Array Expr :=
  (appsOf `LeanVM.Ram.Price.op e #[]).filter (·.getAppNumArgs == 3)

/-- `bound_ops`: for every scalar primitive `op o a b` of the goal whose operands (a shift: its
result) `omega` bounds below `2^64` from the context, the hypothesis `op o a b ≤ word`, then
`op o a b` generalized (`omega` would evaluate a closed one). -/
elab "bound_ops" : tactic => withMainContext do
  for e in opsOf (← instantiateMVars (← getMainTarget)) do
    let ty ← mkAppM ``LE.le #[e, mkConst `LeanVM.Ram.Price.word]
    let stx ← Term.exprToSyntax ty
    let found ← try
        Term.withoutErrToSorry <| evalTactic (← `(tactic| have : $stx := by
          first
          | (apply $(mkIdent `LeanVM.Ram.Price.Ext.op_le_word) <;> first | omega | native_decide)
          | (apply $(mkIdent `LeanVM.Ram.Price.Ext.op_shl_one_le_word); omega)
          | (apply $(mkIdent `LeanVM.Ram.Price.Ext.op_shl_le_word) <;> omega)
          | (apply $(mkIdent `LeanVM.Ram.Price.Ext.op_shiftLeft_le_word) <;> omega)
          | (apply $(mkIdent `LeanVM.Ram.Price.Ext.op_lt_le_word); omega)
          | (apply $(mkIdent `LeanVM.Ram.Price.Ext.op_lt_le_word_left); omega)))
        pure true
      catch _ => pure false
    if found then
      let ex ← Term.exprToSyntax e
      evalTactic (← `(tactic| generalize $ex = _x at *))

/-- `bound_by [l, …]`: for every bound `l : ∀ xs, hyps → f xs ≤ r xs` and every subterm `f as`
of the goal matching it up to reducible unfolding, the hypothesis `f as ≤ r as`, `l`'s hypotheses
by `omega` (or `assumption`). -/
elab "bound_by " "[" ls:term,* "]" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  for l in ls.getElems do
    let lty ← inferType (← elabTerm l none)
    let head ← forallTelescopeReducing lty fun _ concl ↦ do
      let some (_, lhs, _) := leOf? concl | throwError "bound_by: {l} is not a bound"
      pure lhs.getAppFn.constName!
    for e in appsOf head tgt #[] do
      let rhs? ← withoutModifyingState do
        let (_, _, concl) ← forallMetaTelescopeReducing lty
        let some (_, lhs, rhs) := leOf? concl | return none
        if ← withReducible (isDefEq lhs e) then
          let rhs ← instantiateMVars rhs
          return if rhs.hasExprMVar then none else some rhs
        return none
      let some rhs := rhs? | continue
      let ty ← Term.exprToSyntax (← mkAppM ``LE.le #[e, rhs])
      try
        Term.withoutErrToSorry <| evalTactic (← `(tactic| have : $ty := by
          apply $l <;> first | omega | assumption | native_decide))
      catch _ => throwError "bound_by: {l} does not bound{indentExpr e}"

/-- The subterms of `e` headed by a constant other than arithmetic's, closed or a compiled
price. -/
meta partial def closedAtoms (e : Expr) (acc : Array Expr) : Array Expr :=
  let arith := [``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow,
    ``OfNat.ofNat, ``LE.le, ``LT.lt, ``Eq, ``Not, ``And, ``Or]
  match e.getAppFn with
  | .const c _ =>
    if !arith.contains c && !e.hasLooseBVars && !e.hasMVar &&
        (!e.hasFVar || c.getString! == "price") then
      if acc.contains e then acc else acc.push e
    else e.getAppArgs.foldl (fun acc a ↦ closedAtoms a acc) acc
  | _ => match e with
    | .app f a => closedAtoms a (closedAtoms f acc)
    | .mdata _ b => closedAtoms b acc
    | _ => acc

/-- `gen_closed`: every closed number of the goal and the hypotheses headed by a definition, and
every compiled price, generalized, so that `omega` does not evaluate it. -/
elab "gen_closed" : tactic => withMainContext do
  let mut atoms : Array Expr := #[]
  atoms := closedAtoms (← instantiateMVars (← getMainTarget)) atoms
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      atoms := closedAtoms (← instantiateMVars d.type) atoms
  for e in atoms do
    if ← isDefEq (← inferType e) (mkConst ``Nat) then
      let ex ← Term.exprToSyntax e
      try evalTactic (← `(tactic| generalize $ex = _y at *)) catch _ => pure ()

/-- Splits every `Option` match of the goal on a term that is not a constructor, reducing the
branches. -/
syntax "cases_opts" : tactic

elab_rules : tactic
  | `(tactic| cases_opts) => withMainContext do
    let tgt ← instantiateMVars (← getMainTarget)
    let found ← IO.mkRef (none : Option Expr)
    forEachExpr tgt fun e ↦ do
      if (← found.get).isNone then
        let t? := if e.isAppOfArity ``Option.casesOn 5 then some (e.getArg! 2)
          else if e.isAppOfArity ``Option.rec 5 then some (e.getArg! 4) else none
        if let some t := t? then
          if !(t.isAppOf ``Option.none || t.isAppOf ``Option.some) && !t.hasLooseBVars then
            found.set (some t)
    if let some t ← found.get then
      let ts ← Term.exprToSyntax t
      evalTactic (← `(tactic| (generalize $ts = x; cases x <;> try simp only [])))
      evalTactic (← `(tactic| all_goals cases_opts))

end LeanVM.Ram.Price.Ext

namespace LeanVM.Ram.Price.Dec

open Lean Meta Elab Tactic
open LeanVM.Ram.Price.Ext (appsOf leOf?)

/-- `dl_ops`: for every scalar primitive `op o a b` of the goal, `op o a b ≤ word` (its operands
below `2^64`, a shift's result too) or `op o a b ≤ wide` (operands below `2^127`, not a product
nor a shift; `1 <<< k`, `k < 127`; `=` and `-` below `2^128`), then `op o a b` generalized; a
primitive with neither is left. Each operand's least bound among `2^64`, `2^127`, `2^128` is found
once, by `omega`, and selects the lemma. -/
elab "dl_ops" : tactic => withMainContext do
  let ops := LeanVM.Ram.Price.Ext.opsOf (← instantiateMVars (← getMainTarget))
  let mut bits : Std.HashMap Expr Nat := {}
  let mut facts : Array FVarId := #[]
  for e in ops do
    for x in [e.getArg! 1, e.getArg! 2] do
      if bits.contains x then continue
      let xs ← Term.exprToSyntax x
      let mut k := 0
      for b in [64, 127, 128] do
        let ok ← (do
            Term.withoutErrToSorry <| evalTactic (← `(tactic|
              have : $xs < 2 ^ $(Syntax.mkNumLit (toString b)) := by omega))
            pure true) <|> pure false
        if ok then
          k := b
          facts := facts.push (← withMainContext do pure (← getLCtx).lastDecl.get!.fvarId)
          break
      bits := bits.insert x k
  let side ← `(tactic| first | omega | native_decide)
  for e in ops do
    let o := e.getArg! 0
    let a := e.getArg! 1
    let ba := bits.getD a 0
    let bb := bits.getD (e.getArg! 2) 0
    let fits (n : Nat) := ba != 0 && bb != 0 && ba ≤ n && bb ≤ n
    let shl := o.isConstOf `LeanVM.Ram.Lang.PrimitiveOperation.shiftLeft
    let prod := o.isConstOf `LeanVM.Ram.Lang.PrimitiveOperation.multiply ||
      o.isConstOf `LeanVM.Ram.Lang.PrimitiveOperation.carrylessMultiply
    let eqsub := o.isConstOf `LeanVM.Ram.Lang.PrimitiveOperation.equal ||
      o.isConstOf `LeanVM.Ram.Lang.PrimitiveOperation.truncatedSubtract
    let one := a.nat? == some 1
    let mut tries : Array (TSyntax ``Lean.Parser.Tactic.tacticSeq × Name) := #[]
    if !shl && fits 64 then tries := tries.push (← `(tacticSeq|
      (apply $(mkIdent `LeanVM.Ram.Price.Ext.op_le_word) <;> $side)), `LeanVM.Ram.Price.word)
    if shl && one then tries := tries.push (← `(tacticSeq|
      (apply $(mkIdent `LeanVM.Ram.Price.Ext.op_shl_one_le_word); omega)), `LeanVM.Ram.Price.word)
    if shl && fits 64 then tries := tries.push (← `(tacticSeq|
      (apply $(mkIdent `LeanVM.Ram.Price.Ext.op_shl_le_word) <;> omega)),
      `LeanVM.Ram.Price.word)
    if !shl && !prod && fits 127 then tries := tries.push (← `(tacticSeq|
      (apply $(mkIdent `LeanVM.Ram.Glue.op_le_wide) <;> $side)), `LeanVM.Ram.Glue.wide)
    if shl && one then tries := tries.push (← `(tacticSeq|
      (apply $(mkIdent `LeanVM.Ram.Price.Dec.op_shl_one_le_wide); omega)), `LeanVM.Ram.Glue.wide)
    if eqsub && fits 128 then tries := tries.push (← `(tacticSeq|
      (apply $(mkIdent `LeanVM.Ram.Price.Dec.op_eqsub_le_wide) <;> $side)), `LeanVM.Ram.Glue.wide)
    for (t, c) in tries do
      let ty ← Term.exprToSyntax (← mkAppM ``LE.le #[e, mkConst c])
      let ok ← (do
          Term.withoutErrToSorry <| evalTactic (← `(tactic| have : $ty := by $t))
          pure true) <|> pure false
      if ok then
        evalTactic (← `(tactic| generalize $(← Term.exprToSyntax e) = _x at *))
        break
  for fv in facts do
    try liftMetaTactic fun g ↦ return [← g.clear fv] catch _ => pure ()

/-- `gen_apps f`: every application of `f` in the goal with no bound variable generalized,
the largest first, so that a goal holding a value many times (a frame read inside the next) stays
small. -/
elab "gen_apps " c:ident : tactic => withMainContext do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let es := appsOf n (← instantiateMVars (← getMainTarget)) #[]
  for e in es.qsort (fun a b ↦ a.approxDepth.toNat > b.approxDepth.toNat) do
    let ex ← Term.exprToSyntax e
    try evalTactic (← `(tactic| with_reducible generalize $ex = _f at *)) catch _ => pure ()

/-- `bound_with [l, …]`: for every bound `l : ∀ xs, hyps → f xs ≤ r xs` and every subterm `f as`
of the goal matching it up to reducible unfolding (a compiled price is never unfolded), the
hypothesis `f as ≤ r as` when `omega` or `assumption` proves `l`'s hypotheses. -/
elab "bound_with " "[" ls:term,* "]" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  for l in ls.getElems do
    let lty ← inferType (← elabTerm l none)
    let head ← forallTelescopeReducing lty fun _ concl ↦ do
      let some (_, lhs, _) := leOf? concl | throwError "bound_with: {l} is not a bound"
      pure lhs.getAppFn.constName!
    for e in appsOf head tgt #[] do
      let rhs? ← withoutModifyingState do
        let (_, _, concl) ← forallMetaTelescopeReducing lty
        let some (_, lhs, rhs) := leOf? concl | return none
        if ← withReducible (isDefEq lhs e) then
          let rhs ← instantiateMVars rhs
          return if rhs.hasExprMVar then none else some rhs
        return none
      let some rhs := rhs? | continue
      let ty ← mkAppM ``LE.le #[e, rhs]
      let pf ← mkFreshExprMVar ty
      let ok ← try
          let gs ← Tactic.run pf.mvarId! (withoutRecover <| evalTactic (← `(tactic|
            with_reducible apply $l <;> first | omega | assumption)))
          pure gs.isEmpty
        catch _ => pure false
      if ok then
        let g ← getMainGoal
        let (_, g) ← (← g.assert `this ty (← instantiateMVars pf)).intro1P
        replaceMainGoal [g]

end LeanVM.Ram.Price.Dec
