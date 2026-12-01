module

public import X86.Auto.Rules
public import X86.Auto.Cmd
public meta import Lean.Elab.Tactic
public meta import X86.Auto.Rules

/-!
# `auto_ghosts`, `auto_leaves`

`auto_ghosts`: each named value an edge or a call gives (`At2H.g' σ0 A B S env j`, `gCH …`, `gOf σ env j`,
`gC …`, `j` a numeral) is rewritten to its transfer term evaluated in the source's environment, then `auto_ev`
evaluates the terms over the ghosts. The term is the kernel's normal form of `sv σ j` (computed by `Kernel.whnf`, an
oracle: the rewrite's proof is checked by the kernel), so a proof names no transfer term.

`auto_leaves (t₁) (t₂) (t₃)`: a walk's leaf goals (`At2H.walk`'s conjunction) split, each taken by its kind of stop
(`by_stop`).
-/

namespace X86.Auto

open Lean Meta Elab Tactic X86.Sym X86.Cfg

/-- The kernel's normal form of a closed term: its weak head normal form, then a constructor's fields. -/
public meta partial def kernNorm (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let e' ← match Kernel.whnf env (← getLCtx) e with
    | .ok r => pure r
    | .error _ => throwError "kernNorm: the kernel cannot reduce{indentExpr e}"
  let f := e'.getAppFn
  match f with
  | .const c _ =>
    match env.find? c with
    | some (.ctorInfo ci) =>
      let args := e'.getAppArgs
      let mut out := args
      for i in [ci.numParams:args.size] do
        out := out.set! i (← kernNorm args[i]!)
      return mkAppN f out
    | _ => return e'
  | _ => return e'

/-- A proof of `a = b` checked by the kernel's definitional unfolding (`b` the normal form of `a`). -/
public meta def kernEq (a b : Expr) : MetaM Expr := do
  mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)

/-- `pf : lhs = rhs` restated as `e = rhs`, `e` definitionally `lhs`. -/
meta def restate (e pf : Expr) : MetaM Expr := do
  let some (_, _, rhs) := (← instantiateMVars (← inferType pf)).eq? | throwError "auto_ghosts: not an equation"
  mkExpectedTypeHint pf (← mkEq e rhs)

/-- The equation rewriting one named value `e`, or none. -/
meta def ghostEq (e : Expr) : MetaM (Option Expr) := do
  let e0 ← whnfR (← instantiateMVars e)
  let args := e0.getAppArgs
  if e0.isAppOfArity ``gOf 4 then
    let σ := args[0]!
    let j := args[3]!
    if σ.hasFVar || j.hasFVar || σ.hasMVar then return none
    let s := mkApp2 (mkConst ``sv) σ j
    let t ← kernNorm s
    return some (← restate e (mkAppN (mkConst ``gOf_eq) #[args[2]!, σ, args[1]!, j, t, ← kernEq s t]))
  else if e0.isAppOfArity ``gC 10 then
    let res := args[2]!
    let resM := args[3]!
    let S := args[6]!
    let j := args[9]!
    if S.hasFVar || res.hasFVar || resM.hasFVar || j.hasFVar || S.hasMVar then return none
    let rq := mkApp2 (mkConst ``gCres) res j
    let r ← kernNorm rq
    if r.isAppOf ``Option.some then
      return some (← restate e (mkAppN (mkConst ``gC_eq_reg) (args ++ #[r.appArg!, ← kernEq rq r])))
    let mq := mkApp2 (mkConst ``gCresM) resM j
    let mb ← kernNorm mq
    let ex := mkApp2 (mkConst ``exOf) res resM
    let s := mkApp2 (mkConst ``sv) (mkAppN (mkConst ``infer) #[args[1]!, ex, mkApp (mkConst ``Cut2.toCut) args[4]!,
      mkApp (mkConst ``Cut2.toCut) args[5]!, S]) j
    let t ← kernNorm s
    return some (← restate e (mkAppN (mkConst ``gC_eq_sv) (args ++ #[t, ← kernEq rq r, ← kernEq mq mb,
      ← kernEq s t])))
  else return none

/-- The subterms of `e` with `p`, closed under binders. -/
meta partial def collectApps (p : Expr → Bool) (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if p e && !e.hasLooseBVars && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => collectApps p a (collectApps p f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectApps p b (collectApps p t acc)
  | .letE _ t v b _ => collectApps p b (collectApps p v (collectApps p t acc))
  | .mdata _ b | .proj _ _ b => collectApps p b acc
  | _ => acc

/-- The named values in `e`. -/
meta def ghostsIn (e : Expr) : MetaM (Array Expr) := do
  return collectApps (fun x => x.isAppOf ``At2H.g' || x.isAppOf ``edgeG || x.isAppOf ``carveG ||
    x.isAppOf ``gCH || x.isAppOf ``gOf || x.isAppOf ``gC)
    (← instantiateMVars e) #[]

/-- Rewrites the named values of the goal and the hypotheses to their transfer terms; false if there are none. -/
meta def autoGhosts : TacticM Bool := withMainContext do
  let mut eqs : Array Expr := #[]
  let mut seen : Array Expr := #[]
  let mut locs : Array Expr := #[← getMainTarget]
  for d in ← getLCtx do
    unless d.isImplementationDetail do locs := locs.push d.type
  for l in locs do
    for x in ← ghostsIn l do
      unless seen.contains x do
        seen := seen.push x
        if let some h ← ghostEq x then eqs := eqs.push h
  if eqs.isEmpty then return false
  let mut g ← getMainGoal
  let mut ids : Array Ident := #[]
  for h in eqs do
    let n ← mkFreshUserName `ghost
    let (_, g') ← (← g.assert n (← inferType h) h).intro1P
    g := g'
    ids := ids.push (mkIdent n)
  replaceMainGoal [g]
  let lems ← ids.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
  evalTactic (← `(tactic| try simp only [$lems,*] at *))
  evalTactic (← `(tactic| try clear $ids*))
  return true

/-- `auto_ghosts`: the named values an edge or a call gives as their transfer terms, then `auto_ev`. -/
syntax (name := autoGhostsTac) "auto_ghosts" : tactic

elab_rules : tactic
  | `(tactic| auto_ghosts) => do
    for _ in [0:4] do
      evalTactic (← `(tactic| try auto_ev))
      if (← getGoals).isEmpty then return
      unless ← autoGhosts do return
    evalTactic (← `(tactic| try auto_ev))

/-- `auto_leaves (t₁) (t₂) (t₃) (t₄)?`: a walk's leaf goals, each by `by_stop (t₁) (t₂) (t₃) (t₄)?`. -/
syntax "auto_leaves " "(" tacticSeq ")" " (" tacticSeq ")" " (" tacticSeq ")" (" (" tacticSeq ")")? : tactic

macro_rules
  | `(tactic| auto_leaves ($r) ($a) ($c)) =>
    `(tactic| (repeat' apply And.intro) <;> first | exact True.intro | by_stop ($r) ($a) ($c))
  | `(tactic| auto_leaves ($r) ($a) ($c) ($s)) =>
    `(tactic| (repeat' apply And.intro) <;> first | exact True.intro | by_stop ($r) ($a) ($c) ($s))

end X86.Auto
