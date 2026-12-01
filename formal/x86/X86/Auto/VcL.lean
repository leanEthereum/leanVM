module

public import X86.Auto.Leaf
public meta import Lean.Elab.Tactic
public meta import X86.Auto.Leaf

/-!
# `auto_vcl`: `auto_vc` whose closers cannot run away

`auto_vc`'s closers (`rfl`, `auto_nil`, `exact Elems.nil`, `omega`, `auto_bv`) run on every goal the split leaves.
On a semantic goal (`lanesAt d x = stT t`, a frame predicate) `rfl` and the unifier unfold the model until the
declaration's heartbeats are gone or the recursion depth is reached, which `first` cannot catch. `auto_vcl` does the
same rewriting, then closes each goal by its kind, each closer under a bounded budget and caught if it runs out:

- any goal: `True`, a hypothesis or a conjunct of one (`assumption` through `And`), `rfl` at reducible transparency;
- an (in)equation over `Nat`, `Int` or `BitVec` (or its negation): `decide` if it is closed, `omega`, `auto_bv`;
- `Elems …`: `Elems.nil`; `∀ x ∈ l, …`: `auto_nil`.

The rest is left, in order. `auto_toL hA B P' [l…] (with σ)? (pre (tac))?`: `auto_toH` over `auto_vcl` (`B` with at
most one element region; none closed by `nomatch`), its continuation by `auto_closeL`.
-/

namespace X86.Auto

open Lean Meta Elab Tactic

/-- Runs `tac` with at most `bound` more heartbeats (never more than the declaration has left); false, the state
restored, if it fails, runs out or reaches the maximum recursion depth. -/
meta def tryBounded (bound : Nat) (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  let ctx ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - ctx.initHeartbeats
  let lim := if ctx.maxHeartbeats == 0 then used + bound else min ctx.maxHeartbeats (used + bound)
  let ok ← withTheReader Core.Context (fun c => { c with maxHeartbeats := lim }) <|
    tryCatchRuntimeEx (tryCatch (do tac; return (← getGoals).isEmpty) fun _ => return false) fun _ => return false
  unless ok do s.restore
  return ok

/-- The conjuncts of `e : t` (`t` an `And` up to reducible unfolding), `e` first. -/
meta partial def conjuncts (e t : Expr) (depth : Nat) : MetaM (Array (Expr × Expr)) := do
  let t' ← whnfR t
  if depth == 0 || !t'.isAppOfArity ``And 2 then return #[(e, t)]
  let l ← conjuncts (mkApp3 (mkConst ``And.left) t'.appFn!.appArg! t'.appArg! e) t'.appFn!.appArg! (depth - 1)
  let r ← conjuncts (mkApp3 (mkConst ``And.right) t'.appFn!.appArg! t'.appArg! e) t'.appArg! (depth - 1)
  return #[(e, t)] ++ l ++ r

/-- `isDefEq` at default transparency with at most `bound` more heartbeats; false, the state restored, if it fails
or runs out. -/
meta def defEqBounded (bound : Nat) (a b : Expr) : MetaM Bool := do
  let s ← saveState
  let ctx ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - ctx.initHeartbeats
  let lim := if ctx.maxHeartbeats == 0 then used + bound else min ctx.maxHeartbeats (used + bound)
  let ok ← withTheReader Core.Context (fun c => { c with maxHeartbeats := lim }) <|
    tryCatchRuntimeEx (tryCatch (isDefEq a b) fun _ => return false) fun _ => return false
  unless ok do s.restore
  return ok

/-- `assumption` through conjunctions: a hypothesis or one of its conjuncts, unfolding instances and reducible
definitions, then (a bounded check each) at default transparency where its head is the goal's. -/
meta def assumptionAnd : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let mut cands : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    cands := cands ++ (← conjuncts d.toExpr (← instantiateMVars d.type) 12)
  for (e, t) in cands do
    if ← withTransparency .instances (isDefEq t tgt) then
      g.assign e
      replaceMainGoal []
      return
  let hd := (← whnfR tgt).getAppFn
  for (e, t) in cands do
    if (← whnfR t).getAppFn == hd then
      if ← defEqBounded (2000 * 1000) t tgt then
        g.assign e
        replaceMainGoal []
        return
  throwError "assumptionAnd: no hypothesis"

/-- An (in)equation over `Nat`, `Int` or `BitVec`, or its negation. -/
meta def isArith (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  let t := if t.isAppOfArity ``Not 1 then t.appArg! else t
  let ty? : Option Expr :=
    if t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Ne 3 then some t.getAppArgs[0]!
    else if t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4 then some t.getAppArgs[0]!
    else none
  let some ty := ty? | return false
  let ty ← whnfR ty
  return ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isAppOf ``BitVec

/-- Closes the main goal by its kind, each closer bounded; false if none does. -/
meta def closeL (bound : Nat) : TacticM Bool := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  if t.isConstOf ``True then
    (← getMainGoal).assign (mkConst ``True.intro)
    replaceMainGoal []
    return true
  if ← tryBounded bound assumptionAnd then return true
  if ← tryBounded bound (evalTactic (← `(tactic| with_reducible rfl))) then return true
  if ← isArith t then
    if !t.hasFVar && !t.hasMVar then
      if ← tryBounded bound (evalTactic (← `(tactic| decide))) then return true
    if ← tryBounded bound (evalTactic (← `(tactic| omega))) then return true
    if ← tryBounded bound (evalTactic (← `(tactic| auto_bv))) then return true
    return false
  let tw ← whnfR t
  if tw.isAppOf ``Elems then
    return ← tryBounded bound (evalTactic (← `(tactic| exact Elems.nil)))
  if tw.isForall then
    return ← tryBounded bound (evalTactic (← `(tactic| auto_nil)))
  return false

/-- The budget of one closer, in heartbeats (thousands, as `maxHeartbeats` counts). -/
meta def closeBound : Nat := 20000 * 1000

/-- `auto_vcl [l₁, …]`: `auto_vc`'s rewriting (the conditions split, the named values as their transfer terms, the
caller's registers as the entry's, `lᵢ` unfolded, a local `lᵢ` rewriting the goal only), the goal's conjunctions
split, each closed by its kind under a bounded budget (`closeL`); the rest left, in order. -/
syntax (name := autoVcl) "auto_vcl" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| auto_vcl $[[$ls,*]]?) => withMainContext do
    let ls := (ls.map (·.getElems)).getD #[]
    let lctx ← getLCtx
    let isLocal (t : Term) : Bool := t.raw.isIdent && (lctx.findFromUserName? t.raw.getId).isSome
    let defs ← (ls.filter (!isLocal ·)).mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    let facts ← (ls.filter isLocal).mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    evalTactic (← `(tactic| focus
      try simp only [CondsOk, AllOf, and_true] at *
      try simp only [$defs,*] at *
      try auto_ghosts
      try auto_fixed
      try simp only [$defs,*] at *
      try simp only [Width.bits] at *
      try auto_ev
      try auto_flags
      try simp only [$facts,*]
      try split_ands))
    let mut left : List MVarId := []
    for g in ← getGoals do
      if ← g.isAssigned then continue
      setGoals [g]
      unless ← closeL closeBound do left := left ++ [g]
    setGoals left

/-- `auto_closeL h [l…]`: `auto_close` with `auto_vcl` on the continuation's facts. -/
syntax "auto_closeL " term:max " [" term,* "]" : tactic

macro_rules
  | `(tactic| auto_closeL $h [$ls,*]) => `(tactic| first
      | exact $h
      | exact ⟨_, $h⟩
      | exact .inr ⟨_, $h⟩
      | exact .inr $h
      | exact ⟨_, $h, by auto_vcl [$ls,*]⟩
      | exact .inr ⟨_, $h, by auto_vcl [$ls,*]⟩
      | exact ⟨_, by assumption, $h⟩
      | exact .inr ⟨_, by assumption, $h⟩
      | exact ⟨_, by assumption, $h, by auto_vcl [$ls,*]⟩
      | exact .inr ⟨_, by assumption, $h, by auto_vcl [$ls,*]⟩
      | (refine .inl ?_; auto_closeL $h [$ls,*])
      | (refine .inr ?_; auto_closeL $h [$ls,*])
      | (apply Exists.intro; auto_closeL $h [$ls,*])
      | (refine ⟨$h, ?_⟩; auto_vcl [$ls,*]; done)
      | (refine ⟨by assumption, ?_⟩; auto_closeL $h [$ls,*]))

/-- `auto_toL hA B P' [l…] (with σ)? (keep e)? (pre (tac))?`: a leaf at cut `B` (`leafToH`): `tac` first (facts for
the invariant and the continuation), `e hA hm` (what the function keeps, moved by the leaf), no element region closed
by `nomatch` (one left first), `auto_vcl [l…]` on `B`'s invariant, the continuation by `auto_closeL`. -/
syntax "auto_toL " term:max term:max term:max " [" term,* "]" (" with " term:max)? (&" keep " term:max)?
  (&" pre " "(" tacticSeq ")")? : tactic

macro_rules
  | `(tactic| auto_toL $hA $B $P [$ls,*] $[with $σ]? $[keep $e]? $[pre ($t)]?) => do
    let σ ← match σ with
      | some s => pure s
      | none => `([])
    let t ← match t with
      | some t => pure t
      | none => `(Lean.Parser.Tactic.tacticSeq| skip)
    let (st', hm, hc, hB, q, hq) := (mkIdent `st', mkIdent `hm, mkIdent `hc, mkIdent `hB, mkIdent `q, mkIdent `hq)
    `(tactic| (
      refine (leafToH $hA (σ0 := $σ) (B := $B) (P' := $P) (by decide +kernel) fun $st' $hm $hc => ?_)
      ($t)
      $(← match e with
        | some e => `(tactic| have := $e $hA $hm)
        | none => `(tactic| skip))
      refine ⟨?el, ?inv, fun $hB => ?cont⟩
      case' el => try exact fun $q $hq => nomatch $hq
      case' cont => try auto_closeL $hB [$ls,*]
      case' inv => auto_vcl [$ls,*]))

end X86.Auto
