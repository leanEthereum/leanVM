module

public import X86.Auto.Infer
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic
public meta import X86.Auto.Infer

/-!
# `auto_cut`

`auto_cut name := t`, `t : Cut2H` (an inference, `inferAt`/`inferCall`/`prune`, run as compiled code at elaboration
time, an untrusted oracle): the definition `name` with `t`'s value as a literal, so that walks and edge decisions
evaluate it. Rerun after a recompile, it gives the new binary's location maps.
-/

namespace X86.Auto

open Lean Elab Command Meta X86.Sym X86.Cfg

/-- A template as a term. -/
public meta def cutExpr (c : Cut2H) : Expr :=
  mkAppN (mkConst ``Cut2H.mk) #[
    mkAppN (mkConst ``Cut2.mk) #[
      mkAppN (mkConst ``Cut.mk) #[toExpr c.i, toExpr c.rs, toExpr c.regs, toExpr c.words, toExpr c.aliases,
        toExpr c.ret],
      toExpr c.dirty, toExpr c.born, toExpr c.labels],
    toExpr c.heap, toExpr c.hregs]

/-- Adds `name : Cut2H := c`, compiled, and prints its location map. -/
public meta def addCut (name : Name) (c : Cut2H) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  liftCoreM <| withExporting <| addAndCompile (.defnDecl {
    name := declName, levelParams := [], type := mkConst ``Cut2H, value := cutExpr c, hints := .abbrev,
    safety := .safe })
  let regs := ", ".intercalate (c.regs.map fun p => s!"{reprStr p.1} ↦ {reprStr p.2}")
  logInfo m!"{declName} at {c.i}: {regs}; {c.words.length} words; regions {c.rs}"

/-- `sym_walk` with the leaves named and exported: each distinct state `name.S0`, ..., `name.lv` the literal leaves,
and `name : t = some [leaves]`, checked by the kernel. Everything is exported, so the walk, its states and every
decision over them can live in one module (`FooWalks`) and be used by the step modules importing it; a decision over
every leaf of the walk is stated on `name.lv`, whatever their order or number. -/
public meta def addWalkLv (name : Name) (src : String) (v : Option (List Leaf)) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  let some lv := v | throwError "auto_walk {declName}: the walk fails"
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "auto_walk: cannot parse the term: {e}"
  let mut states : Array SState := #[]
  for lf in lv do
    unless states.contains lf.S do states := states.push lf.S
  let names := (List.range states.size).toArray.map fun j => declName ++ .mkSimple s!"S{j}"
  liftTermElabM <| withExporting do
    for (nm, S) in names.zip states do
      addDecl (.defnDecl {
        name := nm, levelParams := [], type := mkConst ``SState, value := toExpr S, hints := .abbrev,
        safety := .safe })
    let leaf (lf : Leaf) : Expr :=
      mkApp3 (mkConst ``Leaf.mk) (toExpr lf.conds) (mkConst names[(states.idxOf? lf.S).getD 0]!) (toExpr lf.stop)
    let lvName := declName ++ `lv
    let lvVal ← mkListLit (mkConst ``Leaf) (lv.map leaf)
    addDecl (.defnDecl {
      name := lvName, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Leaf), value := lvVal,
      hints := .abbrev, safety := .safe })
    let lhs ← instantiateMVars (← Term.elabTermAndSynthesize stx (toTypeExpr (Option (List Leaf))))
    let rhs := mkApp2 (mkConst ``Option.some [0]) (mkApp (mkConst ``List [0]) (mkConst ``Leaf)) lvVal
    addDecl (.thmDecl { name := declName, levelParams := [], type := ← mkEq lhs rhs, value := ← mkEqRefl rhs })
  logInfo m!"{declName}: {describeLeaves lv}"

/-- `auto_walk name := t`: `sym_walk` with its states exported (usable across modules) and the leaves `name.lv`. -/
syntax (name := autoWalk) "auto_walk " ident " := " term : command

macro_rules
  | `(auto_walk $n := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        X86.Auto.addWalkLv $(quote n.getId) $(quote t.raw.reprint.get!) ($t))

/-- `auto_cut name := t`: the template `t` evaluates to, as the definition `name`. -/
syntax (name := autoCut) "auto_cut " ident " := " term : command

macro_rules
  | `(auto_cut $n := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from X86.Auto.addCut $(quote n.getId) ($t))

/-- `by_stop (t₁) (t₂) (t₃) (t₄)?`: on a goal of a walk's leaf (`walk_then`'s, `∀ st', lf.Holds env k st' → ...`),
`t₁` for a `ret` leaf, `t₂` for a leaf at a cut, `t₃` for a call, `t₄` for a leaf the executor cannot run (a trap,
refuted from its conditions by `leafNo`); so a step's leaves are taken by their kind, whatever their order or
number, and a failure is the chosen tactic's own. -/
syntax (name := byStop) "by_stop " "(" tacticSeq ")" " (" tacticSeq ")" " (" tacticSeq ")" (" (" tacticSeq ")")? :
  tactic

open Lean.Elab.Tactic in
elab_rules : tactic
  | `(tactic| by_stop ($r) ($a) ($c) $[($s)]?) => do
    let tgt := (← instantiateMVars (← getMainTarget)).headBeta
    let has (n : Name) : Bool := (tgt.find? (·.isAppOf n)).isSome
    if has ``Stop.ret then evalTactic r
    else if has ``Stop.at then evalTactic a
    else if has ``Stop.stuck then
      match s with
      | some s => evalTactic s
      | none => throwError "by_stop: a stuck leaf and no tactic for it"
    else evalTactic c

end X86.Auto
