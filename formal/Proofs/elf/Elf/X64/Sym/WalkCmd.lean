module

public import Elf.X64.Sym.Walk
public meta import Lean.Elab.Command
public meta import Elf.X64.Sym.Walk

/-!
# `sym_walk`

`sym_walk name := run code jumps cuts i S` runs the walk (compiled code, an untrusted oracle) and
adds the theorem `name : run code jumps cuts i S = some leaves`, the leaves literal, checked by the
kernel alone (`Eq.refl`, as `sym_part`). Each distinct state of the leaves is a definition,
`name.S0`, `name.S1`, ..., so that goals stay short and leaves with one state share the facts a
proof derives from it.
-/

namespace NativeRustcX64.Sym

open Lean Elab Command Meta

/-- A walk's leaves, in short. -/
public meta def describeLeaves (lv : List Leaf) : String :=
  s!"{lv.length} leaves: " ++ ", ".intercalate (lv.map fun lf => match lf.stop with
    | .at i => s!"at {i}"
    | .call l i => s!"call {l} (back at {i})"
    | .callAt _ i => s!"call through a value (back at {i})"
    | .jmpAt _ => "jump through a value"
    | .ret _ => "ret"
    | .out l => s!"out to {l}"
    | .stuck i => s!"stuck at {i}")

/-- Adds the theorem `name : t = some leaves`, `t` the term `src`, checked by the kernel, each
distinct state of the leaves a definition `name.S0`, `name.S1`, ... -/
public meta def addWalkThm (name : Name) (src : String) (v : Option (List Leaf)) :
    CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  let some lv := v | throwError "sym_walk {declName}: the walk fails"
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "sym_walk: cannot parse the term: {e}"
  let mut states : Array SState := #[]
  for lf in lv do
    unless states.contains lf.S do states := states.push lf.S
  let names := (List.range states.size).toArray.map fun j => declName ++ .mkSimple s!"S{j}"
  liftTermElabM do
    for (nm, S) in names.zip states do
      addDecl (.defnDecl (mkDefinitionValEx nm [] (mkConst ``SState) (toExpr S) .abbrev .safe []))
    -- Compiled, as `sym_part`'s, so that a compiled check (`heavy_decide`) can read the states.
    compileDecls names
    let lhs ← instantiateMVars
      (← Term.elabTermAndSynthesize stx (toTypeExpr (Option (List Leaf))))
    let leaf (lf : Leaf) : Expr :=
      mkApp3 (mkConst ``Leaf.mk) (toExpr lf.conds)
        (mkConst names[(states.idxOf? lf.S).getD 0]!) (toExpr lf.stop)
    let rhs := mkApp2 (mkConst ``Option.some [0]) (mkApp (mkConst ``List [0]) (mkConst ``Leaf))
      (← mkListLit (mkConst ``Leaf) (lv.map leaf))
    let type ← mkEq lhs rhs
    let value ← mkEqRefl rhs
    let t0 ← IO.monoMsNow
    addDecl (.thmDecl { name := declName, levelParams := [], type, value })
    let t1 ← IO.monoMsNow
    logInfo m!"sym_walk {declName}: {describeLeaves lv}; {states.size} states; kernel check {t1 - t0} ms"

/-- `sym_walk name := t`, `t : Option (List Leaf)` (typically `run code jumps cuts i S`): the
theorem `name : t = r`, `r` the literal leaves, their states the definitions `name.S0`,
`name.S1`, ..., checked by the kernel. -/
syntax (name := symWalk) "sym_walk " ident " := " term : command

macro_rules
  | `(sym_walk $n := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        NativeRustcX64.Sym.addWalkThm $(quote n.getId) $(quote t.raw.reprint.get!) ($t))

end NativeRustcX64.Sym
