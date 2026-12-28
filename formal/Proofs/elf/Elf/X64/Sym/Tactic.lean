module

public import Elf.X64.Sym.Exec
public meta import Lean.Elab.Command
public meta import Elf.X64.Sym.Exec

/-!
# Running the symbolic executor on a block

`sym_block name := exec ds S` runs the executor (compiled code, an untrusted oracle) on the block
`ds` from `S` and adds the theorem `name : exec ds S = r` with `r` the result as a literal
(`some (S', x)`, with `S'` explicit), checked by the kernel alone: its proof is `Eq.refl r`, the
kernel evaluating `exec ds S` to `r`. It reports the kernel's time.

`sym_part` does the same for a successful run, with its outgoing state and exit stored as
separate definitions so that a later part can use the outgoing state.
-/

namespace NativeRustcX64.Sym

open Lean Elab Command Meta

/-- Adds the theorem `name : t = toExpr v`, `t` the term `src`, proved by `Eq.refl` and checked
by the kernel. -/
public meta def addBlockThm (name : Name) (src : String) (v : Option (SState × Exit)) :
    CommandElabM Unit := do
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "sym_block: cannot parse the block term: {e}"
  let declName := (← getCurrNamespace) ++ name
  liftTermElabM do
    let ty := mkApp (mkConst ``Option [0])
      (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``SState) (mkConst ``Exit))
    let lhs ← instantiateMVars (← Term.elabTermAndSynthesize stx ty)
    let rhs := toExpr v
    let type ← mkEq lhs rhs
    let value ← mkEqRefl rhs
    let t0 ← IO.monoMsNow
    addDecl (.thmDecl { name := declName, levelParams := [], type, value })
    let t1 ← IO.monoMsNow
    let res := match v with
      | some (_, .fall) => "falls through"
      | some (_, .jump l) => s!"jumps to {l}"
      | some (_, .cond _ l) => s!"branches to {l} or falls through"
      | some (_, .call l) => s!"calls {l}"
      | some (_, .ret _) => "returns"
      | none => "fails"
    logInfo m!"sym_block {declName}: {res}; kernel check {t1 - t0} ms"

/-- `sym_block name := t`, `t : Option (SState × Exit)` (typically `exec ds S`): the theorem
`name : t = r`, `r` the literal value of `t`, checked by the kernel. -/
syntax (name := symBlock) "sym_block " ident " := " term : command

macro_rules
  | `(sym_block $n := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        NativeRustcX64.Sym.addBlockThm $(quote n.getId) $(quote t.raw.reprint.get!) ($t))

/-- Adds `name.out`, `name.exit` and `name.run : t = some (name.out, name.exit)` from the
executor's result `v` for the term `src`. The kernel checks the definitions and the equality. -/
public meta def addPart (name : Name) (src : String) (v : Option (SState × Exit)) :
    CommandElabM Unit := do
  let some (S, x) := v | throwError "sym_part: the executor fails"
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "sym_part: cannot parse the block term: {e}"
  let base := (← getCurrNamespace) ++ name
  let outName := Name.str base "out"
  let exitName := Name.str base "exit"
  liftTermElabM do
    let ty := mkApp (mkConst ``Option [0])
      (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``SState) (mkConst ``Exit))
    let lhs ← instantiateMVars (← Term.elabTermAndSynthesize stx ty)
    addDecl (.defnDecl (mkDefinitionValEx outName [] (mkConst ``SState) (toExpr S) .abbrev .safe []))
    addDecl (.defnDecl (mkDefinitionValEx exitName [] (mkConst ``Exit) (toExpr x) .abbrev .safe []))
    compileDecls #[outName, exitName]
    let rhs := mkApp2 (mkConst ``Option.some [0])
      (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``SState) (mkConst ``Exit))
      (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``SState) (mkConst ``Exit)
        (mkConst outName) (mkConst exitName))
    let type ← mkEq lhs rhs
    let value ← mkEqRefl rhs
    let t0 ← IO.monoMsNow
    addDecl (.thmDecl { name := Name.str base "run", levelParams := [], type, value })
    let t1 ← IO.monoMsNow
    logInfo m!"sym_part {base}: kernel check {t1 - t0} ms"

/-- `sym_part p := t` binds `p.out` and `p.exit` to a successful run and proves
`p.run : t = some (p.out, p.exit)`. -/
syntax (name := symPart) "sym_part " ident " := " term : command

macro_rules
  | `(sym_part $n := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        NativeRustcX64.Sym.addPart $(quote n.getId) $(quote t.raw.reprint.get!) ($t))

end NativeRustcX64.Sym
