module

public import Elf.X64.Sym.Walk
public meta import Lean.Elab.Command
public meta import Std.Data.HashMap
public meta import Elf.X64.Sym.Walk

/-!
# `sym_walk`

`sym_walk name := run code jumps cuts i S` runs the walk (compiled code, an untrusted oracle) and
adds the theorem `name : run code jumps cuts i S = some leaves`, the leaves literal, checked by the
kernel alone (`Eq.refl`, as `sym_part`). Each distinct state of the leaves is a definition,
`name.S0`, `name.S1`, ..., so that goals stay short and leaves with one state share the facts a
proof derives from it.

`sym_walk_shared` is `sym_walk` for walks whose values share their subterms (a field product's
Karatsuba terms and reduction reuse each partial product): each state's term is built once per
distinct subterm, by the address of the value the compiled walk computed, so the definition
`name.Sj` has the size of the value's graph, not of its tree. The memo reads addresses, so its
builder is `unsafe` behind `implemented_by`; it only shapes the term, which the kernel checks by
`Eq.refl` as `sym_walk`'s. The states are not compiled: no compiled check reads them.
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

public meta section

/-- A list literal. -/
def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

/-- An option literal. -/
meta def optE (ty : Expr) : Option Expr → Expr
  | none => mkApp (mkConst ``Option.none [0]) ty
  | some e => mkApp2 (mkConst ``Option.some [0]) ty e

/-- The terms built so far, by the address of their value. -/
abbrev Memo := StateM (Std.HashMap USize Expr)

mutual
/-- A value's term, each distinct subterm built once. -/
unsafe def symE (s : Sym) : Memo Expr := do
  let p := ptrAddrUnsafe s
  if let some e := (← get).get? p then return e
  let e ← match s with
    | .loadx r off idx n => do
      pure (mkApp4 (mkConst ``Sym.loadx) (toExpr r) (toExpr off) (← symE idx) (toExpr n))
    | .bin op w a b => do
      pure (mkApp4 (mkConst ``Sym.bin) (toExpr op) (toExpr w) (← symE a) (← symE b))
    | .un op w a => do pure (mkApp3 (mkConst ``Sym.un) (toExpr op) (toExpr w) (← symE a))
    | .tern op w a b c => do
      pure (mkApp5 (mkConst ``Sym.tern) (toExpr op) (toExpr w) (← symE a) (← symE b) (← symE c))
    | .ite c a b => do pure (mkApp3 (mkConst ``Sym.ite) (← sboolE c) (← symE a) (← symE b))
    | s => pure (toExpr s)
  modify (·.insert p e)
  return e

/-- A boolean's term, each distinct subterm built once. -/
unsafe def sboolE (b : SBool) : Memo Expr := do
  let p := ptrAddrUnsafe b
  if let some e := (← get).get? p then return e
  let e ← match b with
    | .not c => do pure (mkApp (mkConst ``SBool.not) (← sboolE c))
    | .and c d => do pure (mkApp2 (mkConst ``SBool.and) (← sboolE c) (← sboolE d))
    | .or c d => do pure (mkApp2 (mkConst ``SBool.or) (← sboolE c) (← sboolE d))
    | .beq c d => do pure (mkApp2 (mkConst ``SBool.beq) (← sboolE c) (← sboolE d))
    | .ite c x y => do pure (mkApp3 (mkConst ``SBool.ite) (← sboolE c) (← sboolE x) (← sboolE y))
    | .cmp op w x y => do pure (mkApp4 (mkConst ``SBool.cmp) (toExpr op) (toExpr w) (← symE x) (← symE y))
    | .msb w x => do pure (mkApp2 (mkConst ``SBool.msb) (toExpr w) (← symE x))
    | b => pure (toExpr b)
  modify (·.insert p e)
  return e
end

/-- A write's term. -/
unsafe def writeE (w : Write) : Memo Expr := do
  pure (mkApp4 (mkConst ``Write.mk) (toExpr w.r) (toExpr w.off) (toExpr w.n) (← symE w.v))

/-- A state's term, its values' subterms shared. -/
unsafe def stateE (S : SState) : Memo Expr := do
  let symT := mkConst ``Sym
  let sbT := mkConst ``SBool
  let regs ← S.regs.mapM fun r => do pure (optE symT (← r.mapM symE))
  let fl ← [S.flags.cf, S.flags.zf, S.flags.sf, S.flags.of].mapM fun f => do
    pure (optE sbT (← f.mapM sboolE))
  let mem ← S.mem.mapM writeE
  let known ← S.known.mapM writeE
  let vregT := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``RegMm) (mkApp (mkConst ``List [0]) symT)
  let vregs ← S.vregs.mapM fun (r, ls) => do
    pure (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``RegMm) (mkApp (mkConst ``List [0]) symT)
      (toExpr r) (listE symT (← ls.mapM symE)))
  pure (mkAppN (mkConst ``SState.mk)
    #[listE (mkApp (mkConst ``Option [0]) symT) regs,
      mkAppN (mkConst ``SFlags.mk) fl.toArray,
      listE (mkConst ``Write) mem, toExpr S.regions, toExpr S.labels, toExpr S.bounds,
      toExpr S.aliases, listE (mkConst ``Write) known, toExpr S.roRegions, listE vregT vregs])

/-- `addWalkThm` with each state's term shared. -/
unsafe def addWalkThmSharedImpl (name : Name) (src : String) (v : Option (List Leaf)) :
    CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  let some lv := v | throwError "sym_walk_shared {declName}: the walk fails"
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "sym_walk_shared: cannot parse the term: {e}"
  -- Leaves whose states are the same value (by address) share a definition.
  let mut states : Array SState := #[]
  let mut idx : Array Nat := #[]
  for lf in lv do
    match states.findIdx? (fun S => ptrAddrUnsafe S == ptrAddrUnsafe lf.S) with
    | some j => idx := idx.push j
    | none => idx := idx.push states.size; states := states.push lf.S
  let names := (List.range states.size).toArray.map fun j => declName ++ .mkSimple s!"S{j}"
  let (exprs, _) := (states.mapM stateE).run {}
  liftTermElabM do
    for (nm, e) in names.zip exprs do
      addDecl (.defnDecl (mkDefinitionValEx nm [] (mkConst ``SState) e .abbrev .safe []))
    let lhs ← instantiateMVars
      (← Term.elabTermAndSynthesize stx (toTypeExpr (Option (List Leaf))))
    let leaves := (lv.zip idx.toList).map fun (lf, j) =>
      mkApp3 (mkConst ``Leaf.mk) (toExpr lf.conds) (mkConst names[j]!) (toExpr lf.stop)
    let rhs := mkApp2 (mkConst ``Option.some [0]) (mkApp (mkConst ``List [0]) (mkConst ``Leaf))
      (listE (mkConst ``Leaf) leaves)
    let type ← mkEq lhs rhs
    let value ← mkEqRefl rhs
    let t0 ← IO.monoMsNow
    addDecl (.thmDecl { name := declName, levelParams := [], type, value })
    let t1 ← IO.monoMsNow
    logInfo m!"sym_walk_shared {declName}: {describeLeaves lv}; {states.size} states; kernel check {t1 - t0} ms"

@[implemented_by addWalkThmSharedImpl]
opaque addWalkThmShared (name : Name) (src : String) (v : Option (List Leaf)) :
    CommandElabM Unit

end

/-- `sym_walk_shared name := t`: `sym_walk` with the states' terms shared. -/
syntax (name := symWalkShared) "sym_walk_shared " ident " := " term : command

macro_rules
  | `(sym_walk_shared $n := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        NativeRustcX64.Sym.addWalkThmShared $(quote n.getId) $(quote t.raw.reprint.get!) ($t))

end NativeRustcX64.Sym
