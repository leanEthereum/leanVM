module

public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Trace.Common
public meta import Lean.Elab.Command
public meta import Elf.X64.Sym.WalkCmd

/-!
# `sym_leaves`: a walk's leaves, as definitions

The tables' dispatches (`Seg.lean`) run the same code but for a few constants. A step's proof is
stated once, for a table `T`, about the leaves of the `SET` table's walk adapted to `T` (`Leaf.withAl`,
`Leaf.withReg`, `Leaf.withStop`); each table's walk module checks that its walk gives those leaves.

`sym_leaves name := run code jumps cuts i S` runs the walk (compiled code, an untrusted oracle) and
adds its leaves as reducible definitions: each distinct state `name.S0`, `name.S1`, ..., each leaf `name.L0`,
`name.L1`, ..., and `name`, their list. Nothing is claimed about them: a table's walk module claims
its walk's leaves (`sym_walk`) and the kernel checks them against these.
-/

namespace ProverX64V3Clmul.Trace.Append

open Lean Elab Command NativeRustcX64 NativeRustcX64.Sym

/-- Adds the leaves `v` as definitions `name.S0`, ... (their states), `name.L0`, ... and `name`. -/
public meta def addLeaves (name : Name) (v : Option (List Leaf)) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  let some lv := v | throwError "sym_leaves {declName}: the walk fails"
  let mut states : Array SState := #[]
  for lf in lv do
    unless states.contains lf.S do states := states.push lf.S
  let snames := (List.range states.size).toArray.map fun j => declName ++ .mkSimple s!"S{j}"
  liftTermElabM do
    for (nm, S) in snames.zip states do
      addDecl (.defnDecl (mkDefinitionValEx nm [] (mkConst ``SState) (toExpr S) .abbrev .safe [])) (forceExpose := true)
      setReducibleAttribute nm
    let mut lnames : Array Name := #[]
    for lf in lv do
      let nm := declName ++ .mkSimple s!"L{lnames.size}"
      let e := mkApp3 (mkConst ``Leaf.mk) (toExpr lf.conds)
        (mkConst snames[(states.idxOf? lf.S).getD 0]!) (toExpr lf.stop)
      addDecl (.defnDecl (mkDefinitionValEx nm [] (mkConst ``Leaf) e .abbrev .safe [])) (forceExpose := true)
      setReducibleAttribute nm
      lnames := lnames.push nm
    let l ← Meta.mkListLit (mkConst ``Leaf) (lnames.toList.map mkConst)
    addDecl (.defnDecl (mkDefinitionValEx declName [] (mkApp (mkConst ``List [0]) (mkConst ``Leaf)) l
      .abbrev .safe [])) (forceExpose := true)
  logInfo m!"sym_leaves {declName}: {describeLeaves lv}; {states.size} states"

/-- Adds the theorem `name : t`, `t` an equation `a = b`, its proof `Eq.refl a`, checked by the kernel
alone. -/
public meta def addKernelEq (name : Name) (src : String) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "walk_eq: cannot parse the statement: {e}"
  liftTermElabM do
    let type ← instantiateMVars (← Term.elabTermAndSynthesize stx (mkSort .zero))
    let some (_, a, _) := type.eq? | throwError "walk_eq {declName}: not an equation"
    let t0 ← IO.monoMsNow
    addDecl (.thmDecl { name := declName, levelParams := [], type, value := ← Meta.mkEqRefl a })
    logInfo m!"walk_eq {declName}: kernel check {(← IO.monoMsNow) - t0} ms"

/-- `walk_eq name : a = b`: the theorem, by `Eq.refl`, checked by the kernel alone (a table's walk
against the `SET` table's leaves adapted to it). -/
syntax (name := walkEq) "walk_eq " ident " : " term : command

macro_rules
  | `(walk_eq $n : $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        ProverX64V3Clmul.Trace.Append.addKernelEq $(quote n.getId) $(quote t.raw.reprint.get!))

/-- `sym_leaves name := t`, `t : Option (List Leaf)` (typically `run code jumps cuts i S`): the
leaves of `t` as the definitions `name.L0`, ..., their states `name.S0`, ..., their list `name`. -/
syntax (name := symLeaves) "sym_leaves " ident " := " term : command

macro_rules
  | `(sym_leaves $n := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        ProverX64V3Clmul.Trace.Append.addLeaves $(quote n.getId) ($t))

@[expose] public section

/-- `lf` with its state's aliases `al`. -/
def _root_.NativeRustcX64.Sym.Leaf.withAl (lf : Leaf) (al : List (Sym × Nat × Int)) : Leaf := { lf with S := { lf.S with aliases := al } }

/-- `lf` with its state's register `r` the value `v`. -/
def _root_.NativeRustcX64.Sym.Leaf.withReg (lf : Leaf) (r : Reg64) (v : Sym) : Leaf :=
  { lf with S := { lf.S with regs := lf.S.regs.set r.idx (some v) } }

/-- `lf` at the stop `s`. -/
def _root_.NativeRustcX64.Sym.Leaf.withStop (lf : Leaf) (s : Stop) : Leaf := { lf with stop := s }

theorem _root_.NativeRustcX64.Sym.Leaf.withAl_mem (lf : Leaf) (al : List (Sym × Nat × Int)) :
    (lf.withAl al).S.mem = lf.S.mem := rfl

theorem _root_.NativeRustcX64.Sym.Leaf.withReg_mem (lf : Leaf) (r : Reg64) (v : Sym) :
    (lf.withReg r v).S.mem = lf.S.mem := rfl

theorem _root_.NativeRustcX64.Sym.Leaf.withStop_S (lf : Leaf) (s : Stop) : (lf.withStop s).S = lf.S := rfl

theorem writesIn_withAl (rs : List Nat) (lf : Leaf) (al : List (Sym × Nat × Int)) :
    writesIn rs (lf.withAl al).S = writesIn rs lf.S := rfl

theorem writesIn_withReg (rs : List Nat) (lf : Leaf) (r : Reg64) (v : Sym) :
    writesIn rs (lf.withReg r v).S = writesIn rs lf.S := rfl

end

/-- A check of an adapted leaf's writes: back to the `SET` table's leaf, then `decide`. -/
macro "leaf_decide" : tactic => `(tactic| ((try simp only [Leaf.withAl_mem, Leaf.withReg_mem,
  Leaf.withStop_S, writesIn_withAl, writesIn_withReg]); decide))

end ProverX64V3Clmul.Trace.Append
