import Lean

/-!
# Axiom footprint of imported declarations

Run `lake env bash ../../tools/axiom-footprint.sh [--allow-native] PROJECT "MODULE [MODULE...]" DECLARATION...`
from a built proof project. `--allow-native` also allows the auxiliary axioms `native_decide` adds, one per use
(`<decl>._native.native_decide.ax_<k>_<l>`, each stating the evaluated fact): for `lean_prover_asm` in development
mode, where `heavy_decide` is `native_decide` (`ProverAsm.Heavy`); its kernel-mode build is checked without it. The launcher clears the project search path while Lean loads this checker.
The checker takes the allowed declarations from the toolchain's `Init`. It then reads the
project's compiled modules and follows the dependencies of each named declaration.

A `DECLARATION` of the form `ROOT.*` names every declaration of every loaded module under the module
name `ROOT` (the module `ROOT` and its submodules), an `axiom` declared there included: the check
then covers what a module states without naming it, which a search of the source cannot promise.
It prints one line per such argument, with the number of declarations and their axioms.

The result is a footprint check on compiled objects: it reads each declaration's stored value
and does not type-check it, so it is no kernel replay, and nothing in the gate replays the
compiled modules. The kernel checks each declaration once, when the build adds it (`addDecl`),
unless an option such as `debug.skipKernelTC` is set; `escape-scan.py` and `lakefile-scan.py`
forbid the ways to set one that they can see.
-/

open Lean

private def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Whether `n` is an auxiliary axiom of `native_decide`, which `--allow-native` allows: a name with the components
`_native` and `native_decide`. -/
private def isNativeAux (n : Name) : Bool :=
  let parts := n.components.map toString
  parts.contains "_native" && parts.contains "native_decide"

private def standardAxioms : IO (List (Name × AxiomVal)) := do
  let env ← importModules #[{ module := `Init }] {}
  allowed.mapM fun name => do
    let some (.axiomInfo info) := env.find? name
      | throw (IO.userError s!"missing standard axiom '{name}'")
    return (name, info)

/-- The memo of `axiomsOf`, and the declarations being walked with their depth. -/
private structure Walk where
  memo : Std.HashMap Name (Array Name) := {}
  active : Std.HashMap Name Nat := {}

/-- The axioms `c` depends on, through types, values and constructors as `collectAxioms` follows them, and the least
depth of a declaration being walked that the walk met (a cycle, through an inductive type and its constructors). A
result is memoized only when its walk met none above `c`, so a memoized result is never one cut short by a cycle, and
the proofs the checked declarations share are walked once. -/
private partial def axiomsOf (env : Environment) (depth : Nat) (c : Name) : StateM Walk (Array Name × Nat) := do
  if let some s := (← get).memo[c]? then return (s, depth)
  if let some d := (← get).active[c]? then return (#[], d)
  modify fun w => { w with active := w.active.insert c depth }
  let step (acc : Array Name × Nat) (d : Name) := do
    let (s, low) ← axiomsOf env (depth + 1) d
    return (s.foldl (fun a n => if a.contains n then a else a.push n) acc.1, min acc.2 low)
  let ofExprs (es : List Expr) := es.foldlM (init := (#[], depth)) fun acc e => e.getUsedConstants.foldlM step acc
  let (s, low) ← match env.find? c with
    | some (.axiomInfo _) => pure (#[c], depth)
    | some (.defnInfo v) => ofExprs [v.type, v.value]
    | some (.thmInfo v) => ofExprs [v.type, v.value]
    | some (.opaqueInfo v) => ofExprs [v.type, v.value]
    | some (.ctorInfo v) => ofExprs [v.type]
    | some (.recInfo v) => ofExprs [v.type]
    | some (.inductInfo v) => do v.ctors.foldlM step (← ofExprs [v.type])
    | some (.quotInfo _) | none => pure (#[], depth)
  modify fun w => { w with active := w.active.erase c, memo := if low < depth then w.memo else w.memo.insert c s }
  return (s, low)

def main (args : List String) : IO UInt32 := do
  let (native, args) := match args with
    | projectPath :: "--allow-native" :: rest => (true, projectPath :: rest)
    | _ => (false, args)
  let projectPath :: project :: modules :: declaration :: rest := args
    | IO.eprintln "usage: axiom-footprint.sh PROJECT \"MODULE [MODULE...]\" DECLARATION..."
      return 2
  let roots := modules.splitOn " "
  if roots.any String.isEmpty then
    IO.eprintln s!"error: {project}: expected one or more module names"
    return 2
  let builtinPath ← getBuiltinSearchPath (← findSysroot)
  searchPathRef.set builtinPath
  let expected ← standardAxioms
  searchPathRef.set (System.SearchPath.parse projectPath ++ builtinPath)
  let imports := roots.toArray.map fun name => ({ module := name.toName } : Import)
  let env ← importModules imports {} (loadExts := false)
  let mut passed := true
  let mut walk : Walk := {}
  for text in declaration :: rest do
    -- `ROOT.*`: the declarations of the loaded modules under `ROOT`.
    let names : Array Name ← if text.endsWith ".*" then do
        let root : Name := (text.dropEnd 2).toString.toName
        let mut found : Array Name := #[]
        let mut modules := 0
        for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
          if root.isPrefixOf mod then
            modules := modules + 1
            found := found ++ data.constNames
        if modules == 0 then
          IO.eprintln s!"error: {project}: no loaded module under '{root}'"
          passed := false
        pure found
      else pure #[text.toName]
    let mut all : Array Name := #[]
    for name in names do
      if (env.find? name).isNone then
        IO.eprintln s!"error: {project}: unknown declaration '{name}'"
        passed := false
        continue
      let ((axioms, _), walk') := (axiomsOf env 0 name).run walk
      walk := walk'
      all := axioms.foldl (fun a n => if a.contains n then a else a.push n) all
      if !text.endsWith ".*" then
        if axioms.isEmpty then
          IO.println s!"'{name}' does not depend on any axioms"
        else
          IO.println s!"'{name}' depends on axioms: {axioms.toList}"
      for dependency in axioms do
        if native && isNativeAux dependency then continue
        match expected.lookup dependency, env.find? dependency with
        | some standard, some (.axiomInfo found) =>
          unless found.type == standard.type && found.levelParams == standard.levelParams &&
              found.isUnsafe == standard.isUnsafe do
            IO.eprintln s!"error: {project}: {name} uses a changed standard axiom '{dependency}'"
            passed := false
        | _, _ =>
          IO.eprintln s!"error: {project}: {name} depends on more axioms: '{dependency}'"
          passed := false
    if text.endsWith ".*" then
      IO.println s!"'{text}': {names.size} declarations, depending on axioms: {all.toList}"
  return if passed then 0 else 1
