import Lean

/-!
# Compiled runs on the fast forms

Run `lake env bash ../../tools/fast-check.sh [--tests DIR...]` from a built proof project. The launcher
reads the executables' roots from the project's `lakefile.toml`, and with `--tests` the modules below each
source directory `DIR` that run `#guard` or `#eval`, then clears the project search path while Lean loads
this checker, as `axiom-footprint.sh` does.

The statement (`Spec/`, `Security/`) is compiled with its own definitions: `K`'s product bit by bit, the
Keccak round as loops. Code runs fast where it is compiled with the fast forms' `@[csimp]` lemmas and the
copies of the statement's definitions (`Proofs/fast`, `Fast/Copy.lean`) in scope. This checker reads the
compiled code (the IR) the modules hold:

* each executable, from its `main`, must reach none of the slow leaves below (`slow`), nor a
  specialization made inside one: a path to one is printed, through the statement's definition that
  lacks its copy;
* each listed test module, whose `#guard`s and `#eval`s the interpreter runs at build time, must import
  the copy of every statement definition it imports whose code reaches a slow leaf, where a module the
  project builds holds one (the `@[csimp]` lemma's module).

`tools/test-fast-check.sh` plants a missing copy and checks that this checker fails.
-/

open Lean

/-- The slow leaves: `K`'s product and its loop, the Keccak round and its linear part, the rotation,
the permutation, and Keccak-256 over lists, in the statement. -/
def slow : Array Name := #[`LeanVM.Parameters.K.mul, `LeanVM.Parameters.K.clmul,
  `LeanVM.Semantics.Keccak.rot, `LeanVM.Semantics.Keccak.linear, `LeanVM.Semantics.Keccak.round,
  `LeanVM.Semantics.keccakF1600, `LeanVM.Protocol.KeccakHash.absorbWith,
  `LeanVM.Protocol.KeccakHash.keccak256With, `LeanVM.Protocol.KeccakHash.keccak256]

/-- Whether a name component is a compiler-made one (`_boxed`, `_redArg`, `_closed_1`, `_at_`). -/
def internal : Name → Bool
  | .str _ s => s.startsWith "_"
  | .num _ _ => true
  | .anonymous => false

/-- Whether an IR declaration is a slow leaf's code: the leaf, one of its auxiliary declarations
(`_boxed`, `_redArg`, ...), or a specialization made inside it (`_at_.leaf...`); not its copy
(`leaf.fast`), nor a closed term (`_closed_0`), a value the compiler extracted from it and shares
with the module's other code. -/
def isSlow (n : Name) : Bool :=
  let cs := n.components.toArray
  !cs.any (fun c => match c with | .str _ s => s.startsWith "_closed" | _ => false) &&
  slow.any fun l =>
    let ls := l.components.toArray
    (List.range (cs.size + 1 - ls.size)).any fun i =>
      cs.extract i (i + ls.size) == ls && (i == 0 || cs[i - 1]! == `_at_) &&
        (cs.size == i + ls.size || internal cs[i + ls.size]!)

/-- Whether a module is the statement's. -/
def isStatement (m : Name) : Bool := (`Spec).isPrefixOf m || (`Security).isPrefixOf m

/-- The IR declarations a declaration's code calls. -/
def callees (env : Environment) (n : Name) : Array Name :=
  match IR.findEnvDecl env n with
  | some d => IR.collectUsedDecls env [d]
  | none => #[]

/-- The module of a declaration, compiler-made ones included. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- The path from `main` to each slow leaf it reaches, breadth first. -/
def slowPaths (env : Environment) : Array (List Name) := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : NameSet := ({} : NameSet).insert `main
  let mut queue := #[`main]
  let mut i := 0
  let mut found := #[]
  while h : i < queue.size do
    let n := queue[i]
    i := i + 1
    if isSlow n then
      let mut path := [n]
      let mut c := n
      while c != `main do
        c := parent[c]!
        path := c :: path
      found := found.push path
      continue
    -- The generated data (`Spec/Data/`), evaluated once when a program starts, is compiled as the
    -- statement compiles it: the copier leaves it.
    if (moduleOf env n).any (`Spec.Data).isPrefixOf then continue
    for c in callees env n do
      unless seen.contains c do
        seen := seen.insert c
        parent := parent.insert c n
        queue := queue.push c
  return found

/-- The statement's declarations whose code reaches a slow leaf through the statement's code. -/
def slowStatement (env : Environment) : NameSet := Id.run do
  let mut decls : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if isStatement env.header.moduleNames[i]! then
      for d in IR.declMapExt.getModuleIREntries env i do
        decls := decls.push d.name
      for d in IR.declMapExt.getModuleEntries env i do
        decls := decls.push d.name
  let edges := decls.map fun d => (d, callees env d)
  let mut reach : NameSet := decls.foldl (fun s d => if isSlow d then s.insert d else s) {}
  let mut changed := true
  while changed do
    changed := false
    for (d, cs) in edges do
      if !reach.contains d && cs.any reach.contains then
        reach := reach.insert d
        changed := true
  return reach

/-- The modules a module imports, directly or not. -/
def closure (env : Environment) (m : Name) : NameSet := Id.run do
  let idx : Std.HashMap Name Nat :=
    (env.header.moduleNames.zipIdx).foldl (fun s (n, i) => s.insert n i) {}
  let mut seen : NameSet := {}
  let mut todo := [m]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if let some i := idx[n]? then
        for imp in env.header.moduleData[i]!.imports do
          unless seen.contains imp.module do
            seen := seen.insert imp.module
            todo := imp.module :: todo
  return seen

/-- The statement's definition that code compiled outside the statement calls on a path: the first
declaration of the statement on it, without its compiler-made suffixes. -/
def statementOn (env : Environment) (path : List Name) : Option Name := do
  let n ← path.find? fun n => (moduleOf env n).any isStatement
  let rec user : Name → Name
    | .str p s => if s.startsWith "_" then user p else .str p s
    | .num p _ => user p
    | .anonymous => .anonymous
  return (n.components.takeWhile (· != `_at_)).foldl (· ++ ·) .anonymous |> user

/-- The executable `root`'s paths to a slow leaf, printed; whether there is none. -/
def checkExecutable (root : Name) : IO Bool := do
  let env ← importModules #[{ module := root }] {}
  unless env.contains `main do
    IO.eprintln s!"{root}: no `main`"
    return false
  let paths := slowPaths env
  for path in paths do
    let via := match statementOn env path with
      | some d => s!", through `{d}`, which has no copy here"
      | none => ""
    IO.eprintln s!"{root}: `main` reaches the slow `{path.getLast!}`{via}: {" → ".intercalate (path.map toString)}"
  return paths.isEmpty

/-- The constants a module names, as its `.ilean` (next to its `.olean`) records them. -/
def named (m : Name) : IO NameSet := do
  let ilean ← Server.Ilean.load ((← findOLean m).withExtension "ilean")
  let mut out : NameSet := {}
  for (r, _) in ilean.references do
    if let .const _ n := r then out := out.insert n.toName
  return out

/-- Each test module whose `#guard`s and `#eval`s may run a statement definition compiled slow
without its copy, printed; whether there is none. A test module imports the module holding the copy
(among `copies`, the project's copy modules, and the tests' imports) of each such definition it
imports: of every one whose copy is `Proofs/fast`'s (the fields and Keccak, reached through notation
and instances), and of every other one it names (its `.ilean`'s references). A module of the module
system can import only the copy modules in it. -/
def checkTests (tests copies : Array Name) : IO Bool := do
  let env ← importModules ((tests ++ copies).map fun t => { module := t }) {}
  let reach := slowStatement env
  -- Each `@[csimp]` lemma's statement definition and module, read from the modules' entries.
  let mut csimp : NameMap Name := {}
  for i in [0:env.header.moduleNames.size] do
    for e in Compiler.CSimp.ext.ext.getModuleEntries env i do
      if let .global e := e then csimp := csimp.insert e.fromDeclName env.header.moduleNames[i]!
  let isModule (m : Name) : Bool := (env.getModuleIdx? m).any (env.header.moduleData[·]!.isModule)
  let mut ok := true
  for t in tests do
    let imports := closure env t
    let names ← named t
    let mut missing : Std.HashMap Name (Array Name) := {}
    for d in reach.toList do
      let (some dm, some cm) := (moduleOf env d, csimp.find? d) | continue
      -- A module of the module system imports none outside it.
      if imports.contains dm && !imports.contains cm && cm != t && (isModule cm || !isModule t) &&
          ((`Fast).isPrefixOf cm || names.contains d) then
        missing := missing.insert cm ((missing.getD cm #[]).push d)
    for (cm, ds) in missing.toList do
      ok := false
      IO.eprintln s!"{t}: runs `#guard` or `#eval` without importing `{cm}`, which holds the fast code of {(ds.qsort Name.lt).toList.take 5}{if ds.size > 5 then s!" and {ds.size - 5} more" else ""}"
  return ok

/-- `PROJECT_PATH ROOT` checks an executable, `PROJECT_PATH --tests MODULE... --copies MODULE...` test
modules. -/
def main (args : List String) : IO UInt32 := do
  let usage := IO.userError "usage: PROJECT_PATH (ROOT | --tests MODULE... --copies MODULE...)"
  let projectPath :: args := args | throw usage
  initSearchPath (← findSysroot) (System.SearchPath.parse projectPath)
  let names (l : List String) := l.toArray.map String.toName
  let ok ← match args with
    | [root] => checkExecutable root.toName
    | "--tests" :: rest =>
      let (tests, copies) := rest.span (· != "--copies")
      if tests.isEmpty then pure true else checkTests (names tests) (names (copies.drop 1))
    | _ => throw usage
  return if ok then 0 else 1
