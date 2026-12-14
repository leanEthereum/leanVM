import Lean

/-!
# Compiled runs on the fast forms

Run `lake env bash ../../tools/fast-check.sh PROJECT [--tests DIR...]` from a built proof project, PROJECT its
path. The launcher reads the executables' roots from the project's `lakefile.toml`, and with `--tests` the
modules below each source directory `DIR` that run `#guard` or `#eval`, then clears the project search path
while Lean loads this checker, as `axiom-footprint.sh` does.

The statement (`Spec/`, `Security/`) is compiled with its own definitions: `K`'s product bit by bit, the
Keccak round as loops. Code runs fast where it is compiled with the fast forms' `@[csimp]` lemmas and the
copies of the statement's definitions (`Proofs/fast`, `Fast/Copy.lean`) in scope. This checker reads the
compiled code (the IR) the modules hold:

* each executable must reach none of the slow leaves below (`slow`), nor a specialization made inside
  one, from its `main` or from a constant it evaluates when it starts (each module's nullary definitions
  outside the statement): a path to one is printed, through the statement's definition that has no copy
  or whose caller was compiled without it;
* each listed test module, whose `#guard`s and `#eval`s the interpreter runs at build time, must reach
  none from a definition its `#guard`s and `#eval`s name (read from its `.ilean`, the commands' lines from
  its source), as the `@[csimp]` lemmas it imports replace them, and must import the copy of every
  definition of the fields and Keccak it imports whose code reaches one (notation reaches them unnamed),
  where a module the project builds holds one.

The statement's own constants and its generated data (`Spec/Data/`), evaluated when a program starts, are
compiled as the statement compiles them, and the copies leave them.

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

/-- Whether a name has a closed term's component (`_closed_0`): a value the compiler extracted. -/
def isClosed (n : Name) : Bool :=
  n.components.any fun c => match c with | .str _ s => s.startsWith "_closed" | _ => false

/-- Whether an IR declaration is a slow leaf's code: the leaf, one of its auxiliary declarations
(`_boxed`, `_redArg`, ...), or a specialization made inside it (`_at_.leaf...`); not its copy
(`leaf.fast`), nor a closed term (`_closed_0`), a value the compiler extracted from it and shares
with the module's other code. -/
def isSlow (n : Name) : Bool :=
  let cs := n.components.toArray
  !isClosed n &&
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

/-- The IR declarations of a module. -/
def moduleDecls (env : Environment) (i : Nat) : Array IR.Decl :=
  IR.declMapExt.getModuleIREntries env i ++ IR.declMapExt.getModuleEntries env i

/-- Whether a declaration is a constant a compiled program evaluates when it starts: a nullary
definition, not a closed term (evaluated when first used). -/
def isStartup (env : Environment) (n : Name) : Bool :=
  match IR.findEnvDecl env n with
  | some (.fdecl _ xs ..) => xs.isEmpty && !isClosed n
  | _ => false

/-- The path from one of `roots` to each slow leaf they reach, breadth first; in a compiled program
(`compiled`), not through a constant evaluated when it starts, whose code a caller does not run. -/
def slowPaths (env : Environment) (roots : Array Name) (compiled : Bool) : Array (List Name) := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : NameSet := roots.foldl (·.insert ·) {}
  let mut queue := roots
  let mut i := 0
  let mut found := #[]
  while h : i < queue.size do
    let n := queue[i]
    i := i + 1
    if isSlow n then
      let mut path := [n]
      let mut c := n
      while true do
        match parent[c]? with
        | some p => c := p; path := c :: path
        | none => break
      found := found.push path
      continue
    -- The generated data (`Spec/Data/`), evaluated once when a program starts, is compiled as the
    -- statement compiles it: the copier leaves it.
    if (moduleOf env n).any (`Spec.Data).isPrefixOf then continue
    for c in callees env n do
      unless seen.contains c || (compiled && isStartup env c) do
        seen := seen.insert c
        parent := parent.insert c n
        queue := queue.push c
  return found

/-- The statement's declarations whose code reaches a slow leaf through the statement's code. -/
def slowStatement (env : Environment) : NameSet := Id.run do
  let mut decls : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if isStatement env.header.moduleNames[i]! then
      decls := decls ++ (moduleDecls env i).map (·.name)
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

/-- The name of these components, hygienic ones included (`++` panics on those). -/
def ofComponents (cs : List Name) : Name :=
  cs.foldl (fun n c => match c with | .str _ s => .str n s | .num _ k => .num n k | .anonymous => n)
    .anonymous

/-- The statement's definition that code compiled outside the statement calls on a path: the first
declaration of the statement on it, without its compiler-made suffixes. -/
def statementOn (env : Environment) (path : List Name) : Option Name := do
  let n ← path.find? fun n => (moduleOf env n).any isStatement
  let rec user : Name → Name
    | .str p s => if s.startsWith "_" then user p else .str p s
    | .num p _ => user p
    | .anonymous => .anonymous
  return user (ofComponents (n.components.takeWhile (· != `_at_)))

/-- Each `@[csimp]` lemma's definition, with what it compiles as and the lemma's module, read from
the modules' entries. -/
def csimps (env : Environment) : NameMap (Name × Name) := Id.run do
  let mut out : NameMap (Name × Name) := {}
  for i in [0:env.header.moduleNames.size] do
    for e in Compiler.CSimp.ext.ext.getModuleEntries env i do
      if let .global e := e then
        out := out.insert e.fromDeclName (e.toDeclName, env.header.moduleNames[i]!)
  return out

/-- Why a path reaches its slow leaf: through the statement's definition on it, which has no copy,
whose copy is in a module not imported (`imported`), or whose caller was compiled without its copy. -/
def why (env : Environment) (cs : NameMap (Name × Name)) (imported : Name → Bool) (path : List Name) :
    String :=
  match statementOn env path with
  | none => ""
  | some d => match cs.find? d with
    | none => s!", through `{d}`, which has no copy"
    | some (_, cm) =>
      if imported cm then s!", through `{d}`, called by code compiled without its copy (`{cm}`)"
      else s!", through `{d}`, without importing `{cm}`, which holds its copy"

/-- The constants a program evaluates when it starts, outside the statement: the nullary
definitions (not closed terms, evaluated when first used) of the modules that import one holding a
slow leaf. -/
def startup (env : Environment) : Array Name := Id.run do
  let leafMods : Std.HashSet Nat := slow.foldl (fun s l => match env.getModuleIdxFor? l with
    | some i => s.insert i.toNat | none => s) {}
  -- A module comes after those it imports.
  let mut reaches : Array Bool := #[]
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    let r := leafMods.contains i || env.header.moduleData[i]!.imports.any fun imp =>
      (env.getModuleIdx? imp.module).any fun j => reaches[j.toNat]?.getD false
    reaches := reaches.push r
    if r && !isStatement env.header.moduleNames[i]! then
      out := out ++ ((moduleDecls env i).map (·.name)).filter (isStartup env)
  return out

/-- The executable `root`'s paths to a slow leaf, from `main` or a constant evaluated when it starts,
printed; whether there is none. -/
def checkExecutable (root : Name) : IO Bool := do
  let env ← importModules #[{ module := root }] {}
  unless env.contains `main do
    IO.eprintln s!"{root}: no `main`"
    return false
  let cs := csimps env
  let paths := slowPaths env (#[`main] ++ startup env) true
  for path in paths do
    let start := if path.head! == `main then "`main`" else s!"`{path.head!}`, evaluated when it starts,"
    IO.eprintln s!"{root}: {start} reaches the slow `{path.getLast!}`{why env cs (fun _ => true) path}: {" → ".intercalate (path.map toString)}"
  return paths.isEmpty

/-- The 0-based lines of a source's `#guard` and `#eval` commands: each such line and the lines
after it indented further. -/
def commandLines (file : System.FilePath) : IO (Std.HashSet Nat) := do
  let lines ← IO.FS.lines file
  let indent (l : String) := (l.toList.takeWhile (· == ' ')).length
  let mut out : Std.HashSet Nat := {}
  let mut cmd : Option Nat := none
  for h : i in [0:lines.size] do
    let l := lines[i]
    let t := l.toList.dropWhile Char.isWhitespace
    if ["#guard".toList, "#eval".toList].contains (t.takeWhile (!·.isWhitespace)) then
      cmd := some (indent l)
    else if t.isEmpty || cmd.all (indent l ≤ ·) then
      cmd := none
    if cmd.isSome then out := out.insert i
  return out

/-- The constants a test module's `#guard`s and `#eval`s name, as its `.ilean` (next to its
`.olean`) records them. -/
def namedInCommands (m : Name) (file : System.FilePath) : IO NameSet := do
  let ilean ← Server.Ilean.load ((← findOLean m).withExtension "ilean")
  let lines ← commandLines file
  let mut out : NameSet := {}
  for (r, info) in ilean.references do
    if let .const _ n := r then
      if info.usages.any (lines.contains ·.startPosLine) then out := out.insert n.toName
  return out

/-- Each test module whose `#guard`s and `#eval`s may run a slow leaf, printed; whether there is
none. A definition they name runs as the `@[csimp]` lemma the module imports or holds replaces it,
and must reach no slow leaf; and the module imports the module holding the copy (among `copies`, the
project's copy modules, and the tests' imports) of each of the fields' and Keccak's definitions it
imports whose code reaches one (`Proofs/fast`'s, reached through notation and instances). A module of
the module system can import only the copy modules in it. -/
def checkTests (tests : Array (Name × System.FilePath)) (copies : Array Name) : IO Bool := do
  let env ← importModules ((tests.map (·.1) ++ copies).map fun t => { module := t }) {}
  let reach := slowStatement env
  let cs := csimps env
  let isModule (m : Name) : Bool := (env.getModuleIdx? m).any (env.header.moduleData[·]!.isModule)
  let mut ok := true
  for (t, file) in tests do
    let imports := closure env t
    let imported (m : Name) := imports.contains m || m == t
    -- What the commands run: each definition they name, as the lemmas in scope replace it.
    let roots := ((← namedInCommands t file).toList.toArray.qsort Name.lt).filterMap fun n =>
      let n := match cs.find? n with | some (to, cm) => if imported cm then to else n | none => n
      if (IR.findEnvDecl env n).isSome then some n else none
    for path in slowPaths env roots false do
      ok := false
      IO.eprintln s!"{t}: a `#guard` or `#eval` runs `{path.head!}`, which reaches the slow `{path.getLast!}`{why env cs imported path}: {" → ".intercalate (path.map toString)}"
    let mut missing : Std.HashMap Name (Array Name) := {}
    for d in reach.toList do
      let (some dm, some (_, cm)) := (moduleOf env d, cs.find? d) | continue
      -- A module of the module system imports none outside it.
      if imports.contains dm && !imported cm && (isModule cm || !isModule t) && (`Fast).isPrefixOf cm then
        missing := missing.insert cm ((missing.getD cm #[]).push d)
    for (cm, ds) in missing.toList do
      ok := false
      IO.eprintln s!"{t}: runs `#guard` or `#eval` without importing `{cm}`, which holds the fast code of {(ds.qsort Name.lt).toList.take 5}{if ds.size > 5 then s!" and {ds.size - 5} more" else ""}"
  return ok

/-- `PROJECT_PATH ROOT` checks an executable, `PROJECT_PATH --tests MODULE=FILE... --copies MODULE...`
test modules. -/
def main (args : List String) : IO UInt32 := do
  let usage := IO.userError "usage: PROJECT_PATH (ROOT | --tests MODULE=FILE... --copies MODULE...)"
  let projectPath :: args := args | throw usage
  initSearchPath (← findSysroot) (System.SearchPath.parse projectPath)
  let ok ← match args with
    | [root] => checkExecutable root.toName
    | "--tests" :: rest =>
      let (tests, copies) := rest.span (· != "--copies")
      let tests ← tests.toArray.mapM fun s => match s.splitOn "=" with
        | [m, f] => pure (m.toName, (f : System.FilePath))
        | _ => throw usage
      if tests.isEmpty then pure true else checkTests tests ((copies.drop 1).toArray.map String.toName)
    | _ => throw usage
  return if ok then 0 else 1
