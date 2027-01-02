import Lean

/-!
# Axiom footprint of imported declarations

Run `lake env bash ../../tools/axiom-footprint.sh PROJECT "MODULE [MODULE...]" DECLARATION...`
from a built proof project. The launcher clears the project search path while Lean loads this checker.
The checker takes the allowed declarations from the toolchain's `Init`. It then reads the
project's compiled modules and follows the dependencies of each named declaration.

A `DECLARATION` of the form `ROOT.*` names every declaration of every loaded module under the module
name `ROOT` (the module `ROOT` and its submodules), an `axiom` declared there included: the check
then covers what a module states without naming it, which a search of the source cannot promise.
It prints one line per such argument, with the number of declarations and their axioms.

A `DECLARATION` of the form `NAME=STATEMENT@MODULE` also checks what `NAME` states: its type must be the constant
`STATEMENT`, declared in `MODULE`, applied to arguments, or `∀ x₁ … xₙ, STATEMENT x₁ … xₙ`, so that it takes no
hypothesis of its own. A proof module can declare a constant that the source of an end theorem then names instead of the
statement's (`LeanVM.Security.Theorems` for `Security.Theorems`, in a theorem of the namespace `LeanVM`), or a macro or
an unexpander that hides it from `#check`; the compiled type holds the constant itself.

`--closed CLASS INSTANCE`, before the declarations, is for a project whose theorems take a class of facts as an
instance argument, one module giving the instance. An axiom footprint does not show such an argument, so the checker
also fails when

* a named declaration's type mentions `CLASS`, itself or through the definitions it mentions: the declaration is
  conditional on facts nobody has to prove (it may have any other hypothesis: the checker looks for `CLASS` alone);
* a loaded declaration other than `INSTANCE` gives a `CLASS`, whatever its own arguments (the constructor aside), or `INSTANCE` does not or takes an argument: the facts could come from elsewhere.

The result is a footprint check on compiled objects: it reads each declaration's stored value
and does not type-check it, so it is no kernel replay, and nothing in the gate replays the
compiled modules. The kernel checks each declaration once, when the build adds it (`addDecl`),
unless an option such as `debug.skipKernelTC` is set; `escape-scan.py` and `lakefile-scan.py`
forbid the ways to set one that they can see.
-/

open Lean

private def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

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

/-- What a type gives, past its arguments. -/
private partial def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | .letE _ _ _ b _ => conclusion b
  | .mdata _ e => conclusion e
  | e => e

/-- The constant at the head of a type or of a definition's body, past its arguments. -/
private partial def headOf : Expr → Option Name
  | .lam _ _ b _ => headOf b
  | e => match (conclusion e).getAppFn with
    | .const n _ => some n
    | _ => none

/-- The names that stand for `cls`: itself, and the definitions whose value is one of them. -/
private partial def aliasesOf (env : Environment) (cls : Name) : NameSet :=
  let defs := env.constants.fold (init := #[]) fun acc n c => match c with
    | .defnInfo v => match headOf v.value with
      | some h => acc.push (n, h)
      | none => acc
    | _ => acc
  let rec grow (s : NameSet) : NameSet :=
    let t := defs.foldl (fun t (n, h) => if t.contains h then t.insert n else t) s
    if t.size == s.size then s else grow t
  grow (NameSet.empty.insert cls)

/-- Whether `cls` is met from the constants of `e`, through types and the values of definitions. The memo holds the
constants already met; a definition met in a cycle adds nothing. -/
private partial def mentions (env : Environment) (cls : Name) (e : Expr) : StateM NameSet (Option Name) := do
  for c in e.getUsedConstants do
    if c == cls then return some c
    if (← get).contains c then continue
    modify (·.insert c)
    let some info := env.find? c | continue
    let es := match info with
      | .defnInfo v => [v.type, v.value]
      | .inductInfo v => v.type :: v.ctors.filterMap fun k => (env.find? k).map fun (i : ConstantInfo) => i.type
      | _ => [info.type]
    for e in es do
      if (← mentions env cls e).isSome then return some c
  return none

/-- The violations of `--closed cls inst`: another declaration that gives a `cls`, or an `inst` that does not. -/
private def otherSources (env : Environment) (cls inst : Name) : Array String := Id.run do
  let names := aliasesOf env cls
  let gives (c : ConstantInfo) : Bool := match (conclusion c.type).getAppFn with
    | .const n _ => names.contains n
    | _ => false
  let mut out := #[]
  match env.find? inst with
  | none => out := out.push s!"unknown instance '{inst}'"
  | some c =>
    if c.type.consumeMData.isForall || !gives c then
      out := out.push s!"'{inst}' is not a closed proof of '{cls}'"
  return env.constants.fold (init := out) fun out n c =>
    if n == inst || !gives c || c matches .ctorInfo _ || n == cls ++ `mk ++ `_flat_ctor then out
    else out.push s!"'{n}' also gives '{cls}': only '{inst}' may"

/-- The constant that `type` states: its head, when `type` is that constant applied to arguments, or to exactly the
variables that `type` binds, in order. Any other binder could be a hypothesis. -/
private def statementOf (type : Expr) : Option Name :=
  let rec go (binders : Nat) : Expr → Option Name
    | .forallE _ _ b _ => go (binders + 1) b
    | .mdata _ e => go binders e
    | e =>
      let bound := (Array.range binders).map fun i => Expr.bvar (binders - 1 - i)
      if binders == 0 || e.getAppArgs == bound then e.getAppFn.constName? else none
  go 0 type

/-- `NAME=STATEMENT@MODULE`, or a declaration alone. -/
private def parsePin (text : String) : Option (String × Option (Name × Name)) :=
  match text.splitOn "=" with
  | [name] => some (name, none)
  | [name, pin] => match pin.splitOn "@" with
    | [statement, module] =>
      if name.isEmpty || name.endsWith ".*" || statement.isEmpty || module.isEmpty then none
      else some (name, some (statement.toName, module.toName))
    | _ => none
  | _ => none

/-- Why `name` does not state `statement` of `module`, if it does not. -/
private def misstated (env : Environment) (name statement module : Name) : Option String := do
  let info ← env.find? name
  let some stated := statementOf info.type
    | some s!"{name} does not state '{statement}': its type is not that constant applied to arguments"
  let home := (env.getModuleIdxFor? stated).bind fun i => env.header.moduleNames[i.toNat]?
  if stated == statement && home == some module then none
  else some s!"{name} states '{stated}' of {home.getD .anonymous}, not '{statement}' of {module}"

def main (args : List String) : IO UInt32 := do
  let (closed, args) := match args with
    | path :: project :: modules :: "--closed" :: cls :: inst :: rest =>
        (some (cls.toName, inst.toName), path :: project :: modules :: rest)
    | _ => (none, args)
  let projectPath :: project :: modules :: declaration :: rest := args
    | IO.eprintln "usage: axiom-footprint.sh PROJECT \"MODULE [MODULE...]\" [--closed CLASS INSTANCE] DECLARATION..."
      return 2
  if declaration.startsWith "--" then
    IO.eprintln s!"error: {project}: '{declaration}' needs CLASS INSTANCE and a declaration"
    return 2
  for text in declaration :: rest do
    if (parsePin text).isNone then
      IO.eprintln s!"error: {project}: '{text}' is not NAME=STATEMENT@MODULE"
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
  if let some (cls, inst) := closed then
    if (env.find? cls).isNone then
      IO.eprintln s!"error: {project}: unknown class '{cls}'"
      passed := false
    for e in otherSources env cls inst do
      IO.eprintln s!"error: {project}: {e}"
      passed := false
  for argument in declaration :: rest do
    let some (text, pin) := parsePin argument | return 2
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
      if let some (cls, _) := closed then
        if let some info := env.find? name then
          if let some through := ((mentions env cls info.type).run {}).1 then
            let by_ := if through == cls then "" else s!", through '{through}'"
            IO.eprintln s!"error: {project}: {name} is conditional: its type mentions '{cls}'{by_}"
            passed := false
      let ((axioms, _), walk') := (axiomsOf env 0 name).run walk
      walk := walk'
      all := axioms.foldl (fun a n => if a.contains n then a else a.push n) all
      if !text.endsWith ".*" then
        if axioms.isEmpty then
          IO.println s!"'{name}' does not depend on any axioms"
        else
          IO.println s!"'{name}' depends on axioms: {axioms.toList}"
      for dependency in axioms do
        match expected.lookup dependency, env.find? dependency with
        | some standard, some (.axiomInfo found) =>
          unless found.type == standard.type && found.levelParams == standard.levelParams &&
              found.isUnsafe == standard.isUnsafe do
            IO.eprintln s!"error: {project}: {name} uses a changed standard axiom '{dependency}'"
            passed := false
        | _, _ =>
          IO.eprintln s!"error: {project}: {name} depends on more axioms: '{dependency}'"
          passed := false
    if let some (statement, module) := pin then
      if let some e := misstated env text.toName statement module then
        IO.eprintln s!"error: {project}: {e}"
        passed := false
      else if (env.find? text.toName).isSome then
        IO.println s!"'{text}' states '{statement}' of {module}"
    if text.endsWith ".*" then
      IO.println s!"'{text}': {names.size} declarations, depending on axioms: {all.toList}"
  return if passed then 0 else 1
