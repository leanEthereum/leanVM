import Lean

/-!
# Kernel replay of a project's modules

`tools/kernel-replay.py PROJECT_DIR` runs it on a built project: it names the modules the project
builds and the project's search path, which it clears while Lean loads this checker. Two modes:

    lean --run KernelReplay.lean SEARCH_PATH order BUILD_DIR[:...] TRUSTED_DIR[:...] MODULE...
    lean --run KernelReplay.lean SEARCH_PATH replay [--trace] PROJECT MODULE...

`order` prints the project's modules, one per line with its depth and its view, each after its imports:
the import closure of the named modules, each classified by where its `.olean` is (symbolic links
resolved), under a `BUILD_DIR` (the project's), under a `TRUSTED_DIR` (the toolchain's and the
packages'), or neither, which fails. A module is deeper than every project module it reaches, so
modules of one depth never reach one another. `replay` takes a run of modules of one depth and one view
(which of their imports their build saw in full): it imports, once, every module the run's modules
import, as Lean's build of a `module` does (their exported parts, the full data of an `import all`),
and sends every constant of the run's modules, one module after the other, to the kernel
(`Kernel.Environment.replay`, as `leanchecker` does) over those imports, never over what the run's own
`.olean`s store. So a declaration added without kernel checking, such as with `debug.skipKernelTC`,
fails here even when the build, `#print axioms` and a source scan pass it. Each module is checked over
the parts of its imports its build saw: no module of the run imports another, and all saw the same
parts, so none sees a full body where its build saw a statement, over which the kernel can take
another, far costlier, path to the same verdict.

A run imports the `.olean`s of the project's modules outside it as they are stored, read as Lean's
import reads them. That is sound when every module is replayed: each stored constant is checked in
its own module's run, over stored constants checked the same way. What `replay` does not check is
checked here:
* `replay` skips a theorem whose twin (same name, type, universes) it already has, and fails on one
  whose twin is an axiom (an exported copy), where an import of both modules keeps either: each such
  copy is merged as Lean's import merges it, and checked on its own, under another name, against the
  other copy, a checked theorem or the statement of one; a copy whose proof reaches its own name fails;
* `replay` compares a module's constructors and recursors with those the kernel generates, not its
  inductive types, and adds the built-in quotient whatever a stored one says: each stored constant it
  checks must be the environment's after it, and no project module may declare a quotient;
* `replay` takes an axiom as an assumption: no project module may declare one;
* the run's environment holds the run's other modules too: every constant a module's constants name
  must be declared in that module or in one it imports, as in Lean's own import of it;
* a `module`'s importers read its exported part, not the part replayed: each of its constants must be
  the checked one or, for a body not exposed, an axiom with the checked one's name, universes and type;
* Lean's import keys constants by their listed names and keeps different copies of a repeated one, and
  takes a module's kind and imports from its first part: every part must list each constant once under
  its own name, and a `module`'s parts must agree on its kind and imports.

`replay` skips `unsafe` and `partial` constants, such as the compiler's `_unsafe_rec`, and the kernel
rejects a safe declaration that uses one; the output counts them. Lean can read a module's data from its
compiled IR (`.ir`, `.ir.sig`), reached only by `meta import`s: a project module's IR must declare no
constant and agree with its `.olean` on its kind and imports.

Trusted, not replayed: the modules under the `TRUSTED_DIR`s. Their `.olean`s must be what was fetched or
built before any project code ran, and this checker the reviewed one: code that runs during the build can
rewrite either, which this check cannot see, so a run of it in the job that built the change trusts the
change's build-time code.
-/

open Lean

/-- Each constant once, under its own name: Lean's import and `replay` key constants by `constNames`, and on a
repeated name keep different copies, so a part that repeats one, or names a constant other than its own, fails. -/
def wellFormed (module : Name) (data : ModuleData) : IO Unit := do
  unless data.constNames.size == data.constants.size do
    throw <| IO.userError s!"module {module} has {data.constNames.size} names for {data.constants.size} constants"
  let mut seen : NameSet := {}
  for n in data.constNames, c in data.constants do
    unless n == c.name do
      throw <| IO.userError s!"module {module} lists '{n}' for the constant '{c.name}'"
    if seen.contains n then
      throw <| IO.userError s!"module {module} lists the constant '{n}' twice"
    seen := seen.insert n

/-- A module's data as Lean's import reads it (`readModuleDataPartsOfMod`): the `.olean` alone unless it is a
`module`, else its three parts, of which the last holds every constant. Lean takes a module's kind and, without
`import all`, its imports from the first part, and `import all` its constants from the last: the parts must agree
on both, so the order walked and the constants checked are those every importer reads. -/
def readParts (module : Name) : IO (ModuleData × CompactedRegion) := do
  let file ← findOLean module
  unless ← file.pathExists do
    throw <| IO.userError s!"object file '{file}' of module {module} does not exist"
  let some main := (← readModuleDataParts #[file]).back?
    | throw <| IO.userError s!"module {module} has no data"
  -- Lean can take a module's data from its compiled IR (`ImportedModule.mainModule?`, for a module reached only by
  -- `meta import`s), constants and imports included: Lean writes no constant there and the `.olean`'s imports, and
  -- anything else is refused.
  let irSig := file.withExtension "ir.sig"
  if ← irSig.pathExists then
    let ir ← readModuleDataParts #[irSig, file.withExtension "ir"]
    for (d, _) in ir do
      unless d.constNames.isEmpty && d.constants.isEmpty do
        throw <| IO.userError s!"module {module}'s compiled IR declares constants"
    let some (code, _) := ir.back? | throw <| IO.userError s!"module {module} has no IR data"
    unless code.isModule == main.1.isModule && code.imports == main.1.imports do
      throw <| IO.userError s!"module {module}'s compiled IR disagrees with its `.olean` on its kind or its imports"
  if !main.1.isModule then
    wellFormed module main.1
    return main
  let parts ← readModuleDataParts
    #[file, OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
  for (d, _) in parts do
    unless d.isModule && d.imports == main.1.imports do
      throw <| IO.userError s!"module {module}'s `.olean` parts disagree on its kind or its imports"
    wellFormed module d
  let some last := parts.back? | throw <| IO.userError s!"module {module} has no data"
  return last

/-- Whether `module`'s `.olean`, symbolic links resolved, lies under one of `dirs`. -/
def isOwn (dirs : Array String) (module : Name) : IO Bool := do
  let path := (← IO.FS.realPath (← findOLean module)).toString
  return dirs.any (path.startsWith <| · ++ "/")

/-- The view a `module`'s build had of its imports: a `module` is elaborated over its imports' exported parts, those
it imports with `import all` excepted, a file outside the module system over everything. Modules of one view see
the same parts of what they import, so a run of them is checked over what each one's build saw. -/
def view (data : ModuleData) : String :=
  if !data.isModule then "all" else
    "module:" ++ ",".intercalate
      ((data.imports.filter (·.importAll)).map (·.module.toString) |>.qsort (· < ·)).toList

/-- Walk `module`'s imports depth first, pushing each project module after its imports with its depth: one more than
its imports' deepest, so a module is deeper than every project module it reaches. A module is the project's if its
`.olean` lies under `dirs`, trusted if under `trusted`, and fails otherwise: a project module whose `.olean` resolves
elsewhere (a symbolic link, a library directory of its own) would otherwise be taken as trusted and never checked. -/
partial def walk (dirs trusted : Array String) (module : Name) :
    StateT (Std.HashMap Name Nat × Array (Nat × String × Name)) IO Nat := do
  if let some d := (← get).1[module]? then return d
  if !(← isOwn dirs module) then
    unless ← isOwn trusted module do
      throw <| IO.userError
        s!"{module} resolves to {← IO.FS.realPath (← findOLean module)}, in neither the project's builds nor a trusted directory"
    modify fun (depth, order) => (depth.insert module 0, order)
    return 0
  let (data, _) ← readParts module
  let mut d := 1
  for i in data.imports do d := max d ((← walk dirs trusted i.module) + 1)
  modify fun (depth, order) => (depth.insert module d, order.push (d, view data, module))
  return d

def order (buildDirs trustedDirs : String) (roots : List String) : IO UInt32 := do
  -- An entry that does not exist (a package with nothing built) holds no module.
  let real (ds : String) := do
    let ds ← (ds.splitOn ":").toArray.filter (· != "") |>.filterM fun d => System.FilePath.pathExists ⟨d⟩
    ds.mapM fun d => return (← IO.FS.realPath ⟨d⟩).toString
  let dirs ← real buildDirs
  let trusted ← real trustedDirs
  -- A module the project builds that resolves elsewhere on the search path would be taken as trusted.
  for m in roots do
    unless ← isOwn dirs m.toName do
      IO.eprintln s!"error: {m}, which the project builds, resolves to {← findOLean m.toName}, outside its build"
      return 1
  let (_, _, own) ← (roots.forM fun m => discard <| walk dirs trusted m.toName).run ({}, #[])
  for (d, v, m) in own do IO.println s!"{d} {v} {m}"
  return 0

/-- The modules `module` imports, directly or not. -/
def reach (importsOf : Std.HashMap Name (Array Name)) (module : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := importsOf[module]?.getD #[]
  while todo.size > 0 do
    let m := todo.back!
    todo := todo.pop
    unless seen.contains m do
      seen := seen.insert m
      todo := todo ++ (importsOf[m]?.getD #[])
  return seen

def replay (trace : Bool) (project : String) (modules : List String) : IO UInt32 := do
  let run := modules.toArray.map String.toName
  let inRun : NameSet := run.foldl (·.insert ·) {}
  let mut datas := #[]
  let mut imports : Array Import := #[]
  for m in run do
    let (data, _) ← readParts m
    datas := datas.push (m, data)
    for i in data.imports do
      if inRun.contains i.module then
        IO.eprintln s!"error: {project}: {m} imports {i.module}, of the same run: a run's modules must not reach one another"
        return 1
      else
        match imports.findIdx? (·.module == i.module) with
        | some k => imports := imports.modify k fun j =>
            { j with importAll := j.importAll || i.importAll, isExported := j.isExported || i.isExported }
        | none => imports := imports.push { i with isMeta := false }
  -- As Lean elaborates a `module`: over its imports' exported parts (`processHeaderCore`), where a definition
  -- whose body is not exposed is opaque, unless imported with `import all`. Over its full imports the kernel can
  -- unfold what the build never could, and take another, possibly far costlier, path to the same verdict.
  if let some (m, _) := datas.find? fun (_, d) => view d != view datas[0]!.2 then
    IO.eprintln s!"error: {project}: {m}'s build saw its imports otherwise than {datas[0]!.1}'s: a run's modules must share one view"
    return 1
  let level := if datas.all (·.2.isModule) then OLeanLevel.exported else .private
  let base ← importModules imports {} (loadExts := false) (level := level)
  if let some m := base.header.moduleNames.find? inRun.contains then
    IO.eprintln s!"error: {project}: {m} is imported by a module of the run: a run's modules must not reach one another"
    return 1
  -- Which modules import which, and which declare each constant: the base's from its header, the run's here.
  let mut importsOf : Std.HashMap Name (Array Name) := {}
  for m in base.header.moduleNames, d in base.header.moduleData do
    importsOf := importsOf.insert m (d.imports.map (·.module))
  for (m, d) in datas do
    importsOf := importsOf.insert m (d.imports.map (·.module))
  let mut declaredBy : Std.HashMap Name (Array Name) := {}
  for m in base.header.moduleNames, d in base.header.moduleData do
    for n in d.constNames do
      declaredBy := declaredBy.alter n fun o => some ((o.getD #[]).push m)
  for (m, d) in datas do
    for n in d.constNames do
      declaredBy := declaredBy.alter n fun o => some ((o.getD #[]).push m)
  let mut env := base.toKernelEnv
  for (module, data) in datas do
    let start ← IO.monoMsNow
    let closure := reach importsOf module
    for ci in data.constants do
      for u in ci.getUsedConstantsAsSet do
        unless (declaredBy[u]?.getD #[]).any (fun o => o == module || closure.contains o) do
          IO.eprintln s!"error: {project}: {module}: '{ci.name}' names '{u}', which no module it imports declares"
          return 1
    -- No project module declares an axiom (`escape-scan.py`) or a quotient (`Init.Prelude` alone does): `replay`
    -- takes an axiom as an assumption, and adds the built-in quotient whatever a stored one says.
    if let some ci := data.constants.find? fun ci => ci matches .axiomInfo _ | .quotInfo _ then
      IO.eprintln s!"error: {project}: {module} declares '{ci.name}', an axiom or a quotient"
      return 1
    let mut consts : Std.HashMap Name ConstantInfo := {}
    for name in data.constNames, ci in data.constants do
      consts := consts.insert name ci
    -- A theorem the environment already has, as a theorem or an axiom with its statement (a realized `eq_1` that
    -- several modules declare, or its exported copy), is merged as Lean's import merges it (`subsumesInfo`): the
    -- copy stays, and this one is checked on its own, under another name. Any other clash fails.
    let mut twins : Array TheoremVal := #[]
    for ci in data.constants do
      if let .thmInfo t := ci then
        if let some c := env.find? t.name then
          -- As `subsumesInfo`. The copy in the environment is a checked theorem, or the statement of one (a module's
          -- exported part, tied to its checked constants below): a twin's statement is proved, whatever its value.
          let same := c.toConstantVal == t.toConstantVal && match c with
            | .thmInfo u => u.all == t.all
            | .axiomInfo a => !a.isUnsafe && t.all == [a.name]
            | _ => false
          unless same do
            IO.eprintln s!"error: {project}: {module}: the theorem '{t.name}' clashes with a constant of another statement"
            return 1
          twins := twins.push t
          consts := consts.erase t.name
    -- A twin is checked against the other copy, so one whose proof reaches its own name, through the module's
    -- constants, would prove its statement from that statement: no honest proof does, and it fails.
    let own : Std.HashMap Name ConstantInfo := data.constants.foldl (fun m c => m.insert c.name c) {}
    for t in twins do
      let mut seen : NameSet := {}
      let mut todo := t.value.getUsedConstants
      while todo.size > 0 do
        let n := todo.back!
        todo := todo.pop
        if n == t.name then
          IO.eprintln s!"error: {project}: {module}: the theorem '{t.name}', a copy of another module's, depends on itself"
          return 1
        unless seen.contains n do
          seen := seen.insert n
          if let some c := own[n]? then todo := todo ++ c.getUsedConstantsAsSet.toArray
    try
      env ← env.replay consts
      for t in twins do
        match env.addDeclCore 0 0 (.thmDecl { t with name := `_kernelReplay.twin ++ t.name }) none with
        | .ok _ => pure ()
        | .error e => throw <| IO.userError s!"the copy of the theorem '{t.name}' does not check: {← (e.toMessageData {}).toString}"
    catch e =>
      IO.eprintln s!"error: {project}: {module}: {e}"
      return 1
    -- Every stored constant `replay` checked is the one in the environment: an inductive type the kernel generated
    -- from its constructors included, which `replay` does not compare.
    let twinNames : NameSet := twins.foldl (·.insert ·.name) {}
    for ci in data.constants do
      unless ci.isUnsafe || ci.isPartial || twinNames.contains ci.name || env.find? ci.name == some ci do
        IO.eprintln s!"error: {project}: {module}: '{ci.name}' is not the constant the kernel checked"
        return 1
    -- What a `module`'s importers read is its exported part, which the replay above did not read: each of its
    -- constants must be the checked one, or that one's statement as an axiom (a body not exposed), and nothing
    -- else, so that every run importing it builds on what was checked here.
    if data.isModule then
      let some (exported, _) := (← readModuleDataParts #[← findOLean module]).back?
        | throw <| IO.userError s!"module {module} has no data"
      let stored : Std.HashMap Name ConstantInfo :=
        data.constants.foldl (fun m c => m.insert c.name c) {}
      for e in exported.constants do
        -- Against the module's own stored constant, each of which was checked above (replayed, or as a twin).
        -- An `unsafe` or `partial` one, which `replay` skips, only has to stay so: no safe constant can use it.
        let ok := if e.isUnsafe || e.isPartial then (stored[e.name]?).any (fun c => c.isUnsafe || c.isPartial) else
          match stored[e.name]?, e with
          | some c, .axiomInfo a => c == e ||
              (!a.isUnsafe && !c.isUnsafe && !c.isPartial && a.toConstantVal == c.toConstantVal)
          | some c, _ => c == e
          | none, _ => false
        unless ok do
          IO.eprintln s!"error: {project}: {module}: its exported part's '{e.name}' is not the checked constant nor its statement"
          return 1
    if trace then
      IO.println s!"{module}: {consts.size} constants, {(← IO.monoMsNow) - start} ms"
  -- The constants inspected, and of them those `replay` does not send to the kernel (`unsafe`, `partial`).
  let all := datas.flatMap (·.2.constants)
  IO.println s!"replayed {all.size} {(all.filter fun c => c.isUnsafe || c.isPartial).size}"
  return 0

def main (args : List String) : IO UInt32 := do
  let projectPath :: mode :: rest := args | usage
  let builtinPath ← getBuiltinSearchPath (← findSysroot)
  searchPathRef.set (System.SearchPath.parse projectPath ++ builtinPath)
  match mode, rest with
  | "order", buildDirs :: trustedDirs :: root :: roots => order buildDirs trustedDirs (root :: roots)
  -- On a dedicated thread, as `leanchecker` does: the main thread's stack is too small for some replays.
  | "replay", "--trace" :: project :: m :: ms => onThread (replay true project (m :: ms))
  | "replay", project :: m :: ms => onThread (replay false project (m :: ms))
  | _, _ => usage
where
  onThread (act : IO UInt32) : IO UInt32 := do
    IO.ofExcept (← IO.wait (← IO.asTask act (prio := .dedicated)))
  usage := do
    IO.eprintln "usage: KernelReplay.lean SEARCH_PATH (order BUILD_DIR[:...] TRUSTED_DIR[:...] MODULE... | replay [--trace] PROJECT MODULE...)"
    return 2
