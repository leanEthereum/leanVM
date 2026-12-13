import Lean

/-!
# Kernel replay of compiled modules

`kernel-replay.sh` compiles this program and runs it in two modes:

* `list SEARCH_PATH PROJECT_DIR INCLUDE_DIR...` prints each module to replay, one per line: the
  modules that `PROJECT_DIR` builds into `PROJECT_DIR/.lake/build/lib/lean` and has a source file
  for, and each module of their import closure whose `.olean` lies in an `INCLUDE_DIR`. It fails if
  an `INCLUDE_DIR` does not exist or holds no module of the closure: `kernel-replay.sh` passes one
  for a package that the project requires, so its modules must be replayed.
* `replay SEARCH_PATH MODULE` checks one module against the import view of the batch build.
  It checks the exports against the full declarations, then replays the full declarations
  through the kernel. It prints `error: MODULE: ...` if the check fails.

Both modes read the project's compiled modules from `SEARCH_PATH` (the project's `LEAN_PATH`).
-/

open Lean System

/-- Points the search path at the project and the toolchain. -/
def setSearchPath (projectPath : String) : IO Unit := do
  let builtin ← getBuiltinSearchPath (← findSysroot)
  searchPathRef.set (SearchPath.parse projectPath ++ builtin)

/-- Whether `path` lies below the directory `dir`. Both are real paths. -/
def isBelow (dir path : FilePath) : Bool :=
  path.toString.startsWith (dir.toString ++ "/")

/-- The path of module `m`'s source file relative to its source directory. -/
def sourcePath (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString (escape := false))) ++ ".lean"

/-- The `.lean` files below `dir`, outside `.lake` directories, relative to `dir`'s parent, so that a
project whose source directory is its parent (`formal/leanvm/Theory`, `srcDir = ".."`) names its own
modules' sources too. -/
def sourceFiles (dir : FilePath) : IO (Array String) := do
  let files ← dir.walkDir (enter := fun p => pure (p.fileName != some ".lake"))
  let base := (dir.parent.getD dir).toString ++ "/"
  return files.filterMap fun f =>
    if f.extension == some "lean" then (f.toString.drop base.length).toString else none

/-- Whether some source file is module `m`'s, in the project's root or in a source directory. -/
def hasSource (sources : Array String) (m : Name) : Bool :=
  let p := sourcePath m
  sources.any fun s => s == p || s.endsWith ("/" ++ p)

/-- A copy of `n` that shares nothing with the compacted region that holds `n`. -/
def copyName : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (copyName p) (String.ofList s.toList)
  | .num p k => .num (copyName p) k

unsafe def list (projectPath : String) (projectDir : FilePath) (includeDirs : List FilePath) :
    IO UInt32 := do
  setSearchPath projectPath
  let projectDir ← IO.FS.realPath projectDir
  let ownLib := projectDir / ".lake" / "build" / "lib" / "lean"
  unless ← ownLib.isDir do
    throw <| IO.userError s!"{ownLib} does not exist: build the project first"
  let ownLib ← IO.FS.realPath ownLib
  let mut includes := #[ownLib]
  for d in includeDirs do
    unless ← d.isDir do
      throw <| IO.userError s!"{d} does not exist: the project requires the package it holds, so build it first"
    includes := includes.push (← IO.FS.realPath d)
  let mut reached := includes.map fun _ => false
  let sysLib ← IO.FS.realPath (← getLibDir (← findSysroot))
  let sources ← sourceFiles projectDir
  let mut roots := #[]
  for f in ← ownLib.walkDir do
    if f.extension == some "olean" then
      let m ← moduleNameOfFileName f ownLib
      if hasSource sources m then
        roots := roots.push m
  if roots.isEmpty then
    throw <| IO.userError s!"{ownLib} holds no module with a source file: build the project first"
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut closure := #[]
  while h : todo.size > 0 do
    let m := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    let file ← IO.FS.realPath (← findOLean m)
    -- The toolchain's own modules import no package's module.
    if isBelow sysLib file then continue
    if let some i := includes.findIdx? (isBelow · file) then
      closure := closure.push m
      reached := reached.set! i true
    let (data, region) ← readModuleData file
    let imports := data.imports.map (copyName ·.module)
    region.free
    for i in imports do
      unless seen.contains i do
        todo := todo.push i
  for d in includeDirs, r in reached.extract 1 do
    unless r do
      throw <| IO.userError s!"no module that the project imports lies in {d}"
  for m in closure.qsort (·.toString < ·.toString) do
    IO.println m
  return 0

/-- Tests whether an export is the full declaration or its axiom form in
`Lean.AddDecl.addDeclCore`. -/
private def matchesExport (exported full : ConstantInfo) : Bool :=
  exported == full ||
    match exported with
    | .axiomInfo a =>
      a.name == full.name && a.levelParams == full.levelParams && a.type == full.type &&
        match full with
        | .thmInfo _ => !a.isUnsafe
        | .defnInfo d => a.isUnsafe == (d.safety != .safe)
        | .opaqueInfo o => a.isUnsafe == o.isUnsafe
        | _ => false
    | _ => false

/-- Replays the full declarations against the imports of the batch build. -/
unsafe def replayOne (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless ← mFile.pathExists do
    throw <| IO.userError s!"object file '{mFile}' does not exist"
  let (exported, exportedRegion) ← readModuleData mFile
  let full ← if exported.isModule then do
    -- Lean's `readModuleDataPartsOfMod` reads each part with its preceding regions.
    let sFile := OLeanLevel.server.adjustFileName mFile
    unless ← sFile.pathExists do
      throw <| IO.userError s!"object file '{sFile}' does not exist"
    let (_, serverRegion) ← CompactedRegion.read (α := ModuleData) sFile #[exportedRegion]
    let pFile := OLeanLevel.private.adjustFileName mFile
    unless ← pFile.pathExists do
      throw <| IO.userError s!"object file '{pFile}' does not exist"
    let (full, _) ← CompactedRegion.read (α := ModuleData) pFile #[exportedRegion, serverRegion]
    unless full.isModule == exported.isModule && full.imports == exported.imports do
      throw <| IO.userError s!"private module header in '{pFile}' does not match '{mFile}'"
    pure full
  else pure exported
  unless full.constNames.size == full.constants.size do
    throw <| IO.userError "full module data has different numbers of names and constants"
  let mut newConstants : Std.HashMap Name ConstantInfo := Std.HashMap.emptyWithCapacity full.constants.size
  for name in full.constNames, ci in full.constants do
    unless name == ci.name do
      throw <| IO.userError s!"constant key '{name}' does not match declaration '{ci.name}'"
    if newConstants.contains name then
      throw <| IO.userError s!"duplicate constant '{name}'"
    newConstants := newConstants.insert name ci
  if exported.isModule then
    unless exported.constNames.size == exported.constants.size do
      throw <| IO.userError "exported module data has different numbers of names and constants"
    for name in exported.constNames, ci in exported.constants do
      unless name == ci.name && (newConstants[name]?).any (matchesExport ci) do
        throw <| IO.userError s!"exported constant '{name}' does not match its private counterpart"
  let level : OLeanLevel := if exported.isModule then .exported else .private
  let env ← Lean.importModules exported.imports {} (level := level)
  discard <| env.toKernelEnv.replay newConstants

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "list" :: projectPath :: projectDir :: includeDirs =>
    list projectPath projectDir (includeDirs.map FilePath.mk)
  | ["replay", projectPath, m] =>
    try
      setSearchPath projectPath
      replayOne m.toName
      return 0
    catch e =>
      IO.eprintln s!"error: {m}: {e}"
      return 1
  | _ =>
    IO.eprintln "usage: kernel-replay list SEARCH_PATH PROJECT_DIR INCLUDE_DIR..."
    IO.eprintln "       kernel-replay replay SEARCH_PATH MODULE"
    return 2
