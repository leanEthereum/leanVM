import Lean

/-!
# Kernel replay of compiled modules

`kernel-replay.sh` runs this program with `lean --run`, in two modes:

* `list SEARCH_PATH PROJECT_DIR INCLUDE_DIR...` prints each module to replay, one per line: the
  modules that `PROJECT_DIR` builds into `PROJECT_DIR/.lake/build/lib/lean` and has a source file
  for, and each module of their import closure whose `.olean` lies in an `INCLUDE_DIR`. It fails if
  an `INCLUDE_DIR` does not exist or holds no module of the closure: `kernel-replay.sh` passes one
  for a package that the project requires, so its modules must be replayed. A line is `prefix M`
  when the search path holds another `.olean` whose name extends `M`, and `module M` otherwise.
  `leanchecker M` replays every module whose name `M` is a prefix of, at once, and
  crashes on some of them: a `prefix` module needs the `replay` mode.
* `replay SEARCH_PATH MODULE...` adds the constants of each module, one module after the other, to
  the environment of its imports through the kernel, as `leanchecker` does for one module. It
  prints `error: M: ...` for each module that the kernel rejects.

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
project whose source directory is its parent (`formal/Statement`, `srcDir = ".."`) names its own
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
  -- Every strict prefix of every module name in the search path, as `leanchecker` finds them.
  let sp ← searchPathRef.get
  let mut prefixes : NameSet := {}
  for f in ← sp.findAllWithExt "olean" do
    if let some n ← searchModuleNameOfFileName f sp then
      let mut p := n.getPrefix
      while !p.isAnonymous && !prefixes.contains p do
        prefixes := prefixes.insert p
        p := p.getPrefix
  for m in closure.qsort (·.toString < ·.toString) do
    IO.println s!"{if prefixes.contains m then "prefix" else "module"} {m}"
  return 0

/-- Replays one module's constants, as `leanchecker`'s `replayFromImports` does. -/
unsafe def replayOne (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless ← mFile.pathExists do
    throw <| IO.userError s!"object file '{mFile}' does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if ← sFile.pathExists then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if ← pFile.pathExists then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  -- The last part (the most private one) holds every constant of the earlier parts.
  let last := parts[parts.size - 1].1
  let mut newConstants := {}
  for name in last.constNames, ci in last.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  env.freeRegions

unsafe def replay (projectPath : String) (modules : List String) : IO UInt32 := do
  setSearchPath projectPath
  let mut failed := false
  for m in modules do
    try
      replayOne m.toName
    catch e =>
      IO.eprintln s!"error: {m}: {e}"
      failed := true
  return if failed then 1 else 0

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "list" :: projectPath :: projectDir :: includeDirs =>
    list projectPath projectDir (includeDirs.map FilePath.mk)
  | "replay" :: projectPath :: modules => replay projectPath modules
  | _ =>
    IO.eprintln "usage: KernelReplay.lean list SEARCH_PATH PROJECT_DIR INCLUDE_DIR..."
    IO.eprintln "       KernelReplay.lean replay SEARCH_PATH MODULE..."
    return 2
