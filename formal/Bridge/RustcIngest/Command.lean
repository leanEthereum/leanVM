module

public meta import Bridge.RustcIngest.Core
public meta import Lean.Elab.Command
public meta import Lean.Parser.Module

namespace Ingest

open Lean Elab Command

public meta section

/-- Parse the generated module body in the importing module's environment. -/
def elaborateSource (path source : String) : CommandElabM Unit := do
  let input := Parser.mkInputContext source path
  let (_, initial, messages) ← Parser.parseHeader input
  if messages.hasErrors then
    throwError "invalid generated module header: {path}"
  let mut state := initial
  repeat
    let (command, next, messages) := Parser.parseCommand input
      { env := ← getEnv, options := ← getOptions } state {}
    if messages.hasErrors then
      for message in messages.toList do
        logError (← message.data.toString)
      throwError "invalid generated command in {path}"
    if Parser.isTerminalCommand command then break
    withReader (fun context => { context with fileName := path, fileMap := input.fileMap }) do
      elabCommand command
    state := next

/-- Function modules parse only their function; aggregate modules check the whole program. -/
def filesForModule {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (arch : Arch I C) (env : Environment) (names : Std.HashMap String String)
    (inputs : Array (String × String)) (path : String) : IO (Array File) := do
  let pieces := (path.splitOn "/").toArray
  if pieces.size ≥ 4 then
    let dir := pieces[2]!
    let name := (pieces[3]!.splitOn ".").head!
    if name != "Names" && name != "Offsets" && name != "Labels" && !(dir == "Common" && name == "Program") then
      let mut selected : Option (Fn I C) := none
      for (scheme, text) in inputs do
        if dir != "Common" && dir != dirOf scheme then continue
        let functions ← IO.ofExcept (functions (text.splitOn "\n").toArray)
        let some function := functions.find? (fun f => (names[f.name]? <|> shortName f.name) == some name)
          | throw <| IO.userError s!"{scheme}: missing function {name}"
        let function ← ingestFunction arch env names function
        if let some previous := selected then
          unless previous.lines == function.lines && previous.prog == function.prog do
            throw <| IO.userError s!"{function.sym} differs between schemes"
        selected := some function
      let some function := selected | throw <| IO.userError s!"missing function for {path}"
      return (fnModules arch dir function).1
  let schemes ← inputs.mapM fun (scheme, text) => ingestScheme arch env names scheme text
  emit arch env schemes

/-- The file at `rel` in the package of the module being elaborated: the package directory is the
nearest directory above the module's source file that holds a Lake configuration, so that the read
does not depend on the working directory. -/
def packageFile (rel : System.FilePath) : CommandElabM System.FilePath := do
  let file : System.FilePath := (← read).fileName
  let parts := file.components
  for k in (List.range parts.length).reverse do
    if k == 0 && file.isAbsolute then break
    let dir : System.FilePath := if k == 0 then "." else System.mkFilePath (parts.take k)
    if (← (dir / "lakefile.toml").pathExists) || (← (dir / "lakefile.lean").pathExists) then
      return dir / rel
  throwError "no Lake package above {file}"

/-- The assembly `asm` and optional naming and alignment files are package-relative,
Lake-tracked inputs of every reader module. Each scheme is ingested from `asm`. -/
def elaborateModule {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (ns path : String) (asm : String) (schemes : Array String) (names : Option String)
    (zeroAlignsFile : Option String := none) : CommandElabM Unit := do
  let zeroAligns ← match zeroAlignsFile with
    | some file => do
      let text ← IO.FS.readFile (← packageFile file)
      some <$> IO.ofExcept (parseZeroAligns text)
    | none => pure base.zeroAligns
  let arch := { base with ns, labels := labelsFor schemes, zeroAligns }
  let assembly ← IO.FS.readFile (← packageFile asm)
  let inputs := schemes.map fun scheme => (scheme, assembly)
  let names ← match names with
    | some file => readNames (← packageFile file)
    | none => pure {}
  let files ← filesForModule arch (← getEnv) names inputs path
  let some (_, source) := files.find? (fun file => file.1 == path)
    | throwError "the assembly does not produce module {path}; run {wrappersScript schemes}"
  elaborateSource path source

/-- Ingest one function from the package-relative assembly `asm`, with the zero-padding alignment table `aligns`,
directly into the current module: all its modules, or with `part` only the one named `part` of the function split
into parts (`fnModules` with `split`): `Names`, `Part<p>`, or `short` for the function's module that joins them. -/
def elaborateFnFrom {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (asm aligns ns dir fnSym short : String) (lbl : String := short)
    (part : Option String := none) (jumps : Bool := false) : CommandElabM Unit := do
  let assembly ← IO.FS.readFile (← packageFile asm)
  let zeros ← IO.FS.readFile (← packageFile aligns)
  let arch := { base with ns, labels := true, zeroAligns := some (← IO.ofExcept (parseZeroAligns zeros)) }
  let fns ← IO.ofExcept (functions (assembly.splitOn "\n").toArray)
  let some rawFn := fns.find? (fun f => f.name == fnSym)
    | throwError "{asm}: missing function {fnSym}"
  let names : Std.HashMap String String := ({} : Std.HashMap String String).insert fnSym short
  let fn ← ingestFunction arch (← getEnv) names rawFn (some lbl)
  let (files, _) := fnModules arch dir fn (split := part.isSome) (jumps := jumps)
  match part with
  | none => for (p, src) in files do elaborateSource p src
  | some m =>
    let mod := s!"{ns}.Code.{dir}.{short}"
    let path := modPath (if m == short then mod else s!"{mod}.{m}")
    let some (_, src) := files.find? (·.1 == path)
      | throwError "{fnSym} has no module {path}; run the ingestion's ingest/wrappers.sh"
    elaborateSource path src

/-- Ingest one function from `rustc/asm/{stem}-{target}.s` directly into the current module. -/
def elaborateSingleFn {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (stem target ns dir fnSym short : String) : CommandElabM Unit :=
  elaborateFnFrom base s!"rustc/asm/{stem}-{target}.s" s!"rustc/asm/{stem}-{target}.aligns" ns dir fnSym short

end

end Ingest
