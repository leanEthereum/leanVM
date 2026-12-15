module

public meta import Bridge.RustcIngest.Core

namespace Ingest

open Lean

/-- The length of a byte-only data label, or `none` if an item is a data word. -/
meta def datumByteCount (items : Array Datum) : Option Nat :=
  items.foldlM (fun n d => match d with
    | .bytes bs => some (n + bs.size)
    | .word .. => none) 0

/-- A scheme's data labels by use. A block (`blockStarts`) whose last directive refers to a panic entry is
a panic path. The first component holds the data labels the core functions refer to outside panic paths,
the second those they refer to from panic paths. -/
meta def dataLabelUses {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (arch : Arch I C) (s : Scheme I C) : Array String × Array String := Id.run do
  let dataLabels := s.rodata.map (·.1)
  let mut live : Array String := #[]
  let mut panicOnly : Array String := #[]
  for f in s.fns do
    let starts := blockStarts arch f.prog
    let ends := (starts.toList.drop 1).toArray.push f.prog.size
    for (st, en) in starts.zip ends do
      let block := f.prog.extract st en
      let panicPath := match block.back? with
        | some d => (referencedLabels d).any s.traps.contains
        | none => false
      for l in block.flatMap referencedLabels do
        if dataLabels.contains l then
          if panicPath then
            unless panicOnly.contains l do panicOnly := panicOnly.push l
          else
            unless live.contains l do live := live.push l
  return (live, panicOnly)

/-- The name in `<dir>.Symbols` of a panic entry or data label of `s`. -/
meta def symbolOf {I C : Type} (s : Scheme I C) (l : String) : Except String String :=
  match s.traps.idxOf? l, (s.rodata.map (·.1)).idxOf? l with
  | some i, _ => pure s!"{s.dir}.Symbols.trap{i}Label"
  | none, some i => pure s!"{s.dir}.Symbols.rodata{i}Label"
  | none, none => throw s!"{l}: neither a panic entry nor data"

/-- The definition of `deadLabels`: the panic entries of `s` and the data only its panic paths refer to.
`tables` names the tables defined before it. -/
meta def deadLabelsSrc {I C : Type} (s : Scheme I C) (tables : String) (live panicOnly : Array String) :
    Except String String := do
  let dead := s.traps ++ (s.rodata.map (·.1)).filter fun l => panicOnly.contains l && !live.contains l
  let deadSyms ← dead.mapM (symbolOf s)
  let deadSrc := ",\n    ".intercalate deadSyms.toList
  return s!"/-- The labels the proved code refers to outside its functions and the {tables} above: the panic\n\
      entries it calls, and the data that only its panic paths (blocks ending in a call to a panic\n\
      entry) refer to. A linked ELF may place them anywhere. -/\n" ++
    s!"@[expose] public def deadLabels : List String :=\n  [ {deadSrc} ]\n\n"

/-- The source of `<ns>/Rodata/Names.lean` for the leanSPHINCS scheme `s`: the labels of its
round constants (192 bytes), optional framed context (`Sphincs.frame`), and dead labels. These
tables are the only data labels the core functions refer to outside panic paths. -/
meta def rodataNamesSource {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (arch : Arch I C) (s : Scheme I C) : Except String String := do
  let (live, panicOnly) := dataLabelUses arch s
  let tables := s.rodata.filter fun (l, _) => live.contains l
  let (rcs, others) := tables.toList.partition fun (_, items) => datumByteCount items == some 192
  let [(rc, _)] := rcs
    | throw s!"{s.name}: expected one 192-byte table outside panic paths, the round constants, found {rcs.map (·.1)}"
  let frameSrc ← match others with
    | [] => pure ""
    | [(f, _)] => pure (s!"/-- The label of the framed context in rustc's assembly. -/\n" ++
        s!"@[expose] public def frameLabel : String := {← symbolOf s f}\n\n")
    | _ => throw s!"{s.name}: expected at most one further table outside panic paths, found {others.map (·.1)}"
  let deadSrc ← deadLabelsSrc s "tables" live panicOnly
  return header "# The leanSPHINCS program's `.rodata` tables and dead labels\n\n\
      Written by `Proofs/lean_sig_asm/ingest/wrappers.sh` from committed rustc assembly. `wrappers.sh --check` fails\n\
      when this file is stale." [s!"{arch.ns}.Code.Sphincs.Names"] ++
    s!"namespace {arch.ns}\n\n" ++
    s!"/-- The label of the Keccak round constants in rustc's assembly. `Common.rc_data` checks that the table at it holds them. -/\n" ++
    s!"@[expose] public def roundConstantsLabel : String := {← symbolOf s rc}\n\n" ++
    frameSrc ++ deadSrc ++
    s!"end {arch.ns}\n"

/-- The source of `<ns>/Rodata/Names.lean` for the leanVM scheme `s`: the labels of the tables its
functions read outside panic paths, in the assembly's order, and its dead labels (`dataLabelUses`,
`deadLabelsSrc`). -/
meta def vmRodataNamesSource {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (arch : Arch I C) (s : Scheme I C) : Except String String := do
  let (live, panicOnly) := dataLabelUses arch s
  let tables ← (s.rodata.filterMap fun (l, _) => if live.contains l then some l else none).mapM (symbolOf s)
  let tableSrc := ",\n    ".intercalate tables.toList
  return header "# The leanVM program's `.rodata` tables and dead labels\n\n\
      Written by `Proofs/lean_vm_asm/ingest/wrappers.sh` from committed rustc assembly. `wrappers.sh --check`\n\
      fails when this file is stale." [s!"{arch.ns}.Code.{s.dir}.Names"] ++
    s!"namespace {arch.ns}\n\n" ++
    "/-- The labels of the tables the proved code reads outside its panic paths, in the assembly's order. -/\n" ++
    s!"@[expose] public def tableLabels : List String :=\n  [ {tableSrc} ]\n\n" ++
    (← deadLabelsSrc s "tables" live panicOnly) ++
    s!"end {arch.ns}\n"

/-- Write the committed wrapper of each module ingested from the assembly `asm` (relative to the
package directory), using the given schemes, naming table and measured alignments. Write
`<ns>/Rodata/Names.lean` for the last scheme. -/
public meta def writeWrappers {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (adapter command : String) (asm : String) (schemes : Array String)
    (names : Option String) (args : List String) (emptyAligns : Option System.FilePath := none)
    (zeroAlignsFile : Option System.FilePath := none) : IO UInt32 := do
  let [out] := args | throw <| IO.userError "expected an output directory"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := base.syntaxModule.toName }] {}
  let ns := base.ns
  let zeroAligns ← match zeroAlignsFile with
    | some file => do
      let text ← IO.FS.readFile file
      some <$> IO.ofExcept (parseZeroAligns text)
    | none => pure base.zeroAligns
  let arch := { base with labels := labelsFor schemes, zeroAligns }
  let assembly ← readAssembly asm emptyAligns
  let names ← match names with
    | some file => readNames file
    | none => pure {}
  let schemes ← schemes.mapM fun scheme => ingestScheme arch env names scheme assembly
  let some last := schemes.back? | throw <| IO.userError "expected a scheme"
  let script := if last.name == "leanvm" then "Proofs/lean_vm_asm/ingest/wrappers.sh"
    else "Proofs/lean_sig_asm/ingest/wrappers.sh"
  for (path, source) in ← emit arch env schemes do
    let imports := (source.splitOn "\n").filter (·.startsWith "public import ")
    let wrapper := "module\n\n" ++ String.join (imports.map (· ++ "\n")) ++
      s!"public meta import Bridge.RustcIngest.{adapter}\n\n" ++
      s!"/-!\n# Ingested rustc code: `{path}`\n\n" ++
      s!"Written by `{script}`. `{command}` elaborates this module's declarations from\n" ++
      "committed rustc assembly. `wrappers.sh --check` fails when this file is stale.\n-/\n\n" ++
      s!"{command} {ns.quote} {path.quote}\n"
    let file : System.FilePath := out / path
    IO.FS.createDirAll file.parent.get!
    IO.FS.writeFile file wrapper
  let namesFile : System.FilePath := out / ns / "Rodata" / "Names.lean"
  IO.FS.createDirAll namesFile.parent.get!
  IO.FS.writeFile namesFile (← IO.ofExcept
    (if last.name == "leanvm" then vmRodataNamesSource arch last else rodataNamesSource arch last))
  return 0

end Ingest
