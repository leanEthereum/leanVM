module

public meta import RustcIngest.Core

namespace Ingest

open Lean

/-- The bytes of a data label's items, or `none` if an item is a data word. -/
meta def datumBytes (items : Array Datum) : Option (List UInt8) :=
  items.foldl (fun acc d => match acc, d with
    | some bs, .bytes b => some (bs ++ b.toList)
    | _, _ => none) (some [])

/-- The source of `<ns>/Rodata/Names.lean` for the leanSPHINCS scheme `s`: the labels of its `.rodata`
tables and its dead labels.

A block (`blockStarts`) whose last directive refers to a panic entry is a panic path. A data label
that the core functions refer to only from panic paths is dead, and so is each panic entry. The data
labels referred to outside panic paths are the tables: the round constants (192 bytes), the one-byte
constant (the byte `1`) and, if there is a third, the framed context (`Sphincs.frame`). Any other
set of tables is an error. -/
meta def rodataNamesSource {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (arch : Arch I C) (s : Scheme I C) : Except String String := do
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
  let symbol (l : String) : Except String String :=
    match s.traps.idxOf? l, dataLabels.idxOf? l with
    | some i, _ => pure s!"Sphincs.Symbols.trap{i}Label"
    | none, some i => pure s!"Sphincs.Symbols.rodata{i}Label"
    | none, none => throw s!"{l}: neither a panic entry nor data"
  let tables := s.rodata.filter fun (l, _) => live.contains l
  let byteOf (items : Array Datum) := datumBytes items
  let (rcs, rest) := tables.toList.partition fun (_, items) => (byteOf items).map List.length == some 192
  let (ones, others) := rest.partition fun (_, items) => byteOf items == some [1]
  let [(rc, _)] := rcs
    | throw s!"{s.name}: expected one 192-byte table outside panic paths, the round constants, found {rcs.map (·.1)}"
  let [(one, _)] := ones
    | throw s!"{s.name}: expected one table of the byte 1 outside panic paths, found {ones.map (·.1)}"
  let frame? ← match others with
    | [] => pure none
    | [(f, _)] => pure (some f)
    | _ => throw s!"{s.name}: expected at most one further table outside panic paths, found {others.map (·.1)}"
  let dead := s.traps ++ dataLabels.filter fun l => panicOnly.contains l && !live.contains l
  let deadSyms ← dead.mapM symbol
  let deadSrc := ",\n    ".intercalate deadSyms.toList
  let frameSrc ← match frame? with
    | none => pure ""
    | some f => pure (s!"/-- The label of the framed context in rustc's assembly. -/\n" ++
        s!"@[expose] public def frameLabel : String := {← symbol f}\n\n")
  return header "# The leanSPHINCS program's `.rodata` tables and dead labels\n\n\
      Written by `rustc/ingest/wrappers.sh` from committed rustc assembly. `wrappers.sh --check` fails\n\
      when this file is stale." [s!"{arch.ns}.Code.Sphincs.Names"] ++
    s!"namespace {arch.ns}\n\n" ++
    s!"/-- The label of the Keccak round constants in rustc's assembly. `Common.rc_data` checks that the table at it holds them. -/\n" ++
    s!"@[expose] public def roundConstantsLabel : String := {← symbol rc}\n\n" ++
    s!"/-- The label of the one-byte constant, the byte `1`, in rustc's assembly. -/\n" ++
    s!"@[expose] public def oneByteLabel : String := {← symbol one}\n\n" ++
    frameSrc ++
    "/-- The labels the proved code refers to outside its functions and the tables above: the panic\n\
      entries it calls, and the data that only its panic paths (blocks ending in a call to a panic\n\
      entry) refer to. A linked ELF may place them anywhere. -/\n" ++
    s!"@[expose] public def deadLabels : List String :=\n  [ {deadSrc} ]\n\n" ++
    s!"end {arch.ns}\n"

public meta def writeWrappers {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (target adapter command : String) (args : List String) : IO UInt32 := do
  let [out] := args | throw <| IO.userError "expected an output directory"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := base.syntaxModule.toName }] {}
  let ns := base.ns
  let zeros ← IO.FS.readFile s!"rustc/asm/signatures-{target}.aligns"
  let arch := { base with ns, labels := true, zeroAligns := some (← IO.ofExcept (parseZeroAligns zeros)) }
  let assembly ← IO.FS.readFile s!"rustc/asm/signatures-{target}.s"
  let sphincs ← ingestScheme arch env {} "sphincs" assembly
  let schemes := #[← ingestScheme arch env {} "xmss" assembly, sphincs]
  for (path, source) in ← emit arch env schemes do
    let imports := (source.splitOn "\n").filter (·.startsWith "public import ")
    let wrapper := "module\n\n" ++ String.join (imports.map (· ++ "\n")) ++
      s!"public meta import RustcIngest.{adapter}\n\n" ++
      s!"/-!\n# Ingested rustc code: `{path}`\n\n" ++
      s!"Written by `rustc/ingest/wrappers.sh`. `{command}` elaborates this module's declarations from\n" ++
      "committed rustc assembly. `wrappers.sh --check` fails when this file is stale.\n-/\n\n" ++
      s!"{command} {ns.quote} {path.quote}\n"
    let file : System.FilePath := out / path
    IO.FS.createDirAll file.parent.get!
    IO.FS.writeFile file wrapper
  let names : System.FilePath := out / ns / "Rodata" / "Names.lean"
  IO.FS.createDirAll names.parent.get!
  IO.FS.writeFile names (← IO.ofExcept (rodataNamesSource arch sphincs))
  return 0

end Ingest
