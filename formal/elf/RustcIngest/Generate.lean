module

public meta import RustcIngest.Core

namespace Ingest

open Lean

/-- The bytes of a data label's items, or `none` if an item is a data word. -/
meta def datumBytes (items : Array Datum) : Option (List UInt8) :=
  items.foldl (fun acc d => match acc, d with
    | some bs, .bytes b => some (bs ++ b.toList)
    | _, _ => none) (some [])

/-- The source of `<ns>/Rodata/Names.lean` for the leanSPHINCS scheme `s`: the label of the Keccak round
constants. They are the one data label whose items are 192 bytes (`Common.rc_data` checks the contents). -/
meta def rodataNamesSource {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (arch : Arch I C) (s : Scheme I C) : Except String String := do
  let tables := s.rodata.filter fun (_, items) => (datumBytes items).map List.length == some 192
  let [(rc, _)] := tables.toList
    | throw s!"{s.name}: expected one 192-byte data label, the round constants, found {tables.map (·.1)}"
  return "module\n\n/-!\n# The Keccak round constants' label\n\n\
      Written by `rustc/ingest/wrappers.sh` from committed rustc assembly. `wrappers.sh --check` fails\n\
      when this file is stale.\n-/\n\n" ++
    s!"namespace {arch.ns}\n\n" ++
    s!"/-- The label of the Keccak round constants in rustc's assembly. `Common.rc_data` checks that the table at it holds them. -/\n" ++
    s!"@[expose] public def roundConstantsLabel : String := {rc.quote}\n\n" ++
    s!"end {arch.ns}\n"

public meta def writeWrappers {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (target adapter command : String) (args : List String) : IO UInt32 := do
  let [out] := args | throw <| IO.userError "expected an output directory"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := base.syntaxModule.toName }] {}
  let ns := base.ns
  let arch := { base with ns, labels := true }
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
