import Bridge.RustcIngest.X64

/-!
The split functions of the prover pin, for `wrappers.sh`.

`lake env lean --run Parts.lean ASM ALIGNS NAMES OUT`, in Bridge: writes to OUT a line `SYMBOL PARTS` for each
ingested function of NAMES (`prover-names.txt`) whose ingestion (`ingest_x64_prover`) splits its code into PARTS
`Part<p>` modules (`Ingest.fnParts`), so that `wrappers.py` writes a wrapper for each of its modules.
-/

open Ingest

def main (args : List String) : IO UInt32 := do
  let [asm, aligns, names, out] := args | throw <| IO.userError "usage: Parts ASM ALIGNS NAMES OUT"
  let zeros ← IO.ofExcept (parseZeroAligns (← IO.FS.readFile aligns))
  let arch := { x64 with zeroAligns := some zeros }
  let fns ← IO.ofExcept (functions ((← IO.FS.readFile asm).splitOn "\n").toArray)
  let byName : Std.HashMap String AsmFn := fns.foldl (fun m f => m.insert f.name f) {}
  let h ← IO.FS.Handle.mk out .write
  -- Each distinct line parsed once: the functions share most of their lines.
  let mut parsed : Std.HashMap String (Kraken.Directive Instr ConstExpr) := {}
  for line in ← IO.FS.lines names do
    -- A row of five columns is a function ingested up to a label (`ingest_x64_prover_cut`), which does not split.
    let [sym, short, _, "1"] := line.splitOn " " | continue
    let some f := byName[sym]? | throw <| IO.userError s!"{asm}: missing function {sym}"
    let lines ← IO.ofExcept (cleanLines arch f short)
    -- A part holds `partBlocks` blocks of at least one directive each.
    if lines.size ≤ partBlocks then continue
    let mut prog := #[]
    for l in lines do
      match parsed[l]? with
      | some d => prog := prog.push d
      | none =>
        -- One directive per line.
        for d in ← parseLines arch sym #[l] do
          parsed := parsed.insert l d
          prog := prog.push d
    let (_, parts) := fnParts arch prog (split := true)
    if parts.size > 1 then h.putStrLn s!"{sym} {parts.size}"
  return 0
