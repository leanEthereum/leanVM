import Kraken.X64.Parser

/-!
Kraken's parse of each instruction form of the pinned assembly, for the gap report (`gaps.sh`).

`lake env lean --run ParseForms.lean FORMS OUT`, in a Kraken checkout: writes to OUT each line of FORMS that Kraken's
x86-64 parser rejects, with the error. A parsed form has semantics: Kraken's are total on its syntax.
-/

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let [forms, out] := args | throw <| IO.userError "usage: ParseForms FORMS OUT"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Kraken.X64.Parser }] {} (loadExts := true)
  let h ← IO.FS.Handle.mk out .write
  let mut failed := 0
  for l in ← IO.FS.lines forms do
    try
      discard <| (Kraken.X64.Parser.Meta.parse l).run'.toIO { fileName := "<input>", fileMap := default } { env }
    catch e =>
      failed := failed + 1
      h.putStrLn s!"{l}\t{(toString e).replace "\n" " "}"
  IO.eprintln s!"{failed} forms rejected"
  return 0
