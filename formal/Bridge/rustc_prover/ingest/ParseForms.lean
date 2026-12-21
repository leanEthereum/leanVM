import Kraken.X64.Parser

/-!
Kraken's parse of each instruction form of the pinned assembly, for `gaps.sh` and `wrappers.sh`.

`lake env lean --run ParseForms.lean FORMS OUT`, in a Lake package with Kraken: writes to OUT each line of FORMS that
Kraken's x86-64 parser rejects, with the error. A parsed form has semantics: Kraken's are total on its syntax.
-/

def main (args : List String) : IO UInt32 := do
  let [forms, out] := args | throw <| IO.userError "usage: ParseForms FORMS OUT"
  let h ← IO.FS.Handle.mk out .write
  let mut failed := 0
  for l in ← IO.FS.lines forms do
    try
      discard <| Kraken.X64.Parser.parse l
    catch e =>
      failed := failed + 1
      h.putStrLn s!"{l}\t{(toString e).replace "\n" " "}"
  IO.eprintln s!"{failed} forms rejected"
  return 0
