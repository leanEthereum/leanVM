module

public meta import Kraken.X64.Parser

/-!
# Ingestion of the field fragments

`field_x64 "name"` is Kraken's reading of `crates/field/asm/x86_64/name.s`, the text that `asm!` inlines.
-/

namespace FieldAsm

open Lean Elab Term

public meta section

/-- The fragment `name`, found from `Bridge/FieldAsm/Code/`, the directory of the module that reads it. -/
elab "field_x64 " name:str : term => do
  let some code := (System.FilePath.mk (← getFileName)).parent | throwError "no directory for the module"
  let file := code / ".." / ".." / ".." / ".." / "crates" / "field" / "asm" / "x86_64" / s!"{name.getString}.s"
  withRef name <| Kraken.X64.Parser.elabX64 (Kraken.Parser.stripDirectives (← IO.FS.readFile file))

end

end FieldAsm
