module

public meta import Kraken.AArch64.Parser

/-!
# Ingestion of the AArch64 field fragments

`field_arm "name"` is Kraken's reading of `crates/field/asm/aarch64/name.s`, the text that `asm!` inlines.
-/

namespace FieldAsm

open Lean Elab Term

public meta section

/-- The fragment `name`, found from `Bridge/FieldAsm/Code/`, the directory of the module that reads it. -/
elab "field_arm " name:str : term => do
  let some code := (System.FilePath.mk (← getFileName)).parent | throwError "no directory for the module"
  let file := code / ".." / ".." / ".." / ".." / "crates" / "field" / "asm" / "aarch64" / s!"{name.getString}.s"
  withRef name <| Kraken.AArch64.Parser.elabAArch64 (Kraken.Parser.stripDirectives (← IO.FS.readFile file))

end

end FieldAsm
