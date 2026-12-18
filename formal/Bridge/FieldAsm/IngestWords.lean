module

public meta import Lean.Elab.Term

/-!
# Ingestion of the field's tables

`field_words "name"` is the words of `crates/field/name.bin`, the table that `include_bytes!` reads.
-/

namespace FieldAsm

open Lean Elab Term

public meta section

/-- The little-endian words of `crates/field/name.bin`, as `u64::from_le_bytes` reads them, found from
`Bridge/FieldAsm/Code/`. -/
elab "field_words " name:str : term => do
  let some code := (System.FilePath.mk (← getFileName)).parent | throwError "no directory for the module"
  let bytes ← IO.FS.readBinFile (code / ".." / ".." / ".." / ".." / "crates" / "field" / s!"{name.getString}.bin")
  unless bytes.size % 8 == 0 do throwErrorAt name "the file is not whole words"
  let word (w : Nat) : Nat := (List.range 8).foldr (fun b acc => acc * 256 + bytes[8 * w + b]!.toNat) 0
  return toExpr ((List.range (bytes.size / 8)).map word)

end

end FieldAsm
