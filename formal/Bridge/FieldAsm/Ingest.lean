module

public meta import Kraken.X64.Parser

/-!
# Ingestion of the field fragments

`field_x64 "name"` is Kraken's reading of `crates/field/asm/x86_64/name.s`, the text that `asm!` inlines.

Its numeric local labels, which `asm!` may repeat, become named ones.

A contract with labels assumes each resolves inside the copy it runs.
-/

namespace FieldAsm

open Lean Elab Term

public meta section

/-- `n` is a decimal number with no leading zero, as LLVM's assembler reads a numeric label by its value. -/
def decimal (n : String) : Bool := !n.isEmpty && n.all Char.isDigit && (n == "0" || !n.startsWith "0")

/-- The digits `N` of a line `N:`, a numeric local label. -/
def localLabel (line : String) : Option String :=
  let t := line.trimAscii.toString
  let n := (t.dropEnd 1).toString
  if t.endsWith ":" && !n.isEmpty && n.all Char.isDigit then some n else none

/-- The conditional jumps, the only references to a label the contracts rename. -/
def condJump (op : String) : Bool := op.startsWith "j" && op != "jmp"

/-- Numeric local labels as Kraken's named ones: `N:` becomes `.LN:`, and a jump to `Nb` or `Nf` one to `.LN`.

Each `N` is decimal and defined once, each `Nb` or `Nf` is a conditional jump's one operand on the side its suffix says,
and no line is a directive, which Kraken's parser would drop. -/
def localLabels (text : String) : Except String String := do
  let lines := (text.splitOn "\n").toArray
  let defs := (List.range lines.size).filterMap fun i => (localLabel lines[i]!).map (·, i)
  for (n, i) in defs do
    unless decimal n do throw s!"local label {n} is not a decimal number with no leading zero"
    if defs.any fun (m, j) => m == n && j != i then throw s!"local label {n} is defined twice"
  let out ← (List.range lines.size).mapM fun i => do
    let line := lines[i]!
    if line.trimAscii.toString.startsWith "." then throw s!"directive {line.trimAscii} in a fragment"
    if let some n := localLabel line then return s!".L{n}:"
    let words := (line.trimAscii.toString.split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty)
    let isRef (w : String) := (w.endsWith "b" || w.endsWith "f") && w.length > 1 && (w.dropEnd 1).all Char.isDigit
    let some ref := words.find? isRef | return line
    let n := (ref.dropEnd 1).toString
    unless words.length == 2 && words.getLast? == some ref && condJump words.head! && decimal n do
      throw s!"local label {ref} is not a conditional jump's one operand"
    let some (_, j) := defs.find? (·.1 == n) | throw s!"local label {ref} is not defined"
    unless (if ref.endsWith "b" then j < i else i < j) do throw s!"local label {ref} is on the other side"
    return s!"{words.head!} .L{n}"
  return "\n".intercalate out

/-- The fragment `name`, found from `Bridge/FieldAsm/Code/`, the directory of the module that reads it. -/
elab "field_x64 " name:str : term => do
  let some code := (System.FilePath.mk (← getFileName)).parent | throwError "no directory for the module"
  let file := code / ".." / ".." / ".." / ".." / "crates" / "field" / "asm" / "x86_64" / s!"{name.getString}.s"
  let text ← match localLabels (← IO.FS.readFile file) with
    | .ok text => pure text
    | .error e => throwErrorAt name e
  withRef name <| Kraken.X64.Parser.elabX64 (Kraken.Parser.stripDirectives text)

end

end FieldAsm
