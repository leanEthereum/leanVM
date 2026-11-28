module

public import X86.Code
public import Kraken.X64.PrintATT

/-!
# `lake exe print-code OUT`

Writes `X86.Code.pieces` as AT&T assembly to `OUT`, each piece in a section of its own with its alignment, a code
section's first label its function's symbol, for `asm-object.sh` and `link_check.py`.
-/

public def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: print-code OUT" *> pure 2
  let mut text := ""
  for p in X86.Code.pieces do
    let flags := if p.code then "\"ax\"" else "\"a\""
    text := text ++ s!"\t.section\t{p.name},{flags},@progbits\n\t.p2align\t{p.align}\n"
    text := text ++ Kraken.X64.toATT p.dirs ++ "\n\n"
  IO.FS.writeFile out text
  pure 0
