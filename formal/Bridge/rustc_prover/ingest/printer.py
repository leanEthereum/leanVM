#!/usr/bin/env python3
"""The source of `faithful.sh`'s printer: a Lean program that imports every ingested function of the prover pin and
prints each with Kraken's AT&T printer (`Kraken.X64.ATT.directive`), in a section `.text.<symbol>` of its own.

Usage: printer.py NAMES > Print.lean   (then `lake env lean --run Print.lean OUT.s`, in `formal/Bridge`)
"""

import sys

rows = [l.split() for l in open(sys.argv[1], encoding="utf-8") if not l.startswith("#")]
# A fifth column (the label where a cut function's ingested prefix ends) does not change the print.
rows = [(r[0], r[1], r[2]) for r in rows if r[3] == "1"]
print("import Kraken.X64.PrintATT")
for _, name, d in rows:
    print(f"import Bridge.ProverX64V3Clmul.Code.{d}.{name}")
print("\ndef functions : List (String × Program) := [")
print(",\n".join(f'  ("{sym}", ProverX64V3Clmul.{d}.{name}.code)' for sym, name, d in rows))
print("]\n")
print('''def main (args : List String) : IO UInt32 := do
  let [out] := args | throw <| IO.userError "usage: Print OUT"
  let h ← IO.FS.Handle.mk out .write
  for (sym, code) in functions do
    h.putStr s!"\\t.section .text.{sym},\\"ax\\",@progbits\\n\\t.p2align 4\\n"
    for d in code do
      let indent := match d with | .label _ => "" | _ => "\\t"
      h.putStrLn (indent ++ Kraken.X64.ATT.directive d)
  IO.eprintln s!"{functions.length} functions printed"
  return 0''')
