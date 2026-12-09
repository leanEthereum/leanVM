module

import Kraken.AArch64.Print
import NativeRustcArm.Code.Common.Program
import NativeRustcArm.Code.Xmss
import NativeRustcArm.Code.XmssAlign

/-!
# `print-rustc-code-arm`

Prints ingested rustc AArch64 programs through Kraken's printer (`Kraken.AArch64.Print.directive`)
for `rustc/ingest/faithful.sh` round-trip assembly comparison.
-/

def printWithSections (ds : Program) (opens : String → Option String) : Except String String := do
  let mut out := ""
  let mut opened := false
  for d in ds do
    if let .label l := d then
      if let some s := opens l then
        out := out ++ s
        opened := true
    unless opened do throw "a directive before the first section"
    let indent := match d with | .label _ => "" | _ => "\t"
    out := out ++ indent ++ Kraken.AArch64.Print.directive d ++ "\n"
  return out

def asmFile (code rodata : Program) (dataAlign : String → Nat) : Except String String := do
  let n := code.length - rodata.length
  unless code.drop n == rodata do throw "the program does not end with its data"
  let text ← printWithSections (code.take n) fun l =>
    if l.startsWith ".L" then none else some s!"\t.section .text.{l},\"ax\",@progbits\n\t.p2align 2\n"
  let data ← printWithSections rodata fun l =>
    some s!"\t.section .rodata.{l},\"a\",@progbits\n\t.p2align {dataAlign l}\n"
  return text ++ data

public def main (args : List String) : IO UInt32 := do
  if args == ["common-entries"] then
    for l in [NativeRustcArm.Common.Memcpy.entryLabel, NativeRustcArm.Common.Memset.entryLabel,
        NativeRustcArm.Common.KeccakF.entryLabel, NativeRustcArm.Common.Hash.entryLabel,
        NativeRustcArm.Common.Update.entryLabel,
        NativeRustcArm.Common.Finalize.entryLabel] do
      IO.println l
    return 0
  let prog? : Option (Program × Program × (String → Nat)) := match args with
    | ["common", _] => some (NativeRustcArm.Common.code, NativeRustcArm.Common.rodata, fun _ => 0)
    | ["xmss", _] => some (NativeRustcArm.Xmss.code, NativeRustcArm.Xmss.rodata, NativeRustcArm.Xmss.dataAlign)
    | _ => none
  match prog?, args with
  | some (code, rodata, dataAlign), [_, path] =>
    match asmFile code rodata dataAlign with
    | .ok s => IO.FS.writeFile path s; return 0
    | .error e => IO.eprintln e; return 1
  | _, _ =>
    IO.eprintln "usage: print-rustc-code-arm (common FILE.s | common-entries | xmss FILE.s)"
    return 2
