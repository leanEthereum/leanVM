module

import Kraken.X64.PrintATT
import NativeRustcX64.Code.Common.Program
import NativeRustcX64.Code.Xmss
import NativeRustcX64.Code.XmssAlign

/-!
# `print-rustc-code-x64`

Prints ingested rustc x86-64 programs through Kraken's AT&T printer (`Kraken.X64.ATT.directive`)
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
    out := out ++ indent ++ Kraken.X64.ATT.directive d ++ "\n"
  return out

def asmFile (code rodata : Program) (dataAlign : String → Nat) : Except String String := do
  let n := code.length - rodata.length
  unless code.drop n == rodata do throw "the program does not end with its data"
  let text ← printWithSections (code.take n) fun l =>
    if l.startsWith ".L" then none else some s!"\t.section .text.{l},\"ax\",@progbits\n\t.p2align 4\n"
  let data ← printWithSections rodata fun l =>
    some s!"\t.section .rodata.{l},\"a\",@progbits\n\t.p2align {dataAlign l}\n"
  return text ++ data

public def main (args : List String) : IO UInt32 := do
  if args == ["common-entries"] then
    for l in [NativeRustcX64.Common.Memcpy.entryLabel, NativeRustcX64.Common.Memset.entryLabel,
        NativeRustcX64.Common.KeccakF.entryLabel, NativeRustcX64.Common.Hash.entryLabel,
        NativeRustcX64.Common.Update.entryLabel,
        NativeRustcX64.Common.Finalize.entryLabel] do
      IO.println l
    return 0
  let prog? : Option (Program × Program × (String → Nat)) := match args with
    | ["common", _] => some (NativeRustcX64.Common.code, NativeRustcX64.Common.rodata, fun _ => 0)
    | ["xmss", _] => some (NativeRustcX64.Xmss.code, NativeRustcX64.Xmss.rodata, NativeRustcX64.Xmss.dataAlign)
    | _ => none
  match prog?, args with
  | some (code, rodata, dataAlign), [_, path] =>
    match asmFile code rodata dataAlign with
    | .ok s => IO.FS.writeFile path s; return 0
    | .error e => IO.eprintln e; return 1
  | _, _ =>
    IO.eprintln "usage: print-rustc-code-x64 (common FILE.s | common-entries | xmss FILE.s)"
    return 2
