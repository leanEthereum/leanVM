module

import Kraken.X64.PrintATT
import NativeRustcX64.Code.Common.Memcpy
import NativeRustcX64.Code.Common.Memset
import NativeRustcX64.Code.Common.KeccakF
import NativeRustcX64.Code.Common.Update
import NativeRustcX64.Code.Common.Finalize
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

private def commonCode : Program :=
  List.flatten [
    NativeRustcX64.Common.Memcpy.code,
    NativeRustcX64.Common.Memset.code,
    NativeRustcX64.Common.KeccakF.code,
    NativeRustcX64.Common.Update.code,
    NativeRustcX64.Common.Finalize.code
  ]

public def main (args : List String) : IO UInt32 := do
  let prog? : Option (Program × Program × (String → Nat)) := match args with
    | ["common", _] => some (commonCode, [], fun _ => 0)
    | ["xmss", _] => some (NativeRustcX64.Xmss.code, NativeRustcX64.Xmss.rodata, NativeRustcX64.Xmss.dataAlign)
    | _ => none
  match prog?, args with
  | some (code, rodata, dataAlign), [_, path] =>
    match asmFile code rodata dataAlign with
    | .ok s => IO.FS.writeFile path s; return 0
    | .error e => IO.eprintln e; return 1
  | _, _ =>
    IO.eprintln "usage: print-rustc-code-x64 common FILE.s"
    return 2
