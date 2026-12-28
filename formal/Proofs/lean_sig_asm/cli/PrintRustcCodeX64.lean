module

import Kraken.X64.PrintATT
import Bridge.NativeRustcX64.Code.Sphincs
import Bridge.NativeRustcX64.Code.SphincsAlign
import Bridge.NativeRustcX64.Code.Xmss
import Bridge.NativeRustcX64.Code.XmssAlign
import Bridge.NativeRustcX64.Wrapper.Code.Bool
import Bridge.NativeRustcX64.Wrapper.Code.Checked
import Bridge.NativeRustcX64.Wrapper.Code.XmssBool
import Bridge.NativeRustcX64.Wrapper.Code.XmssChecked
import Bridge.NativeRustcX64.Code.Common.Program

/-!
# `print-rustc-code-x64`

`lake exe print-rustc-code-x64 sphincs FILE.s` (or `xmss`) writes an ingested rustc program for x86-64
as an assembly file, each directive printed by Kraken's AT&T printer
(`Kraken.X64.ATT.directive`). Sections and alignment are added: each function (a label
not starting with `.L`) opens a section `.text.<name>`, as rustc's do, and each data label of `rodata`
a section `.rodata.<label>` with rustc's alignment from its separate `Align` module. `Proofs/lean_sig_asm/ingest/faithful.sh`
assembles the file and compares it with rustc's assembly, assembled. (AArch64's is `print-rustc-code-arm`,
a separate executable: Kraken's two architectures declare the same root names.)
-/

/-- The directives printed, each label for which `opens` gives a section directive opening it. -/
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

/-- The assembly of `code`, whose last directives are `rodata`: a section `.text.<f>` at each label `f`
not starting with `.L` before `rodata`, a section `.rodata.<l>` at each label `l` of `rodata`. -/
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
        NativeRustcX64.Common.KeccakF.entryLabel, NativeRustcX64.Common.Update.entryLabel,
        NativeRustcX64.Common.Finalize.entryLabel, NativeRustcX64.Common.Hash.entryLabel] do
      IO.println l
    return 0
  let prog? : Option (Program × Program × (String → Nat)) := match args with
    | ["xmss", _] => some (NativeRustcX64.Xmss.code, NativeRustcX64.Xmss.rodata, NativeRustcX64.Xmss.dataAlign)
    | ["sphincs", _] => some (NativeRustcX64.Sphincs.code, NativeRustcX64.Sphincs.rodata, NativeRustcX64.Sphincs.dataAlign)
    | ["wrapper_bool", _] => some (NativeRustcX64.Wrapper.Bool.code, [], fun _ => 0)
    | ["wrapper_checked", _] => some (NativeRustcX64.Wrapper.Checked.code, [], fun _ => 0)
    | ["xmss_wrapper_bool", _] => some (NativeRustcX64.Wrapper.XmssBool.code, [], fun _ => 0)
    | ["xmss_wrapper_checked", _] => some (NativeRustcX64.Wrapper.XmssChecked.code, [], fun _ => 0)
    | ["common", _] => some (NativeRustcX64.Common.code, NativeRustcX64.Common.rodata, fun _ => 0)
    | _ => none
  match prog?, args with
  | some (code, rodata, dataAlign), [_, path] =>
    match asmFile code rodata dataAlign with
    | .ok s => IO.FS.writeFile path s; return 0
    | .error e => IO.eprintln e; return 1
  | _, _ =>
    IO.eprintln "usage: print-rustc-code-x64 ((xmss|sphincs|wrapper_bool|wrapper_checked|xmss_wrapper_bool|xmss_wrapper_checked|common) FILE.s | common-entries)"
    return 2
