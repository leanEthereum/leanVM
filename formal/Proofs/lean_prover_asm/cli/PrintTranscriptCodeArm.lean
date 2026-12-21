module

import Kraken.AArch64.Print
import Bridge.NativeRustcProverArm.Transcript.Code.New
import Bridge.NativeRustcProverArm.Transcript.Code.Observe
import Bridge.NativeRustcProverArm.Transcript.Code.Sample
import Bridge.NativeRustcProverArm.Transcript.Code.AbsorbNonce
import Bridge.NativeRustcArm.Code.Common.KeccakF
import Bridge.NativeRustcArm.Code.Common.Memcpy
import Bridge.NativeRustcArm.Code.Common.Memset

/-!
# `print-transcript-code-arm`

`lake exe print-transcript-code-arm new FILE.s` (or `observe`, `sample`, `absorb_nonce`) writes an ingested
entry point of the transcript for AArch64 as an assembly file, each directive printed by Kraken's printer
(`Kraken.AArch64.Print.directive`). A section is added: each function (a label not starting with `.L`) opens a
section `.text.<name>`, as rustc's do. An entry point has no data of its own. `ingest/faithful.sh`
assembles the file and compares it with rustc's assembly (`Bridge/rustc/asm/transcript-aarch64.s`), assembled.
`lake exe print-transcript-code-arm callees` prints the labels of the functions an entry point calls that
`formal/Bridge` ingests and the theorems place beside it, a line each: `faithful.sh` allows a call to no
other function but a panic entry.
(x86-64's is `print-transcript-code-x64`, a separate executable: Kraken's two architectures declare the same
root names.)
-/

/-- The assembly of `code`: a section `.text.<f>` at each label `f` not starting with `.L`. -/
def asmFile (code : Program) : Except String String := do
  let mut out := ""
  let mut opened := false
  for d in code do
    if let .label l := d then
      unless l.startsWith ".L" do
        out := out ++ s!"\t.section .text.{l},\"ax\",@progbits\n\t.p2align 2\n"
        opened := true
    unless opened do throw "a directive before the first section"
    let indent := match d with | .label _ => "" | _ => "\t"
    out := out ++ indent ++ Kraken.AArch64.Print.directive d ++ "\n"
  return out

public def main (args : List String) : IO UInt32 := do
  if args == ["callees"] then
    for l in [NativeRustcArm.Common.KeccakF.entryLabel, NativeRustcArm.Common.Memcpy.entryLabel,
        NativeRustcArm.Common.Memset.entryLabel] do
      IO.println l
    return 0
  let prog? : Option Program := match args with
    | ["new", _] => some NativeRustcProverArm.Transcript.New.code
    | ["observe", _] => some NativeRustcProverArm.Transcript.Observe.code
    | ["sample", _] => some NativeRustcProverArm.Transcript.Sample.code
    | ["absorb_nonce", _] => some NativeRustcProverArm.Transcript.AbsorbNonce.code
    | _ => none
  match prog?, args with
  | some code, [_, path] =>
    match asmFile code with
    | .ok s => IO.FS.writeFile path s; return 0
    | .error e => IO.eprintln e; return 1
  | _, _ =>
    IO.eprintln "usage: print-transcript-code-arm ((new|observe|sample|absorb_nonce) FILE.s | callees)"
    return 2
