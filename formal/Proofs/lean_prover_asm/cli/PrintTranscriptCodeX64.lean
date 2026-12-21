module

import Kraken.X64.PrintATT
import Bridge.NativeRustcProverX64.Transcript.Code.New
import Bridge.NativeRustcProverX64.Transcript.Code.Observe
import Bridge.NativeRustcProverX64.Transcript.Code.Sample
import Bridge.NativeRustcProverX64.Transcript.Code.AbsorbNonce
import Bridge.NativeRustcX64.Code.Common.KeccakF
import Bridge.NativeRustcX64.Code.Common.Memcpy
import Bridge.NativeRustcX64.Code.Common.Memset

/-!
# `print-transcript-code-x64`

`lake exe print-transcript-code-x64 new FILE.s` (or `observe`, `sample`, `absorb_nonce`) writes an ingested
entry point of the transcript for x86-64 as an assembly file, each directive printed by Kraken's AT&T printer
(`Kraken.X64.ATT.directive`). A section is added: each function (a label not starting with `.L`) opens a
section `.text.<name>`, as rustc's do. An entry point has no data of its own. `ingest/faithful.sh`
assembles the file and compares it with rustc's assembly (`Bridge/rustc/asm/transcript-x86_64.s`), assembled.
`lake exe print-transcript-code-x64 callees` prints the labels of the functions an entry point calls that
`formal/Bridge` ingests and the theorems place beside it, a line each: `faithful.sh` allows a call to no
other function but a panic entry.
(AArch64's is `print-transcript-code-arm`, a separate executable: Kraken's two architectures declare the
same root names.)
-/

/-- The assembly of `code`: a section `.text.<f>` at each label `f` not starting with `.L`. -/
def asmFile (code : Program) : Except String String := do
  let mut out := ""
  let mut opened := false
  for d in code do
    if let .label l := d then
      unless l.startsWith ".L" do
        out := out ++ s!"\t.section .text.{l},\"ax\",@progbits\n\t.p2align 4\n"
        opened := true
    unless opened do throw "a directive before the first section"
    let indent := match d with | .label _ => "" | _ => "\t"
    out := out ++ indent ++ Kraken.X64.ATT.directive d ++ "\n"
  return out

public def main (args : List String) : IO UInt32 := do
  if args == ["callees"] then
    for l in [NativeRustcX64.Common.KeccakF.entryLabel, NativeRustcX64.Common.Memcpy.entryLabel,
        NativeRustcX64.Common.Memset.entryLabel] do
      IO.println l
    return 0
  let prog? : Option Program := match args with
    | ["new", _] => some NativeRustcProverX64.Transcript.New.code
    | ["observe", _] => some NativeRustcProverX64.Transcript.Observe.code
    | ["sample", _] => some NativeRustcProverX64.Transcript.Sample.code
    | ["absorb_nonce", _] => some NativeRustcProverX64.Transcript.AbsorbNonce.code
    | _ => none
  match prog?, args with
  | some code, [_, path] =>
    match asmFile code with
    | .ok s => IO.FS.writeFile path s; return 0
    | .error e => IO.eprintln e; return 1
  | _, _ =>
    IO.eprintln "usage: print-transcript-code-x64 ((new|observe|sample|absorb_nonce) FILE.s | callees)"
    return 2
