import Statement.Prover.Prove
import LeanVM.Prover.Fast.Prover
import LeanVM.Protocol.Verifier
import LeanVM.Cli.Common
import LeanVM.Cli.Execute
import LeanVM.Prover.Advice

/-!
# `leanvm-prove`: the statement's honest prover on a program, an input and a trace

`lake exe leanvm-prove <case dir> [fuel]` reads, from the case directory
(`scripts/export-prover-traces-rust.sh` writes them):

* `bytecode.bin`: the program's bytecode table (the sixteen slots of every instruction, slot by
  slot), decoded into a `Program` (`decodeProgram`, checked to re-encode to the same words);
* `public_input.bin`: the public input's 32 bytes;
* `memory.bin`: the execution's memory, 16 bytes per cell;
* `trace.txt`: `<log2 cells> <steps> <rate>`;
* `keccak_rows.txt`: the `KECCAK` table's rows in order (`Execution.keccakRows`' registers), a
  `<pc> <fp>` line per row, as indices;
* `advice.txt`: the advice (`CompiledProgram::export_hints`), which the statement's executor runs
  on for each row's hinted value (the Rust exports none), its rows checked to be the file's;

runs `LeanVM.Prover.prove` with Keccak-256 and Keccak-f[1600] (the deployed hashes, `Id`),
compiled as its copy with `E`'s arithmetic on machine words (`LeanVM.Prover.Fast.Prover`), at
`fuel` nonces per proof of work (default `2^64`, every `u64` nonce the Rust's search tries), and
writes the proof, its bytes, in the case directory as `lean_proof.bin`, which `leanvm-verify` and
the Rust verifier read.

It prints the time taken; if the prover makes no proof (`none`), it says so and exits with `1`.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

namespace LeanvmProve

def main (args : List String) : IO UInt32 := do
  match args with
  | dir :: rest =>
    let fuel := (rest.head?.bind String.toNat?).getD (2 ^ 64)
    let read := fun (p : String) => do return (← IO.FS.readBinFile (dir ++ "/" ++ p)).toList
    let some words := LeanVM.Cli.wordsOfBytes (← IO.FS.readBinFile (dir ++ "/bytecode.bin"))
      | do IO.eprintln "bad bytecode"; return 2
    let some digest := decodeDigest (← read "public_input.bin") | do
      IO.eprintln "bad public input"; return 2
    let prog ← match LeanVM.Cli.decodeProgram words with
      | .ok p => pure p
      | .error e => do IO.eprintln e; return 2
    let input : PublicInput := ⟨fun i ↦ K.ofLane digest[i]⟩
    let some mem := LeanVM.Cli.scalarsOfBytes (← IO.FS.readBinFile (dir ++ "/memory.bin"))
      | do IO.eprintln "bad memory"; return 2
    let nums := (((← IO.FS.readFile (dir ++ "/trace.txt")).trimAscii.toString.splitOn " ")).filterMap String.toNat?
    let [κ, steps, ρ] := nums | do IO.eprintln "bad trace.txt"; return 2
    unless mem.size = 2 ^ κ do IO.eprintln "the memory is not 2^κ cells"; return 2
    let regs ← match LeanVM.Cli.keccakRowsOf (← IO.FS.readFile (dir ++ "/keccak_rows.txt")) with
      | .ok rows => pure rows
      | .error e => do IO.eprintln e; return 2
    let adv ← match LeanVM.Prover.parseAdvice (← IO.FS.readFile (dir ++ "/advice.txt")) with
      | .ok adv => pure adv
      | .error e => do IO.eprintln e; return 2
    let rows ← match LeanVM.Cli.executeWith (LeanVM.Cli.opsOf prog) prog input adv with
      | .ok e =>
        if e.keccakRows.map (·.1) == regs then pure e.keccakRows
        else do IO.eprintln s!"{dir}: the executor's KECCAK rows are not keccak_rows.txt's"; return 1
      | .error (pc, _) => do IO.eprintln s!"{dir}: the executor fails at pc {pc}"; return 1
    let t : Execution prog := ⟨κ, fun i ↦ mem.getD i.val 0, steps, rows⟩
    let start ← IO.monoMsNow
    let some proof := LeanVM.Prover.prove (m := Id) keccakF1600 prog input t ρ fuel
      | do
        IO.eprintln s!"{dir}: no proof (the trace is no valid execution within the cap, the rate \
          is invalid, or a proof of work found no nonce below {fuel})"
        return 1
    IO.FS.writeBinFile (dir ++ "/lean_proof.bin") ⟨proof.toArray⟩
    let stop ← IO.monoMsNow
    IO.println s!"{dir}: {proof.length} bytes, {(stop - start).toFloat / 1000} s"
    return 0
  | _ =>
    IO.eprintln "usage: leanvm-prove <case dir> [fuel]"
    return 2

end LeanvmProve

def main (args : List String) : IO UInt32 := LeanvmProve.main args
