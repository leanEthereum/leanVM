import Zkvm.Verifier
import Zkvm.Cli.Common
import Executable.Prover.Fast.Verifier
import Spec.Executable.Verifier
import Executable.Verifier

/-!
# `leanvm-verify`: the deployed verifier on a proof's files

The files are the Rust prover's (`scripts/export-verifier-fixtures-rust.sh`): the bytecode, the
public input and the proof, its bytes. `scripts/fuzz-verifier.py` compares the verdicts with the
Rust verifier's (`scripts/rust-verifier-cli`) on mutated proofs.

* `lake exe leanvm-verify <bytecode> <public input> <proof>`: the statement's verifier on a
  proof's files (`LeanVM.verifyFiles`, `Spec/Executable/Verifier.lean`): the bytecode decoded into
  the program it encodes (`decodeProgram`), anything that does not decode rejected, as the
  deployed verifier does, then leanVM's verifier over Keccak-f[1600] on the proof's bytes. It
  compiles as `verifyFilesFast` (`@[csimp]`, `LeanVM.verifyFiles_eq`, `Executable/Verifier.lean`),
  which runs `Verifier.verify` on the decoded words; prints the verdict, and the exit code is `0`
  on acceptance.
* `lake exe leanvm-verify --batch`: one case per line of standard input, its three paths separated
  by tabs; one line per case, its verdict and its time in milliseconds, so that the fuzz pays the
  process's start once per batch of cases, not once per case.
* `lake exe leanvm-verify --events <bytecode> <public input> <proof>`: run the verifier on an
  honest proof and print, as one JSON object, what it reads of the proof, in order (`Event`), and
  the proof's length: `scripts/fuzz-verifier.py` computes the positions it mutates from them. The
  verifier's program logs its own reads (`traced`), and the statement's `run` runs it.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier Iop Pcs.Verifier
  Common Common.Parameters
open LeanVM.Protocol.Compile Snark Common.Grinding Common.Transcript
open Common.KeccakHash

namespace LeanvmVerify

/-- **The verifier on its files, compiled**: `LeanVM.verifyFiles` as `LeanVM.verifyFiles_eq`
states it, compiled where `decodeProgram` and `verify` are their fast forms. -/
def verifyFilesFast (bytecode publicInput proof : List UInt8) : Bool :=
  match decodeWords bytecode, decodeDigest publicInput with
  | some words, some digest =>
    match LeanVM.decodeProgram words.toArray with
    | .ok _ => verify words digest proof
    | .error _ => false
  | _, _ => false

@[csimp] theorem verifyFiles_eq_verifyFilesFast : @LeanVM.verifyFiles = @verifyFilesFast :=
  funext fun bytecode ↦ funext fun publicInput ↦ funext fun proof ↦
    LeanVM.verifyFiles_eq bytecode publicInput proof

/-! ## What an honest proof's run reads (`--events`) -/

/-- What the verifier reads of the proof. -/
inductive Event where
  /-- `count` scalars in a row, 16 bytes each. -/
  | scalars (count : ℕ)
  /-- A proof-of-work nonce, a scalar, checked to `bits` bits. -/
  | nonce (bits : ℕ)
  /-- A commitment's root, two scalars. -/
  | root
  /-- An opening at `positions` of a commitment to `2^height` leaves of `width` words, `row` of them
  read. -/
  | opening (height width row : ℕ) (positions : List ℕ)

/-- The JSON of an event: its name, then its fields. -/
def Event.json : Event → String
  | .scalars count => s!"[\"scalars\", {count}]"
  | .nonce bits => s!"[\"nonce\", {bits}]"
  | .root => "[\"root\"]"
  | .opening height width row positions =>
    s!"[\"opening\", {height}, {width}, {row}, {positions}]"

/-- The program, returning with its value the events of its run after `log`; `shapes` are the
commitments read so far. -/
def traced {α : Type} : VerifierProgram α → Array (ℕ × ℕ × ℕ) → Array Event →
    VerifierProgram (α × Array Event)
  | .ret a, _, log => .ret (a, log)
  | .fail, _, _ => .fail
  | .read k, shapes, log => .read fun x ↦ traced (k x) shapes <|
      match log.back? with
      | some (.scalars count) => log.pop.push (.scalars (count + 1))
      | _ => log.push (.scalars 1)
  | .sample k, shapes, log => .sample fun c ↦ traced (k c) shapes log
  | .grind bits k, shapes, log => .grind bits (traced k shapes (log.push (.nonce bits)))
  | .commit height width row k, shapes, log =>
    .commit height width row (traced k (shapes.push (height, width, row)) (log.push .root))
  | .query i positions k, shapes, log => .query i positions fun rows ↦
      let (height, width, row) := shapes.getD i (0, 0, 0)
      traced (k rows) shapes (log.push (.opening height width row positions))

/-- **The events of an honest proof**, as JSON, or an error: the run must accept with every byte
read. -/
def events (bytecode publicInput proof : List UInt8) : Except String String :=
  match decodeWords bytecode, decodeDigest publicInput with
  | some words, some digest =>
    let seed := Id.run (spongeSeedWith (m := Id) keccakF1600 words digest)
    let program := traced (verifyExecution computedBytecodeValue words digest) #[] #[]
    match Id.run (run (m := Id) keccakF1600 program ⟨⟨seed, [], none⟩, proof, [], {}⟩) with
    | some (((), log), s) =>
      if s.proof.isEmpty then
        .ok ("{\"events\": [" ++ ", ".intercalate (log.toList.map Event.json) ++
          s!"], \"length\": {proof.length}}")
      else .error "the honest proof has bytes left over"
    | none => .error "the honest proof is rejected"
  | _, _ => .error "a file does not decode"

/-- The verdict on one proof's files; `none` unless there are three paths. -/
def verdictOf (paths : List String) : IO (Option Bool) := do
  let read := fun (p : String) => do return (← IO.FS.readBinFile p).toList
  match paths with
  | [bytecode, publicInput, proof] =>
    return some (LeanVM.verifyFiles (← read bytecode) (← read publicInput) (← read proof))
  | _ => return none

/-- The verdict's line. -/
def verdictLine (ok : Bool) : String :=
  if ok then "verification succeeded" else "verification failed"

/-- `--batch`: every line of standard input is one case, its paths separated by tabs; for each, in
order, one line `<verdict>\t<milliseconds>`, and on standard error a line `case <n>` before the
case runs, so that what a case prints there (a panic) is told apart. -/
partial def batch (stdin stdout stderr : IO.FS.Stream) (n : ℕ) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAscii.toString
  if line.isEmpty then return ← batch stdin stdout stderr n
  stderr.putStrLn s!"case {n}"
  stderr.flush
  let start ← IO.monoMsNow
  let result ← try
      pure (((← verdictOf (line.splitOn "\t")).map verdictLine).getD "error: not 3 paths")
    catch e => pure s!"error: {(toString e).replace "\n" " "}"
  stdout.putStrLn s!"{result}\t{(← IO.monoMsNow) - start}"
  stdout.flush
  batch stdin stdout stderr (n + 1)

/-- The driver. -/
def main (args : List String) : IO UInt32 := do
  let read := fun (p : String) => do return (← IO.FS.readBinFile p).toList
  match args with
  | ["--batch"] =>
    batch (← IO.getStdin) (← IO.getStdout) (← IO.getStderr) 0
    return 0
  | ["--events", bytecode, publicInput, proof] =>
    match events (← read bytecode) (← read publicInput) (← read proof) with
    | .ok json =>
      IO.println json
      return 0
    | .error message =>
      IO.eprintln s!"leanvm-verify --events: {message}"
      return 1
  | paths =>
    match ← verdictOf paths with
    | some ok =>
      IO.println (verdictLine ok)
      return if ok then 0 else 1
    | none =>
      IO.eprintln "usage: leanvm-verify <bytecode> <public input> <proof> | \
        --events <bytecode> <public input> <proof> | --batch"
      return 2

end LeanvmVerify

def main (args : List String) : IO UInt32 := LeanvmVerify.main args
