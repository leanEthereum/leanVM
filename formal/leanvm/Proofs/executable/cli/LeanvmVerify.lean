import Zkvm.Verifier
import Zkvm.Wire.Encoding
import Zkvm.Cli.Common
import Executable.Prover.Fast.Verifier
import Executable.Statement.ExecutableVerifier
import Executable.Wire.Verifier

/-!
# `leanvm-verify`: the deployed verifier on a proof's files

Two forms, on the files the Rust prover writes (`scripts/export-verifier-fixtures-rust.sh`);
each prints the verdict, and the exit code is `0` on acceptance. `scripts/fuzz-verifier.py`
compares them with the Rust verifier (`scripts/rust-verifier-cli`, its two forms) on mutated
proofs.

* `lake exe leanvm-verify <bytecode> <public input> <stream> <merkle phases>`: the proof in its
  structured form, the Rust `Proof` (`crates/verifier/src/transcript.rs`): the scalars
  (`stream.bin`) and the phases of unpruned Merkle paths (`merkle_phases.bin`, `readPhasesFile`);
  runs `Verifier.verify` (`Zkvm/Facts/Verifier.lean`, the statement's verifier compiled, on the
  program's bytecode words) on it.
* `lake exe leanvm-verify <bytecode> <public input> <proof wire>`: the statement's verifier on a
  proof's files (`LeanVM.verifyWire`, `Executable/Statement/ExecutableVerifier.lean`): the
  bytecode decoded into the program it encodes (`decodeProgram`), the proof from its one wire
  encoding (`Proof::to_bytes`, `crates/verifier/src/wire.rs`, `proof.wire`) with
  `Proof.fromBytes` (`Zkvm/Statement/Wire.lean`) over Keccak-f[1600], anything that does not
  decode rejected, as the deployed verifier does, then leanVM's verifier on them. It compiles as
  `verifyWireFast` (`@[csimp]`, `LeanVM.verifyWire_eq`, `Executable/Wire/Verifier.lean`), which
  runs `Verifier.verify` on the decoded words.
* `lake exe leanvm-verify --batch`: one case per line of standard input, its three or four paths
  separated by tabs; one line per case, its verdict and its time in milliseconds, so that the
  fuzz pays the process's start once per batch of cases, not once per case.
* `lake exe leanvm-verify --events <bytecode> <public input> <stream> <merkle phases>`: run the
  verifier on an honest structured proof and print, as one JSON object, the stream offset where
  each of its phases starts, where each commitment root and proof-of-work nonce is read, and the
  stream's length: the positions `scripts/fuzz-verifier.py` mutates. The phases are marked by a
  copy of `verifyExecution`'s and `verifyKeccak`'s sequencing that runs the statement's own
  sub-programs (`tracedExecution`); the roots and nonces come from a logging copy of the compiled
  reading (`runLog`), run both on that copy and on `leanVmVerifierProgram` itself, and the two
  logs must agree, so a change to the verifier's sequencing that the copy does not follow is
  reported rather than silently mutating the wrong positions.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier Iop Pcs.Verifier
  Common Common.Parameters
open LeanVM.Protocol.Compile Snark Common.Grinding Common.Transcript
open Common.KeccakHash

namespace LeanvmVerify

/-- **`merkle_phases.bin`**, the Rust `Vec<Vec<MerklePath>>` (`LeanVM.Cli.readPhases`); trailing
bytes or a short read are refused. -/
def readPhasesFile (b : ByteArray) : Option (List (List Opening)) := do
  let (phases, pos) ← LeanVM.Cli.readPhases b 0
  if pos = b.size then some phases else none

/-- **The verifier on the structured proof**: decode the bytecode, the public input, the scalars
and the phases, and run `verify`; anything that does not decode is rejected. -/
def verifyStructured (bytecode publicInput stream : List UInt8) (phases : ByteArray) : Bool :=
  match decodeWords bytecode, decodeDigest publicInput, decodeScalars stream,
      readPhasesFile phases with
  | some words, some digest, some scalars, some openings => verify words digest ⟨scalars, openings⟩
  | _, _, _, _ => false

/-- **The verifier on the wire, compiled**: `LeanVM.verifyWire` as `LeanVM.verifyWire_eq` states
it, compiled where `decodeProgram`, `Proof.fromBytes` and `verify` are their fast forms. -/
def verifyWireFast (bytecode publicInput proof : List UInt8) : Bool :=
  match decodeWords bytecode, decodeDigest publicInput,
      Id.run (Proof.fromBytes (m := Id) keccakF1600 proof) with
  | some words, some digest, some π =>
    match LeanVM.decodeProgram words.toArray with
    | .ok _ => verify words digest π
    | .error _ => false
  | _, _, _ => false

@[csimp] theorem verifyWire_eq_verifyWireFast : @LeanVM.verifyWire = @verifyWireFast :=
  funext fun bytecode ↦ funext fun publicInput ↦ funext fun proof ↦
    LeanVM.verifyWire_eq bytecode publicInput proof

/-! ## The mutation positions of an honest proof (`--events`) -/

/-- Where an honest run reads what the fuzz mutates: each phase's first stream offset, each root's
and each proof-of-work nonce's (with its bits). -/
structure Log where
  phases : Array (String × ℕ) := #[]
  roots : Array ℕ := #[]
  nonces : Array (ℕ × ℕ) := #[]

/-- The compiled reading (`runWithHash` over Keccak-256 and Keccak-f[1600]), logging the stream
offset of every root and nonce read; `total` is the whole stream's length. -/
def runLog {α : Type} (total : ℕ) : VerifierProgram α → VerifierProgramState → Log →
    Option (α × VerifierProgramState) × Log
  | .ret a, s, log => (some (a, s), log)
  | .fail, _, log => (none, log)
  | .read k, s, log => match s.stream, s.sponge.ground with
    | x :: xs, none =>
      let sp := Id.run (absorb keccakF1600 s.sponge x dsObserve)
      runLog total (k x) { s with sponge := sp, stream := xs } log
    | _, _ => (none, log)
  | .sample k, s, log =>
    let (c, sp) := Id.run (squeeze keccakF1600 s.sponge)
    runLog total (k c) { s with sponge := sp } log
  | .grind bits k, s, log => match s.stream, s.sponge.ground with
    | n :: xs, none =>
      let log := { log with nonces := log.nonces.push (total - s.stream.length, bits) }
      let (pow, sp) := Id.run (absorbNonce keccakF1600 s.sponge n)
      if powOk bits pow then runLog total k { s with sponge := sp, stream := xs } log
      else (none, log)
    | _, _ => (none, log)
  | .commit height width k, s, log => match s.stream, s.sponge.ground with
    | x0 :: x1 :: xs, none =>
      let log := { log with roots := log.roots.push (total - s.stream.length) }
      let sp := Id.run (absorb keccakF1600 s.sponge x0 dsObserve)
      let sp := Id.run (absorb keccakF1600 sp x1 dsObserve)
      let roots := s.roots ++ [(digestFromHalves (x0, x1), height, width)]
      runLog total k { s with sponge := sp, stream := xs, roots := roots } log
    | _, _ => (none, log)
  | .query i ps k, s, log => match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest =>
      match Id.run (openPhaseWithHash (m := Id) keccak256 root height width ps phase) with
      | some rows => runLog total (k rows) { s with openings := rest } log
      | none => (none, log)
    | _, _ => (none, log)

/-- A traced run: the state and the log, `none` once the proof is rejected. -/
abbrev Traced := StateT (VerifierProgramState × Log) Option

/-- Run one of the verifier's sub-programs. -/
def exec {α : Type} (total : ℕ) (program : VerifierProgram α) : Traced α := fun (s, log) ↦
  match runLog total program s log with
  | (some (a, s), log) => some (a, (s, log))
  | (none, _) => none

/-- Mark that the phase `name` starts here. -/
def mark (total : ℕ) (name : String) : Traced Unit := modify fun (s, log) ↦
  (s, { log with phases := log.phases.push (name, total - s.stream.length) })

/-- `verifyKeccak`'s sequencing, its layers and its two openings of `q_keccak` marked. -/
def tracedKeccak (total logSteps : ℕ) (inst output : List E) :
    Traced (List ColumnClaim × List E × List E) := do
  mark total "keccak"
  let packBits := logSteps - 4
  let rLow := inst.take 4
  exec total (VerifierProgram.grindProofOfWork
    (grindingBits (keccakSegmentBits + keccakLaneBits)))
  let segment ← exec total (VerifierProgram.sampleChallenges keccakSegmentBits)
  let lanePoint ← exec total (VerifierProgram.sampleChallenges keccakLaneBits)
  let committed ← exec total (if 1 < keccakSegments then VerifierProgram.readScalar else pure 0)
  let first := keccakFirstClaim inst segment lanePoint output committed
  let claim ← (List.range keccakDepth).foldlM (fun claim step ↦ do
    mark total "keccak-layer"
    exec total (verifyKeccakLayer logSteps step claim)) first
  let outputs ← if 1 < keccakSegments then do
      mark total "keccak-open"
      let (slot, weights, value) ← exec total (keccakOpen logSteps first 1 (keccakSegments - 1)
        committed)
      let word ← exec total VerifierProgram.readScalar
      exec total (VerifierProgram.require (weights.headD 0 * word = value))
      pure [(⟨qkeccak, rLow ++ inst.drop 4 ++ slot, word⟩ : ColumnClaim)]
    else pure []
  let (low, value) ← exec total (sumcheck claim.value 3 (List.replicate 4 none))
  mark total "keccak-open"
  let (slot, weights, value) ← exec total (keccakOpen logSteps claim 0 keccakSegments value)
  let slices ← exec total (VerifierProgram.readScalars kBits)
  exec total (VerifierProgram.require (multilinearEval claim.mu low * dot weights slices = value))
  return (outputs, low ++ claim.point.take packBits ++ slot, slices)

/-- `verifyExecution computedBytecodeValue`'s sequencing, each phase marked where the fuzz cuts the
stream (the table sumcheck's end is the public input's start; the stack root and its
out-of-domain sample are the fuzz's own phase, from the root's offset). -/
def tracedExecution (total : ℕ) (bytecode : List K) (publicInput : Digest256) : Traced Unit := do
  mark total "sizes"
  let (layout, logInverseRate) ← exec total (readAnnouncedSizes bytecode)
  exec total (commitStack layout.stackLog logInverseRate)
  let ood ← exec total (readOod layout.stackLog)
  mark total "bus"
  let bus ← exec total (verifyBusBalance computedBytecodeValue layout)
  mark total "tables"
  let evaluations ← exec total (tablePhase layout bus)
  mark total "public"
  let claims := bus.claims ++ tableColumnClaims evaluations
  let publicClaims ← exec total (publicInputPhase layout publicInput)
  let claims := claims ++ publicClaims
  let (point, values) := evaluations.getD opKeccak ([], [])
  let (outputs, keccakPoint, keccakSlices) ← tracedKeccak total
    (layout.tableLogHeights.getD opKeccak 0) point
    ((List.range 25).map fun lane ↦ values.getD (keccakOut + lane) 0)
  let claims := claims ++ outputs
  mark total "ring"
  let (ringTarget, ringWeight) ← exec total (ringSwitch keccakPoint keccakSlices)
  mark total "whir"
  exec total (verifyStackedOpening layout.stackLog logInverseRate
    (ringSwitchClaim layout ringTarget ringWeight :: claims.filterMap (·.onStack layout) ++ [ood]))

/-- The JSON of the log: phases as `[name, offset]`, roots as offsets, nonces as `[offset, bits]`. -/
def Log.json (log : Log) (total : ℕ) : String :=
  let pair (a b : String) := s!"[{a}, {b}]"
  let list (xs : List String) := "[" ++ ", ".intercalate xs ++ "]"
  "{\"phase\": " ++ list (log.phases.toList.map fun (n, o) ↦ pair s!"\"{n}\"" (toString o)) ++
  ", \"root\": " ++ list (log.roots.toList.map toString) ++
  ", \"nonce\": " ++ list (log.nonces.toList.map fun (o, b) ↦ pair (toString o) (toString b)) ++
  s!", \"stream_length\": {total}}"

/-- **The mutation positions of an honest structured proof**, or an error: the traced run must
accept with the stream and openings consumed, and log the same roots and nonces as the verifier
program itself. -/
def events (bytecode publicInput stream : List UInt8) (phases : ByteArray) : Except String String :=
  match decodeWords bytecode, decodeDigest publicInput, decodeScalars stream,
      readPhasesFile phases with
  | some words, some digest, some scalars, some openings =>
    let total := scalars.length
    let start : VerifierProgramState := ⟨⟨seed words digest, [], none⟩, scalars, openings, []⟩
    let (whole, reference) := runLog total (leanVmVerifierProgram words digest) start {}
    match tracedExecution total words digest |>.run (start, {}), whole with
    | some ((), (s, log)), some (true, _) =>
      if !(s.stream.isEmpty && s.openings.isEmpty) then
        .error "the traced run leaves part of the proof unread"
      else if log.roots != reference.roots || log.nonces != reference.nonces then
        .error "the traced run's roots or nonces differ from the verifier's: \
          tracedExecution no longer follows verifyExecution"
      else .ok (log.json total)
    | _, _ => .error "the honest proof is rejected"
  | _, _, _, _ => .error "a file does not decode"

/-- The verdict on one proof's files, the structured form (four paths) or the wire form (three);
`none` for another number of paths. -/
def verdictOf (paths : List String) : IO (Option Bool) := do
  let read := fun (p : String) => do return (← IO.FS.readBinFile p).toList
  match paths with
  | [bytecode, publicInput, stream, phases] =>
    return some (verifyStructured (← read bytecode) (← read publicInput) (← read stream)
      (← IO.FS.readBinFile phases))
  | [bytecode, publicInput, proof] =>
    return some (LeanVM.verifyWire (← read bytecode) (← read publicInput) (← read proof))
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
      pure (((← verdictOf (line.splitOn "\t")).map verdictLine).getD "error: not 3 or 4 paths")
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
  | ["--events", bytecode, publicInput, stream, phases] =>
    match events (← read bytecode) (← read publicInput) (← read stream)
        (← IO.FS.readBinFile phases) with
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
      IO.eprintln "usage: leanvm-verify <bytecode> <public input> (<stream> <merkle phases> | \
        <proof wire>) | --events <bytecode> <public input> <stream> <merkle phases> | --batch"
      return 2

end LeanvmVerify

def main (args : List String) : IO UInt32 := LeanvmVerify.main args
