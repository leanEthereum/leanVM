import LeanCircuitFormal.Spec.Decode

/-!
# `circuit-verify`: the leanCircuit verifier on a proof's files

`lake exe circuit-verify <circuit.lcir> <public input> <stream> <merkle phases>` decodes the
circuit (`decodeCircuit`, as `decode_circuit` loads it), the 32-byte public input (four
little-endian words), and the proof in its structured form, the Rust `Proof`
(`crates/verifier/src/transcript.rs`): the scalars (`stream.bin`, 16 bytes each, two
little-endian limbs) and the Merkle openings phase by phase (`merkle_phases.bin`: a `u32` phase
count; per phase a `u32` path count; per path its `u64` position, its leaf's `u32` length and `u64`
words, its siblings' `u32` count and 32 bytes each; nothing left over). It runs `verifyCircuit`
and prints `accept`, or `reject: <where>`: the input that does not decode, or the first step of
the verifier that fails, found by running the program's steps one by one (`traced`), a copy of
`circuitVerifierProgram`'s sequencing whose verdict must agree with the program's.

The circuit may instead be the verifier's circuit written whole (magic `LCVC1\0\0\0`,
`scripts/circuit-fixtures/src/encode.rs`), for the malformed circuits `LCIR1` cannot express: it
is read as it is, with no validation, which the verifier's own first step then makes.

`lake exe circuit-verify --batch` reads one case per line of standard input, its four paths
separated by tabs, and prints one verdict line per case, so the process starts once per batch.
`scripts/vectors.sh` sets the verdicts beside the Rust verifier's.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanCircuitFormal.Verifier

namespace CircuitVerify

/-! ## The files -/

/-- A digest: four little-endian words. -/
def digest : Parser Digest256 := do
  return #v[← Parser.u64, ← Parser.u64, ← Parser.u64, ← Parser.u64]

/-- A scalar: its two little-endian limbs. -/
def scalar : Parser E := do
  let c0 ← Parser.u64
  let c1 ← Parser.u64
  return E.ofLimbs (K.ofLane c0) (K.ofLane c1)

/-- A Merkle path: its position, its leaf's words, its siblings. -/
def opening : Parser Opening := do
  let leafIndex ← Parser.u64
  let leaf ← Parser.counted 8 (K.ofLane <$> Parser.u64)
  let path ← Parser.counted 32 digest
  return ⟨leafIndex.toNat, leaf.toList, path.toList⟩

/-- Read the whole of a file with a parser, nothing left over. -/
def parseAll {α : Type} (p : Parser α) (bytes : ByteArray) : Option α :=
  let whole : Parser α := do
    let a ← p
    guard ((← Parser.remaining) = 0)
    return a
  (whole.run 0 bytes).map (·.1)

/-- `stream.bin`. -/
def scalars (bytes : ByteArray) : Option (List E) :=
  if bytes.size % 16 = 0 then
    parseAll (do
      let mut out := #[]
      for _ in [0:bytes.size / 16] do
        out := out.push (← scalar)
      return out.toList) bytes
  else none

/-- `merkle_phases.bin`. -/
def phases (bytes : ByteArray) : Option (List (List Opening)) :=
  parseAll ((·.toList.map Array.toList) <$> Parser.counted 4 (Parser.counted 16 opening)) bytes

/-- A column written whole: its name, its kind (`0` committed, `1` structure: its registered flag
and values, then its separable terms; `2` and `3` a Keccak input and output lane), its padding
value. -/
def wholeColumn : Parser (String × Column × UInt64) := do
  let name ← Parser.string
  let column : Column ← match ← Parser.u8 with
    | 0 => pure .committed
    | 1 => do
      let registered : Option (Array UInt64) ← match ← Parser.u8 with
        | 0 => pure none
        | 1 => some <$> Parser.counted 8 Parser.u64
        | _ => failure
      let terms ← Parser.counted 12 do
        let coeff ← Parser.u64
        let factors ← Parser.counted 16 (Prod.mk <$> Parser.u64 <*> Parser.u64)
        return (⟨coeff, factors.toList⟩ : Separable)
      pure (.structure ⟨terms.toList, registered.map Array.toList⟩)
    | 2 => .keccakIn <$> Parser.u32
    | 3 => .keccakOut <$> Parser.u32
    | _ => failure
  let padding ← Parser.u64
  return (name, column, padding)

/-- A table written whole: its name, rows, log-height, columns, constraints and flushes. -/
def wholeTable : Parser LeanCircuitFormal.Verifier.Table := do
  let name ← Parser.string
  let rows ← Parser.u64
  let logHeight ← Parser.u32
  let columns := (← Parser.counted 1 wholeColumn).toList
  let constraints ← Parser.counted 4 Parser.expr
  let flushes ← Parser.counted 4 Parser.flush
  return { name, rows := rows.toNat, logHeight
           columns := columns.map (·.2.1), names := columns.map (·.1)
           padding := columns.map (·.2.2)
           constraints := constraints.toList.map exprOfIr
           flushes := flushes.toList.map fun f ↦
             ⟨f.direction, f.coords.toList.map exprOfIr, f.gate, f.label⟩ }

/-- The verifier's circuit written whole: the magic, its name, the public channel, the Keccak
table's index, the five Keccak channels, the tables. -/
def wholeCircuit : Parser Circuit := do
  guard ((← Parser.take 8).toList = "LCVC1".toUTF8.toList ++ [0, 0, 0])
  let name ← Parser.string
  let publicChannel ← Parser.u64
  let keccakTable ← Parser.u32
  let keccakChannels : LeanCircuit.Ir.KeccakChannels :=
    ⟨← Parser.u64, ← Parser.u64, ← Parser.u64, ← Parser.u64, ← Parser.u64⟩
  let tables ← Parser.counted 1 wholeTable
  return ⟨name, tables.toList, keccakTable, keccakChannels, publicChannel⟩

/-- The circuit of a file: written whole, or its `LCIR1` bytes (`decodeCircuit`). -/
def circuitOf (bytes : ByteArray) : Option Circuit :=
  if bytes.extract 0 5 == "LCVC1".toUTF8 then parseAll wholeCircuit bytes else decodeCircuit bytes

/-! ## The traced run -/

/-- A run of the verifier's steps one by one: the state, or the first step that fails. -/
abbrev Traced := StateT VerifierProgramState (Except String)

/-- Run one step of the verifier over Keccak-f[1600], named `step` if it fails. -/
def exec {α : Type} (step : String) (program : VerifierProgram α) : Traced α := fun s ↦
  match Id.run (run (m := Id) keccakF1600 program s) with
  | some (a, s) => .ok (a, s)
  | none => .error step

/-- `circuitVerifierProgram`'s sequencing, each step named. -/
def traced (c : Circuit) (publicInput : Digest256) : Traced Unit := do
  exec "the circuit is not well formed" (VerifierProgram.require c.validate)
  let layout ← exec "the circuit has no layout" (liftOption (CircuitLayout.new c))
  let (logInvRate, ood) ← exec "step 1, the rate and the commitment" (commitPhase layout)
  let bus ← exec "step 2, the bus" (busPhase c publicInput)
  let (point, evaluations) ← exec "step 3, the table sumcheck" (tablePhase c bus)
  let (ringClaim, outputClaims) ←
    exec "step 4, the Keccak reduction and the ring switch" (keccakPhase c layout point evaluations)
  exec "step 5, the stacked opening"
    (verifyStackedOpeningWith (batchGrindingBitsFor (stackedClaims layout)) layout.stackLog
      logInvRate (ringClaim :: columnClaims c layout point evaluations ++ outputClaims ++ [ood]))

/-- The verdict on a decoded case: `none` on acceptance, else where it fails. The program's own
verdict (`verifyCircuit`) is the verdict; the traced run only names the step, and must agree. -/
def verdict (c : Circuit) (publicInput : Digest256) (proof : Proof) :
    Except String (Option String) :=
  let accepted := verifyCircuit c publicInput proof
  let seed := keccakF1600 (seedInput (fiatShamirIv c) publicInput)
  let start : VerifierProgramState := ⟨⟨seed, [], none⟩, proof.stream, proof.openings, []⟩
  let failure := match (traced c publicInput).run start with
    | .error step => some step
    | .ok ((), s) =>
      if s.stream.isEmpty && s.openings.isEmpty then none else some "the proof is not fully read"
  if accepted == failure.isNone then .ok failure
  else .error "the traced run disagrees with the verifier"

/-- The verdict line of one case's four files. -/
def caseLine (paths : List String) : IO String := do
  match paths with
  | [circuitPath, publicPath, streamPath, phasesPath] =>
    let circuit ← IO.FS.readBinFile circuitPath
    let publicInput ← IO.FS.readBinFile publicPath
    let stream ← IO.FS.readBinFile streamPath
    let openings ← IO.FS.readBinFile phasesPath
    match circuitOf circuit, parseAll digest publicInput, scalars stream, phases openings with
    | none, _, _, _ => return "reject: the circuit does not decode"
    | _, none, _, _ => return "reject: the public input is not 32 bytes"
    | _, _, none, _ => return "reject: the stream does not decode"
    | _, _, _, none => return "reject: the Merkle phases do not decode"
    | some c, some pi, some s, some o =>
      match verdict c pi ⟨s, o⟩ with
      | .ok none => return "accept"
      | .ok (some step) => return s!"reject: {step}"
      | .error message => return s!"error: {message}"
  | _ => return "error: expected four paths"

/-- `--batch`: a verdict line per line of standard input. -/
partial def batch (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAscii.toString
  unless line.isEmpty do
    let result ← try caseLine (line.splitOn "\t")
      catch e => pure s!"error: {(toString e).replace "\n" " "}"
    stdout.putStrLn result
    stdout.flush
  batch stdin stdout

/-- The driver: exit code `0` on acceptance, `1` on rejection, `2` on an error. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--batch"] =>
    batch (← IO.getStdin) (← IO.getStdout)
    return 0
  | [_, _, _, _] =>
    let line ← caseLine args
    IO.println line
    return if line == "accept" then 0 else if line.startsWith "reject" then 1 else 2
  | _ =>
    IO.eprintln
      "usage: circuit-verify <circuit.lcir> <public input> <stream> <merkle phases> | --batch"
    return 2

end CircuitVerify

def main (args : List String) : IO UInt32 := CircuitVerify.main args
