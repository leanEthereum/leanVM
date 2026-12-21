import Bridge.ProverAsm.Statement.Transcript.Layout
import Fast.Keccak
import Fast.Copy

-- The statement's definitions the check runs, compiled with the fast Keccak (`Proofs/fast`).
fast_copy_modules Spec Bridge.ProverAsm

/-!
# `check-transcript-kat`

`lake exe check-transcript-kat [FILE]` runs the statement's steps on the known answers of
`crates/fiat_shamir_prover` (`scripts/transcript_kat.txt`, which `scripts/transcript-kat.sh` writes and
`scripts/transcript-kat/src/main.rs` describes). A line is a step of the Rust and the 240 bytes of the state it
leaves, and the check keeps the sponge of the lines so far:

- `layout`: the size is `stateSize`, `ground` is at 0, the lanes at `lanesOffset` and `n_pending` after them.
- `new`: the sponge is `seeded` of the two digests.
- `observe`: the sponge is `observed` of the scalar.
- `sample`: `sampled` gives the challenge and the sponge.
- `absorb_nonce`: the sponge is `nonceBound` of the nonce.
- `proof`: the bytes are those of the scalars and nonces since the last `new`, a nonce as the scalar `nonceBound`
  absorbs.

After each step the line's bytes are `stateBytes` of the sponge, the bytes `StateBytes` holds of with zeros after
the tag of an absent challenge (`stateBytes_spec`), which is what the Rust prints there.

Exit status 0 when every line agrees, 1 when one does not or the lines are not the expected ones, 2 when the file
is missing or malformed.
-/

namespace CheckTranscriptKat

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Transcript

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def hexBytes (s : String) : Option (List UInt8) :=
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | a :: b :: rest => do
        let hi ← hexDigit a
        let lo ← hexDigit b
        return UInt8.ofNat (16 * hi + lo) :: (← go rest)
    | [_] => none
  go s.toList

/-- The bytes of `s`, if it is the hex of `n` bytes. -/
def hexOf (n : Nat) (s : String) : Option (List UInt8) :=
  (hexBytes s).filter (·.length = n)

/-- The 240 bytes of a state of `sponge`, zeros after the tag of an absent challenge. -/
def stateBytes (sponge : Sponge) : List UInt8 :=
  groundBytes sponge.ground (List.replicate scalarSize 0) ++ lanesBytes (duplexInput sponge) ++
    wordBytes sponge.pending.length.toUInt64

/-- `stateBytes` is a state of its sponge. -/
theorem stateBytes_spec (sponge : Sponge) (h : sponge.pending.length ≤ rateScalars) :
    StateBytes (stateBytes sponge) sponge :=
  ⟨h, _, List.length_replicate, rfl⟩

/-- The scalar a grinding nonce is absorbed as. -/
def nonceScalar (nonce : UInt64) : E := ofK (K.ofLane nonce)

/-- What the lines so far give: the sponge, and the bytes the prover sent since the last `new`. -/
structure Run where
  sponge : Sponge
  sent : List UInt8

/-- Whether `bytes` are a state of the run's sponge, with at most `rateScalars` scalars waiting. -/
def Run.holds (run : Run) (bytes : List UInt8) : Bool :=
  decide (run.sponge.pending.length ≤ rateScalars) && bytes == stateBytes run.sponge

/-- A line's kind. -/
inductive Kind where
  | layout
  | new
  | observe
  | sample
  | absorbNonce
  | proof
  deriving BEq

/-- The verdict on a line: malformed, or its kind, whether it agrees and the run after it. -/
abbrev Verdict : Type := Option (Kind × Bool × Option Run)

/-- One line on the run before it. A step before the first `new` is malformed. -/
def checkLine (run : Option Run) (line : String) : Verdict :=
  match line.splitOn " ", run with
  | ["layout", size, ground, lanes, nPending], _ =>
    let ok := size.toNat? == some stateSize && ground.toNat? == some 0 &&
      lanes.toNat? == some lanesOffset && nPending.toNat? == some (lanesOffset + lanesSize)
    some (.layout, ok, run)
  | ["new", iv, publicInput, state], _ => do
    let (iv, _) ← takeDigest (← hexOf digestSize iv)
    let (publicInput, _) ← takeDigest (← hexOf digestSize publicInput)
    let run : Run := ⟨seeded iv publicInput, []⟩
    return (.new, run.holds (← hexOf stateSize state), some run)
  | ["observe", x, state], some run => do
    let (x, _) ← takeScalar (← hexOf scalarSize x)
    let run : Run := ⟨observed run.sponge x, run.sent ++ x.toBytes⟩
    return (.observe, run.holds (← hexOf stateSize state), some run)
  | ["sample", challenge, state], some run => do
    let challenge ← hexOf scalarSize challenge
    let (c, sponge) := sampled run.sponge
    let run : Run := ⟨sponge, run.sent⟩
    return (.sample, c.toBytes == challenge && run.holds (← hexOf stateSize state), some run)
  | ["absorb_nonce", nonce, state], some run => do
    let nonce := littleEndianLane (← hexOf 8 nonce) 0
    let run : Run := ⟨nonceBound run.sponge nonce, run.sent ++ (nonceScalar nonce).toBytes⟩
    return (.absorbNonce, run.holds (← hexOf stateSize state), some run)
  | ["proof", proof], some run => do
    return (.proof, (← hexBytes proof) == run.sent, some run)
  | _, _ => none

/-- The lines of each kind in `scripts/transcript_kat.txt`: a change to the Rust's steps changes this. -/
def expectedLines : List (Kind × Nat) :=
  [(.layout, 1), (.new, 2), (.observe, 42), (.sample, 25), (.absorbNonce, 11), (.proof, 1)]

end CheckTranscriptKat

open CheckTranscriptKat in
public def main (args : List String) : IO UInt32 := do
  let file : System.FilePath := match args with
    | [file] => file
    | _ => "scripts/transcript_kat.txt"
  unless ← file.pathExists do
    IO.eprintln s!"missing {file}"
    return 2
  let lines := (← IO.FS.readFile file).splitOn "\n" |>.filter (· ≠ "")
  let mut run : Option Run := none
  let mut kinds : List Kind := []
  let mut mismatches : Nat := 0
  for line in lines, i in List.range lines.length do
    let some (kind, ok, next) := checkLine run line
      | do IO.eprintln s!"malformed line {i + 1} in {file}: {line.take 40}"; return 2
    unless ok do
      IO.println s!"line {i + 1}: MISMATCH ({line.take 40})"
      mismatches := mismatches + 1
    kinds := kind :: kinds
    run := next
  let counts := expectedLines.map fun (kind, _) ↦ (kind, kinds.count kind)
  IO.println s!"summary: {lines.length} lines checked, {mismatches} mismatches"
  if counts != expectedLines then
    IO.eprintln s!"expected {expectedLines.map (·.2)} lines of each kind in {file}, got {counts.map (·.2)}"
    return 1
  return if mismatches == 0 then 0 else 1
