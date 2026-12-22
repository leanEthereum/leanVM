import Spec.Aggregate
import LeanVM.Prover.Fast.Guest
import LeanVM.Cli.GuestCase

-- The statement's definitions and the executable's own code that calls them, compiled with the copies.
fast_copy_modules Spec Security LeanVM.Cli

/-!
# `aggregate-diff`: leanVM's aggregation API against the Rust's

`lake exe aggregate-diff [--prove-case NAME...] <case>...` reads cases written by the exporter's
`guest_diff` (`scripts/guest-export/src/export/guest_diff.rs`, `api_case`, format
`leanvm-aggregate-diff 3`, in `<dir>/api/`): one call of the Rust `aggregate`, its inputs and what
it returned, the claims and the proof or an error, and claims and proofs the Rust's `verify`
rejected. For a call that returned a proof, beside the same call's guest-diff case
(`<dir>/<case>.txt`, which `guest-diff` reads), it checks that

* `Aggregate.assemble` (`Spec/Aggregate.lean`) on the inputs gives the Rust's claims, byte for byte,
  the Rust proof's deferred claim, and a witness whose streams (`guestStreams`) are the ones the
  Rust installed: the node the guest's prover proves (while a case's raw leanPCS statements are
  pending, `Case.pcsStreamsPending`, but their streams, reported as skipped);
* the claims and the proof read back from their bytes and give the same bytes;
* `AggregateProof.verify` accepts the Rust's proof of the claims, and rejects it with a byte flipped
  or with other claims (another DA root, and one leanPCS statement fewer);
* for a case named by `--prove-case`, `Aggregate.aggregate` gives the Rust's proof, byte for byte (a
  node with children takes minutes: the guest verifies them).

For a call the Rust refused, it checks that `Aggregate.assemble` refuses it with the same error, its
message the Rust's. For each claims and proof the Rust's `verify` rejected (`forgeries`: a leaf's
proof under a forged deferred value, and under its claims unsorted, each VM proof valid), it checks
that `AggregateProof.verify` rejects them too.

It prints each check's result and exits with `1` if one fails.
-/

open LeanVM.Parameters LeanVM.Aggregate LeanVM.Cli.GuestCase

namespace AggregateDiff

/-- A case: the call's inputs, and the bytes of the claims and the proof it returned. -/
structure Case where
  name : String
  logInvRate : Nat
  children : List (AggregateClaims × AggregateProof)
  rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature)
  rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature)
  rawPcs : List Openings
  blobs : Option BlobMatrix
  output : OutputClaims
  /-- The bytes of the claims and the proof, or the error's message. -/
  result : Except (List UInt8) (List UInt8 × List UInt8)
  /-- Claims and proofs the Rust's `verify` rejected, each named. -/
  rejected : List (String × AggregateClaims × AggregateProof)

/-- A symbol of its `16` little-endian bytes, its low limb first. -/
def symbolOfBytes (bytes : List UInt8) : LeanDa.Symbol :=
  ⟨K.ofLane (ofLittleEndian (bytes.take 8)).toUInt64, K.ofLane (ofLittleEndian (bytes.drop 8 |>.take 8)).toUInt64⟩

/-- A row of its symbols' bytes. -/
def rowOfBytes (bytes : List UInt8) : List LeanDa.Symbol :=
  (List.range (bytes.length / 16)).map fun i ↦ symbolOfBytes (bytes.drop (16 * i))

/-- A raw signature: its key's, message's and signature's bytes, decoded. -/
def rawR {PublicKey Signature : Type} (key : List UInt8 → Option PublicKey)
    (signature : List UInt8 → Option Signature) : R (PublicKey × HashSig.Message × Signature) := do
  return (← decodedR key, ← decodedR HashSig.Message.ofBytes?, ← decodedR signature)

def caseR : R Case := do
  expect "leanvm-aggregate-diff"; expect "3"
  expect "case"; let name ← tok
  expect "rate"; let logInvRate ← nat
  expect "children"
  let children ← many do return (← decodedR AggregateClaims.ofBytes, ← decodedR AggregateProof.ofBytes)
  expect "raw_xmss"
  let rawXmss ← many (rawR LeanXmss.PublicKey.ofBytes? LeanXmss.Signature.ofBytes?)
  expect "raw_sphincs"
  let rawSphincs ← many (rawR Sphincs.PublicKey.ofBytes? Sphincs.Signature.ofBytes?)
  expect "raw_pcs"
  let rawPcs ← many openingsR
  expect "blobs"
  let rows ← many do return rowOfBytes (← bytesR)
  expect "output"
  let output ← match ← tok with
    | "all" => pure OutputClaims.all
    | "only" => OutputClaims.only <$> decodedR AggregateClaims.ofBytes
    | t => throw s!"`{t}` is no output"
  let result ← match ← tok with
    | "claims" => do
      let claims ← bytesR
      expect "proof"
      pure (.ok (claims, ← bytesR))
    | "error" => .error <$> bytesR
    | t => throw s!"`{t}` is no result"
  expect "rejected"
  let rejected ← many do
    return (← tok, ← decodedR AggregateClaims.ofBytes, ← decodedR AggregateProof.ofBytes)
  expect "end"
  let blobs ← if rows = [] then pure none else match BlobMatrix.build rows with
    | some matrix => pure (some matrix)
    | none => throw s!"{rows.length} blob rows: expected 1 to {LeanDa.maxRows}"
  return ⟨name, logInvRate, children, rawXmss, rawSphincs, rawPcs, blobs, output, result, rejected⟩

def readApiCase (path : System.FilePath) : IO Case := do
  let text ← IO.FS.readFile path
  let toks := (((text.split Char.isWhitespace).toList.map (·.toString)).filter (· != "")).toArray
  match (caseR.run toks).run' 0 with
  | .ok c => return c
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- An error's message, as the Rust's `Display` gives it. -/
def describe : AggregateError → String
  | .invalidInput reason => s!"invalid input: {reason}"
  | .invalidSignature => "a raw signature is invalid"
  | .invalidOpening => "a raw leanPCS opening is invalid"
  | .invalidChild => "a child is invalid"
  | .provingFailed => "proving failed"

def timed {α : Type} (f : Unit → α) : IO (α × Float) := do
  let start ← IO.monoMsNow
  let a := f ()
  return (a, ((← IO.monoMsNow) - start).toFloat / 1000)

/-- The bytes with the last one flipped. -/
def flipLast (bytes : List UInt8) : List UInt8 :=
  bytes.dropLast ++ [bytes.getLastD 0 ^^^ 1]

/-- The first stream where two streams differ, if any. -/
def streamDiff (lean rust : LeanVM.Guest.Prover.Streams) : Option String :=
  if lean = rust then none
  else match (lean.zip rust).find? (fun (l, r) ↦ l ≠ r) with
    | some ((name, _), _) => some s!"stream `{name}`"
    | none => some s!"{lean.length} streams, Rust {rust.length}"

def main (args : List String) : IO UInt32 := do
  let rec parse : List String → List String → List String → Option (List String × List String)
    | "--prove-case" :: n :: rest, ns, cs => parse rest (ns ++ [n]) cs
    | c :: rest, ns, cs => if c.startsWith "--" then none else parse rest ns (cs ++ [c])
    | [], ns, cs => some (ns, cs)
  let some (proveNames, cases) := parse args [] [] | do
    IO.eprintln "usage: aggregate-diff [--prove-case NAME...] <case>..."; return 2
  if cases.isEmpty then IO.eprintln "usage: aggregate-diff [--prove-case NAME...] <case>..."; return 2
  let bytecode := LeanVM.bytecodeWords LeanVM.Guest.guestProgram
  let iv := LeanVM.Protocol.Verifier.fiatShamirIv bytecode
  let mut ok := true
  for path in cases do
    let c ← readApiCase path
    let check (what : String) (holds : Bool) : IO Bool := do
      IO.println s!"  {what}: {if holds then "ok" else "FAIL"}"
      return holds
    IO.println s!"{c.name}:"
    let (assembled, time) ← timed fun _ ↦
      assemble c.children c.rawXmss c.rawSphincs c.rawPcs c.blobs c.output c.logInvRate
    match c.result with
    | .error message =>
      let rust := String.fromUTF8! (ByteArray.mk message.toArray)
      match assembled with
      | .error e => ok := (← check s!"refused as the Rust: {rust} ({time} s)"
          ((describe e).toUTF8.toList == message)) && ok
      | .ok _ => IO.println s!"  refused as the Rust ({rust}): FAIL, assembled ({time} s)"; ok := false
    | .ok (claimBytes, proofBytes) =>
      let node ← LeanVM.Cli.GuestCase.readCase
        ((System.FilePath.mk path).parent.bind (·.parent) |>.getD "." |>.join s!"{c.name}.txt")
      let some rustProof := AggregateProof.ofBytes proofBytes
        | do IO.println "  the Rust's proof does not read: FAIL"; ok := false; continue
      let some rustClaims := AggregateClaims.ofBytes claimBytes
        | do IO.println "  the Rust's claims do not read: FAIL"; ok := false; continue
      match assembled with
      | .error e =>
        IO.println s!"  assembled: FAIL, {describe e} ({time} s)"
        ok := false
      | .ok (claims, statement, witness) =>
        IO.println s!"  assembled ({time} s)"
        ok := (← check "the claims are the Rust's" (claims.toBytes == claimBytes)) && ok
        ok := (← check "the deferred claim is the Rust's"
          (statement.deferredClaim.toWords = rustProof.deferredClaim.toWords)) && ok
        let streams := LeanVM.Guest.guestStreams bytecode iv statement witness
        match streamDiff (node.compared streams) (node.compared node.streams) with
        | none => ok := (← check "the witness streams are the Rust's" true) && ok
        | some d => IO.println s!"  the witness streams are the Rust's: FAIL, {d} differs"; ok := false
        if node.pcsStreamsPending then
          IO.println "  the raw leanPCS statements' streams: SKIPPED (pending `honestPushes`)"
      ok := (← check "the bytes read back"
        (rustClaims.toBytes == claimBytes && rustProof.toBytes == proofBytes)) && ok
      let (accepted, time) ← timed fun _ ↦ rustProof.verify rustClaims
      ok := (← check s!"verify accepts ({time} s)" accepted) && ok
      let flipped := (AggregateProof.ofBytes (flipLast proofBytes)).all (!·.verify rustClaims)
      ok := (← check "verify rejects a flipped byte" flipped) && ok
      let other := { rustClaims with
        daCommitment := if rustClaims.daCommitment.isSome then none else some (Vector.replicate 32 0) }
      ok := (← check "verify rejects other claims" (!rustProof.verify other)) && ok
      unless rustClaims.pcs = [] do
        let fewer := { rustClaims with pcs := rustClaims.pcs.drop 1 }
        ok := (← check "verify rejects a statement fewer" (!rustProof.verify fewer)) && ok
      if proveNames.contains c.name then
        let (result, time) ← timed fun _ ↦
          aggregate c.children c.rawXmss c.rawSphincs c.rawPcs c.blobs c.output c.logInvRate
        match result with
        | .error e => IO.println s!"  proved: FAIL, {describe e} ({time} s)"; ok := false
        | .ok (_, proof) =>
          ok := (← check s!"the proof is the Rust's ({time} s)" (proof.toBytes == proofBytes)) && ok
    for (name, claims, proof) in c.rejected do
      let (rejected, time) ← timed fun _ ↦ !proof.verify claims
      ok := (← check s!"verify rejects `{name}` as the Rust's does ({time} s)" rejected) && ok
    (← IO.getStdout).flush
  return if ok then 0 else 1

end AggregateDiff

def main (args : List String) : IO UInt32 := AggregateDiff.main args
