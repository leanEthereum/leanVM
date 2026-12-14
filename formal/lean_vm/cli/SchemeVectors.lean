import Statement.LeanSphincs
import Statement.LeanXmss
import Statement.Fast.Keccak
import Common.KnownAnswers
import LeanVM.Cli.Common

/-!
# `scheme-vectors`: the crates' test vectors on the statement's signature schemes, compiled

`lake exe scheme-vectors` runs the statement's leanSPHINCS and leanXMSS
(`Statement/LeanSphincs.lean`, `Statement/LeanXmss.lean`, over Keccak-f[1600]) on each scheme's
known answer (`lean_sphincs/tests/lean_sphincs/known_answer.hex`,
`lean_xmss/tests/lean_xmss/known_answer.hex`, under this repository's `crates`, `../../crates`;
the first argument overrides it) and on each scheme's rejected signatures
(`known_answer_rejects.hex` beside each known answer):

* the verification of each known answer, which must accept, and of the same signature with one
  byte flipped, which must reject; leanXMSS's known answer is at a fixed leaf index, which no
  signature carries;
* leanXMSS's signer on its known answer, from the secret key: the public parameter is the key's,
  the one-time signature is the signature's randomizer and chain values, and the tree's node beside
  the path at each of the levels `0` to `9` is the signature's (`xmssTreeLevels`: level `l` hashes
  `2^l` one-time keys, so the levels above are not rebuilt);
* each scheme's verification of each rejected signature, which must reject: the known answer with
  one byte changed in a field of the signature, of the public key or of the message, and leanXMSS's
  two signatures whose digest's digits sum to one less and one more than the target.

leanSPHINCS's key generation and signing (its known answer) are `lean_sphincs`'s `signature-kat`,
which the gate's `lean_sphincs` stage and the `lean-sphincs-formalization` job run.

The exit code is `0` when every case passes. Not a proof: evidence that the statement's schemes are
the crate's.
-/

open HashSig LeanVM.Cli

namespace SchemeVectors

/-- The bytes of a hexadecimal string, `0x` first. -/
def hexBytes (s : String) : List Nat :=
  let rec go : List Char → List Nat
    | a :: b :: rest => (16 * (hexDigit? a).getD 0 + (hexDigit? b).getD 0) :: go rest
    | _ => []
  go ((s.drop 2).toString.toList)

/-- Bytes as the decoders read them. -/
def byteList (bytes : List Nat) : List UInt8 := bytes.map UInt8.ofNat

/-- A case's verdict. -/
inductive Verdict where
  | pass | fail

/-- The known answers' message `m[i] = 7 i + 3` (`known_answer`, `tests/lean_sphincs/scheme.rs`
and `tests/lean_xmss/scheme.rs`; their keys' seed `S[i] = 37 i + 11`), from the file's line count,
so that the compiler does not evaluate it as a closed term at start-up. -/
def knownAnswerMessage (lineCount : Nat) : Message :=
  let b := if lineCount = 2 then 7 else 0
  ⟨Vector.ofFn fun i => UInt8.ofNat ((b * i.val + 3) % 256)⟩

/-- leanSPHINCS's known answer, its two lines the public key's and the signature's hex: its
verification, which must accept, and the signature with its last byte flipped, which must
reject. -/
def knownAnswerCases (lines : List String) : List (String × Verdict) :=
  let message := knownAnswerMessage lines.length
  let publicKeyBytes := hexBytes ("0x" ++ lines.getD 0 "")
  let signatureBytes := hexBytes ("0x" ++ lines.getD 1 "")
  let flippedBytes := signatureBytes.dropLast ++ [(signatureBytes.getLastD 0) ^^^ 1]
  let verdict (ok : Bool) : Verdict := if ok then .pass else .fail
  match sphincsPublicKey? (byteList publicKeyBytes),
      sphincsSignature? (byteList signatureBytes),
      sphincsSignature? (byteList flippedBytes) with
  | some publicKey, some signature, some flipped =>
    [("verify", verdict (Sphincs.verifyWithKeccak publicKey message signature)),
      ("verify, a byte flipped", verdict !(Sphincs.verifyWithKeccak publicKey message flipped))]
  | _, _, _ => [("decode", .fail)]

/-- The known answers' secret key `S_0[i] = 37 i + 11`, from the file's line count, as
`knownAnswerMessage`. -/
def knownAnswerSecretKey (lineCount : Nat) : LeanXmss.SecretKey :=
  let a := if lineCount = 2 then 37 else 0
  ⟨Vector.ofFn fun i => UInt8.ofNat ((a * i.val + 11) % 256)⟩

/-- Keccak-f[1600] as a computation of the state monad: under `Id` the compiler duplicates the pure
bindings of the schemes' `do` blocks (each derivation recomputed at each use), so the signer's
side runs the statement's definitions over `StateM Unit`, whose binds it keeps. -/
def keccak (state : LeanVM.Semantics.KeccakState) : StateM Unit LeanVM.Semantics.KeccakState :=
  pure (LeanVM.Semantics.keccakF1600 state)

/-- The levels of leanXMSS's tree the known answer rebuilds beside its path, from the leaves:
the node at level `l` hashes `2^l` one-time keys. -/
def xmssTreeLevels : Nat := 10

/-- **The signer's side of leanXMSS's known answer**, from the secret key: the public parameter,
the one-time signature of `message` at `leafIndex` under the key's root `root` (the randomizer and
the chain values), and the tree's nodes beside the path of `leafIndex` at the levels below
`xmssTreeLevels`. -/
def xmssSignerSide (secretKey : LeanXmss.SecretKey) (root : Digest) (leafIndex : LeanXmss.LeafIndex)
    (message : Message) : PublicParameter × Option (Randomizer × List Digest) × List Digest :=
  (do
    let (parameter, prfKey) ← LeanXmss.deriveKeys (m := StateM Unit) keccak secretKey
    let signed ← LeanXmss.KeyGenerationAndSigning.otsSign (m := StateM Unit) keccak parameter
      prfKey root leafIndex secretKey message
    let nodes ← (List.range xmssTreeLevels).mapM fun level =>
      LeanXmss.KeyGenerationAndSigning.treeNode (m := StateM Unit) keccak parameter secretKey level
        (Nat.xor (leafIndex.val / 2 ^ level) 1)
    return (parameter, signed.map fun signed => (signed.1, List.ofFn signed.2), nodes) :
      StateM Unit (PublicParameter × Option (Randomizer × List Digest) × List Digest)).run' ()

/-- The leaf index leanXMSS's known answer is signed at (`KNOWN_LEAF_INDEX`, `scheme.rs`). -/
def knownLeafIndex : LeanXmss.LeafIndex := ⟨0xA5C37E19, by decide⟩

/-- leanXMSS's known answer, its two lines the public key's and the signature's hex: its
verification, which must accept at the leaf index `knownLeafIndex`, the signature with its last byte
flipped, which must reject, and the signer's side from the secret key (`xmssSignerSide`): the
public parameter is the key's, the one-time signature the signature's, and the tree's nodes beside
the path its lower levels'. -/
def xmssKnownAnswerCases (lines : List String) : List (String × Verdict) :=
  let message := knownAnswerMessage lines.length
  let signatureBytes := hexBytes ("0x" ++ lines.getD 1 "")
  let flippedBytes := signatureBytes.dropLast ++ [(signatureBytes.getLastD 0) ^^^ 1]
  let verdict (ok : Bool) : Verdict := if ok then .pass else .fail
  match LeanXmss.PublicKey.ofBytes? (byteList (hexBytes ("0x" ++ lines.getD 0 ""))),
      LeanXmss.Signature.ofBytes? (byteList signatureBytes),
      LeanXmss.Signature.ofBytes? (byteList flippedBytes) with
  | some publicKey, some signature, some flipped =>
    let fields := signature.fields
    let (parameter, signed, nodes) :=
      xmssSignerSide (knownAnswerSecretKey lines.length) publicKey.fields.root knownLeafIndex message
    [("verify", verdict (LeanXmss.verifyWithKeccak publicKey knownLeafIndex message signature)),
      ("verify, a byte flipped",
        verdict !(LeanXmss.verifyWithKeccak publicKey knownLeafIndex message flipped)),
      ("public parameter", verdict (parameter == publicKey.fields.parameter)),
      ("one-time signature",
        verdict (signed == some (fields.randomizer, List.ofFn fields.chainValues))),
      (s!"tree, levels 0 to {xmssTreeLevels - 1}",
        verdict (nodes == (List.ofFn fields.authenticationPath).take xmssTreeLevels))]
  | _, _, _ => [("decode", .fail)]

/-- One of a scheme's rejected signatures, a line `name hex(public key) hex(message)
hex(signature)`, read by the scheme's decoders and judged by its verifier: its name, and whether
the line is well formed and the verifier rejects it. -/
def rejectCase {PublicKey Signature : Type} (publicKeyOf? : List UInt8 → Option PublicKey)
    (signatureOf? : List UInt8 → Option Signature) (verify : PublicKey → Message → Signature → Bool)
    (line : String) : String × Verdict :=
  match line.splitOn " " with
  | [name, publicKey, message, signature] =>
    let rejected := match publicKeyOf? (byteList (hexBytes ("0x" ++ publicKey))),
        Message.ofBytes? (byteList (hexBytes ("0x" ++ message))),
        signatureOf? (byteList (hexBytes ("0x" ++ signature))) with
      | some publicKey, some message, some signature => !(verify publicKey message signature)
      | _, _, _ => false
    (name, if rejected then .pass else .fail)
  | _ => ((line.take 32).toString, .fail)

/-- One of leanXMSS's rejected signatures, a line `name leaf_index hex(public key) hex(message)
hex(signature)`, the leaf index in decimal: its name, and whether the line is well formed and the
verifier rejects it. -/
def xmssRejectCase (line : String) : String × Verdict :=
  match line.splitOn " " with
  | [name, index, publicKey, message, signature] =>
    let rejected := match index.toNat?, LeanXmss.PublicKey.ofBytes? (byteList (hexBytes ("0x" ++ publicKey))),
        Message.ofBytes? (byteList (hexBytes ("0x" ++ message))),
        LeanXmss.Signature.ofBytes? (byteList (hexBytes ("0x" ++ signature))) with
      | some index, some publicKey, some message, some signature =>
        if h : index < LeanXmss.lifetime then
          !(LeanXmss.verifyWithKeccak publicKey ⟨index, h⟩ message signature)
        else false
      | _, _, _, _ => false
    (name, if rejected then .pass else .fail)
  | _ => ((line.take 32).toString, .fail)

end SchemeVectors

open SchemeVectors in
/-- The driver: every case of every kind, in order. -/
def main (args : List String) : IO UInt32 := do
  let crates : System.FilePath := (args.filter (!·.startsWith "--")).headD "../../crates"
  let mut failed := 0
  let mut passed := 0
  let knownAnswer := crates / "lean_sphincs" / "tests" / "lean_sphincs" / "known_answer.hex"
  let lines := (← IO.FS.readFile knownAnswer).splitOn "\n" |>.filter (· ≠ "")
  for (name, verdict) in knownAnswerCases lines do
    match verdict with
    | .pass => passed := passed + 1; IO.println s!"sphincs/known_answer {name}: ok"
    | .fail => failed := failed + 1; IO.println s!"sphincs/known_answer {name}: FAILED"
    (← IO.getStdout).flush
  let xmssKnownAnswer := crates / "lean_xmss" / "tests" / "lean_xmss" / "known_answer.hex"
  let xmssLines := (← IO.FS.readFile xmssKnownAnswer).splitOn "\n" |>.filter (· ≠ "")
  for (name, verdict) in xmssKnownAnswerCases xmssLines do
    match verdict with
    | .pass => passed := passed + 1; IO.println s!"xmss/known_answer {name}: ok"
    | .fail => failed := failed + 1; IO.println s!"xmss/known_answer {name}: FAILED"
    (← IO.getStdout).flush
  let schemes : List (String × (String → String × Verdict)) :=
    [("lean_sphincs", rejectCase sphincsPublicKey? sphincsSignature?
        Sphincs.verifyWithKeccak),
      ("lean_xmss", xmssRejectCase)]
  for (crate, case) in schemes do
    let scheme := crate.drop 5
    let rejects := crates / crate / "tests" / crate / "known_answer_rejects.hex"
    let rejectLines := (← IO.FS.readFile rejects).splitOn "\n" |>.filter (· ≠ "")
    if rejectLines.isEmpty then
      failed := failed + 1; IO.println s!"{scheme}/known_answer_rejects: FAILED (no case)"
    for line in rejectLines do
      match case line with
      | (name, .pass) =>
        passed := passed + 1; IO.println s!"{scheme}/known_answer_rejects {name}: ok"
      | (name, _) =>
        failed := failed + 1; IO.println s!"{scheme}/known_answer_rejects {name}: FAILED"
      (← IO.getStdout).flush
  IO.println s!"{passed} passed, {failed} failed"
  return if failed == 0 && passed > 0 then 0 else 1
