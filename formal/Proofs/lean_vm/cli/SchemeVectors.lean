import Common.Fast.Schemes
import Common.KnownAnswers
import LeanVM.Cli.Common

/-!
# `scheme-vectors`: the crates' test vectors on the statement's signature schemes, compiled

`lake exe scheme-vectors` runs the statement's leanSPHINCS and leanXMSS verifiers
(`Spec/Schemes/LeanSphincs.lean`, `Spec/Schemes/LeanXmss.lean`) on each scheme's known answer (`lean_sphincs/tests/lean_sphincs/known_answer.hex`,
`lean_xmss/tests/lean_xmss/known_answer.hex`, under this repository's `crates`, `../../../crates`;
the first argument overrides it) and on each scheme's rejected signatures
(`known_answer_rejects.hex` beside each known answer):

* the verification of each known answer, which must accept, and of the same signature with one
  byte flipped, which must reject; leanXMSS's known answer holds its fixed leaf index in its first
  4 bytes, and rejects with that index changed;
* each scheme's verification of each rejected signature, which must reject, as many as the crate's
  test pins (`rejectCount`): the known answer with one byte changed in a field of the signature, of
  the public key or of the message, and leanXMSS's two signatures whose digest's digits sum to one
  less and one more than the target.

The exit code is `0` when every case passes. Not a proof: evidence that the statement's schemes are
the crate's.
-/

open HashSig LeanVM.Cli

namespace SchemeVectors

/-- The bytes of a hexadecimal string, or `none` on a character not a hexadecimal digit or an odd
length. -/
def hexBytes (s : String) : Option (List UInt8) :=
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | [_] => none
    | a :: b :: rest =>
      match hexDigit? a, hexDigit? b, go rest with
      | some hi, some lo, some tail => some (UInt8.ofNat (16 * hi + lo) :: tail)
      | _, _, _ => none
  go s.toList

/-- The number of each scheme's rejected signatures, as the crates' tests pin them
(`known_answer_rejects`, `src/scheme.rs`). -/
def rejectCount : String → Nat
  | "lean_sphincs" => 21
  | "lean_xmss" => 11
  | _ => 0

/-- A case's verdict. -/
inductive Verdict where
  | pass | fail

/-- The known answers' message `m[i] = 7 i + 3` (`known_answer`, `tests/lean_sphincs/scheme.rs`
and `tests/lean_xmss/scheme.rs`), from the file's line count,
so that the compiler does not evaluate it as a closed term at start-up. -/
def knownAnswerMessage (lineCount : Nat) : Message :=
  let b := if lineCount = 2 then 7 else 0
  ⟨Vector.ofFn fun i => UInt8.ofNat ((b * i.val + 3) % 256)⟩

/-- leanSPHINCS's known answer, its two lines the public key's and the signature's hex: its
verification, which must accept, and the signature with its last byte flipped, which must
reject. -/
def knownAnswerCases (lines : List String) : List (String × Verdict) :=
  let message := knownAnswerMessage lines.length
  let verdict (ok : Bool) : Verdict := if ok then .pass else .fail
  let decoded : Option (Sphincs.PublicKey × Sphincs.Signature × Sphincs.Signature) := do
    let publicKeyBytes ← hexBytes (lines.getD 0 "")
    let signatureBytes ← hexBytes (lines.getD 1 "")
    let flippedBytes := signatureBytes.dropLast ++ [signatureBytes.getLastD 0 ^^^ 1]
    return (← Sphincs.PublicKey.ofBytes? publicKeyBytes,
      ← Sphincs.Signature.ofBytes? signatureBytes, ← Sphincs.Signature.ofBytes? flippedBytes)
  match decoded with
  | some (publicKey, signature, flipped) =>
    [("verify", verdict (Sphincs.verify publicKey message signature)),
      ("verify, a byte flipped", verdict !(Sphincs.verify publicKey message flipped))]
  | none => [("decode", .fail)]

/-- The leaf index leanXMSS's known answer is signed at (`KNOWN_LEAF_INDEX`, `scheme.rs`), which its
signature holds in its first 4 bytes. -/
def knownLeafIndex : Nat := 0xA5C37E19

/-- leanXMSS's known answer, its two lines the public key's and the signature's hex: the
signature's leaf index, which must be `knownLeafIndex`, its verification, which must accept, and
the signature with its last byte flipped and with its leaf index's first byte flipped, which must
reject. -/
def xmssKnownAnswerCases (lines : List String) : List (String × Verdict) :=
  let message := knownAnswerMessage lines.length
  let verdict (ok : Bool) : Verdict := if ok then .pass else .fail
  let decoded : Option (LeanXmss.PublicKey × LeanXmss.Signature × LeanXmss.Signature ×
      LeanXmss.Signature) := do
    let publicKeyBytes ← hexBytes (lines.getD 0 "")
    let signatureBytes ← hexBytes (lines.getD 1 "")
    let flippedBytes := signatureBytes.dropLast ++ [signatureBytes.getLastD 0 ^^^ 1]
    let otherIndexBytes := (signatureBytes.headD 0 ^^^ 1) :: signatureBytes.tail
    return (← LeanXmss.PublicKey.ofBytes? publicKeyBytes,
      ← LeanXmss.Signature.ofBytes? signatureBytes, ← LeanXmss.Signature.ofBytes? flippedBytes,
      ← LeanXmss.Signature.ofBytes? otherIndexBytes)
  match decoded with
  | some (publicKey, signature, flipped, otherIndex) =>
    [("leaf index", verdict (signature.leafIndex == knownLeafIndex)),
      ("verify", verdict (LeanXmss.verify publicKey message signature)),
      ("verify, a byte flipped", verdict !(LeanXmss.verify publicKey message flipped)),
      ("verify, another leaf index", verdict !(LeanXmss.verify publicKey message otherIndex))]
  | none => [("decode", .fail)]

/-- One of a scheme's rejected signatures, a line `name hex(public key) hex(message)
hex(signature)`, read by the scheme's decoders and judged by its verifier: its name, and whether
the line is well formed and the verifier rejects it. -/
def rejectCase {PublicKey Signature : Type} (publicKeyOf? : List UInt8 → Option PublicKey)
    (signatureOf? : List UInt8 → Option Signature) (verify : PublicKey → Message → Signature → Bool)
    (line : String) : String × Verdict :=
  match line.splitOn " " with
  | [name, publicKey, message, signature] =>
    let decoded : Option (PublicKey × Message × Signature) := do
      return (← publicKeyOf? (← hexBytes publicKey),
        ← Message.ofBytes? (← hexBytes message), ← signatureOf? (← hexBytes signature))
    let rejected := match decoded with
      | some (publicKey, message, signature) => !(verify publicKey message signature)
      | none => false
    (name, if rejected then .pass else .fail)
  | _ => ((line.take 32).toString, .fail)

end SchemeVectors

open SchemeVectors in
/-- The driver: every case of every kind, in order. -/
def main (args : List String) : IO UInt32 := do
  let crates : System.FilePath := (args.filter (!·.startsWith "--")).headD "../../../crates"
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
    [("lean_sphincs", rejectCase Sphincs.PublicKey.ofBytes? Sphincs.Signature.ofBytes?
        Sphincs.verify),
      ("lean_xmss", rejectCase LeanXmss.PublicKey.ofBytes? LeanXmss.Signature.ofBytes?
        LeanXmss.verify)]
  for (crate, case) in schemes do
    let scheme := crate.drop 5
    let rejects := crates / crate / "tests" / crate / "known_answer_rejects.hex"
    let rejectLines := (← IO.FS.readFile rejects).splitOn "\n" |>.filter (· ≠ "")
    let count := rejectCount crate
    if rejectLines.length != count then
      failed := failed + 1
      IO.println s!"{scheme}/known_answer_rejects: FAILED ({rejectLines.length} cases, not {count})"
    for line in rejectLines do
      match case line with
      | (name, .pass) =>
        passed := passed + 1; IO.println s!"{scheme}/known_answer_rejects {name}: ok"
      | (name, _) =>
        failed := failed + 1; IO.println s!"{scheme}/known_answer_rejects {name}: FAILED"
      (← IO.getStdout).flush
  IO.println s!"{passed} passed, {failed} failed"
  return if failed == 0 && passed > 0 then 0 else 1
