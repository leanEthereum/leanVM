import Statement.LeanSphincs
import Statement.LeanXmss
import Statement.Fast.Keccak
import LeanVM.Cli.Common

/-!
# `scheme-vectors`: the crates' test vectors on the statement's signature schemes, compiled

`lake exe scheme-vectors` runs the statement's leanSPHINCS and leanXMSS
(`Statement/LeanSphincs.lean`, `Statement/LeanXmss.lean`, over Keccak-f[1600]) on
leanSPHINCS's EthLib test vectors as the crate vendors them (`lean_sphincs/tests/lean_sphincs/ethlib`
under this repository's `crates`, `../../crates`; the first argument overrides it), on each
scheme's known answer (`lean_sphincs/tests/lean_sphincs/known_answer.hex`,
`lean_xmss/tests/lean_xmss/known_answer.hex`) and on leanXMSS's rejected signatures
(`lean_xmss/tests/lean_xmss/known_answer_rejects.hex`):

* leanSPHINCS's verification of its EthLib cases (`verify`);
* the verification of each known answer, which must accept, and of the same signature with one
  byte flipped, which must reject; leanXMSS's signature carries the known answer's leaf index;
* leanXMSS's signer on its known answer, from the key's seed: the public parameter is the key's,
  the one-time signature is the signature's randomizer and chain values, and the tree's node beside
  the path at each of the levels `0` to `9` is the signature's (`xmssTreeLevels`: level `l` hashes
  `2^l` one-time keys, so the levels above are not rebuilt);
* leanXMSS's verification of each rejected signature, which must reject: the known answer with one
  byte changed in each field of the signature, of the public key and of the message, and two
  signatures whose digest's digits sum to one less and one more than the target.

leanSPHINCS's key generation and signing (its EthLib `key_gen` and `sign` cases, and the known
answer) are `lean_sphincs`'s `signature-kat`, which compiles the statement's signer with the
`@[csimp]` restatements it needs; no gate runs it.

A case whose output is `null` is an input the crate rejects for its length: the statement's
schemes take values of fixed sizes, so it is skipped. The exit code is `0` when every case passes.
Not a proof: evidence that the statement's schemes are the crate's.
-/

open HashSig LeanVM.Cli

namespace SchemeVectors

/-- The bytes of a hexadecimal string, `0x` first. -/
def hexBytes (s : String) : List Nat :=
  let rec go : List Char → List Nat
    | a :: b :: rest => (16 * (hexDigit? a).getD 0 + (hexDigit? b).getD 0) :: go rest
    | _ => []
  go ((s.drop 2).toString.toList)

/-- The 16 bytes at offset `o`. -/
def digestAt (bytes : List Nat) (o : Nat) : Digest := bitsLE 128 ((bytes.drop o).take 16)

/-- A field of a case's YAML: `key: value`, the quotes dropped. -/
def field (text : String) (key : String) : Option String :=
  (text.splitOn "\n").findSome? fun line =>
    let t := line.trimAscii.toString
    if t.startsWith (key ++ ": ") then
      some (((t.drop (key.length + 2)).toString.replace "'" "").replace "\"" "")
    else none

/-- A leanXMSS public key: the root, then the parameter. -/
def publicKeyOf (bytes : List Nat) : PublicKey := ⟨digestAt bytes 0, digestAt bytes 16⟩

/-- A leanSPHINCS public key: `PK.seed`, then `PK.root` (`from_bytes`,
`lean_sphincs/scheme.rs`). -/
def sphincsPublicKeyOf (bytes : List Nat) : Sphincs.PublicKey :=
  ⟨digestAt bytes 0, digestAt bytes 16⟩

/-- A leanSPHINCS signature (`from_bytes`, `lean_sphincs/scheme.rs`): the randomizer, 24
FORS openings of a secret and 10 path nodes, then the bottom, middle and top layers, each a 4-byte
big-endian counter, 64 chain values and its tree's siblings. -/
def sphincsSignatureOf (bytes : List Nat) : Sphincs.Signature :=
  let layerStart (layer : Sphincs.Layer) : Nat := 16 + 24 * 176 + 1156 * layer.val
  ⟨digestAt bytes 0,
    fun tree => ⟨digestAt bytes (16 + 176 * tree.val),
      fun level => digestAt bytes (16 + 176 * tree.val + 16 + 16 * level.val)⟩,
    fun layer => ⟨bitsLE 32 ((bytes.drop (layerStart layer)).take 4).reverse,
      fun chain => digestAt bytes (layerStart layer + 4 + 16 * chain.val),
      fun level => digestAt bytes (layerStart layer + 4 + 1024 + 16 * level.val)⟩⟩

/-- A leanXMSS signature (`from_bytes`, `lean_xmss/scheme.rs`): the 4-byte leaf index, the
randomizer, 64 chain values and 32 siblings. -/
def xmssSignatureOf (bytes : List Nat) : LeanXmss.Signature :=
  ⟨(bitsLE 32 (bytes.take 4)).toFin, digestAt bytes 4,
    fun chain => digestAt bytes (20 + 16 * chain.val),
    fun level => digestAt bytes (20 + 1024 + 16 * level.val)⟩

/-- A case's verdict. -/
inductive Verdict where
  | pass | fail | skip

/-- Runs one case of a kind on its YAML. -/
def runCase (kind : String) (text : String) : Verdict := Id.run do
  let some output := field text "output" | return .fail
  if output == "null" then return .skip
  let bytes (key : String) : List Nat := hexBytes ((field text key).getD "")
  match kind with
  | "sphincs/verify" =>
    let ok := Sphincs.verifyWithKeccak (sphincsPublicKeyOf (bytes "public_key"))
      (bitsLE 256 (bytes "message")) (sphincsSignatureOf (bytes "signature"))
    return if ok == (output == "true") then .pass else .fail
  | _ => return .fail

/-- The known answers' message `m[i] = 7 i + 3` (`known_answer`, `tests/lean_sphincs/scheme.rs`
and `tests/lean_xmss/scheme.rs`; their keys' seed `S[i] = 37 i + 11`), from the file's line count,
so that the compiler does not evaluate it as a closed term at start-up. -/
def knownAnswerMessage (lineCount : Nat) : BitVec 256 :=
  let b := if lineCount = 2 then 7 else 0
  bitsLE 256 ((List.range 32).map fun i => (b * i + 3) % 256)

/-- leanSPHINCS's known answer, its two lines the public key's and the signature's hex: its
verification, which must accept, and the signature with its last byte flipped, which must
reject. -/
def knownAnswerCases (lines : List String) : List (String × Verdict) :=
  let message := knownAnswerMessage lines.length
  let publicKeyBytes := hexBytes ("0x" ++ lines.getD 0 "")
  let signatureBytes := hexBytes ("0x" ++ lines.getD 1 "")
  let publicKey := sphincsPublicKeyOf publicKeyBytes
  let signature := sphincsSignatureOf signatureBytes
  let flipped := sphincsSignatureOf
    (signatureBytes.dropLast ++ [(signatureBytes.getLastD 0) ^^^ 1])
  let verdict (ok : Bool) : Verdict := if ok then .pass else .fail
  [("verify", verdict (signatureBytes.length == 7740 &&
      Sphincs.verifyWithKeccak publicKey message signature)),
    ("verify, a byte flipped", verdict !(Sphincs.verifyWithKeccak publicKey message flipped))]

/-- The known answers' key seed `S_0[i] = 37 i + 11`, from the file's line count, as
`knownAnswerMessage`. -/
def knownAnswerSeed (lineCount : Nat) : BitVec 256 :=
  let a := if lineCount = 2 then 37 else 0
  bitsLE 256 ((List.range 32).map fun i => (a * i + 11) % 256)

/-- Keccak-f[1600] as a computation of the state monad: under `Id` the compiler duplicates the pure
bindings of the schemes' `do` blocks (each derivation recomputed at each use), so the signer's
side runs the statement's definitions over `StateM Unit`, whose binds it keeps. -/
def keccak (state : LeanVM.Semantics.KeccakState) : StateM Unit LeanVM.Semantics.KeccakState :=
  pure (LeanVM.Semantics.keccakF1600 state)

/-- The levels of leanXMSS's tree the known answer rebuilds beside its path, from the leaves:
the node at level `l` hashes `2^l` one-time keys. -/
def xmssTreeLevels : Nat := 10

/-- **The signer's side of leanXMSS's known answer**, from the key's seed: the public parameter,
the one-time signature of `message` at `leafIndex` (the randomizer and the chain values), and the
tree's nodes beside the path of `leafIndex` at the levels below `xmssTreeLevels`. -/
def xmssSignerSide (masterSeed : MasterSeed) (leafIndex : LeanXmss.LeafIndex) (message : Message) :
    PublicParameter × Option (Randomizer × List Digest) × List Digest :=
  (do
    let seed ← LeanXmss.schemeSeedOf (m := StateM Unit) keccak masterSeed
    let parameter ←
      LeanXmss.KeyGenerationAndSigning.publicParameterOf (m := StateM Unit) keccak seed
    let signed ← LeanXmss.KeyGenerationAndSigning.otsSign (m := StateM Unit) keccak parameter
      leafIndex seed message
    let nodes ← (List.range xmssTreeLevels).mapM fun level =>
      LeanXmss.KeyGenerationAndSigning.treeNode (m := StateM Unit) keccak parameter seed level
        (Nat.xor (leafIndex.val / 2 ^ level) 1)
    return (parameter, signed.map fun signed => (signed.1, List.ofFn signed.2), nodes) :
      StateM Unit (PublicParameter × Option (Randomizer × List Digest) × List Digest)).run' ()

/-- leanXMSS's known answer, its two lines the public key's and the signature's hex: its
verification, which must accept at the leaf index `0xA5C37E19`, the signature with its last byte
flipped, which must reject, and the signer's side from the key's seed (`xmssSignerSide`): the
public parameter is the key's, the one-time signature the signature's, and the tree's nodes beside
the path its lower levels'. -/
def xmssKnownAnswerCases (lines : List String) : List (String × Verdict) :=
  let message := knownAnswerMessage lines.length
  let signatureBytes := hexBytes ("0x" ++ lines.getD 1 "")
  let publicKey := publicKeyOf (hexBytes ("0x" ++ lines.getD 0 ""))
  let signature := xmssSignatureOf signatureBytes
  let flipped := xmssSignatureOf (signatureBytes.dropLast ++ [(signatureBytes.getLastD 0) ^^^ 1])
  let verdict (ok : Bool) : Verdict := if ok then .pass else .fail
  let (parameter, signed, nodes) :=
    xmssSignerSide (knownAnswerSeed lines.length) signature.leafIndex message
  [("verify", verdict (signatureBytes.length == 1556 && signature.leafIndex.val == 0xA5C37E19 &&
      LeanXmss.verifyWithKeccak publicKey message signature)),
    ("verify, a byte flipped", verdict !(LeanXmss.verifyWithKeccak publicKey message flipped)),
    ("public parameter", verdict (parameter == publicKey.parameter)),
    ("one-time signature",
      verdict (signed == some (signature.randomizer, List.ofFn signature.chainValues))),
    (s!"tree, levels 0 to {xmssTreeLevels - 1}",
      verdict (nodes == (List.ofFn signature.authenticationPath).take xmssTreeLevels))]

/-- One of leanXMSS's rejected signatures, a line `name hex(public key) hex(message)
hex(signature)`: its name, and whether the line is well formed and the verifier rejects it. -/
def xmssRejectCase (line : String) : String × Verdict :=
  match line.splitOn " " with
  | [name, publicKey, message, signature] =>
    let publicKeyBytes := hexBytes ("0x" ++ publicKey)
    let messageBytes := hexBytes ("0x" ++ message)
    let signatureBytes := hexBytes ("0x" ++ signature)
    let rejected := publicKeyBytes.length == 32 && messageBytes.length == 32 &&
      signatureBytes.length == 1556 &&
      !(LeanXmss.verifyWithKeccak (publicKeyOf publicKeyBytes) (bitsLE 256 messageBytes)
        (xmssSignatureOf signatureBytes))
    (name, if rejected then .pass else .fail)
  | _ => ((line.take 32).toString, .fail)

end SchemeVectors

open SchemeVectors in
/-- The driver: every case of every kind, in order. -/
def main (args : List String) : IO UInt32 := do
  let crates : System.FilePath := (args.filter (!·.startsWith "--")).headD "../../crates"
  let vectors (scheme : String) : System.FilePath :=
    crates / s!"lean_{scheme}" / "tests" / s!"lean_{scheme}" / "ethlib"
  let kinds := ["sphincs/verify"]
  let mut failed := 0
  let mut passed := 0
  let mut skipped := 0
  let knownAnswer := crates / "lean_sphincs" / "tests" / "lean_sphincs" / "known_answer.hex"
  let lines := (← IO.FS.readFile knownAnswer).splitOn "\n" |>.filter (· ≠ "")
  for (name, verdict) in knownAnswerCases lines do
    match verdict with
    | .pass => passed := passed + 1; IO.println s!"sphincs/known_answer {name}: ok"
    | .skip => skipped := skipped + 1
    | .fail => failed := failed + 1; IO.println s!"sphincs/known_answer {name}: FAILED"
    (← IO.getStdout).flush
  let xmssKnownAnswer := crates / "lean_xmss" / "tests" / "lean_xmss" / "known_answer.hex"
  let xmssLines := (← IO.FS.readFile xmssKnownAnswer).splitOn "\n" |>.filter (· ≠ "")
  for (name, verdict) in xmssKnownAnswerCases xmssLines do
    match verdict with
    | .pass => passed := passed + 1; IO.println s!"xmss/known_answer {name}: ok"
    | .skip => skipped := skipped + 1
    | .fail => failed := failed + 1; IO.println s!"xmss/known_answer {name}: FAILED"
    (← IO.getStdout).flush
  let xmssRejects := crates / "lean_xmss" / "tests" / "lean_xmss" / "known_answer_rejects.hex"
  let rejectLines := (← IO.FS.readFile xmssRejects).splitOn "\n" |>.filter (· ≠ "")
  if rejectLines.isEmpty then
    failed := failed + 1; IO.println "xmss/known_answer_rejects: FAILED (no case)"
  for line in rejectLines do
    match xmssRejectCase line with
    | (name, .pass) => passed := passed + 1; IO.println s!"xmss/known_answer_rejects {name}: ok"
    | (name, _) => failed := failed + 1; IO.println s!"xmss/known_answer_rejects {name}: FAILED"
    (← IO.getStdout).flush
  for kind in kinds do
    let (scheme, handler) := match kind.splitOn "/" with
      | [scheme, handler] => (scheme, handler)
      | _ => (kind, "")
    let dir := vectors scheme / handler
    let entries ← dir.readDir
    let cases := (entries.map (·.fileName)).qsort (· < ·)
    for name in cases do
      let file := dir / name / "data.yaml"
      unless ← file.pathExists do continue
      let text ← IO.FS.readFile file
      let start ← IO.monoMsNow
      let verdict := runCase kind text
      let ms := (← IO.monoMsNow) - start
      match verdict with
      | .pass => passed := passed + 1; IO.println s!"{kind}/{name}: ok ({ms} ms)"
      | .skip => skipped := skipped + 1; IO.println s!"{kind}/{name}: skipped (an input of another length)"
      | .fail => failed := failed + 1; IO.println s!"{kind}/{name}: FAILED"
      (← IO.getStdout).flush
  IO.println s!"{passed} passed, {failed} failed, {skipped} skipped"
  return if failed == 0 && passed > 0 then 0 else 1
