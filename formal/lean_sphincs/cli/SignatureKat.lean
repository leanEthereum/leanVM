module

public import Common.KnownAnswers
public import LeanSphincs.Signer
public import LeanXmss.Signer

@[expose] public section

/-!
# The crates' known answers against the signature schemes

`signature-kat DIR` runs the schemes' signers (`LeanSphincs/Signer.lean`, `LeanXmss/Signer.lean`)
and the statement's verifiers, compiled over Keccak-f[1600], on the crates' known answers (`DIR` is
this repository's `crates`):

* leanSPHINCS's key generation, signer and verifier on its known answer
  (`crates/lean_sphincs/tests/lean_sphincs/known_answer.hex`, given as a second argument): the
  bytes must match.
* leanXMSS's verifier, public parameter and one-time signer on its known answer
  (`lean_xmss/tests/lean_xmss/known_answer.hex`). The root is not rebuilt: that hashes all `2^32`
  one-time keys.

Each case prints its checks; the exit code is the number of mismatches. `--sphincs` and `--xmss`
run one scheme's cases.
-/

open HashSig

namespace SignatureKat

/-- Keccak-f[1600] as a computation of the state monad: under `Id` the compiler duplicates the pure
bindings of the schemes' `do` blocks (each derivation recomputed at each use), so the
cases run the statement's definitions over `StateM Unit`, whose binds it keeps. -/
def keccak (state : LeanVM.Semantics.KeccakState) : StateM Unit LeanVM.Semantics.KeccakState :=
  pure (LeanVM.Semantics.keccakF1600 state)

/-! ## Bytes -/

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

partial def hexBytes (s : String) : Option (List UInt8) :=
  let s : String := if s.startsWith "0x" then (s.drop 2).toString else s
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | a :: b :: rest => do
        let hi ← hexDigit a
        let lo ← hexDigit b
        return (UInt8.ofNat (16 * hi + lo)) :: (← go rest)
    | [_] => none
  go s.toList

def hexOf (bytes : List UInt8) : String :=
  let digit (n : Nat) : Char := "0123456789abcdef".toList[n]!
  "0x" ++ String.ofList (bytes.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

/-! ## leanSPHINCS -/

namespace Sphincs
open _root_.Sphincs

def verify (publicKey : _root_.Sphincs.PublicKey) (message : Message)
    (signature : _root_.Sphincs.Signature) : Bool :=
  (_root_.Sphincs.verify (m := StateM Unit) keccak publicKey message signature).run' ()

end Sphincs

/-! ## leanXMSS -/

namespace Xmss
open LeanXmss

def verify (publicKey : PublicKey) (message : Message) (signature : LeanXmss.Signature) : Bool :=
  (Verification.verify (m := StateM Unit) keccak publicKey message signature).run' ()

/-- The public parameter of the secret key, and its one-time signature of `message` at
`leafIndex` under the root `root`: the randomizer and the chain values. -/
def oneTime (secretKey : LeanXmss.SecretKey) (root : Digest) (leafIndex : LeafIndex)
    (message : Message) :
    PublicParameter × Option (Randomizer × List Digest) :=
  (do
    let (parameter, prfKey) ← deriveKeys (m := StateM Unit) keccak secretKey
    let signed ←
      KeyGenerationAndSigning.otsSign (m := StateM Unit) keccak parameter prfKey root leafIndex
        secretKey message
    return (parameter, signed.map fun signed => (signed.1, List.ofFn signed.2)) :
      StateM Unit (PublicParameter × Option (Randomizer × List Digest))).run' ()

end Xmss

/-! ## The cases -/

/-- leanSPHINCS's known answer (`known_answer`, `tests/lean_sphincs/scheme.rs`): the public key
and the signature of the secret key `S[i] = 37 i + 11` and the message
`m[i] = 7 i + 3`, and its verification. -/
def knownAnswer (path : System.FilePath) : IO Bool := do
  let lines := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  -- the constants from the file's length, so that the compiler does not evaluate the known answer
  -- as a closed term at start-up
  let (a, b) := if lines.length = 2 then (37, 7) else (0, 0)
  let secretKey : _root_.Sphincs.SecretKey := ⟨Vector.ofFn fun i => UInt8.ofNat (a * i.val + 11)⟩
  let message : Message := ⟨Vector.ofFn fun i => UInt8.ofNat (b * i.val + 3)⟩
  let (publicKey, signature) := (do
      let (publicKey, _) ← _root_.Sphincs.keygen (m := StateM Unit) keccak secretKey
      let signature ← _root_.Sphincs.sign (m := StateM Unit) keccak secretKey message
      return (publicKey, signature) : StateM Unit _).run' ()
  let publicKeyOk := hexOf publicKey.bytes.toList == "0x" ++ lines[0]!
  let signatureOk :=
    (signature.map fun s => hexOf s.bytes.toList) == some ("0x" ++ lines[1]!)
  let verifyOk := signature.map (Sphincs.verify publicKey message) == some true
  IO.println s!"sphincs known_answer: public key {publicKeyOk}, signature {signatureOk}, verify {verifyOk}"
  return publicKeyOk && signatureOk && verifyOk

/-- The leaf index of leanXMSS's known answer, which its signature holds in its first 4 bytes
(`KNOWN_LEAF_INDEX`, `lean_xmss/src/scheme.rs`). -/
def xmssKnownLeafIndex : LeanXmss.LeafIndex := ⟨0xA5C37E19, by decide⟩

/-- leanXMSS's known answer (`known_answer`, `lean_xmss/src/scheme.rs`): the public key of the
seed `S_0[i] = 37 i + 11` and its signature of the message `m[i] = 7 i + 3` at the leaf index
`xmssKnownLeafIndex`. The signature holds that leaf index and verifies, and not with the index's
first byte changed, and the public parameter, the randomizer and the chain values are the signer's. -/
def xmssKnownAnswer (path : System.FilePath) : IO Bool := do
  let lines := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  -- the constants from the file's length, as in `knownAnswer`
  let (a, b) := if lines.length = 2 then (37, 7) else (0, 0)
  let secretKey : LeanXmss.SecretKey := ⟨Vector.ofFn fun i => UInt8.ofNat (a * i.val + 11)⟩
  let message : Message := ⟨Vector.ofFn fun i => UInt8.ofNat (b * i.val + 3)⟩
  let some publicKey := (hexBytes lines[0]!).bind LeanXmss.PublicKey.ofBytes?
    | IO.println "xmss known_answer: no public key"; return false
  let some signature := (hexBytes lines[1]!).bind LeanXmss.Signature.ofBytes?
    | IO.println "xmss known_answer: no signature"; return false
  let fields := signature.fields
  let indexOk := fields.leafIndex == xmssKnownLeafIndex
  let verifyOk := Xmss.verify publicKey message signature
  let otherIndexRejected := match LeanXmss.Signature.ofBytes?
      (((signature.bytes.toList.headD 0) ^^^ 1) :: signature.bytes.toList.tail) with
    | some other => !Xmss.verify publicKey message other
    | none => false
  let (parameter, signed) :=
    Xmss.oneTime secretKey publicKey.fields.root fields.leafIndex message
  let parameterOk := parameter == publicKey.fields.parameter
  let oneTimeOk :=
    signed == some (fields.randomizer, List.ofFn fields.chainValues)
  IO.println s!"xmss known_answer: leaf index {indexOk}, verify {verifyOk}, another leaf index rejected {otherIndexRejected}, public parameter {parameterOk}, one-time signature {oneTimeOk}"
  return indexOk && verifyOk && otherIndexRejected && parameterOk && oneTimeOk

end SignatureKat

open SignatureKat in
def main (args : List String) : IO UInt32 := do
  let onlySphincs := args.contains "--sphincs"
  let onlyXmss := args.contains "--xmss"
  let args := args.filter fun arg => !arg.startsWith "--"
  let some (dir : String) := args.head? | do
    IO.eprintln "usage: signature-kat CRATES_DIR [SPHINCS_KNOWN_ANSWER_HEX] [--sphincs|--xmss]"
    return 2
  let mut mismatches : UInt32 := 0
  unless onlyXmss do
    if let some (hex : String) := args[1]? then
      unless ← knownAnswer (System.FilePath.mk hex) do mismatches := mismatches + 1
  unless onlySphincs do
    let hex := System.FilePath.mk dir / "lean_xmss" / "tests" / "lean_xmss" / "known_answer.hex"
    unless ← xmssKnownAnswer hex do mismatches := mismatches + 1
  IO.println s!"{mismatches} mismatches"
  return mismatches
