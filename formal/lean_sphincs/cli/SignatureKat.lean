module

public import Statement.LeanXmssScheme
public import Statement.LeanSphincsScheme

@[expose] public section

/-!
# The crates' known answers against the statement's signature schemes

`signature-kat DIR` runs the statement's signature schemes, compiled over Keccak-f[1600], on the
crates' known answers (`DIR` is this repository's `crates`):

* leanSPHINCS's key generation, signer and verifier on the EthLib test vectors the crate vendors
  (`lean_sphincs/tests/lean_sphincs/ethlib`: the `key_gen`, `sign` and `verify` cases) and on its
  known answer (`crates/lean_sphincs/tests/lean_sphincs/known_answer.hex`, given as a second
  argument): the bytes must match. An input of the wrong length is rejected (`null`).
* leanXMSS's verifier, public parameter and one-time signer on its known answer
  (`lean_xmss/tests/lean_xmss/known_answer.hex`). The root is not rebuilt: that hashes all `2^32`
  one-time keys.

Each case prints `ok` or `MISMATCH`; the exit code is the number of mismatches. `--sphincs` and
`--xmss` run one scheme's cases.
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

def bitVecOf (n : Nat) (bytes : List UInt8) : Option (BitVec (8 * n)) :=
  if bytes.length = n then some (ofLittleEndianBytes n bytes) else none

/-! ## leanSPHINCS -/

namespace Sphincs
open _root_.Sphincs

def keygen (seed : MasterSeed) : _root_.Sphincs.PublicKey :=
  ((KeyGenerationAndSigning.keygenFromSeed (m := StateM Unit) keccak seed).run' ()).1

def sign (seed : MasterSeed) (message : Message) : Option Signature :=
  (KeyGenerationAndSigning.sign (m := StateM Unit) keccak seed message).run' ()

def verify (publicKey : _root_.Sphincs.PublicKey) (message : Message) (signature : Signature) :
    Bool :=
  (Verification.verify (m := StateM Unit) keccak publicKey message signature).run' ()

end Sphincs

/-! ## leanXMSS -/

namespace Xmss
open LeanXmss

def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  (Verification.verify (m := StateM Unit) keccak publicKey message signature).run' ()

/-- The public parameter of the key's seed, and its one-time signature of `message` at
`leafIndex`: the randomizer and the chain values. -/
def oneTime (masterSeed : MasterSeed) (leafIndex : LeafIndex) (message : Message) :
    PublicParameter × Option (Randomizer × List Digest) :=
  (do
    let seed ← schemeSeedOf (m := StateM Unit) keccak masterSeed
    let parameter ← KeyGenerationAndSigning.publicParameterOf (m := StateM Unit) keccak seed
    let signed ←
      KeyGenerationAndSigning.otsSign (m := StateM Unit) keccak parameter leafIndex seed message
    return (parameter, signed.map fun signed => (signed.1, List.ofFn signed.2)) :
      StateM Unit (PublicParameter × Option (Randomizer × List Digest))).run' ()

end Xmss

/-! ## The cases -/

/-- The value of `key: value` in a case file, quotes removed. -/
def field (lines : List String) (key : String) : Option String :=
  lines.findSome? fun line =>
    let line := line.trimAsciiStart.toString
    if line.startsWith (key ++ ":") then
      some ((((line.drop (key.length + 1)).trimAscii.toString).replace "'" "").replace "\"" "")
    else none

/-- The expected output: some bytes, `true`/`false`, or `none` for `null`. -/
def expected (lines : List String) : Option String :=
  match field lines "output" with
  | some "null" => none
  | other => other

def outputOf (bytes : Option (List UInt8)) : Option String := bytes.map hexOf

def bool (b : Option Bool) : Option String := b.map fun b => if b then "true" else "false"

def runCase (kind : String) (lines : List String) : Option String :=
  let bytes (key : String) : Option (List UInt8) := (field lines key).bind hexBytes
  match kind with
  | "key_gen" => do
      let seed ← (bytes "seed").bind (bitVecOf 32)
      return hexOf (Sphincs.keygen seed).toBytes
  | "sign" => do
      let seed ← (bytes "seed").bind (bitVecOf 32)
      let message ← (bytes "message").bind (bitVecOf 32)
      let signature ← Sphincs.sign seed message
      return hexOf signature.toBytes
  | "verify" => do
      let publicKey ← (bytes "public_key").bind _root_.Sphincs.PublicKey.ofBytes
      let message ← (bytes "message").bind (bitVecOf 32)
      let signature ← (bytes "signature").bind _root_.Sphincs.Signature.ofBytes
      bool (some (Sphincs.verify publicKey message signature))
  | _ => none

/-- leanSPHINCS's known answer (`known_answer`, `tests/lean_sphincs/scheme.rs`): the public key
and the signature of `SK.seed[i] = 37 i + 11` and the message `m[i] = 7 i + 3`, `sign` on the
expanded key, and its verification. -/
def knownAnswer (path : System.FilePath) : IO Bool := do
  let lines := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  -- the constants from the file's length, so that the compiler does not evaluate the known answer
  -- as a closed term at start-up
  let (a, b) := if lines.length = 2 then (37, 7) else (0, 0)
  let seedBytes : List UInt8 := (List.range 32).map fun i => UInt8.ofNat (a * i + 11)
  let messageBytes : List UInt8 := (List.range 32).map fun i => UInt8.ofNat (b * i + 3)
  let seed : MasterSeed := ofLittleEndianBytes 32 seedBytes
  let message : Message := ofLittleEndianBytes 32 messageBytes
  let (publicKey, signature) := (do
      let key ← _root_.Sphincs.KeyGenerationAndSigning.expandKey (m := StateM Unit) keccak seed
      let (publicKey, _) ←
        _root_.Sphincs.KeyGenerationAndSigning.keygenInternal (m := StateM Unit) keccak key
      let signature ←
        _root_.Sphincs.KeyGenerationAndSigning.signWithExpandedKey (m := StateM Unit) keccak key
          message
      return (publicKey, signature) : StateM Unit _).run' ()
  let publicKeyOk := hexOf publicKey.toBytes == "0x" ++ lines[0]!
  let signatureOk :=
    (signature.map fun s => hexOf s.toBytes) == some ("0x" ++ lines[1]!)
  let verifyOk := signature.map (Sphincs.verify publicKey message) == some true
  IO.println s!"sphincs known_answer: public key {publicKeyOk}, signature {signatureOk}, verify {verifyOk}"
  return publicKeyOk && signatureOk && verifyOk

/-- leanXMSS's known answer (`known_answer`, `tests/lean_xmss/scheme.rs`): the public key of the
seed `S_0[i] = 37 i + 11` and its signature of the message `m[i] = 7 i + 3`. The signature
verifies, and the public parameter, the randomizer and the chain values are the signer's. -/
def xmssKnownAnswer (path : System.FilePath) : IO Bool := do
  let lines := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  -- the constants from the file's length, as in `knownAnswer`
  let (a, b) := if lines.length = 2 then (37, 7) else (0, 0)
  let seedBytes : List UInt8 := (List.range 32).map fun i => UInt8.ofNat (a * i + 11)
  let messageBytes : List UInt8 := (List.range 32).map fun i => UInt8.ofNat (b * i + 3)
  let seed : MasterSeed := ofLittleEndianBytes 32 seedBytes
  let message : Message := ofLittleEndianBytes 32 messageBytes
  let some publicKey := (hexBytes lines[0]!).bind PublicKey.ofBytes
    | IO.println "xmss known_answer: no public key"; return false
  let some signature := (hexBytes lines[1]!).bind LeanXmss.Signature.ofBytes
    | IO.println "xmss known_answer: no signature"; return false
  let verifyOk := Xmss.verify publicKey message signature
  let (parameter, signed) := Xmss.oneTime seed signature.leafIndex message
  let parameterOk := parameter == publicKey.parameter
  let oneTimeOk :=
    signed == some (signature.randomizer, List.ofFn signature.chainValues)
  IO.println s!"xmss known_answer: verify {verifyOk}, public parameter {parameterOk}, one-time signature {oneTimeOk}"
  return verifyOk && parameterOk && oneTimeOk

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
    for kind in ["key_gen", "sign", "verify"] do
      let kindDir : System.FilePath :=
        System.FilePath.mk dir / "lean_sphincs" / "tests" / "lean_sphincs" / "ethlib" / kind
      unless ← kindDir.isDir do continue
      let cases := ((← kindDir.readDir).map (·.path)).qsort (·.toString < ·.toString)
      for case in cases do
        let file := case / "data.yaml"
        unless ← file.pathExists do continue
        let lines := (← IO.FS.readFile file).splitOn "\n"
        let got := runCase kind lines
        let ok := got == expected lines
        IO.println s!"sphincs {kind} {case.fileName.getD ""}: {if ok then "ok" else "MISMATCH"}"
        unless ok do
          mismatches := mismatches + 1
          IO.println s!"  expected {expected lines}\n  got      {got}"
        (← IO.getStdout).flush
    if let some (hex : String) := args[1]? then
      unless ← knownAnswer (System.FilePath.mk hex) do mismatches := mismatches + 1
  unless onlySphincs do
    let hex := System.FilePath.mk dir / "lean_xmss" / "tests" / "lean_xmss" / "known_answer.hex"
    unless ← xmssKnownAnswer hex do mismatches := mismatches + 1
  IO.println s!"{mismatches} mismatches"
  return mismatches
