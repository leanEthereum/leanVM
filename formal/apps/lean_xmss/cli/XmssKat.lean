module

public import LeanXmss.KnownAnswers

@[expose] public section

/-!
# The crate's known answer against the statement's leanXMSS

`xmss-kat DIR` runs the statement's leanXMSS, compiled over Keccak-f[1600], on the crate's known
answer (`DIR` is this repository's `crates`, the known answer
`lean_xmss/tests/lean_xmss/known_answer.hex`): its verifier, public parameter and one-time signer.
The root is not rebuilt: that hashes all `2^32` one-time keys. The case prints its checks; the exit
code is the number of mismatches. leanSPHINCS's is `lean_sphincs`'s `sphincs-kat`.
-/

open HashSig

namespace XmssKat

/-- Keccak-f[1600] as a computation of the state monad: under `Id` the compiler duplicates the pure
bindings of the scheme's `do` blocks (each derivation recomputed at each use), so the
cases run the statement's definitions over `StateM Unit`, whose binds it keeps. -/
def keccak (state : Common.KeccakState) : StateM Unit Common.KeccakState :=
  pure (Common.keccakF1600 state)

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

/-! ## The case -/

/-- leanXMSS's known answer (`known_answer`, `tests/lean_xmss/scheme.rs`): the public key of the
seed `S_0[i] = 37 i + 11` and its signature of the message `m[i] = 7 i + 3`. The signature
verifies, and the public parameter, the randomizer and the chain values are the signer's. -/
def knownAnswer (path : System.FilePath) : IO Bool := do
  let lines := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  -- the constants from the file's length, so that the compiler does not evaluate the known answer
  -- as a closed term at start-up
  let (a, b) := if lines.length = 2 then (37, 7) else (0, 0)
  let secretKey : LeanXmss.SecretKey := ⟨Vector.ofFn fun i => UInt8.ofNat (a * i.val + 11)⟩
  let message : Message := ⟨Vector.ofFn fun i => UInt8.ofNat (b * i.val + 3)⟩
  let some publicKey := (hexBytes lines[0]!).bind LeanXmss.PublicKey.ofBytes?
    | IO.println "xmss known_answer: no public key"; return false
  let some signature := (hexBytes lines[1]!).bind LeanXmss.Signature.ofBytes?
    | IO.println "xmss known_answer: no signature"; return false
  let verifyOk := Xmss.verify publicKey message signature
  let fields := signature.fields
  let (parameter, signed) :=
    Xmss.oneTime secretKey publicKey.fields.root fields.leafIndex message
  let parameterOk := parameter == publicKey.fields.parameter
  let oneTimeOk :=
    signed == some (fields.randomizer, List.ofFn fields.chainValues)
  IO.println s!"xmss known_answer: verify {verifyOk}, public parameter {parameterOk}, one-time signature {oneTimeOk}"
  return verifyOk && parameterOk && oneTimeOk

end XmssKat

open XmssKat in
def main (args : List String) : IO UInt32 := do
  let some (dir : String) := args.head? | do
    IO.eprintln "usage: xmss-kat CRATES_DIR"
    return 2
  let hex := System.FilePath.mk dir / "lean_xmss" / "tests" / "lean_xmss" / "known_answer.hex"
  let mismatches : UInt32 := if ← knownAnswer hex then 0 else 1
  IO.println s!"{mismatches} mismatches"
  return mismatches
