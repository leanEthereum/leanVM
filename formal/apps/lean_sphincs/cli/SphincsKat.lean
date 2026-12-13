module

public import Sphincs.Statement.LeanSphincs

@[expose] public section

/-!
# The crate's known answer against the statement's leanSPHINCS

`sphincs-kat DIR HEX` runs the statement's key generation, signer and verifier, compiled over
Keccak-f[1600], on leanSPHINCS's known answer (`DIR` is this repository's `crates`, `HEX` the known
answer `crates/lean_sphincs/tests/lean_sphincs/known_answer.hex`): the bytes must match. The case
prints its checks; the exit code is the number of mismatches. leanXMSS's is `lean_xmss`'s
`xmss-kat`.
-/

open HashSig

namespace SphincsKat

/-- Keccak-f[1600] as a computation of the state monad: under `Id` the compiler duplicates the pure
bindings of the scheme's `do` blocks (each derivation recomputed at each use), so the
cases run the statement's definitions over `StateM Unit`, whose binds it keeps. -/
def keccak (state : Common.KeccakState) : StateM Unit Common.KeccakState :=
  pure (Common.keccakF1600 state)

/-! ## Bytes -/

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

/-! ## The case -/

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

end SphincsKat

open SphincsKat in
def main (args : List String) : IO UInt32 := do
  let some (hex : String) := args[1]? | do
    IO.eprintln "usage: sphincs-kat CRATES_DIR KNOWN_ANSWER_HEX"
    return 2
  let mismatches : UInt32 := if ← knownAnswer (System.FilePath.mk hex) then 0 else 1
  IO.println s!"{mismatches} mismatches"
  return mismatches
