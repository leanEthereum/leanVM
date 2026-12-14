import NativeRustc.Sphincs.Verify
import Fast.Keccak
import Fast.Copy

-- The statement's definitions the check runs, compiled with the fast Keccak (`Proofs/fast`).
fast_copy_modules Spec

/-!
# End-to-end KAT check of `Sphincs.verifyWithKeccak` on bytes

Evaluates the expression of the `SphincsAsm.Statement` theorems' return value:
```
Sphincs.verifyWithKeccak ⟨pk⟩ ⟨msg⟩ ⟨sig⟩
```
and cross-checks it against `NativeRustc.Sphincs.sphincsVerifyBytes pk msg sig` (which
`NativeRustc.Sphincs.sphincsVerifyBytes_eq_verifyWithKeccak` proves equal) on the vectors of
`crates/lean_sphincs`'s own tests: `tests/lean_sphincs/known_answer.hex`, the signature of the
message `m[i] = 7 i + 3`, and `known_answer_rejects.hex`, one tampered case per line (a name, then a
public key, a message and a signature in hex).
-/

namespace CheckSphincsBytesKat

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

partial def hexBytes (s : String) : Option (List UInt8) :=
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | a :: b :: rest => do
        let hi ← hexDigit a
        let lo ← hexDigit b
        return UInt8.ofNat (16 * hi + lo) :: (← go rest)
    | [_] => none
  go s.toList

/-- `Sphincs.verifyWithKeccak` of a 36-byte key, a 36-byte message and a 5646-byte signature. -/
def statementVerify (pk msg sig : List UInt8) : Option Bool :=
  if hpk : pk.toArray.size = 36 then
    if hmsg : msg.toArray.size = 36 then
      if hsig : sig.toArray.size = _root_.Sphincs.signatureByteCount then
        some (_root_.Sphincs.verifyWithKeccak ⟨⟨pk.toArray, hpk⟩⟩ ⟨⟨msg.toArray, hmsg⟩⟩
          ⟨⟨sig.toArray, hsig⟩⟩)
      else none
    else none
  else none

def checkVector (label : String) (pk msg sig : List UInt8) (expected : Bool) : IO Bool := do
  let some gotSpec := statementVerify pk msg sig
    | do IO.eprintln s!"{label}: not a 36-byte key, a 36-byte message and a 5646-byte signature"
         return false
  let gotModel := NativeRustc.Sphincs.sphincsVerifyBytes pk msg sig
  let ok := gotSpec == expected && gotModel == expected
  IO.println s!"{label}: spec={gotSpec} model={gotModel} expected={expected} ({if ok then "ok" else "MISMATCH"})"
  return ok

/-- The vectors: the known answer and the cases of `known_answer_rejects.hex`. A change to either
file changes these counts. -/
def expectedValid : Nat := 1

def expectedRejects : Nat := 21

end CheckSphincsBytesKat

open CheckSphincsBytesKat in
def main (args : List String) : IO UInt32 := do
  let cratesDir : System.FilePath := match args with
    | [dir] => dir
    | _ => "../../../crates"
  let vectorDir := cratesDir / "lean_sphincs" / "tests" / "lean_sphincs"
  let knownAnswerFile := vectorDir / "known_answer.hex"
  let rejectsFile := vectorDir / "known_answer_rejects.hex"
  for f in [knownAnswerFile, rejectsFile] do
    unless ← f.pathExists do
      IO.eprintln s!"missing vector file: {f}"
      return 2
  let mut mismatches : UInt32 := 0
  let kaLines := (← IO.FS.readFile knownAnswerFile).splitOn "\n" |>.filter (· ≠ "")
  if kaLines.length != 2 then
    IO.eprintln s!"expected 2 hex lines in {knownAnswerFile}, got {kaLines.length}"
    return 2
  let some pk := hexBytes kaLines[0]! | do IO.eprintln "bad known_answer pk"; return 2
  let some sig := hexBytes kaLines[1]! | do IO.eprintln "bad known_answer sig"; return 2
  let msg : List UInt8 := (List.range 36).map fun i => UInt8.ofNat (7 * i + 3)
  let mut valid : Nat := 0
  if ← checkVector "known_answer.hex" pk msg sig true then valid := valid + 1
  else mismatches := mismatches + 1
  let mut rejected : Nat := 0
  for line in (← IO.FS.readFile rejectsFile).splitOn "\n" |>.filter (· ≠ "") do
    match line.splitOn " " with
    | [name, pkHex, msgHex, sigHex] =>
      let some pk := hexBytes pkHex | do IO.eprintln s!"bad public key in {name}"; return 2
      let some msg := hexBytes msgHex | do IO.eprintln s!"bad message in {name}"; return 2
      let some sig := hexBytes sigHex | do IO.eprintln s!"bad signature in {name}"; return 2
      if ← checkVector name pk msg sig false then rejected := rejected + 1
      else mismatches := mismatches + 1
    | _ =>
      IO.eprintln s!"malformed line in {rejectsFile}"
      return 2
  IO.println s!"summary: {valid} valid and {rejected} invalid vectors agree, {mismatches} mismatches"
  if valid != expectedValid || rejected != expectedRejects || mismatches != 0 then return 1
  return 0
