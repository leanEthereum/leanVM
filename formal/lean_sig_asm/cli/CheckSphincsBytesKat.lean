module

import NativeRustc.Sphincs.Verify

/-!
# End-to-end KAT check of `Sphincs.verifyWithKeccak` on bytes

Evaluates the expression of the `SphincsAsm.Statement` theorems' return value:
```
Sphincs.verifyWithKeccak ⟨pk⟩ ⟨msg⟩ ⟨sig⟩
```
and cross-checks it against `NativeRustc.Sphincs.sphincsVerifyBytes pk msg sig` across every
fixed-size (`32 B pk, 32 B msg, 7740 B sig`) EthLib `lean_sphincs` verification vector and
`crates/lean_sphincs/tests/lean_sphincs/known_answer.hex`.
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

def field (lines : List String) (key : String) : Option String :=
  lines.findSome? fun line =>
    let line := line.trimAsciiStart.toString
    if line.startsWith (key ++ ":") then
      some ((((line.drop (key.length + 1)).trimAscii.toString).replace "'" "").replace "\"" "")
    else none

/-- `Sphincs.verifyWithKeccak` of a 32-byte key, a 32-byte message and a 7740-byte signature. -/
def statementVerify (pk msg sig : List UInt8) : Option Bool :=
  if hpk : pk.toArray.size = 32 then
    if hmsg : msg.toArray.size = 32 then
      if hsig : sig.toArray.size = _root_.Sphincs.signatureByteCount then
        some (_root_.Sphincs.verifyWithKeccak ⟨⟨pk.toArray, hpk⟩⟩ ⟨⟨msg.toArray, hmsg⟩⟩
          ⟨⟨sig.toArray, hsig⟩⟩)
      else none
    else none
  else none

def checkVector (label : String) (pk msg sig : List UInt8) (expected : Bool) : IO Bool := do
  let some gotSpec := statementVerify pk msg sig
    | do IO.eprintln s!"{label}: not a 32-byte key, a 32-byte message and a 7740-byte signature"
         return false
  let gotModel := NativeRustc.Sphincs.sphincsVerifyBytes pk msg sig
  let ok := gotSpec == expected && gotModel == expected
  IO.println s!"{label}: spec={gotSpec} model={gotModel} expected={expected} ({if ok then "ok" else "MISMATCH"})"
  return ok

/-- The fixed-size vectors: the 22 of the vendored EthLib set (`ethlib/COMMIT`, pinned by
`ethlib/SHA256SUMS`) and `known_answer.hex`. A re-vendor that changes the set changes this count. -/
def expectedVectors : Nat := 23

end CheckSphincsBytesKat

open CheckSphincsBytesKat in
public def main (args : List String) : IO UInt32 := do
  let cratesDir : System.FilePath := match args with
    | [dir] => dir
    | _ => "../../crates"
  let verifyDir := cratesDir / "lean_sphincs" / "tests" / "lean_sphincs" / "ethlib" / "verify"
  let knownAnswerFile := cratesDir / "lean_sphincs" / "tests" / "lean_sphincs" / "known_answer.hex"
  unless ← verifyDir.isDir do
    IO.eprintln s!"missing ethlib verify dir: {verifyDir}"
    return 2
  let mut checked : Nat := 0
  let mut skippedNonCanonicalLen : Nat := 0
  let mut validPassed : Nat := 0
  let mut invalidPassed : Nat := 0
  let mut mismatches : UInt32 := 0
  let entries := ((← verifyDir.readDir).map (·.path)).qsort (·.toString < ·.toString)
  for entry in entries do
    if !(← entry.isDir) then continue
    let file := entry / "data.yaml"
    let name := entry.fileName.getD entry.toString
    unless ← file.pathExists do
      IO.eprintln s!"missing data.yaml in ethlib vector dir: {entry}"
      return 2
    let lines := (← IO.FS.readFile file).splitOn "\n"
    let some pk := (field lines "public_key").bind hexBytes
      | do IO.eprintln s!"malformed or missing public_key in {file}"; return 2
    let some msg := (field lines "message").bind hexBytes
      | do IO.eprintln s!"malformed or missing message in {file}"; return 2
    let some sig := (field lines "signature").bind hexBytes
      | do IO.eprintln s!"malformed or missing signature in {file}"; return 2
    let some outStr := field lines "output"
      | do IO.eprintln s!"missing output field in {file}"; return 2
    if pk.length != 32 || msg.length != 32 || sig.length != 7740 then
      if outStr == "true" then
        IO.eprintln s!"non-canonical-length vector unexpectedly marked valid: {name}"
        return 2
      skippedNonCanonicalLen := skippedNonCanonicalLen + 1
      continue
    let expected ← match outStr with
      | "true" => pure true
      | "false" => pure false
      | other =>
        IO.eprintln s!"unexpected output value '{other}' in {file}"
        return 2
    checked := checked + 1
    if ← checkVector name pk msg sig expected then
      if expected then validPassed := validPassed + 1 else invalidPassed := invalidPassed + 1
    else
      mismatches := mismatches + 1
  unless ← knownAnswerFile.pathExists do
    IO.eprintln s!"missing known_answer.hex: {knownAnswerFile}"
    return 2
  let kaLines := (← IO.FS.readFile knownAnswerFile).splitOn "\n" |>.filter (· ≠ "")
  if kaLines.length < 2 then
    IO.eprintln s!"expected at least 2 hex lines in {knownAnswerFile}, got {kaLines.length}"
    return 2
  let some pk := hexBytes kaLines[0]! | do IO.eprintln "bad known_answer pk"; return 2
  let some sig := hexBytes kaLines[1]! | do IO.eprintln "bad known_answer sig"; return 2
  if pk.length != 32 || sig.length != 7740 then
    IO.eprintln s!"unexpected known_answer lengths: pk={pk.length}, sig={sig.length}"
    return 2
  let msg : List UInt8 := (List.range 32).map fun i => UInt8.ofNat (7 * i + 3)
  checked := checked + 1
  if ← checkVector "known_answer.hex" pk msg sig true then
    validPassed := validPassed + 1
  else
    mismatches := mismatches + 1
  IO.println s!"summary: {checked} fixed-size vectors checked ({validPassed} valid, {invalidPassed} invalid, {skippedNonCanonicalLen} non-canonical-length invalid skipped), {mismatches} mismatches"
  if checked != expectedVectors then
    IO.eprintln s!"expected {expectedVectors} fixed-size vectors, checked {checked}"
    return 1
  if validPassed == 0 || invalidPassed == 0 || mismatches != 0 then return 1
  return 0
