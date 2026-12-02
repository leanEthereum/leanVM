module

import Native.Xmss.Layout
import NativeRustc.Xmss.Verify

/-!
# End-to-end KAT check of `decodePk`/`decodeMsg`/`decodeSig` with `LeanXmss.verifyWithKeccak`

Evaluates the expression of `NativeRustc{X64,Arm}.XmssVerifier.verify_correct`,
```
LeanXmss.verifyWithKeccak (decodePk pk) (decodeMsg msg) (decodeSig sig)
```
and the byte model `NativeRustc.Xmss.xmssVerifyBytes pk msg sig`, on every fixed-size
(`32 B pk, 32 B msg, 2404 B sig`) EthLib `lean_xmss` verification vector, against the vector's
expected verdict. The vectors of another size are the crate's to reject before `verify` and are
skipped here: the end theorems speak of fixed-size inputs only.
-/

namespace CheckXmssBytesKat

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

def checkVector (label : String) (pk msg sig : List UInt8) (expected : Bool) : IO Bool := do
  let gotSpec := LeanXmss.verifyWithKeccak
    (Native.XmssVerifier.decodePk pk)
    (Native.XmssVerifier.decodeMsg msg)
    (Native.XmssVerifier.decodeSig sig)
  let gotModel := NativeRustc.Xmss.xmssVerifyBytes pk msg sig
  let ok := gotSpec == expected && gotModel == expected
  IO.println s!"{label}: spec={gotSpec} model={gotModel} expected={expected} ({if ok then "ok" else "MISMATCH"})"
  return ok

end CheckXmssBytesKat

open CheckXmssBytesKat in
public def main (args : List String) : IO UInt32 := do
  let cratesDir : System.FilePath := match args with
    | [dir] => dir
    | _ => "../../crates"
  let verifyDir := cratesDir / "lean_xmss" / "tests" / "lean_xmss" / "ethlib" / "verify"
  unless ← verifyDir.isDir do
    IO.eprintln s!"missing ethlib verify dir: {verifyDir}"
    return 2
  let mut checked : Nat := 0
  let mut validPassed : Nat := 0
  let mut invalidPassed : Nat := 0
  let mut mismatches : UInt32 := 0
  let entries := ((← verifyDir.readDir).map (·.path)).qsort (·.toString < ·.toString)
  for entry in entries do
    let file := entry / "data.yaml"
    unless ← file.pathExists do continue
    let name := entry.fileName.getD entry.toString
    let lines := (← IO.FS.readFile file).splitOn "\n"
    let some pk := (field lines "public_key").bind hexBytes | continue
    let some msg := (field lines "message").bind hexBytes | continue
    let some sig := (field lines "signature").bind hexBytes | continue
    let some outStr := field lines "output" | continue
    if pk.length != 32 || msg.length != 32 || sig.length != 2404 then
      continue
    let expected := outStr == "true"
    checked := checked + 1
    if ← checkVector name pk msg sig expected then
      if expected then validPassed := validPassed + 1 else invalidPassed := invalidPassed + 1
    else
      mismatches := mismatches + 1
  IO.println s!"summary: {checked} fixed-size vectors checked ({validPassed} valid, {invalidPassed} invalid), {mismatches} mismatches"
  if checked == 0 || validPassed == 0 || mismatches != 0 then return 1
  return 0
