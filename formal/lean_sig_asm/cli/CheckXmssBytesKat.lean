module

import NativeRustc.Xmss.Verify

/-!
# End-to-end KAT check of `LeanXmss.verifyWithKeccak` on bytes

Evaluates the expression of the end theorems' return value:
```
LeanXmss.verifyWithKeccak ⟨pk⟩ e ⟨msg⟩ ⟨sig⟩
```
and cross-checks it against `NativeRustc.Xmss.xmssVerifyBytes pk msg sig e` on
`crates/lean_xmss/tests/lean_xmss/known_answer.hex` (valid, at the leaf index `knownLeafIndex`,
which the file does not hold), every line of `known_answer_rejects.hex` (each rejected, a line
being a name, a leaf index, the key, the message and the signature), and the known answer with one
byte or the leaf index changed at each place of `derivedRejects` (each rejected).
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

/-- The known answer's leaf index, which `known_answer.hex` does not hold. -/
def knownLeafIndex : UInt32 := 0xA5C37E19

/-- `LeanXmss.verifyWithKeccak` of a 40-byte key, a leaf index, a 40-byte message and a 2260-byte
signature. -/
def statementVerify (pk msg sig : List UInt8) (e : UInt32) : Option Bool :=
  if hpk : pk.toArray.size = 40 then
    if hmsg : msg.toArray.size = 40 then
      if hsig : sig.toArray.size = LeanXmss.signatureByteCount then
        some (LeanXmss.verifyWithKeccak ⟨⟨pk.toArray, hpk⟩⟩ ⟨e.toNat, e.toNat_lt⟩
          ⟨⟨msg.toArray, hmsg⟩⟩ ⟨⟨sig.toArray, hsig⟩⟩)
      else none
    else none
  else none

def checkVector (label : String) (pk msg sig : List UInt8) (e : UInt32) (expected : Bool) :
    IO Bool := do
  let some gotSpec := statementVerify pk msg sig e
    | do IO.eprintln s!"{label}: not a 40-byte key, a 40-byte message and a 2260-byte signature"
         return false
  let gotModel := NativeRustc.Xmss.xmssVerifyBytes pk msg sig e
  let ok := gotSpec == expected && gotModel == expected
  IO.println s!"{label}: spec={gotSpec} model={gotModel} expected={expected} ({if ok then "ok" else "MISMATCH"})"
  return ok

/-- A part of a verification's input. -/
inductive Part where
  | pk
  | msg
  | sig
  | leaf

/-- Reject cases that the crate's file does not hold: the known answer with the byte at `offset` of
`part` XORed with `mask` (the leaf index's byte `offset`, little-endian, for `.leaf`). The crate's cases change the lowest bit of the first byte of each field
(the last byte, for the last chain value and the last path node); these change the highest bit of
the bytes at the other end of each field and of fields in the middle. A signature is the
randomizer (20), 80 chain values (20 each, from byte 20) and 32 path nodes (20 each, from byte
1620); a public key is the root (20) and the public parameter (20). -/
def derivedRejects : List (String × Part × Nat × UInt8) := [
  ("leaf_index_last_byte", .leaf, 3, 0x80),
  ("randomizer_last_byte", .sig, 19, 0x80),
  ("first_chain_value_last_byte", .sig, 20 + 19, 0x80),
  ("middle_chain_value", .sig, 20 + 40 * 20, 0x80),
  ("last_chain_value_first_byte", .sig, 20 + 79 * 20, 0x80),
  ("first_path_node_last_byte", .sig, 1620 + 19, 0x80),
  ("middle_path_node", .sig, 1620 + 16 * 20, 0x80),
  ("last_path_node_first_byte", .sig, 1620 + 31 * 20, 0x80),
  ("root_last_byte", .pk, 19, 0x80),
  ("public_param_last_byte", .pk, 39, 0x80),
  ("message_last_byte", .msg, 39, 0x80)]

/-- `bytes` with the byte at `offset` XORed with `mask`. -/
def flipAt (bytes : List UInt8) (offset : Nat) (mask : UInt8) : List UInt8 :=
  bytes.set offset (bytes.getD offset 0 ^^^ mask)

/-- The crate's reject cases, the lines of `known_answer_rejects.hex`. -/
def expectedFileRejects : Nat := 11

/-- The vectors: `known_answer.hex`, the 11 lines of `known_answer_rejects.hex` and the 11 cases of
`derivedRejects`. A change to either file or to the list that changes the count changes this. -/
def expectedVectors : Nat := 1 + expectedFileRejects + derivedRejects.length

/-- `e` with byte `offset` (little-endian) XORed with `mask`. -/
def flipLeaf (e : UInt32) (offset : Nat) (mask : UInt8) : UInt32 :=
  e ^^^ (mask.toUInt32 <<< (8 * offset).toUInt32)

/-- The reason the input lengths are not 40, 40 and 2260, if they are not. -/
def badLengths (pk msg sig : List UInt8) : Option String :=
  if pk.length != 40 || msg.length != 40 || sig.length != 2260 then
    some s!"pk={pk.length}, msg={msg.length}, sig={sig.length}"
  else none

end CheckXmssBytesKat

open CheckXmssBytesKat in
public def main (args : List String) : IO UInt32 := do
  let cratesDir : System.FilePath := match args with
    | [dir] => dir
    | _ => "../../crates"
  let dir := cratesDir / "lean_xmss" / "tests" / "lean_xmss"
  let knownAnswerFile := dir / "known_answer.hex"
  let rejectsFile := dir / "known_answer_rejects.hex"
  for file in [knownAnswerFile, rejectsFile] do
    unless ← file.pathExists do
      IO.eprintln s!"missing {file}"
      return 2
  let mut checked : Nat := 0
  let mut validPassed : Nat := 0
  let mut invalidPassed : Nat := 0
  let mut mismatches : Nat := 0
  let kaLines := (← IO.FS.readFile knownAnswerFile).splitOn "\n" |>.filter (· ≠ "")
  if kaLines.length < 2 then
    IO.eprintln s!"expected at least 2 hex lines in {knownAnswerFile}, got {kaLines.length}"
    return 2
  let some pk := hexBytes kaLines[0]! | do IO.eprintln "malformed known_answer pk"; return 2
  let some sig := hexBytes kaLines[1]! | do IO.eprintln "malformed known_answer sig"; return 2
  let msg : List UInt8 := (List.range 40).map fun i => UInt8.ofNat (7 * i + 3)
  if let some reason := badLengths pk msg sig then
    IO.eprintln s!"unexpected known_answer lengths: {reason}"
    return 2
  checked := checked + 1
  if ← checkVector "known_answer" pk msg sig knownLeafIndex true then
    validPassed := validPassed + 1
  else
    mismatches := mismatches + 1
  let rejectLines := (← IO.FS.readFile rejectsFile).splitOn "\n" |>.filter (· ≠ "")
  for line in rejectLines do
    let some (name, e, pk, msg, sig) := (match line.splitOn " " with
      | [name, e, pk, msg, sig] => do
          return (name, UInt32.ofNat (← e.toNat?), ← hexBytes pk, ← hexBytes msg, ← hexBytes sig)
      | _ => none)
      | do IO.eprintln s!"malformed line in {rejectsFile}: {line.take 40}"; return 2
    if let some reason := badLengths pk msg sig then
      IO.eprintln s!"unexpected lengths in reject {name}: {reason}"
      return 2
    checked := checked + 1
    if ← checkVector name pk msg sig e false then
      invalidPassed := invalidPassed + 1
    else
      mismatches := mismatches + 1
  if rejectLines.length != expectedFileRejects then
    IO.eprintln s!"expected {expectedFileRejects} lines in {rejectsFile}, got {rejectLines.length}"
    return 2
  for (name, part, offset, mask) in derivedRejects do
    let (pk', msg', sig', e') := match part with
      | .pk => (flipAt pk offset mask, msg, sig, knownLeafIndex)
      | .msg => (pk, flipAt msg offset mask, sig, knownLeafIndex)
      | .sig => (pk, msg, flipAt sig offset mask, knownLeafIndex)
      | .leaf => (pk, msg, sig, flipLeaf knownLeafIndex offset mask)
    if (pk', msg', sig', e') == (pk, msg, sig, knownLeafIndex) then
      IO.eprintln s!"derived reject {name} does not change the known answer"
      return 2
    checked := checked + 1
    if ← checkVector name pk' msg' sig' e' false then
      invalidPassed := invalidPassed + 1
    else
      mismatches := mismatches + 1
  IO.println s!"summary: {checked} fixed-size vectors checked ({validPassed} valid, {invalidPassed} invalid), {mismatches} mismatches"
  if checked != expectedVectors || validPassed != 1 || invalidPassed + 1 != expectedVectors || mismatches != 0 then
    return 1
  return 0
