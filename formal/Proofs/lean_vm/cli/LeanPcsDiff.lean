import LeanVM.Prover.Fast.Verifier
import Spec.Schemes.LeanPcsVerifier

-- The statement's leanPCS definitions that multiply in `E`, or call one that does, compiled with the fast forms.
fast_copy_modules Spec.Schemes.LeanPcsVerifier

/-!
# `lean-pcs-diff`: the statement's leanPCS verifier against the Rust's, compiled

`lake exe lean-pcs-diff <dir>` reads the opening proofs the Rust makes
(`scripts/export-lean-pcs-rust.sh`, which documents the files) and checks, for `2^n` words at each
`n` of `sizes.txt`, that the claim is of `n` variables, and that on every case of `cases.txt`, the
Rust's opening proof and changes to its claim and to its proof, at least one rejected,
`LeanPcs.verify` gives the Rust's verdict. The changes are another version, a number of variables
outside the sizes, a claim or a proof of another length, a byte that the verifier reads from neither
end, a root whose sixth word is not zero, and one byte changed at positions spread over the scalars
and over the whole proof.

Then the statement (`statementWith`) of the claims of the first two sizes, or of the only one, is
the Rust's (`statement.bin`), and so are those of 6 and of 16 copies of the first claim
(`statement6.bin`, `statement16.bin`): the hashes of six claims end on a block of the hash, so
their count is alone in the last block, and 16 are the most.

The last line counts the cases and the verdicts that differ from the Rust's. The exit code is `0`
when every check passes. Not a proof: evidence that the statement's verifier is the crate's.
-/

open LeanVM.Semantics LeanPcs

namespace LeanPcsDiff

def readBytes (path : String) : IO (List UInt8) := do return (← IO.FS.readBinFile path).toList

/-- Report a check; `ok` is its verdict. -/
def report (failures : IO.Ref Nat) (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  IO.println s!"{if ok then "ok  " else "FAIL"} {name}{if ok then "" else ": " ++ detail}"
  unless ok do failures.modify (· + 1)

def withTime {α : Type} (name : String) (x : IO α) : IO α := do
  let start ← IO.monoMsNow
  let r ← x
  IO.println s!"    {name}: {((← IO.monoMsNow) - start).toFloat / 1000} s"
  pure r

/-- An edit of a case, on the bytes of a claim or of a proof: `xor <offset> <mask>`, `cut <count>`
bytes from the end, `append <count>` zero bytes, or `insert <offset>` of a zero byte. -/
def edit (bytes : List UInt8) : List String → Option (List UInt8)
  | ["xor", offset, mask] => do
    let (i, mask) := (← offset.toNat?, ← mask.toNat?)
    guard (i < bytes.length)
    pure (bytes.modify i (· ^^^ mask.toUInt8))
  | ["cut", count] => do
    let count ← count.toNat?
    guard (count ≤ bytes.length)
    pure (bytes.take (bytes.length - count))
  | ["append", count] => count.toNat?.map fun count ↦ bytes ++ List.replicate count 0
  | ["insert", offset] => offset.toNat?.map fun i ↦ bytes.take i ++ 0 :: bytes.drop i
  | _ => none

/-- A case, a line of `cases.txt`: the Rust's verdict, the case's name and its edits, each of the
claim or of the proof, separated by tabs. It gives the name, and whether `LeanPcs.verify`
has the Rust's verdict on the edited bytes; `none` for a line that is no case. -/
def runCase (claim proof : List UInt8) (line : String) : Option (String × Bool) :=
  match line.splitOn "\t" with
  | verdict :: name :: edits => do
    guard (verdict == "0" || verdict == "1")
    let (claim, proof) ← edits.foldlM (init := (claim, proof)) fun (claim, proof) text ↦
      match text.splitOn " " with
      | "claim" :: text => (edit claim text).map (·, proof)
      | "proof" :: text => (edit proof text).map (claim, ·)
      | _ => none
    pure (name, LeanPcs.verify claim proof == (verdict == "1"))
  | _ => none

/-- The cases the verifier runs on at once, each on a thread of its own. -/
def jobs : Nat := 8

/-- The opening proofs of `2^n` words: their cases, and how many have another verdict than the
Rust's. -/
def openings (failures : IO.Ref Nat) (dir : String) (n : Nat) : IO (Nat × Nat) := do
  let claim ← readBytes (dir ++ "/claim.bin")
  let proof ← readBytes (dir ++ "/proof.bin")
  let name := s!"n = {n}:"
  report failures s!"{name} the claim is of n variables" (claim[1]? == some n.toUInt8)
  let lines := ((← IO.FS.readFile (dir ++ "/cases.txt")).splitOn "\n").filter (· != "")
  report failures s!"{name} cases.txt starts with the opening proof, accepted, and has a rejected case"
    ((lines.head?.map (·.splitOn "\t")) == some ["1", "the opening proof"] && lines.any (·.startsWith "0\t"))
  -- consecutive cases of one name are one line of the report
  let mut differ := 0
  let mut group : Option (String × Nat × List String) := none
  let mut rest := lines ++ [""]
  while !rest.isEmpty do
    let batch := (rest.take jobs).map fun line ↦ (line, Task.spawn fun _ ↦ runCase claim proof line)
    rest := rest.drop jobs
    for (line, task) in batch do
      let result := task.get
      if let some (current, count, different) := group then
        if result.map (·.1) != some current then
          report failures s!"{name} {current}: the Rust's verdict{if count == 1 then "" else s!", {count} cases"}"
            different.isEmpty ("; ".intercalate different.reverse)
          differ := differ + different.length
          group := none
      match result, group with
      | some (current, same), some (_, count, different) =>
        group := some (current, count + 1, if same then different else line :: different)
      | some (current, same), none => group := some (current, 1, if same then [] else [line])
      | none, _ =>
        if line != "" then
          report failures s!"{name} a line of cases.txt is a case" false line
          differ := differ + 1
  return (lines.length, differ)

/-- The statements of the claims of the sizes `ns`, and of 6 and 16 copies of the first, in Lean,
against the Rust's. -/
def statement (failures : IO.Ref Nat) (dir : String) (ns : List Nat) : IO Unit := do
  let claims ← ns.mapM fun n ↦ readBytes (dir ++ s!"/{n}/claim.bin")
  let rust ← readBytes (dir ++ "/statement.bin")
  let lean := Id.run (statementWith (M := Id) keccakF1600 claims)
  report failures "statement: the claims' statement is the Rust's" (lean == some rust)
  report failures "statement: so is it as its 40 bytes"
    ((LeanPcs.statement claims).map (·.toList) == some rust)
  for count in [6, 16] do
    let rust ← readBytes (dir ++ s!"/statement{count}.bin")
    let lean := Id.run (statementWith (M := Id) keccakF1600 (List.replicate count claims[0]!))
    report failures s!"statement: {count} copies of the first claim have the Rust's" (lean == some rust)
  report failures "statement: no claim has none" (Id.run (statementWith (M := Id) keccakF1600 [])).isNone
  report failures "statement: 17 claims have none"
    (Id.run (statementWith (M := Id) keccakF1600 (List.replicate 17 claims[0]!))).isNone

def main (args : List String) : IO UInt32 := do
  let [dir] := args | do IO.eprintln "usage: lean-pcs-diff <dir>"; return 2
  let failures ← IO.mkRef 0
  let lines := ((← IO.FS.readFile (dir ++ "/sizes.txt")).splitOn "\n").filter (· != "")
  let sizes := lines.filterMap String.toNat?
  if sizes.isEmpty then
    IO.eprintln "sizes.txt names no size"
    return 1
  report failures "sizes.txt holds sizes alone" (sizes.length == lines.length)
  let mut cases := 0
  let mut differ := 0
  for n in sizes do
    let (count, different) ← withTime s!"n = {n}" (openings failures (dir ++ s!"/{n}") n)
    cases := cases + count
    differ := differ + different
  withTime "statement" (statement failures dir (sizes.take 2))
  IO.println s!"{cases} cases against the Rust's verdicts, {differ} differ"
  return if (← failures.get) = 0 then 0 else 1

end LeanPcsDiff

def main (args : List String) : IO UInt32 := LeanPcsDiff.main args
