import LeanVM.Prover.Fast.Prover
import Spec.Schemes.LeanPcsVerifier
import LeanVM.Cli.Common

-- The statement's leanPCS definitions that multiply in `E`, or call one that does, compiled with the fast forms.
fast_copy_modules Spec.Schemes.LeanPcsVerifier

/-!
# `lean-pcs-diff`: the statement's leanPCS verifier against the Rust's, compiled

`lake exe lean-pcs-diff <dir>` reads the openings the Rust makes (`scripts/export-lean-pcs-rust.sh`,
which documents the files) and checks, at the rate exponent 1:

* **plain**, `2^n` words for each `n` of `sizes.txt`: the claim is of `n` variables, and on every
  case of `cases.txt`, the Rust's opening and changes to its claim and to its proof, the verifier of
  version 1 (`LeanPcs.verify`) gives the Rust's verdict. The changes are another version, a number
  of variables outside the sizes, a claim or a proof of another length, a byte that the verifier
  reads from neither end, a root whose sixth word is not zero, and one byte changed at positions
  spread over the scalars and over the whole proof;
* **zero-knowledge layout**, 2^16 data words in a table of 2^18: `Zk.table` of the data and the
  masks the Rust drew is the table it committed (so `Zk.dataWord` is `zk::data_index`); `Zk.point`
  is `zk::point`; `Zk.hides` is `zk::hides` on each point of `hides.txt`; and the verifier accepts
  the Rust's claim and proof.

Then the statement (`statementWith`) of two claims, the plain one of the first size then the
zero-knowledge one, is the Rust's (`statement.bin`).

The last line counts the cases and the verdicts that differ from the Rust's. The exit code is `0`
when every check passes. Not a proof: evidence that the statement's verifier is the crate's.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Cli LeanPcs

namespace LeanPcsDiff

def readBytes (path : String) : IO (List UInt8) := do return (← IO.FS.readBinFile path).toList

def readWords (path : String) : IO (Array K) := do
  match wordsOfBytes (← IO.FS.readBinFile path) with
  | some ws => pure ws
  | none => throw (IO.userError s!"{path}: not whole words")

def readElements (path : String) : IO (Array E) := do
  match scalarsOfBytes (← IO.FS.readBinFile path) with
  | some xs => pure xs
  | none => throw (IO.userError s!"{path}: not whole elements")

/-- The vector of an array of the right size. -/
def vectorOf {α : Type} (n : Nat) (xs : Array α) (what : String) : IO (Vector α n) :=
  if h : xs.size = n then pure ⟨xs, h⟩
  else throw (IO.userError s!"{what}: {xs.size} entries, expected {n}")

/-- The verifier's verdict of the bytes, at rate 1/2. -/
def accepts (claim proof : List UInt8) : Bool :=
  Id.run (verifyBytesWith (M := Id) keccakF1600 1 claim proof)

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
claim or of the proof, separated by tabs. It gives the name, and whether the verifier of version 1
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

/-- Plain mode at `2^n` words: its cases, and how many have another verdict than the Rust's. -/
def plain (failures : IO.Ref Nat) (dir : String) (n : Nat) : IO (Nat × Nat) := do
  let claim ← readBytes (dir ++ "/claim.bin")
  let proof ← readBytes (dir ++ "/proof.bin")
  let name := s!"plain n = {n}:"
  report failures s!"{name} the claim is of n variables" (claim[1]? == some n.toUInt8)
  let lines := ((← IO.FS.readFile (dir ++ "/cases.txt")).splitOn "\n").filter (· != "")
  report failures s!"{name} cases.txt starts with the opening, accepted"
    ((lines.head?.map (·.splitOn "\t")) == some ["1", "the opening"])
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

/-- The zero-knowledge layout. -/
def zeroKnowledge (failures : IO.Ref Nat) (dir : String) : IO Unit := do
  let claim ← readBytes (dir ++ "/claim.bin")
  let proof ← readBytes (dir ++ "/proof.bin")
  let data ← vectorOf (2 ^ 16) (← readWords (dir ++ "/data.bin")) "data"
  let p ← vectorOf 16 (← readElements (dir ++ "/point.bin")) "point"
  let masks ← vectorOf (2 ^ (16 + 2)) (← readWords (dir ++ "/masks.bin")) "masks"
  -- the table
  let table ← readWords (dir ++ "/table.bin")
  let leanTable := Zk.table data masks
  report failures "zk: the table of the data and the masks is the Rust's" (leanTable.toArray == table)
  -- the point
  let tablePoint ← readElements (dir ++ "/table_point.bin")
  report failures "zk: Zk.point is zk::point" ((Zk.point p).toArray == tablePoint)
  -- hides
  let mut hidesPoints := 0
  for line in (← IO.FS.readFile (dir ++ "/hides.txt")).splitOn "\n" do
    if let [name, verdict] := line.splitOn " " then
      let q ← vectorOf 16 (← readElements (dir ++ "/" ++ name ++ ".bin")) name
      report failures s!"zk: Zk.hides is zk::hides on {name} ({verdict})" (Zk.hides q == (verdict == "1"))
      hidesPoints := hidesPoints + 1
  report failures "zk: hides.txt holds the five points" (hidesPoints == 5) s!"{hidesPoints} points"
  -- the opening
  report failures "zk: the Rust's opening is accepted" (accepts claim proof)

/-- The statement of the two claims, the plain one of size `n`, in Lean, against the Rust's. -/
def statement (failures : IO.Ref Nat) (dir : String) (n : Nat) : IO Unit := do
  let claims ← [dir ++ s!"/plain/{n}/claim.bin", dir ++ "/zk/claim.bin"].mapM readBytes
  let rust ← readBytes (dir ++ "/statement.bin")
  let lean := Id.run (statementWith (M := Id) keccakF1600 claims)
  report failures "statement: the two claims' statement is the Rust's" (lean == some rust)
  report failures "statement: so is it as its 40 bytes"
    ((LeanPcs.statement claims).map (·.toList) == some rust)
  report failures "statement: no claim has none" (Id.run (statementWith (M := Id) keccakF1600 [])).isNone
  report failures "statement: 17 claims have none"
    (Id.run (statementWith (M := Id) keccakF1600 (List.replicate 17 claims[0]!))).isNone

def main (args : List String) : IO UInt32 := do
  let [dir] := args | do IO.eprintln "usage: lean-pcs-diff <dir>"; return 2
  let failures ← IO.mkRef 0
  let lines := ((← IO.FS.readFile (dir ++ "/sizes.txt")).splitOn "\n").filter (· != "")
  let sizes := lines.filterMap String.toNat?
  let first :: _ := sizes | do IO.eprintln "sizes.txt names no size"; return 1
  report failures "sizes.txt holds sizes alone" (sizes.length == lines.length)
  let mut cases := 0
  let mut differ := 0
  for n in sizes do
    let (count, different) ← withTime s!"plain n = {n}" (plain failures (dir ++ s!"/plain/{n}") n)
    cases := cases + count
    differ := differ + different
  withTime "zero-knowledge" (zeroKnowledge failures (dir ++ "/zk"))
  withTime "statement" (statement failures dir first)
  IO.println s!"{cases} cases against the Rust's verdicts, {differ} differ"
  return if (← failures.get) = 0 then 0 else 1

end LeanPcsDiff

def main (args : List String) : IO UInt32 := LeanPcsDiff.main args
