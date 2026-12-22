import LeanVM.Prover.Fast.Prover
import Spec.Schemes.LeanPcsVerifier
import LeanVM.Cli.Common

-- The statement's leanPCS definitions that multiply in `E`, or call one that does, compiled with the fast forms.
fast_copy_modules Spec.Schemes.LeanPcsVerifier

/-!
# `lean-pcs-diff`: the statement's leanPCS verifier against the Rust's, compiled

`lake exe lean-pcs-diff <dir>` reads the openings the Rust makes (`scripts/export-lean-pcs-rust.sh`,
which documents the files) and checks, at the rate exponent 1:

* **plain**, `2^n` words for each `n` of `sizes.txt`: the claim is of `n` variables, and the
  verifier (`verifyBytesWith`) accepts the Rust's claim and proof and rejects each of a proof with a
  byte changed and the claim with its value changed;
* **zero-knowledge layout**, 2^16 data words in a table of 2^18: `Zk.table` of the data and the
  masks the Rust drew is the table it committed (so `Zk.dataWord` is `zk::data_index`); `Zk.point`
  is `zk::point`; `Zk.hides` is `zk::hides` on each point of `hides.txt`; and the verifier accepts
  the Rust's claim and proof.

Then the statement (`statementWith`) of two claims, the plain one of the first size then the
zero-knowledge one, is the Rust's (`statement.bin`).

The exit code is `0` when every check passes. Not a proof: evidence that the statement's verifier is
the crate's.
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

def flipAt (bytes : List UInt8) (i : Nat) : List UInt8 :=
  bytes.mapIdx fun j b ↦ if j = i then b ^^^ 1 else b

/-- Plain mode at `2^n` words. -/
def plain (failures : IO.Ref Nat) (dir : String) (n : Nat) : IO Unit := do
  let claim ← readBytes (dir ++ "/claim.bin")
  let proof ← readBytes (dir ++ "/proof.bin")
  let name := s!"plain n = {n}:"
  report failures s!"{name} the claim is of n variables" (claim[1]? == some n.toUInt8)
  report failures s!"{name} the Rust's opening is accepted" (accepts claim proof)
  report failures s!"{name} the verifier of version 1 accepts it" (LeanPcs.verify claim proof)
  let last := claim.length - 1
  report failures s!"{name} a changed value is rejected" (!accepts (flipAt claim last) proof)
  for i in [0, proof.length / 2, proof.length - 1] do
    report failures s!"{name} proof byte {i} changed is rejected" (!accepts claim (flipAt proof i))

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
  for n in sizes do
    withTime s!"plain n = {n}" (plain failures (dir ++ s!"/plain/{n}") n)
  withTime "zero-knowledge" (zeroKnowledge failures (dir ++ "/zk"))
  withTime "statement" (statement failures dir first)
  return if (← failures.get) = 0 then 0 else 1

end LeanPcsDiff

def main (args : List String) : IO UInt32 := LeanPcsDiff.main args
