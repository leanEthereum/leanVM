import LeanVM.Prover.Fast.Prover
import Spec.Schemes.LeanPcsProver
import LeanVM.Cli.Common

-- The statement's leanPCS definitions that multiply in `E`, or call one that does, compiled with the fast forms.
fast_copy_modules Spec.Schemes.LeanPcsVerifier Spec.Schemes.LeanPcsProver

/-!
# `lean-pcs-diff`: the statement's leanPCS against the Rust's, compiled

`lake exe lean-pcs-diff <dir>` reads the openings the Rust makes (`scripts/export-lean-pcs-rust.sh`,
which documents the files) and checks, at 2^16 words at the rate exponent 1:

* **plain**: the verifier (`verifyBytesWith`) accepts the Rust's claim and proof and rejects each of
  a proof with a byte changed and the claim with its value changed; the honest prover (`commit`
  then `prove`) gives the Rust's claim (its commitment, point and value) and proof, byte for byte;
* **zero-knowledge layout**, 2^16 data words in a table of 2^18: `Zk.table` of the data and the
  masks the Rust drew is the table it committed (so `Zk.dataWord` is `zk::data_index`); `Zk.point`
  is `zk::point`; `Zk.hides` is `zk::hides` on each point of `hides.txt`; `Zk.commit` then `Zk.prove`
  on the masks of the Rust's attempts give its claim and proof, byte for byte; and the verifier
  accepts them.

The exit code is `0` when every check passes. Not a proof: evidence that the statement's leanPCS is
the crate's.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Cli LeanPcs

namespace LeanPcsDiff

/-- The first index where the byte lists differ, or their lengths. -/
def firstDiff (a b : List UInt8) : String :=
  match (a.zip b).findIdx? (fun (x, y) ↦ x != y) with
  | some i => s!"first difference at byte {i} (lengths {a.length} and {b.length})"
  | none => s!"lengths {a.length} and {b.length}"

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

def fuel : Nat := 2 ^ 64

/-- Plain mode. -/
def plain (failures : IO.Ref Nat) (dir : String) : IO Unit := do
  let shape : Shape := ⟨16, 1⟩
  let claim ← readBytes (dir ++ "/claim.bin")
  let proof ← readBytes (dir ++ "/proof.bin")
  report failures "plain: the Rust's opening is accepted" (accepts claim proof)
  let last := claim.length - 1
  report failures "plain: a changed value is rejected" (!accepts (flipAt claim last) proof)
  for i in [0, proof.length / 2, proof.length - 1] do
    report failures s!"plain: proof byte {i} changed is rejected" (!accepts claim (flipAt proof i))
  let words ← vectorOf (2 ^ shape.n) (← readWords (dir ++ "/words.bin")) "words"
  let point ← vectorOf shape.n (← readElements (dir ++ "/point.bin")) "point"
  let some committed := Id.run (Prover.commit (M := Id) keccakF1600 shape words)
    | report failures "plain: commit" false "none"; return
  let leanClaim := claimBytes shape committed.commitment (committed.claimAt point)
  report failures "plain: the commitment, point and value are the Rust's" (leanClaim == claim)
    (firstDiff leanClaim claim)
  match Id.run (Prover.prove (M := Id) keccakF1600 committed point fuel) with
  | none => report failures "plain: prove" false "none"
  | some leanProof =>
    report failures "plain: the proof is the Rust's" (leanProof == proof) (firstDiff leanProof proof)

/-- The zero-knowledge layout. -/
def zeroKnowledge (failures : IO.Ref Nat) (dir : String) : IO Unit := do
  let claim ← readBytes (dir ++ "/claim.bin")
  let proof ← readBytes (dir ++ "/proof.bin")
  let data ← vectorOf (2 ^ 16) (← readWords (dir ++ "/data.bin")) "data"
  let p ← vectorOf 16 (← readElements (dir ++ "/point.bin")) "point"
  let maskWords ← readWords (dir ++ "/masks.bin")
  let tableSize := 2 ^ (16 + 2)
  let attempts := maskWords.size / tableSize
  unless maskWords.size = attempts * tableSize ∧ 0 < attempts do
    throw (IO.userError "masks.bin: not whole tables")
  let masks : List (Vector K (2 ^ (16 + 2))) := (List.range attempts).map fun a ↦
    Vector.ofFn fun j ↦ maskWords.getD (a * tableSize + j.val) 0
  IO.println s!"    {attempts} attempt(s) of the Rust's masks"
  -- the table
  let table ← readWords (dir ++ "/table.bin")
  let leanTable := Zk.table data (masks.getLast?.getD (Vector.replicate _ 0))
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
  let some committed := Id.run (Prover.Zk.commit (M := Id) keccakF1600 1 data masks)
    | report failures "zk: commit" false "none"; return
  let leanClaim := claimBytes ⟨16 + 2, 1⟩ committed.commitment (committed.claimAt (Zk.point p))
  report failures "zk: the commitment, point and value are the Rust's" (leanClaim == claim)
    (firstDiff leanClaim claim)
  report failures "zk: the Lean claim (at Zk.point p) is accepted with the Rust's proof"
    (accepts leanClaim proof)
  match Id.run (Prover.Zk.prove (M := Id) keccakF1600 committed p fuel) with
  | none => report failures "zk: prove" false "none"
  | some leanProof =>
    report failures "zk: the proof is the Rust's" (leanProof == proof) (firstDiff leanProof proof)

def main (args : List String) : IO UInt32 := do
  let [dir] := args | do IO.eprintln "usage: lean-pcs-diff <dir>"; return 2
  let failures ← IO.mkRef 0
  withTime "plain" (plain failures (dir ++ "/plain"))
  withTime "zero-knowledge" (zeroKnowledge failures (dir ++ "/zk"))
  return if (← failures.get) = 0 then 0 else 1

end LeanPcsDiff

def main (args : List String) : IO UInt32 := LeanPcsDiff.main args
