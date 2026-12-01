module

public import LeanXmss.Statement.LeanXmss

@[expose] public section

/-!
# The crate's known answers against the statement's leanXMSS

`xmss-kat DIR` runs the statement's key generation, signer and verifier, compiled over
Keccak-f[1600], on the EthLib test vectors the crate vendors (`DIR` is this repository's `crates`,
the vectors `lean_xmss/tests/lean_xmss/ethlib`: its `key_gen`, `sign` and `verify` cases): the bytes
must match. An input of the wrong length is rejected (`null`). Each case prints `ok` or `MISMATCH`;
the exit code is the number of mismatches. `--skip-sign` leaves out the signing cases, four tree
builds of `2^16` leaves each (the key's top tree, then the signer's). leanSPHINCS's are
`lean_sphincs`'s `sphincs-kat`.
-/

open HashSig

namespace XmssKat

/-- Keccak-f[1600] as a computation of the state monad: under `Id` the compiler duplicates the pure
bindings of the scheme's `do` blocks (each derivation recomputed at each use), so the
cases run the statement's definitions over `StateM Unit`, whose binds it keeps. -/
def keccak (state : LeanVM.Semantics.KeccakState) : StateM Unit LeanVM.Semantics.KeccakState :=
  pure (LeanVM.Semantics.keccakF1600 state)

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

def hexOf (bytes : List UInt8) : String :=
  let digit (n : Nat) : Char := "0123456789abcdef".toList[n]!
  "0x" ++ String.ofList (bytes.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

/-- Bytes read little endian. -/
def leNat (bytes : List UInt8) : Nat := bytes.foldr (fun b acc => b.toNat + 256 * acc) 0

def bitVecOf (n : Nat) (bytes : List UInt8) : Option (BitVec (8 * n)) :=
  if bytes.length = n then some (BitVec.ofNat (8 * n) (leNat bytes)) else none

/-- A cursor over bytes. -/
abbrev Reader := StateT (List UInt8) Option

def take (n : Nat) : Reader (BitVec (8 * n)) := do
  let bytes ← get
  if bytes.length < n then failure
  set (bytes.drop n)
  return BitVec.ofNat (8 * n) (leNat (bytes.take n))

def readFin {n : Nat} {α : Type} [Inhabited α] (read : Fin n → Reader α) : Reader (Fin n → α) := do
  let values ← (List.finRange n).mapM read
  return fun i => values.getD i.val default

/-! ## leanXMSS -/

namespace Xmss
open LeanXmss

def publicKeyBytes (publicKey : PublicKey) : List UInt8 :=
  littleEndianBytes 16 publicKey.root ++ littleEndianBytes 16 publicKey.parameter

/-- `LeanXmssPublicKey::from_bytes`: the root, then the parameter. -/
def publicKeyOf (bytes : List UInt8) : Option PublicKey :=
  if bytes.length = 32 then
    some ⟨BitVec.ofNat 128 (leNat (bytes.take 16)), BitVec.ofNat 128 (leNat (bytes.drop 16))⟩
  else none

def layerBytes (signature : LayerSignature) : List UInt8 :=
  littleEndianBytes 16 signature.randomizer ++
    (List.ofFn fun chain => littleEndianBytes 16 (signature.chainValues chain)).flatten ++
    (List.ofFn fun level => littleEndianBytes 16 (signature.authenticationPath level)).flatten

/-- `LeanXmssSignature::to_bytes`: the leaf index, the bottom layer, the top layer. -/
def signatureBytes (signature : Signature) : List UInt8 :=
  littleEndianBytes 4 (BitVec.ofNat 32 signature.leafIndex.val) ++
    layerBytes (signature.layers bottomLayer) ++ layerBytes (signature.layers topLayer)

def readLayer : Reader LayerSignature := do
  let randomizer ← take 16
  let chainValues ← readFin fun _ : ChainIndex => take 16
  let path ← readFin fun _ : Fin layerHeight => take 16
  return ⟨randomizer, chainValues, path⟩

def readSignature : Reader Signature := do
  let index ← take 4
  let bottom ← readLayer
  let top ← readLayer
  return ⟨⟨index.toNat, index.isLt⟩, fun layer => if layer = bottomLayer then bottom else top⟩

def signatureOf (bytes : List UInt8) : Option Signature :=
  match readSignature.run bytes with
  | some (signature, []) => some signature
  | _ => none

def keygen (seed : MasterSeed) : PublicKey :=
  ((KeyGenerationAndSigning.keygenFromSeed (m := StateM Unit) keccak seed).run' ()).1

/-- The key of the seed, as the crate's (`key_gen`), then its signature. -/
def sign (seed : MasterSeed) (leafIndex : LeafIndex) (message : Message) : Option Signature :=
  (do
    let (_, secretKey) ← KeyGenerationAndSigning.keygenFromSeed (m := StateM Unit) keccak seed
    KeyGenerationAndSigning.sign (m := StateM Unit) keccak secretKey leafIndex message).run' ()

def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  (Verification.verify (m := StateM Unit) keccak publicKey message signature).run' ()

end Xmss

/-! ## The cases -/

/-- The value of `key: value` in a case file, quotes removed. -/
def field (lines : List String) (key : String) : Option String :=
  lines.findSome? fun line =>
    let line := line.trimAsciiStart.toString
    if line.startsWith (key ++ ":") then
      some ((((line.drop (key.length + 1)).trimAscii.toString).replace "'" "").replace "\"" "")
    else none

/-- The expected output: some bytes, `true`/`false`, or `none` for `null`. -/
def expected (lines : List String) : Option String :=
  match field lines "output" with
  | some "null" => none
  | other => other

def bool (b : Option Bool) : Option String := b.map fun b => if b then "true" else "false"

def runCase (kind : String) (lines : List String) : Option String :=
  let bytes (key : String) : Option (List UInt8) := (field lines key).bind hexBytes
  match kind with
  | "key_gen" => do
      let seed ← (bytes "seed").bind (bitVecOf 32)
      return hexOf (Xmss.publicKeyBytes (Xmss.keygen seed))
  | "sign" => do
      let seed ← (bytes "seed").bind (bitVecOf 32)
      let message ← (bytes "message").bind (bitVecOf 32)
      let index ← (field lines "leaf_index").bind String.toNat?
      if h : index < LeanXmss.lifetime then
        let signature ← Xmss.sign seed ⟨index, h⟩ message
        return hexOf (Xmss.signatureBytes signature)
      else none
  | "verify" => do
      let publicKey ← (bytes "public_key").bind Xmss.publicKeyOf
      let message ← (bytes "message").bind (bitVecOf 32)
      let signature ← (bytes "signature").bind Xmss.signatureOf
      bool (some (Xmss.verify publicKey message signature))
  | _ => none

end XmssKat

open XmssKat in
def main (args : List String) : IO UInt32 := do
  let skipSign := args.contains "--skip-sign"
  let args := args.filter fun arg => !arg.startsWith "--"
  let some (dir : String) := args.head? | do
    IO.eprintln "usage: xmss-kat CRATES_DIR [--skip-sign]"
    return 2
  let mut mismatches : UInt32 := 0
  for kind in ["key_gen", "sign", "verify"] do
    if skipSign && kind == "sign" then continue
    let kindDir : System.FilePath :=
      System.FilePath.mk dir / "lean_xmss" / "tests" / "lean_xmss" / "ethlib" / kind
    unless ← kindDir.isDir do continue
    let cases := ((← kindDir.readDir).map (·.path)).qsort (·.toString < ·.toString)
    for case in cases do
      let file := case / "data.yaml"
      unless ← file.pathExists do continue
      let lines := (← IO.FS.readFile file).splitOn "\n"
      let got := runCase kind lines
      let ok := got == expected lines
      IO.println s!"xmss {kind} {case.fileName.getD ""}: {if ok then "ok" else "MISMATCH"}"
      unless ok do
        mismatches := mismatches + 1
        IO.println s!"  expected {expected lines}\n  got      {got}"
      (← IO.getStdout).flush
  IO.println s!"{mismatches} mismatches"
  return mismatches
