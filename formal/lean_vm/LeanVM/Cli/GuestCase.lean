/-
  LeanVM.Cli.GuestCase

  The reader of the guest's test cases (`scripts/guest-export`'s `guest_diff`, format `leanvm-guest-diff 5`),
  shared by `guest-diff` and `guest-run`. No proof imports it.
-/

module

public import LeanVM.Guest.Hints
public import LeanVM.Cli.Common
public import Common.KnownAnswers

@[expose] public section

namespace LeanVM.Cli.GuestCase

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest
open LeanVM.Guest.Hints LeanVM.Guest.Coverage

/-! ## Reading a case -/

/-- A reader over the case's tokens. -/
abbrev R := ReaderT (Array String) (StateT Nat (Except String))

def tok : R String := do
  let i ← get
  let some t := (← read)[i]? | throw s!"the case ends at token {i}"
  set (i + 1)
  return t

def expect (t : String) : R Unit := do
  let u ← tok
  if u != t then throw s!"expected `{t}` at token {(← get) - 1}, found `{u}`"

def nat : R Nat := do
  let t ← tok
  let some n := t.toNat? | throw s!"`{t}` is not a number"
  return n

def hexOf (t : String) : Option Nat :=
  t.foldl (fun acc c => do return 16 * (← acc) + (← hexDigit? c)) (some 0)

def hex : R Nat := do
  let t ← tok
  let some n := hexOf t | throw s!"`{t}` is not hex"
  return n

def many {α : Type} (item : R α) : R (List α) := do
  let n ← nat
  (List.range n).mapM fun _ => item

def eR : R E := do return word (← hex) (← hex)

def bytesR : R (List UInt8) := do
  let t ← tok
  let cs := t.toList
  if cs.length % 2 != 0 then throw s!"`{t}` is not bytes"
  (List.range (cs.length / 2)).mapM fun i => do
    let some hi := hexDigit? cs[2 * i]! | throw s!"`{t}` is not bytes"
    let some lo := hexDigit? cs[2 * i + 1]! | throw s!"`{t}` is not bytes"
    return (16 * hi + lo).toUInt8

def digestR : R Digest256 := do return digestOfBytes (← bytesR)

/-- An 18-byte hash value. -/
def dValue : R (BitVec 144) := do return bitsLE 144 ((← bytesR).map (·.toNat))

/-- Bytes read by `decode`, which gives `none` on bytes of the wrong length. -/
def decodedR {α : Type} (decode : List UInt8 → Option α) : R α := do
  let bytes ← bytesR
  let some a := decode bytes | throw s!"{bytes.length} bytes are of the wrong length"
  return a

/-- A claim: its key's 36 bytes (`to_bytes`), read by `key`, then its message's 32. -/
def claimR {PublicKey : Type} (key : List UInt8 → Option PublicKey) :
    R (PublicKey × HashSig.Message) := do
  return (← decodedR key, ← decodedR HashSig.Message.ofBytes?)

def deferR : R BytecodeClaim := do
  expect "defer"
  return ⟨← many eR, ← eR⟩

def statementR : R NodeStatement := do
  expect "xmss"
  let xmss ← many (claimR LeanXmss.PublicKey.ofBytes?)
  expect "sphincs"
  let sphincs ← many (claimR Sphincs.PublicKey.ofBytes?)
  expect "da"
  let da ← digestR
  return ⟨⟨xmss, sphincs, da⟩, ← deferR⟩

def childR : R Child := do
  expect "child"
  let statement ← statementR
  expect "fresh"
  let fresh : BytecodeClaim := ⟨← many eR, ← eR⟩
  expect "proof"
  return ⟨statement, fresh, ← bytesR⟩

def fnValue {n : Nat} (xs : List (BitVec 144)) : Fin n → BitVec 144 := fun i => xs.getD i 0

/-- A leanXMSS signature's fields. -/
def xmssSigR : R LeanXmss.SignatureFields := do
  let index ← nat
  return ⟨⟨index % 2 ^ 32, Nat.mod_lt _ (by decide)⟩, ← dValue, fnValue (← many dValue),
    fnValue (← many dValue)⟩

/-- A leanSPHINCS signature's fields. -/
def sphincsSigR : R Sphincs.SignatureFields := do
  let randomizer ← dValue
  let fors ← (List.range Sphincs.forsTreeCount).mapM fun _ => do
    return (⟨← dValue, fnValue (← many dValue)⟩ : Sphincs.ForsTreeOpening)
  let layers ← (List.range Sphincs.layerCount).mapM fun _ => do
    return (BitVec.ofNat 32 (← nat), (← many dValue), (← many dValue))
  let layer := fun (l : Sphincs.Layer) =>
    let (counter, values, path) := layers.getD l.val (0, [], [])
    (⟨counter, fnValue values, fnValue path⟩ : Sphincs.LayerSignature l)
  return ⟨randomizer, fun c => fors.getD c ⟨0, fun _ => 0⟩, layer⟩

/-- A raw leanXMSS signature with its claim. -/
def rawXmssR : R (LeanXmssClaim × LeanXmss.Signature) := do
  return (← claimR LeanXmss.PublicKey.ofBytes?, (← xmssSigR).toSignature)

/-- A raw leanSPHINCS signature with its claim. -/
def rawSphincsR : R (LeanSphincsClaim × Sphincs.Signature) := do
  return (← claimR Sphincs.PublicKey.ofBytes?, (← sphincsSigR).toSignature)

def daWitnessR : R LeanVM.Da.MatrixWitness := do return ⟨← many (many eR)⟩

/-- The blob matrix checked directly, with the DA claim it opens (`NodeWitness.daMatrix`): `direct`, the
root, the membership challenge, the rows; or `none`. -/
def daR : R (Option (DaClaim × LeanVM.Da.MatrixWitness)) := do
  match ← tok with
  | "direct" =>
    let claim := DaClaim.mk (← digestR) (← eR)
    return some (claim, ← daWitnessR)
  | "none" => return none
  | t => throw s!"`{t}` is no DA witness"

/-- A case. -/
structure Case where
  name : String
  iv : Digest256
  logMemory : Nat
  publicInput : List E
  statement : NodeStatement
  witness : NodeWitness
  streams : Streams

def caseR : R Case := do
  expect "leanvm-guest-diff"; expect "5"
  expect "case"; let name ← tok
  expect "iv"; let iv ← digestR
  expect "log_memory"; let logMemory ← nat
  expect "public_input"; let publicInput ← many eR
  expect "statement"; let statement ← statementR
  expect "children"; let children ← many childR
  expect "raw_xmss"; let xmss ← many rawXmssR
  expect "raw_sphincs"; let sphincs ← many rawSphincsR
  expect "da_witness"; let da ← daR
  expect "batch"
  let pairs := fun (xs : List E) => (List.range (xs.length / 2)).map fun i => (xs[2 * i]!, xs[2 * i + 1]!)
  let bc ← many eR
  let stars ← many eR
  -- The lambda grind's nonce, if it grinds, leads `bc_sumcheck_msgs`, then the rounds' pairs (a
  -- round grinds no nonce, `Batch.sumcheckRoundCells`); a leaf batches nothing.
  let hints : BatchingHints :=
    if Batch.batchLambdaGrindBits = 0 then ⟨0, pairs bc, stars.getD 0 0⟩ else
    match bc with
    | nonce :: rounds => ⟨nonce, pairs rounds, stars.getD 0 0⟩
    | [] => ⟨0, [], stars.getD 0 0⟩
  expect "streams"
  let streams ← many do
    expect "stream"
    let n ← tok
    return (n, ← many (many eR))
  expect "end"
  return ⟨name, iv, logMemory, publicInput, statement, ⟨children, xmss, sphincs, da, hints⟩, streams⟩

def readCase (path : System.FilePath) : IO Case := do
  let text ← IO.FS.readFile path
  let toks := (((text.split Char.isWhitespace).toList.map (·.toString)).filter (· != "")).toArray
  match (caseR.run toks).run' 0 with
  | .ok c => return c
  | .error e => throw (IO.userError s!"{path}: {e}")

end LeanVM.Cli.GuestCase
