/-
  LeanVM.Cli.GuestCase

  The reader of the guest's test cases (`scripts/guest-export`'s `guest_diff`, format `leanvm-guest-diff`),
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

def eR : R E := do return word (← hex) (← hex) (← hex)

/-- The bytes of hex digits read in pairs onto `acc`, or `none` on a non-digit or an odd count. -/
def hexBytes? (acc : Array UInt8) : List Char → Option (Array UInt8)
  | [] => some acc
  | a :: b :: rest => do hexBytes? (acc.push (16 * (← hexDigit? a) + (← hexDigit? b)).toUInt8) rest
  | [_] => none

def bytesR : R (List UInt8) := do
  let t ← tok
  let some bytes := hexBytes? (Array.mkEmpty (t.length / 2)) t.toList | throw s!"`{t}` is not bytes"
  return bytes.toList

def digestR : R Digest256 := do return digestOfBytes (← bytesR)

/-- A scheme's `18`-byte value, little endian. -/
def digR : R HashSig.Digest := do return bitsLE HashSig.digestBits ((← bytesR).map (·.toNat))

/-- Bytes read by `decode`, which gives `none` on bytes of the wrong length. -/
def decodedR {α : Type} (decode : List UInt8 → Option α) : R α := do
  let bytes ← bytesR
  let some a := decode bytes | throw s!"{bytes.length} bytes are of the wrong length"
  return a

/-- A claim: its key's 32 bytes (`to_bytes`), read by `key`, then its message's 32. -/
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
  let sphincs ← many (claimR sphincsPublicKey?)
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

def fnDig {n : Nat} (xs : List HashSig.Digest) : Fin n → HashSig.Digest := fun i => xs.getD i 0

/-- A leanXMSS signature's fields. -/
def xmssSigR : R LeanXmss.SignatureFields := do
  let index ← nat
  return ⟨⟨index % 2 ^ 32, Nat.mod_lt _ (by decide)⟩, ← digR, fnDig (← many digR),
    fnDig (← many digR)⟩

/-- A leanSPHINCS signature's bytes, as the signature lays them out: the randomizer, each FORS tree's
secret and path, then each layer's counter (big-endian), chain values and path. -/
def sphincsSigR : R (List UInt8) := do
  let randomizer ← bytesR
  let fors ← (List.range Sphincs.forsTreeCount).mapM fun _ => do
    return (← bytesR) ++ (← many bytesR).flatten
  let layers ← Sphincs.layerHeights.mapM fun _ => do
    return HashSig.bigEndian 4 (← nat) ++ (← many bytesR).flatten ++ (← many bytesR).flatten
  return randomizer ++ fors.flatten ++ layers.flatten

/-- `fields.toSignature`, its bytes computed once. -/
def signatureR {Fields Signature : Type} (toBytes : Fields → List UInt8)
    (ofBytes? : List UInt8 → Option Signature) (fields : Fields) : R Signature := do
  let bytes := toBytes fields
  let some s := ofBytes? bytes | throw s!"a signature of {bytes.length} bytes is of the wrong length"
  return s

/-- A raw leanXMSS signature with its claim. -/
def rawXmssR : R (LeanXmssClaim × LeanXmss.Signature) := do
  return (← claimR LeanXmss.PublicKey.ofBytes?,
    ← signatureR LeanXmss.SignatureFields.toBytes LeanXmss.Signature.ofBytes? (← xmssSigR))

/-- A raw leanSPHINCS signature with its claim. -/
def rawSphincsR : R (LeanSphincsClaim × Sphincs.Signature) := do
  let claim ← claimR sphincsPublicKey?
  let bytes ← sphincsSigR
  let some s := sphincsSignature? bytes | throw s!"a signature of {bytes.length} bytes is of the wrong length"
  return (claim, s)

/-- A symbol, written as a word whose top limb is zero. -/
def symR : R LeanDa.Symbol := do
  let x ← eR
  unless x.limb 2 = 0 do throw "a symbol's top limb is not zero"
  return ⟨x.limb 0, x.limb 1⟩

def daWitnessR : R LeanVM.Da.MatrixWitness := do return ⟨← many (many symR)⟩

/-- The blob matrix checked directly, with the DA claim it opens (`NodeWitness.daMatrix`): `direct`, the
root, the membership challenge, the rows; or `none`. -/
def daR : R (Option (DaClaim × LeanVM.Da.MatrixWitness)) := do
  match ← tok with
  | "direct" =>
    let claim := DaClaim.mk (← digestR) (← eR)
    return some (claim, ← daWitnessR)
  | "none" => return none
  | t => throw s!"`{t}` is no DA witness"

inductive RejectionKind where
  | entryLength
  | constraint

/-- A replacement for one installed entry and the expected fault at the Rust executor's pc. -/
structure Rejection where
  stream : String
  index : Nat
  kind : RejectionKind
  pc : Nat
  replacement : List E

def rejectionR : R Rejection := do
  expect "reject"
  let stream ← tok
  let index ← nat
  let kind ← match ← tok with
    | "entry_length" => pure RejectionKind.entryLength
    | "constraint" => pure RejectionKind.constraint
    | t => throw s!"`{t}` is no rejection kind"
  return ⟨stream, index, kind, ← nat, ← many eR⟩

/-- A case. -/
structure Case where
  name : String
  iv : Digest256
  logMemory : Nat
  publicInput : List E
  statement : NodeStatement
  witness : NodeWitness
  streams : Streams
  rejections : List Rejection

/-- The list's elements in pairs, an odd last one dropped. -/
def pairs : List E → List (E × E)
  | a :: b :: rest => (a, b) :: pairs rest
  | _ => []

def caseR : R Case := do
  expect "leanvm-guest-diff"
  let version ← tok
  unless version == "5" || version == "6" do throw s!"unknown case version `{version}`"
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
  let bc ← many eR
  let stars ← many eR
  -- `bc_sumcheck_msgs` is the rounds' pairs (`Batch.sumcheckRoundCells`); a leaf batches nothing.
  let hints : BatchingHints := ⟨pairs bc, stars.getD 0 0⟩
  expect "streams"
  let streams ← many do
    expect "stream"
    let n ← tok
    return (n, ← many (many eR))
  let rejections ← if version == "6" then do
    expect "rejections"
    many rejectionR
  else pure []
  expect "end"
  unless (← get) == (← read).size do throw "unexpected tokens after `end`"
  return ⟨name, iv, logMemory, publicInput, statement, ⟨children, xmss, sphincs, da, hints⟩, streams, rejections⟩

def readCase (path : System.FilePath) : IO Case := do
  let text ← IO.FS.readFile path
  let toks := (((text.split Char.isWhitespace).toList.map (·.toString)).filter (· != "")).toArray
  match (caseR.run toks).run' 0 with
  | .ok c => return c
  | .error e => throw (IO.userError s!"{path}: {e}")

end LeanVM.Cli.GuestCase
