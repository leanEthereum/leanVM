/-
  LeanVM.Cli.Functions

  The guest's function table for compiled code, read off the statement's blocks. No proof imports
  it.
-/

module

public import LeanVM.Guest.Data.Functions
public import LeanVM.Guest.Fast.GPow
public import Std.Data.HashMap

/-!
# The function table, compiled

The proofs' function table (`LeanVM.Guest.Data.functions`) and its offset-form blocks are
noncomputable: the kernel reads them. Compiled code (`guest-pows`, the compiled tests) reads
`guestFunctions` instead: each function's name, entry pc and length (`Data.headers`) and its code,
the statement's blocks (`Data.blocks`) in offset form, each address `g^i` read back as its offset
`i`. Nothing here is proved: a tool that reads a wrong table writes certificates the kernel
rejects.
-/

@[expose] public section

namespace LeanVM.Cli

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest

/-- The offset `i` of each address `g^i`, `i < 2^16`, by the address's word. -/
def offsetOfAddress : Std.HashMap UInt64 Nat :=
  (List.range (2 ^ 16)).foldl (fun m i ↦ m.insertIfNew (Fast.gpowFast i).lane i) {}

/-- The offset of an address. -/
def offsetOf (x : K) : Except String Nat :=
  match offsetOfAddress[x.lane]? with
  | some i => .ok i
  | none => .error s!"no offset below 2^16 has the address {x.lane}"

/-- An instruction of the statement's in offset form. -/
def toOffset : LeanIsaInstruction → Except String OffsetInstruction
  | .xor a b c => return .xor (← offsetOf a) (← offsetOf b) (← offsetOf c)
  | .mulNative a b c => return .mul (← offsetOf a) (← offsetOf b) (← offsetOf c)
  | .setConstant o k =>
      return .set (← offsetOf o) (k.limb 0).lane.toNat (k.limb 1).lane.toNat (k.limb 2).lane.toNat
  | .deref a b c => return .deref (← offsetOf a) (← offsetOf b) (← offsetOf c)
  | .jump a b c => return .jump (← offsetOf a) (← offsetOf b) (← offsetOf c)
  | .keccak o cap out flags =>
      return .keccak (← offsetOf (o 0)) (← offsetOf (o 1)) (← offsetOf (o 2)) (← offsetOf (o 3))
        (← offsetOf (o 4)) (← offsetOf (o 5)) (← offsetOf (o 6)) (← offsetOf (o 7))
        (← offsetOf (o 8)) (← offsetOf cap) (← offsetOf out) flags

/-- The function table: each header given its chunks, the next blocks of the statement's. -/
def guestFunctions? : Except String (List CompiledFunction) := do
  let mut blocks := Data.blocks
  let mut fns := #[]
  for f in Data.headers do
    let n := (f.instructionCount + chunkSize - 1) / chunkSize
    let chunks ← (blocks.take n).mapM (·.mapM toOffset)
    unless chunks.length == n do throw s!"{f.name}: the statement's blocks end"
    blocks := blocks.drop n
    fns := fns.push { f with chunks }
  unless blocks.isEmpty do throw "the statement has blocks past the functions"
  return fns.toList

/-- `guestFunctions?`, for an executable that checked it first (`guest-pows` exits non-zero on its error). -/
def guestFunctions : List CompiledFunction :=
  match guestFunctions? with
  | .ok fns => fns
  | .error e => panic! s!"guestFunctions: {e}"

end LeanVM.Cli
