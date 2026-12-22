module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.Contract
public meta import ProverAsm.Bus.X64.LayoutTables.Contract

/-!
# The regions `col` and `prod` share

`verifier::layout::col` and `verifier::layout::prod` both build a `Form::term`: a key's buffer from
`malloc`, the value `gpow(exponent)` from `E::ONE` and `E::GEN`, a leaf from `malloc(544)`, the `Form`
stored at RDI. Their cuts start with the same five regions (`rs0`): the frame (`F` bytes below the
return address and the return address), the result's 24 bytes at RDI, and three read-only label
regions, `malloc`'s GOT slot, `E::ONE`, `E::GEN`.

Ghosts: 5 the entry's RDI, 17 the frame's base, 18, 19, 20 the label regions' addresses.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Term

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The label regions: `malloc`'s GOT slot, `E::ONE`, `E::GEN`. -/
def labs : List (Label × Nat) := gotLabs ["malloc"] ++ [(oneLabel, 24), (genLabel, 24)]

/-- The label regions' words. -/
def labW : List Write :=
  gotWords 1 ["malloc"] ++
    [⟨3, 0, 8, .lit 1⟩, ⟨3, 8, 8, .lit 0⟩, ⟨3, 16, 8, .lit 0⟩,
      ⟨4, 0, 8, .lit 2⟩, ⟨4, 8, 8, .lit 0⟩, ⟨4, 16, 8, .lit 0⟩]

/-- The entry with a frame of `F` bytes below the return address: the frame, the result (RDI, 24
bytes), the label regions; the walks' calls return to `ret`. -/
def entryCut (F ret : Nat) : Cut2 := Cut2.entry F [(5, 24)] labs labW ret [2, 3, 4]

/-- The label regions of every cut after the entry. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 2), (oneLabel, 3), (genLabel, 4)]

/-- The regions of every cut: the frame, the result, the label regions. -/
def rs0 (F : Nat) : List (Nat × Nat) := [(17, F + 8), (5, 24), (18, 8), (19, 24), (20, 24)]

/-- The frame's offsets `os` are 16-byte aligned: the bounds a `vmovaps` of a local asks. -/
def alignAt (os : List Nat) : List (Sym × Nat) := os.map fun o => alignFactAt 0 o 16

/-- RSP, the frame's offset 8, is 16-byte aligned (RSP is 8 past a multiple of 16 at the entry and the
frame a multiple of 16). -/
def rspAligned : List (Sym × Nat) := alignAt [8]

end

end ProverAsm.Bus.X64.LayoutTables.Term
