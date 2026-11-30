module

public import X86.Pilot.LayoutBuildTurnIface

/-!
# `cpu::layout::build`: the tables a turn reads

`GLOBAL_COLUMN_BASES` (`bL`), `TABLE_WIDTHS` (`Padding.nL`), the row lengths' switch table (`swL`) and Keccak's round
constants (`Padding`'s), as `TT`, what the precondition's `TP` must give for the turns: their words at the entry,
data memory, not wrapping, apart from the window, the registry, the headers and each other; and the dangling 8 not
data memory (`padding`'s contract may change the registry there).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.KeccakF

@[expose] public section

def bL : Label := ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8"
def swL : Label := ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout5build"

section
variable [XHost]

/-- The tables and their sizes. -/
def ttabs : List (BitVec 64 × Nat) := [(tbl bL, 48), (tbl Padding.nL, 48), (tbl rcL, 192), (tbl swL, 6)]

variable [AllocModel]

/-- **What the turns need of the image**, at the entry. -/
structure TT (D : Nat) (m : MachineData) : Prop where
  bAt : ∀ t < 6, word m.dmem (tbl bL + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 (bases.getD t 0)
  nAt : ∀ t < 6, word m.dmem (tbl Padding.nL + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 (widths.getD t 0)
  sAt : ∀ t < 6, wordN m.dmem (tbl swL + BitVec.ofNat 64 t) 1 = BitVec.ofNat 64 (rowLens.getD t 1)
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  map : ∀ x ∈ ttabs, Mapped m.dmem x.1 x.2
  nw : ∀ x ∈ ttabs, NoWrap x.1 x.2
  win : ∀ x ∈ ttabs, Apart x.1 x.2 (W D m) (wN D + 8)
  reg : ∀ x ∈ ttabs, Apart x.1 x.2 base size
  hdr : ∀ x ∈ ttabs, ∀ h ∈ hdrs m, Apart x.1 x.2 h.1 h.2
  ap : ttabs.Pairwise fun a b => Apart a.1 a.2 b.1 b.2
  z8 : m.dmem.get? 8#64 = none

end

end

end X86.Pilot.LayoutBuild
