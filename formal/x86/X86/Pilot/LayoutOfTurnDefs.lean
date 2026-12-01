module

public import X86.Pilot.LayoutOfTurnKit
public import X86.Pilot.PaddingDefs

/-!
# `cpu::layout::layout_of`: the turn's first cuts

The padding row (`RowAt`: `Table::padding`'s vector at frame 344, its buffer fresh at the turn's base `d0`, live, its
words `rowT t`), back from `Table::padding` (`P55`). `Table::padding`'s contract with the registry kept at every data
byte but the row's buffer (`PadPostS`; `Padding.Post` also leaves the entry at `8` unsaid).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- The padding row's capacity and buffer, from its header at frame 344. -/
def rowC (m : MachineData) (d : DataMem) : Nat := (word d (F m + 344#64)).toNat
def rowP (m : MachineData) (d : DataMem) : BitVec 64 := word d (F m + 352#64)

section
variable [AllocModel]

/-- `Table::padding`'s result with every other registry entry at a data byte kept. -/
def PadPostS (m m' : MachineData) : Prop :=
  Padding.Post m m' ∧ ∀ q, q ≠ Padding.ptrO m m' → (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q

/-- **The padding row** at frame 344: `widths[t]` words `rowT t`, its buffer fresh at `d0`, live. -/
structure RowAt (m : MachineData) (t : Nat) (d0 d : DataMem) : Prop where
  len : word d (F m + 360#64) = BitVec.ofNat 64 (widths.getD t 0)
  cap : widths.getD t 0 ≤ rowC m d
  c63 : rowC m d * 8 < 2 ^ 63
  ne : rowP m d ≠ 0
  nw : NoWrap (rowP m d) (rowC m d * 8)
  f0 : ∀ i < rowC m d * 8, d0.get? (rowP m d + BitVec.ofNat 64 i) = none
  map : Mapped d (rowP m d) (rowC m d * 8)
  rg : Apart (rowP m d) (rowC m d * 8) base size
  lv : live d (rowP m d) = some (rowC m d * 8)
  val : ∀ i < widths.getD t 0, word d (rowP m d + BitVec.ofNat 64 (8 * i)) = rowT t i

variable [XHostV]

/-- **Back from `Table::padding`** (55): RBX and RBP `t`, the row. -/
structure P55 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 55)
  t6 : t < 6
  rsp : rspOf st.data = F m
  fx : TFix m t d0 st
  rbx : reg st.data .rbx = BitVec.ofNat 64 t
  rbp : reg st.data .rbp = BitVec.ofNat 64 t
  r13 : reg st.data .r13 = F m + 160#64
  row : RowAt m t d0 st.data.dmem

end

end

end X86.Pilot.LayoutOf
