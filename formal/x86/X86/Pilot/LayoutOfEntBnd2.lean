module

public import X86.Pilot.LayoutOfEntBnd

/-!
# `cpu::layout::layout_of`: `boundary_blocks`' three blocks

From `boundary_blocks`' postcondition under its ghosts: the state block (`blk0`), the memory block (`blk1`), the
bytecode block (`blk2`), and the `Vec<Block>` holding them (`bblocks`). `Y` is the three coordinate arrays.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Cfg

@[expose] public section

theorem inRange_self {a : BitVec 64} {n j : Nat} (hj : j < n) (hn : n < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 j) := by
  show ((a + BitVec.ofNat 64 j) - a).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

/-- The coordinate arrays of a `boundary_blocks` result. -/
def YB (G : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  InRange (G 26) 512 a ∨ InRange (G 29) 96 a ∨ InRange (G 30) 160 a

/-- A `Const` coordinate from its tag and value words. -/
theorem cst {d : DataMem} {Y : BitVec 64 → Prop} {B : BitVec 64} {o : Nat} {v : BitVec 64}
    (ht : TagAt d (B + BitVec.ofNat 64 o) 0)
    (hm : Mapped d (B + BitVec.ofNat 64 o) 32) (hv : word d (B + BitVec.ofNat 64 (o + 8)) = v) :
    CoordAt d Y (B + BitVec.ofNat 64 o) (.const v) :=
  .const ht hm (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off2]; exact hv)

theorem colCB {d : DataMem} {Y : BitVec 64 → Prop} {B : BitVec 64} {o : Nat} {v : BitVec 64}
    (ht : TagAt d (B + BitVec.ofNat 64 o) 1)
    (hm : Mapped d (B + BitVec.ofNat 64 o) 32) (hv : word d (B + BitVec.ofNat 64 (o + 8)) = v) :
    CoordAt d Y (B + BitVec.ofNat 64 o) (.col v) :=
  .col ht hm (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off2]; exact hv)

theorem pubC {d : DataMem} {Y : BitVec 64 → Prop} {B : BitVec 64} {o : Nat} {v : BitVec 64}
    (ht : TagAt d (B + BitVec.ofNat 64 o) 5)
    (hm : Mapped d (B + BitVec.ofNat 64 o) 32) (hv : word d (B + BitVec.ofNat 64 (o + 8)) = v) :
    CoordAt d Y (B + BitVec.ofNat 64 o) (.pub v) :=
  .pub ht hm (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off2]; exact hv)

variable [XHostV]

section
variable {m2 : MachineData} {G : Nat → BitVec 64}

/-- The truncated flag's tag: the coordinate's tag 1 when pulling, else 0. -/
theorem tagF (hw : BW G m2) {r o : Nat} (hm : (⟨r, o, 4, .un .trunc .W32 (.var 21)⟩ : Write) ∈ Boundary.cX.words)
    {t : Nat} (ht : t < 2) (hg : G 21 = BitVec.ofNat 64 t) :
    TagAt m2.dmem ((Boundary.cX.env G m2 0).base r + BitVec.ofNat 64 o) t := fun i hi => by
  rw [off2, hw _ hm i hi]
  show some (byteOf (UnOp.apply .trunc .W32 (G 21)) i) = _
  rw [hg]
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> rfl

end

end

end X86.Pilot.LayoutOf
