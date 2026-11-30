module

public import X86.Pilot.LayoutOfEntS0
public import X86.Pilot.LayoutOfEntS41

/-!
# `cpu::layout::layout_of`: `EntryOk`

The entry to the tables' loop (`entryOk`): `boundary_blocks(false)`, `boundary_blocks(true)`, the table order, given
`boundary_blocks`' contract with its result's buffer nonzero (`BPost`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **`EntryOk`**, `boundary_blocks`' contract given. -/
theorem entryOk {k : Nat} (hp : Placed code k) (hbb : Spec (Labels.label bbL) Boundary.Pre BPost) : EntryOk k :=
  fun _ hpre => (stepE0 hp hbb hpre).bind fun _ ⟨_, h1⟩ =>
    (stepE34 hp hbb hpre _ h1).bind fun _ ⟨_, h2⟩ => stepE41 hp hpre _ h2

end

end X86.Pilot.LayoutOf
