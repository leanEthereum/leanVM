module

public import X86.Pilot.TransposeBytes
public import X86.Cfg.SpecWMemcpy

/-!
# `transpose_bytes`, every step's writes confined: the window and the covers

`Wt m`, what `Post` frames: the output and the stack below the return address. The walks write the pushes (`saCov`)
or the frame (`covF`); `memcpy` a part of the frame or the output.
-/

namespace X86.Pilot.TransposeBytes

open X86.Sym X86.Code.F.X86_transpose_bytes_83be3869

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wX_w : allWithin (run code jumps [] 160 SX) [] = true := by decide +kernel

/-- What every step may write: the output, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (outOf m) 1024 p ∨ InRange (W m) 4304 p

section
variable [XHostV]

/-- The frame. -/
theorem covF {m : MachineData} (hpre : Pre m) :
    ∀ a : BitVec 64, (F m).toNat + 0 ≤ a.toNat → a.toNat < (F m).toNat + 4224 → Wt m a := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo hpre
  exact fun a h1 h2 => .inr (inW hpre (.inl (inRange_of_nat (by omega) (by omega) (by omega))))

/-- The pushes. -/
theorem saCov {m : MachineData} (hpre : Pre m) :
    ∀ a : BitVec 64, (SA m).toNat + 0 ≤ a.toNat → a.toNat < (SA m).toNat + 48 → Wt m a := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo hpre
  exact fun a h1 h2 => .inr (inW hpre (.inr (inRange_of_nat (by omega) (by omega) (by omega))))

end

end

end X86.Pilot.TransposeBytes
