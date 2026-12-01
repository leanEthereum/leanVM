module

public import X86.Cfg.SpecWNC3BodyIface
public import X86.Pilot.NC3BodySteps2
public import X86.Pilot.NC3BodySteps4
public import X86.Pilot.NC3BodyS152
public import X86.Pilot.NC3BodyS186

/-!
# `product::polynomial`'s fold body, every step's writes confined: the frame walks' decisions, `memset` into the frame

Each frame walk's writes by a fresh decision (`*_w`, in its walks' namespace); `msW`: a `memset` of frame bytes from
offset `o` and its red zone, in the window.
-/

namespace X86.Pilot.NC3BodyWalks1
open X86.Sym X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks
@[expose] public section
theorem wB_w : allWithin (run code jumps [] 87 SB) [(0, 0, 35584)] = true := by decide +kernel
theorem wL_w : allWithin (run code jumps [] 127 SL) [(0, 0, 35584)] = true := by decide +kernel
theorem wR_w : allWithin (run code jumps [145] 132 SR) [(0, 0, 35584)] = true := by decide +kernel
end
end X86.Pilot.NC3BodyWalks1

namespace X86.Pilot.NC3BodyWalks2
open X86.Sym X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks
@[expose] public section
theorem wH_w : allWithin (run code jumps [152] 145 SH) [(0, 0, 35584)] = true := by decide +kernel
end
end X86.Pilot.NC3BodyWalks2

namespace X86.Pilot.NC3BodyS152Walks
open X86.Sym X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks
@[expose] public section
theorem wPos_w : allWithin (run code jumps [168] 152 SPos) [(0, 0, 35584)] = true := by decide +kernel
end
end X86.Pilot.NC3BodyS152Walks

namespace X86.Pilot.NC3BodyS186Walks
open X86.Sym X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks
@[expose] public section
theorem wX_w : ∀ x < 5, allWithin (wX x) [(0, 0, 35584)] = true := by decide +kernel
end
end X86.Pilot.NC3BodyS186Walks

namespace X86.Pilot.NC3Model

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC3Kit

@[expose] public section

variable [AllocModel] [XHostV]

/-- A `memset` of `n` frame bytes from offset `o`, with its red zone: in the window. -/
theorem msW {m : MachineData} (hpre : Pre m) {o n : Nat} (hn : o + n ≤ 35584) :
    ∀ p, InRange (F m + BitVec.ofNat 64 o) n p ∨ InRange (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 40 p →
      Wt m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hz := NC3Zero.zoneP hpre
  have hfo := f_add hpre (o := o) (by omega)
  rintro p (h | h)
  · rw [inRange_iff (by rw [hfo]; omega_only [hn, g2, g3, g5]), hfo] at h
    exact covF hpre p (by omega_only [h]) (by omega_only [h, hn])
  · rw [inRange_iff (by rw [hz]; omega_only [g1, g2, g3, g4, g5]), hz] at h
    exact .inr (.inl (inRange_of_nat (by unfold KN; omega_only [g5]) (by omega_only [h, g1])
      (by unfold KN; omega_only [h, g1, g2, g3, g4])))

end

end X86.Pilot.NC3Model
