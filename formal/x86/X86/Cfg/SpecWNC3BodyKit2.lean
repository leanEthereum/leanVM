module

public import X86.Cfg.SpecWNC3BodyKit
public import X86.Pilot.NC3BodyS168Walks
public import X86.Pilot.NC3BodyS218W
public import X86.Pilot.NC3BodyS298Walks
public import X86.Pilot.NC3BodyS327Walks

/-!
# `product::polynomial`'s fold body, every step's writes confined: the later walks' decisions, the stack, the blocks

Each walk's writes by a fresh decision (`*_w`, in its walks' namespace); `covLo`: the stack below the frame's top;
`covBlk`: a block fresh since the task's head (the bits, the sums), not data memory at the entry.
-/

namespace X86.Pilot.NC3BodyS168Walks
open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks
@[expose] public section
theorem wE_w : ∀ e < 5, allWithin (wE e) [(0, 0, 35584)] = true := by decide +kernel
theorem wB_w : ∀ e < 5, allWithin (wB e) [(0, 0, 35584)] = true := by decide +kernel
theorem wF_w : allWithin (run code jumps [186] 175 SFin) [(0, 0, 35584)] = true := by decide +kernel
end
end X86.Pilot.NC3BodyS168Walks

namespace X86.Pilot.NC3BodyS218W
open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3BodyS218Defs
@[expose] public section
theorem pA_w : allWithin (run code jumps [241] 218 SA0) [] = true := by decide +kernel
theorem pB_w : allWithin (run code jumps cutsB 241 SB0) [(0, 0, 35584), (2, 0, 48)] = true := by decide +kernel
end
end X86.Pilot.NC3BodyS218W

namespace X86.Pilot.NC3BodyS298Walks
open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks
@[expose] public section
theorem wA_w : allWithin (run code jumps [] 298 SA0) [(0, 0, 35584)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [298, 327] 312 SB0) [(0, 0, 35584)] = true := by decide +kernel
end
end X86.Pilot.NC3BodyS298Walks

namespace X86.Pilot.NC3BodyS327Walks
open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks
@[expose] public section
theorem wC_w : allWithin (run code jumps [] 327 SC) [(0, 0, 35584)] = true := by decide +kernel
theorem wD_w : allWithin (run code jumps [327, 67, 385] 346 SD) [(2, 0, 256)] = true := by decide +kernel
end
end X86.Pilot.NC3BodyS327Walks

namespace X86.Pilot.NC3Model

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC3Kit

@[expose] public section

variable [AllocModel] [XHost]

/-- The stack from its bottom to the frame's top: in the window. -/
theorem covLo {m : MachineData} (hpre : Pre m) (p : BitVec 64) (h : Lo m p) : Wt m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  unfold Lo at h
  exact .inr (.inl (inRange_of_nat (by unfold KN; omega_only [g5]) (by omega_only [h])
    (by unfold KN; omega_only [h, g2, g3, g4])))

omit [XHost] in
/-- A block fresh since `d0`, `m`'s memory kept to `d0`: not data memory at the entry, in the window. -/
theorem covBlk {m : MachineData} {d0 : DataMem} (hk0 : Kept m.dmem d0) {p : BitVec 64} {n : Nat}
    (hf : ∀ b < n, d0.get? (p + BitVec.ofNat 64 b) = none) (hnw : NoWrap p n) (a : BitVec 64)
    (h1 : p.toNat ≤ a.toNat) (h2 : a.toNat < p.toNat + n) : Wt m a := by
  unfold NoWrap at hnw
  have e : p + BitVec.ofNat 64 (a.toNat - p.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  exact .inr (.inr (NC15Model.none_back hk0 (e ▸ hf _ (by omega))))

end

end X86.Pilot.NC3Model
