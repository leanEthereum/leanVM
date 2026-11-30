module

public import X86.Pilot.NC3Spec
public import X86.Cfg.SpecWLibc
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWBlock
public import X86.Cfg.SpecWNC15Kit
public import X86.Cfg.SpecWXTac2

/-!
# `product::polynomial`'s pool task, every step's writes confined: the window, the covers, the body's interface

`Wt m` is the Post's frame without the registry: the range's slots, the stack, the bytes not data memory at the entry.
Each walk writes the pushes (`covSA`), the frame (`covF`) or slot `i` (`covO`), each by a fresh decision (`w*_w`).
`BodyOkW`: `BodyOk` with every step confined.
-/

namespace X86.Pilot.NC3Model

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Alloc X86.AllocModel X86.Pilot.NC3Kit

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [36, 403] 10 SP) [(0, 0, 35584)] = true := by decide +kernel
theorem wI_w : allWithin (run code jumps [] 36 SI) [(0, 0, 35584)] = true := by decide +kernel
theorem wA_w : allWithin (run code jumps [] 43 SQ) [(0, 0, 35584)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [] 52 SM) [(0, 0, 35584)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [67, 385] 58 SB) [(0, 0, 35584)] = true := by decide +kernel
theorem wN_w : allWithin (run code jumps [36, 403] 385 SN) [(0, 0, 35584), (2, 0, 48)] = true := by decide +kernel
theorem wX_w : allWithin (run code jumps [] 403 SX) [] = true := by decide +kernel

section
variable [AllocModel]

/-- What every step may write: the range's slots, the stack, the bytes not data memory at the entry. -/
def Wt (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (outS m) (oN m) q ∨ InRange (T0 m) KN q ∨ m.dmem.get? q = none

variable [XHost]

/-- The frame. -/
theorem covF {m : MachineData} (hpre : Pre m) :
    ∀ a : BitVec 64, (F m).toNat + 0 ≤ a.toNat → a.toNat < (F m).toNat + 35584 → Wt m a := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun a h1 h2 => .inr (.inl (inRange_of_nat (by unfold KN; omega_only [g5]) (by omega_only [g1, h1])
    (by unfold KN; omega_only [h2, g2, g3, g4])))

/-- The pushes. -/
theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ a : BitVec 64, (SA m).toNat + 0 ≤ a.toNat → a.toNat < (SA m).toNat + 48 → Wt m a := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun a h1 h2 => .inr (.inl (inRange_of_nat (by unfold KN; omega_only [g5]) (by omega_only [h1, g1, g2])
    (by unfold KN; omega_only [h2, g3, g4])))

/-- Slot `i` of the range. -/
theorem covO {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    ∀ a : BitVec 64, (slotA m i).toNat + 0 ≤ a.toNat → a.toNat < (slotA m i).toNat + 48 → Wt m a := by
  obtain ⟨e, hle, hnw⟩ := NC3Done.slot_nat hpre h1 h2
  exact fun a ha1 ha2 => .inl (inRange_of_nat hnw (by omega) (by omega))

/-- The fold's body from directive 67, every step confined. -/
def BodyOkW (k : Nat) (c : Cf) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bc bp st, T67 k c m i j d0 sp bc bp st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => (∃ bc' bp', T67 k c m i (j + 1) d0 sp bc' bp' st') ∨
      ∃ bc' bp', A385 k c m i d0 sp bc' bp' st') st

end

end

end X86.Pilot.NC3Model
