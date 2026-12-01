module

public import X86.Pilot.NC10Model
public import X86.Pilot.NC10Walks
public import X86.Cfg.Tac2
public import X86.Pilot.HashManyGroup

/-!
# `New_call_10`'s entry: the pushes, the closure's copies, the first task's head or the return
-/

namespace X86.Pilot.NC10Entry

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_f142c997 X86.Pilot.NC10Walks X86.Pilot.NC10Model

@[expose] public section

theorem g384 (m : MachineData) : G m + BitVec.ofNat 64 384 = rspOf m := below_add _ _

section
variable [AllocModel]

/-- The places as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (G m).toNat + 384 = (rspOf m).toNat ∧ (WB m).toNat + WIN = (G m).toNat ∧ (G m).toNat + 392 ≤ 2 ^ 64 := by
  have h0 := hpre.sp
  have h1 := hpre.fNw
  unfold NoWrap at h1
  have e1 : (G m).toNat = (rspOf m).toNat - 384 := toNat_below (by omega_only [h0])
  have e2 : (WB m).toNat = (rspOf m).toNat - (WIN + 384) := toNat_below h0
  rw [e1]
  generalize (WB m).toNat = a at *
  generalize (rspOf m).toNat = r at *
  generalize WIN = b at *
  omega_only [h0, h1, e2]

/-- The frame: data memory, not wrapping. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (G m) 392 ∧ NoWrap (G m) 392 := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  have h1 := hpre.fNw
  unfold NoWrap at h1
  exact ⟨mapped_sub hpre.fMap hpre.fNw (by omega_only [g1]) (by omega_only [g1]), by unfold NoWrap; omega_only [g2]⟩

/-- A byte of the frame below the return address lies in `XT`'s window. -/
theorem g_xt {m : MachineData} (hpre : Pre m) {t : Nat} {p : BitVec 64} (h : InRange (G m) 384 p) : XT m t p := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  have n2 := hpre.fNw
  unfold NoWrap at n2
  rw [inRange_iff (by omega_only [g2])] at h
  exact .inl ((inRange_iff (by omega_only [g1, g2])).mpr ⟨by omega_only [g1, h], by omega_only [g1, h]⟩)

end

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.NC10Entry
