module

public import X86.Pilot.NewCall0SSteps5
public import X86.Pilot.NewCall0SSteps4
import all X86.Pilot.NewCall0W3
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `Enc`'s clones and its counter

`s839`, `s847`: the hasher at 1216 cloned to 2240 and back (`memcpy`); `s851`: the counter stored big endian at 136
and 208 (`bswap`, `movbe`), its four bytes at 208 absorbed by the hasher at 1216.
-/

namespace X86.Pilot.NewCall0SSteps6

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.HasherModel
  X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0W3 X86.Pilot.NewCall0SSteps5 X86.Pilot.NewCall0SSteps4

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData}

omit [XHostV] in
/-- A hasher in the frame through a change missing it. -/
theorem hv_off (hpre : Pre m) {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) {o : Nat}
    (ho : o + 344 ≤ 3376) (hY : ∀ q, Y q → q.toNat < (R m).toNat + 16 + o ∨ (R m).toNat + 16 + o + 344 ≤ q.toNat)
    {inp : List UInt8} (h : HVs d (SP m + BitVec.ofNat 64 o) inp) : HVs d' (SP m + BitVec.ofNat 64 o) inp :=
  HasherVal.congr h hf fun j hj hq => by
    have := hY _ hq
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at this
    omega

omit [XHostV] in
/-- A hasher in the frame copied. -/
theorem hv_copy (hpre : Pre m) {d d' : DataMem} (hk : Kept m.dmem d) (hk' : Kept m.dmem d') {o o' : Nat}
    (ho : o + 344 ≤ 3376) (ho' : o' + 344 ≤ 3376)
    (hb : bytesOf d' (SP m + BitVec.ofNat 64 o') 344 = bytesOf d (SP m + BitVec.ofNat 64 o) 344)
    {inp : List UInt8} (h : HVs d (SP m + BitVec.ofNat 64 o) inp) : HVs d' (SP m + BitVec.ofNat 64 o') inp := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hM := mapR hpre hk
  have hM' := mapR hpre hk'
  exact HasherVal.ofBytes h hb
    (part_ok hM.1 hM.2 (Kept.refl _) (by rw [sp_r, r_off hpre (by omega)]; omega)
      (by rw [sp_r, r_off hpre (by omega)]; omega)).1
    (part_ok hM'.1 hM'.2 (Kept.refl _) (by rw [sp_r, r_off hpre (by omega)]; omega)
      (by rw [sp_r, r_off hpre (by omega)]; omega)).1

end

end X86.Pilot.NewCall0SSteps6
