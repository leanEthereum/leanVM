module

public import X86.Pilot.EqTableSerialHdr

/-!
# `multilinear::eq_table_serial`: the outer head, `r_i` into XMM1 and XMM2, the inner count `2^i`
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_eq_table_serial_5b3c2f89
open X86.Pilot.LayerMulAdd (tV tVal tV_val ev4)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- `r_i`'s words at a point past `calloc`. -/
theorem rWords {m : MachineData} (hpre : Pre m) {q : BitVec 64} {d : MachineData} (hc : Com m q d) {i : Nat}
    (hi : i < nOf m) :
    word d.dmem (rP m + BitVec.ofNat 64 (16 * i)) = (rV m i).1 ∧
      word d.dmem (rP m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) = (rV m i).2 := by
  have hr := hpre.rO
  have e0 := keepC hpre hc.fresh hc.frame hpre.rMap hpre.rNw hpre.rG hpre.rW hr (o := 16 * i) (by omega)
  have e8 := keepC hpre hc.fresh hc.frame hpre.rMap hpre.rNw hpre.rG hpre.rW hr (o := 16 * i + 8) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at e8
  exact ⟨e0, e8⟩

/-- The outer head's environment: the frame, `r_i`. -/
abbrev EO (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(R 48 m, 56), (rP m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) 0

end

end

end X86.Pilot.EqTableSerial
