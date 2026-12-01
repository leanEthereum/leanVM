module

public import X86.Pilot.WhirCommitPDMRDefs

/-!
# `New_call_24`: the geometry and the model's arithmetic
-/

namespace X86.Pilot.NC24.R

open X86.Sym X86.Pilot.HashManyCall X86.Cfg
open X86.Pilot.KeccakF (tbl)

@[expose] public section

section
variable [XHostV]

/-- The stack's places as numbers. -/
theorem geo {m : MachineData} (hpre : PreR m) :
    (K m).toNat = (rspOf m).toNat - 3104 ∧ (B m).toNat = (rspOf m).toNat - 80 ∧ 3104 ≤ (rspOf m).toNat ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.kLo
  have hn := hpre.kNw
  have hk : (K m).toNat = (rspOf m).toNat - 3104 := toNat_below h
  unfold NoWrap at hn
  exact ⟨hk, toNat_below (by omega), h, by omega⟩

/-- The frame: mapped in any memory keeping the entry's, not wrapping. -/
theorem frame_ok {m : MachineData} (hpre : PreR m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 88 ∧ NoWrap (B m) 88 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- A chunk of the range: nonempty, in the parents, its children in range. -/
theorem chunk {m : MachineData} (hpre : PreR m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    0 < cnt m i ∧ cnt m i ≤ wd m ∧ wd m * i + cnt m i ≤ plen m ∧ 2048 * i + 2 * cnt m i ≤ clen m ∧
      32 * plen m < 2 ^ 63 ∧ 32 * clen m < 2 ^ 64 := by
  obtain ⟨a, b⟩ := hpre.ch i h1 h2
  have := hpre.pLt
  have := hpre.cLt
  unfold cnt at *
  have := hpre.w0
  refine ⟨by omega, by omega, by omega, b, by omega, by omega⟩

/-- The earlier chunks are whole: `cnt = w`. -/
theorem cnt_full {m : MachineData} (hpre : PreR m) {i j : Nat} (h1 : sOf m ≤ i) (hj : j < i) (h2 : i < eOf m) :
    cnt m j = wd m := by
  obtain ⟨a, -⟩ := hpre.ch i h1 h2
  have : wd m * (j + 1) ≤ wd m * i := Nat.mul_le_mul_left _ hj
  unfold cnt
  rw [Nat.mul_succ] at this
  omega

end

end

end X86.Pilot.NC24.R
