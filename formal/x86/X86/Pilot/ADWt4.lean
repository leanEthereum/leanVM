module

public import X86.Pilot.ADWt3

/-!
# `aggregate_deferred_claims`'s weights: `axpy`'s precondition for any length (`ax_pre2`)
-/

namespace X86.Pilot.ADWt

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`axpy` of `N` elements** at RDI and R8, both outside the window, each byte `sums`' entry block's or not data
memory at the entry. -/
theorem ax_pre2 (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (hsp : rspOf d = R0 m) {N : Nat}
    (hN0 : 0 < N) (hNl : 16 * N < 2 ^ 64)
    (hsi : reg d .rsi = BitVec.ofNat 64 N) (h9 : reg d .r9 = BitVec.ofNat 64 N)
    (hyM : Mapped d.dmem (reg d .rdi) (16 * N)) (hyN : NoWrap (reg d .rdi) (16 * N))
    (hxM : Mapped d.dmem (reg d .r8) (16 * N)) (hxN : NoWrap (reg d .r8) (16 * N))
    (hyx : Apart (reg d .rdi) (16 * N) (reg d .r8) (16 * N))
    (hyW : (reg d .rdi).toNat + 16 * N ≤ (W K m).toNat ∨ (rspOf m).toNat + 8 ≤ (reg d .rdi).toNat)
    (hxW : (reg d .r8).toNat + 16 * N ≤ (W K m).toNat ∨ (rspOf m).toNat + 8 ≤ (reg d .r8).toNat)
    (hy0 : ∀ j < 16 * N, InAny [sBlk m] (reg d .rdi + BitVec.ofNat 64 j) ∨
      m.dmem.get? (reg d .rdi + BitVec.ofNat 64 j) = none)
    (hx0 : ∀ j < 16 * N, InAny [sBlk m] (reg d .r8 + BitVec.ofNat 64 j) ∨
      m.dmem.get? (reg d .r8 + BitVec.ofNat 64 j) = none) : FieldAxpy.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hn : FieldAxpy.n d = N := by
    unfold FieldAxpy.n; rw [hsi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hF : (FieldAxpy.F d).toNat = (R0 m).toNat - 64 := by
    unfold FieldAxpy.F; rw [hsp, toNat_below (by omega)]
  have e1 : (W K m).toNat ≤ (FieldAxpy.F d).toNat := by omega
  have e2 : (FieldAxpy.F d).toNat + 72 ≤ (rspOf m).toNat + 8 := by omega
  have mT : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have hTm : Mapped m.dmem FieldMul.tableAddr 16 := (hpre.roMap _ mT).1
  have hyN' := hyN
  have hxN' := hxN
  unfold NoWrap at hyN' hxN'
  refine ⟨h9.trans hsi.symm, ?_, ?_, ?_, ?_, ?_, ?_, h.map hpre mT, ro_nw hpre mT, by simpa using hpre.tAl,
    by rw [hsp]; omega, (win_part hpre h.win e1 e2).1, (win_part hpre h.win e1 e2).2, ?_, ?_,
    ro_apart hpre mT (by simp) e1 e2, ?_, ?_⟩ <;> simp -failIfUnchanged only [hn, FieldAxpy.y, FieldAxpy.x]
  · exact hNl
  · exact hyM
  · exact hyN
  · exact hxM
  · exact hxN
  · exact hyx
  · unfold Apart; omega
  · unfold Apart; omega
  · exact (nb_ro hpre hy0 hyN mT (Nat.le_refl _) (Nat.le_refl _) (by omega) (by simp)).symm
  · exact (nb_ro hpre hx0 hxN mT (Nat.le_refl _) (Nat.le_refl _) (by omega) (by simp)).symm

end

end

end X86.Pilot.ADWt
