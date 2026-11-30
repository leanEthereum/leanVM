module

public import X86.Pilot.ADRows15
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the dot products (403 to 421)

The walk `v403` (the closure at frame offset 256, the slice's pointer at 32) and `dispatch` over `13 P` rows with
`dot_rows`' task: `B421`. `dispatch`'s frames take `D` bytes of the window below the return slot (`D + 200 ≤ Kc`).
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADRw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`dispatch`'s window** misses the family's inputs and outputs. -/
theorem dap (hpre : Pre K Kc m) {k n : Nat} {P : BitVec 64} {st : MachineState} (hA : B403 k K m n P st)
    {d1 : MachineData} (hsp1 : rspOf d1 = R0 m) (hD : D + 200 ≤ Kc) :
    ∀ p, InRange (X86.End.stackWin (D + 200) d1) (D + 200 + 8) p →
      ¬(ADFam.RO (adr m st.data.dmem P) p ∨ InRange (adr m st.data.dmem P).P (16 * (adr m st.data.dmem P).nr) p) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  obtain ⟨eR, tN, eT⟩ := rows_in hpre
  have hkl := hpre.kLo
  have e : (X86.End.stackWin (D + 200) d1).toNat = (R0 m).toNat - (D + 200) := by
    unfold X86.End.stackWin; rw [hsp1, toNat_below (by omega)]
  have hll := le_len hA.le
  obtain ⟨-, lN, lE, lW, -⟩ := el_part hpre hA.hp (v := fa m 208)
    (List.mem_append_right _ (List.mem_singleton_self _)) (o := 0) (n := 16384) (by decide) (by omega)
  rw [BitVec.add_zero] at lN lE
  unfold NoWrap at lN
  have aTW := ro_win hpre (r := (tbP m, 8 * nW m)) (by simp [roL]) (by dsimp only; omega)
  dsimp only at aTW
  unfold Apart at aTW
  have aPW := ex_fix hA.hp (x := (P, 208 * per m)) (List.mem_singleton_self _) (r := (W K m, stack + K + 8))
    (by simp [fixL]) (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
  dsimp only at aPW
  unfold Apart at aPW
  have hpn := hA.pn
  unfold NoWrap at hpn
  have f80 := (fa_win hpre (o := 80) (n := 0) (by decide)).1
  have f184 := (fa_win hpre (o := 184) (n := 0) (by decide)).1
  have f256 := (fa_win hpre (o := 256) (n := 0) (by decide)).1
  intro p hp hx
  rw [inRange_iff (by rw [e]; omega), e] at hp
  rcases hx with (h | h | h | h | h) | h
  · rw [inRange_iff (by dsimp only [adr]; omega)] at h; dsimp only [adr] at h; omega
  · rw [inRange_iff (by dsimp only [adr]; omega)] at h; dsimp only [adr] at h; omega
  · rw [inRange_iff (by dsimp only [adr]; omega)] at h; dsimp only [adr] at h; omega
  · rw [inRange_iff (by dsimp only [adr]; omega)] at h; dsimp only [adr] at h; omega
  · rw [inRange_iff (by dsimp only [adr]; omega)] at h; dsimp only [adr] at h; omega
  · rw [inRange_iff (by dsimp only [adr]; omega)] at h; dsimp only [adr] at h; omega

end

end

end X86.Pilot.ADRows
