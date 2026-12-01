module

public import X86.Pilot.ADRows13

/-!
# `aggregate_deferred_claims`'s rows: after `dispatch` (`disp_after`)

`dispatch` writes the buffer and its own window below the return slot; the vectors, the frame and `Body` kept, the
buffer's entries the model's rows: `B421`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- The family's dot products read the slice and the rows only. -/
theorem dv_congr {d d' : DataMem} {a : ADFam.Addr}
    (hl : ∀ j < 16384, d'.get? (a.Lp + BitVec.ofNat 64 j) = d.get? (a.Lp + BitVec.ofNat 64 j))
    (hr : ∀ j < 8192 * a.nr, d'.get? (a.R + BitVec.ofNat 64 j) = d.get? (a.R + BitVec.ofNat 64 j)) {i : Nat}
    (hi : i < a.nr) : ADFam.dvOf d' a i = ADFam.dvOf d a i := by
  unfold ADFam.dvOf dotV
  have hw : ∀ j < 1024, ADFam.wv d' a j = ADFam.wv d a j := fun j hj => ADFam.word128_agree fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hl _ (by omega)
  have hrw : ∀ j < 1024, ADFam.rv d' a i j = ADFam.rv d a i j := fun j hj => word_congr fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have : 1024 * i + j < 1024 * a.nr := by omega
    exact hr _ (by omega)
  rw [ADFam.dotC_congr 1024 hw hrw, ADFam.dotC_congr (c := 0) 1024 hw hrw]

/-- **`dispatch`'s writes**, as numbers: the buffer, its window below the return slot. -/
theorem disp_w (hpre : Pre K Kc m) {d1 : MachineData} {a : ADFam.Addr} (ha : ADFam.DAt a d1)
    (hsp1 : rspOf d1 = R0 m) (hD : D + 200 ≤ Kc) {dv : Nat → V} {p : BitVec 64}
    (h : (ADFam.fam a dv).out d1 0 (DispatchKit.nOf d1) p ∨ DispatchKit.Win D (ADFam.fam a dv) d1 p) :
    InRange a.P (16 * a.nr) p ∨ ((W K m).toNat ≤ p.toNat ∧ p.toNat < (R0 m).toNat) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hn : DispatchKit.nOf d1 = a.nr := by
    unfold DispatchKit.nOf; rw [ha.n, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := ha.nr; omega)
  rcases h with h | h
  · refine .inl ?_
    have h' : InRange (a.P + BitVec.ofNat 64 (16 * 0)) (16 * (DispatchKit.nOf d1 - 0)) p := h
    rw [hn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  · refine .inr ?_
    have h' : InRange (X86.End.stackWin (D + 200) d1) (D + 200) p := h
    have e : (X86.End.stackWin (D + 200) d1).toNat = (R0 m).toNat - (D + 200) := by
      unfold X86.End.stackWin; rw [hsp1, toNat_below (by omega)]
    rw [inRange_iff (by rw [e]; omega), e] at h'
    omega

end

end

end X86.Pilot.ADRows
