module

public import X86.Pilot.LeafBalanceRoundFresh

/-!
# `prove_balance`: `eq_table`'s precondition at a round's calls

`etPre`: at a call from the frame's base (the return address at `B m - 8`) after a walk in the frame, with the
output a frame vector (1816 or 1840), at most 48 coordinates, `r` inside a block apart from the stack and the
registry: `EqTab.Pre D` (its stack window inside the stack, for `D + 640 ≤ K`; the tables from `Pre.tb`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)
open X86.Pilot.EqTableSerial (nOf rP)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K D : Nat} {m : MachineData}

/-- A read-only table byte is untouched by the body and a frame walk. -/
theorem rd_keep (hpre : Pre C I K m) (hK : 32 ≤ K) {st : MachineState} (hbd : Body K m st)
    {lim : List (Nat × Nat × Nat)} (hlim : limOk lim = true) {d1 : DataMem}
    (hf1 : SameOutside st.data.dmem d1 (FW m lim)) {q : BitVec 64} (hq : Rd K m q) : d1.get? q = m.dmem.get? q := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := hq
  rw [hf1 q fun hx => h2 (fw_stack hpre hK hlim hx)]
  refine hbd.fr q fun hw => ?_
  rcases hw with hw | hw | hw | hw | hw | hw
  · exact h4 hw
  · exact h2 hw
  · exact h3 hw
  · rw [hw] at h1; exact absurd h1 (by decide)
  · exact h5 hw
  · exact h7 hw

/-- **`eq_table`'s precondition** at a call from the frame's base after a walk in the frame. -/
theorem etPre (hpre : Pre C I K m) (hKe : D + 640 ≤ K) {st : MachineState} (hbd : Body K m st)
    {lim : List (Nat × Nat × Nat)} (hlim : limOk lim = true) {d1 : MachineData}
    (hf1 : SameOutside st.data.dmem d1.dmem (FW m lim)) (hk1 : Kept st.data.dmem d1.dmem)
    (hs1 : (rspOf d1).toNat = (B m).toNat - 8) (hdf : d1.df = st.data.df) {o : Nat} (ho : o + 24 ≤ 2400)
    (hdi : EqTableSerial.outOf d1 = fa m o) (hn : nOf d1 ≤ 48) {pb : BitVec 64} {pn : Nat}
    (hpM : Mapped st.data.dmem pb pn)
    (hpN : NoWrap pb pn) (hpS : Apart pb pn (Stack K m).1 (Stack K m).2) (hpG : Apart pb pn base size)
    (hpn : pn ≠ 0) (hr : (pb.toNat ≤ (rP d1).toNat ∧ (rP d1).toNat + 16 * nOf d1 ≤ pb.toNat + pn) ∨
      (nOf d1 = 0 ∧ (rP d1).toNat = 0)) :
    EqTab.Pre D d1 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hZ : EqTab.Z D (nOf d1) ≤ stack + D + 624 := by unfold EqTab.Z; omega
  have hZ0 : stack + D + 176 ≤ EqTab.Z D (nOf d1) := by unfold EqTab.Z; omega
  have hKn : (EqTab.K D d1).toNat = (B m).toNat - 8 - EqTab.Z D (nOf d1) := by
    unfold EqTab.K; rw [toNat_below (by omega), hs1]
  obtain ⟨wM, wN⟩ := stack_part hpre hbd (b := EqTab.K D d1) (n := EqTab.Z D (nOf d1) + 8)
    (by rw [hKn, g4]; omega) (by rw [hKn, g4, g5]; omega)
  have hWS : ∀ q, InRange (EqTab.K D d1) (EqTab.Z D (nOf d1) + 8) q → InRange (Stack K m).1 (Stack K m).2 q :=
    fun q hq => by
      rw [X86.Sym.inRange_iff wN, hKn] at hq
      rw [inStack_iff hpre, g4, g5]
      omega
  have hfo := fa_toNat hpre (m := m) (o := o) (by omega)
  obtain ⟨oM, oN⟩ := stack_part hpre hbd (b := fa m o) (n := 24) (by rw [hfo, g4]; omega)
    (by rw [hfo, g4, g5]; omega)
  have hsG := (LeafBalanceStepKit.stack_ok hpre).2
  have tbl : ∀ t ∈ [EqTab.T1, EqTab.T2, EqTab.T3], EqTab.Tbl D d1 t := by
    intro t ht
    obtain ⟨⟨tn, trd⟩, tal, tw0, tw1, tG⟩ := hpre.tb t ht
    have hk : ∀ i < 16, d1.dmem.get? (t + BitVec.ofNat 64 i) = m.dmem.get? (t + BitVec.ofNat 64 i) := fun i hi =>
      rd_keep hpre (by omega) hbd hlim hf1 (trd i hi)
    refine ⟨fun i hi => ?_, tn, tal, ?_, ?_, ?_, tG, ?_⟩
    · obtain ⟨h1, -, -, -, -, -, h7⟩ := trd i hi
      exact hk1 _ (hbd.ko _ h7 h1)
    · rw [← tw0]; exact word_congr fun i hi => hk i (by omega)
    · rw [← tw1]
      exact word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk (8 + i) (by omega)
    · exact (apart_of_out wN (by omega) (by decide) fun i hi h => (trd i hi).2.1 (hWS _ h)).symm
    · rw [hdi]
      have hfoN : NoWrap (fa m o) 24 := oN
      exact (apart_of_out hfoN (by decide) (by decide) fun i hi h => (trd i hi).2.1 (by
        show InRange _ _ (t + BitVec.ofNat 64 i)
        rw [inStack_iff hpre, g4, g5]
        rw [X86.Sym.inRange_iff hfoN, hfo] at h
        omega)).symm
  unfold Apart at hpS hpG
  unfold NoWrap at hpN
  rw [g4, g5] at hpS
  have hrM : Mapped d1.dmem (rP d1) (16 * nOf d1) := by
    rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, -⟩
    · exact (mapped_sub hpM (by unfold NoWrap; omega) hr1 hr2).of_kept hk1
    · exact fun i hi => absurd hi (by omega)
  refine ⟨by rw [hs1]; omega, by rw [hs1]; omega, wM.of_kept hk1, wN, ?_, by omega, ?_, ?_, ?_, ?_, hrM,
    by unfold NoWrap; omega, ?_, ?_, ?_, tbl _ (by simp), tbl _ (by simp), tbl _ (by simp),
    hdf.trans (hbd.df.trans hpre.stk.df), hpre.z32⟩
  · exact (apart_in hsG.symm (by rw [hKn, g4]; omega) (by rw [hKn, g4, g5]; omega)).symm
  · rw [hdi]; exact oM.of_kept hk1
  · rw [hdi]; exact oN
  · rw [hdi]; unfold Apart; rw [hfo, hKn]; omega
  · rw [hdi]; exact (apart_in hsG.symm (by rw [hfo, g4]; omega) (by rw [hfo, g4, g5]; omega)).symm
  · unfold Apart; rw [hKn]; omega
  · unfold Apart; omega
  · rw [hdi]; unfold Apart; rw [hfo]; omega

omit [XHost] [AllocModel] in
/-- An address `16 a` into a block not wrapping: its value, or the block's end at `2^64` with nothing after. -/
theorem rp_cases {pb : BitVec 64} {cap a n : Nat} (hN : NoWrap pb (16 * cap)) (h : a + n ≤ cap) :
    (pb + BitVec.ofNat 64 (16 * a)).toNat = pb.toNat + 16 * a ∨
      (n = 0 ∧ (pb + BitVec.ofNat 64 (16 * a)).toNat = 0) := by
  unfold NoWrap at hN
  by_cases hlt : pb.toNat + 16 * a < 2 ^ 64
  · exact .inl (X86.Sym.toNat_add_ofNat _ _ hlt)
  · refine .inr ⟨by omega, ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

end

end

end X86.Pilot.LeafBalanceRound
