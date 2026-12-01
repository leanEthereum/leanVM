module

public import X86.Pilot.OSWEntry

/-!
# `slot_weights`: `eq_table`'s precondition at its call

`eqPre`: at the call (RSP at the frame's base, the output slot at 72, the point's tail and its length in RSI and
RDX), memory changed only inside the window since the entry, `EqTab.Pre D` holds: its window and the slot are parts
of ours, the three tables `Tb`'s.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

/-- A word apart from the window, kept by a change inside it. -/
theorem keep_win {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem}
    (hf : SameOutside m.dmem d (Win D m)) {a : BitVec 64} {n o : Nat} (hN : NoWrap a n)
    (ha : Apart a n (W (fr D) m) (stack + fr D + 8)) (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  have w0 := hs.wNw
  unfold NoWrap at hN w0
  unfold Apart at ha
  refine keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => ?_
  rw [Win, inRange_iff hs.wNw] at hp
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The same at offset zero. -/
theorem keep_win0 {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem}
    (hf : SameOutside m.dmem d (Win D m)) {a : BitVec 64} {n : Nat} (hN : NoWrap a n)
    (ha : Apart a n (W (fr D) m) (stack + fr D + 8)) (ho : 8 ≤ n) : word d a = word m.dmem a := by
  have h := keep_win hs hf hN ha (o := 0) ho
  rwa [BitVec.add_zero] at h

end

section
variable [XHostV] [AllocModel]

/-- `eq_table`'s window and slot: numbers. -/
theorem eq_nums {D : Nat} {m : MachineData} (hpre : Pre D m) :
    EqTab.Z D (nE m) ≤ (B m).toNat ∧ (W (fr D) m).toNat ≤ (B m).toNat - EqTab.Z D (nE m) ∧
      (B m).toNat + 96 ≤ (rspOf m).toNat + 8 ∧ (B m).toNat % 16 = 8 := by
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hpre.stk
  have hz : EqTab.Z D (nE m) = 112 * (nE m / 10) + stack + D + 176 := rfl
  have h58 := hpre.n58
  have hal := hpre.al
  have e := fr_eq D
  have : nE m / 10 ≤ 5 := by omega
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- A table `Tb` at the call: `EqTab.Tbl`. -/
theorem tbl_of {D : Nat} {m d : MachineData} (hpre : Pre D m) {t : BitVec 64} (ht : Tb D m t)
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (Win D m)) (hsp : rspOf d = B m)
    (hdi : reg d .rdi = B m + BitVec.ofNat 64 72) (hdx : reg d .rdx = BitVec.ofNat 64 (nE m)) :
    EqTab.Tbl D d t := by
  have hs := hpre.stk
  obtain ⟨hz, hzW, h96, -⟩ := eq_nums hpre
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have hn : EqTableSerial.nOf d = nE m := by
    unfold EqTableSerial.nOf
    rw [hdx, BitVec.toNat_ofNat]
    have := hpre.n58
    omega
  have hK : (EqTab.K D d).toNat = (B m).toNat - EqTab.Z D (nE m) := by
    unfold EqTab.K
    rw [hn, hsp]
    exact toNat_below hz
  have hO : (EqTableSerial.outOf d).toNat = (B m).toNat + 72 := by
    unfold EqTableSerial.outOf
    rw [hdi, toNat_add_ofNat _ _ (by omega)]
  have hw := ht.win
  unfold Apart at hw
  refine ⟨ht.map.of_kept hk, ht.nw, ht.al, ?_, ?_, ?_, ht.g, ?_⟩
  · rw [keep_win0 hs hf ht.nw ht.win (by decide)]; exact ht.w0
  · rw [keep_win hs hf ht.nw ht.win (by decide)]; exact ht.w1
  · unfold Apart; rw [hK, hn]; omega_only [hw, hzW, hz, hB, hW, hsp0]
  · unfold Apart; rw [hO]; omega_only [hw, hB, hW, h96, hsp0, fr_eq D]

/-- **`eq_table`'s precondition at the call.** -/
theorem eqPre {D : Nat} {m d : MachineData} (hpre : Pre D m) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (Win D m)) (hsp : rspOf d = B m) (hdi : reg d .rdi = B m + BitVec.ofNat 64 72)
    (hsi : reg d .rsi = rE m) (hdx : reg d .rdx = BitVec.ofNat 64 (nE m)) (hdf : d.df = false) : EqTab.Pre D d := by
  have hs := hpre.stk
  obtain ⟨hz, hzW, h96, hal⟩ := eq_nums hpre
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have hn : EqTableSerial.nOf d = nE m := by
    unfold EqTableSerial.nOf
    rw [hdx, BitVec.toNat_ofNat]
    have := hpre.n58
    omega
  have hK : (EqTab.K D d).toNat = (B m).toNat - EqTab.Z D (nE m) := by
    unfold EqTab.K
    rw [hn, hsp]
    exact toNat_below hz
  have hO : EqTableSerial.outOf d = B m + BitVec.ofNat 64 72 := hdi
  have hO' : (EqTableSerial.outOf d).toNat = (B m).toNat + 72 := by rw [hO, toNat_add_ofNat _ _ (by omega)]
  have hR : EqTableSerial.rP d = rE m := hsi
  have rw' := hpre.rW
  have gw := hs.wG
  unfold Apart at rw' gw
  obtain ⟨kM, kN⟩ := win_part hs hk (b := EqTab.K D d) (n := EqTab.Z D (EqTableSerial.nOf d) + 8)
    (by rw [hK]; exact hzW) (by rw [hK, hn]; omega_only [hz, hB, hr8])
  obtain ⟨oM, oN⟩ := win_part hs hk (b := EqTableSerial.outOf d) (n := 24) (by rw [hO']; omega_only [hzW, hz])
    (by rw [hO']; omega_only [h96])
  refine ⟨?_, ?_, kM, kN, ?_, ?_, oM, oN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tbl_of hpre hpre.t1 hk hf hsp hdi hdx,
    tbl_of hpre hpre.t2 hk hf hsp hdi hdx, tbl_of hpre hpre.t3 hk hf hsp hdi hdx, hdf, hpre.z32⟩
  · rw [hn, hsp]; exact hz
  · rw [hsp]; exact hal
  · unfold Apart; rw [hK, hn]; omega_only [gw, hzW, hz, hW, hsp0, hB]
  · rw [hn]; exact hpre.n58
  · unfold Apart; rw [hK, hO', hn]; omega_only [hz]
  · unfold Apart; rw [hO']; omega_only [gw, hzW, hz, hW, h96, hsp0, hB, fr_eq D]
  · rw [hR, hn]; exact hpre.rM.of_kept hk
  · rw [hR, hn]; exact hpre.rN
  · unfold Apart; rw [hR, hK, hn]; omega_only [rw', hzW, hz, hW, hsp0, hB]
  · rw [hR, hn]; exact hpre.rG
  · unfold Apart; rw [hR, hO', hn]; omega_only [rw', hzW, hz, hW, h96, hsp0, hB, fr_eq D]

end

end

end X86.Pilot.OSW
