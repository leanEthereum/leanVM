module

public import X86.Pilot.Padding
public import X86.Pilot.FromElemF64Lv

/-!
# `Table::padding` with the registry kept: the tail jump

`PostV`: `Post` with every registry entry at a data byte kept but the result buffer's. The tail jump
(`tailLeafV`) by `from_elem`'s `PostLv` (every width is nonzero).
-/

namespace X86.Pilot.Padding

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Pilot.ExtKit X86.Code.F.Padding_979ccbd7
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)

@[expose] public section

section
variable [AllocModel]

/-- `Post`, and every registry entry at a data byte kept but the result buffer's. -/
def PostV (m m' : MachineData) : Prop :=
  Post m m' ∧ ∀ q, q ≠ ptrO m m' → (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q

def RetV (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

/-- Every registry entry at a data byte of `m` kept in `d` but `p`'s. -/
def LvP (m : MachineData) (p : BitVec 64) (d : DataMem) : Prop :=
  ∀ q, q ≠ p → (m.dmem.get? q).isSome → live d q = live m.dmem q

end

variable [AllocModel] [XHostV]

/-- **The tail jump** (`tailLeaf`), every registry entry at a data byte kept but the result's. -/
theorem tailLeafV {k : Nat} (hfe : Spec (Labels.label feL) FromElemF64.Pre FromElemF64.PostLv) {m : MachineData}
    (hpre : Pre m) (ht : tOf m ≠ 5) {st1 : MachineState} (hm1 : Match (E0 k m) w0.S0 st1.data)
    (hpc1 : st1.pc = Labels.label feL) : Eventually (stepX) (RetV m) st1 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hwf := env0 (k := k) hpre
  have t6 := hpre.t6
  have nN := hpre.nNw
  unfold NoWrap at nN
  have e : (tbl nL + BitVec.ofNat 64 (8 * tOf m)).toNat = (tbl nL).toNat + 8 * tOf m :=
    toNat_add_ofNat _ _ (by omega_only [nN, t6])
  have mT : Mapped m.dmem (tbl nL + BitVec.ofNat 64 (8 * tOf m)) 8 :=
    (part_ok hpre.nMap hpre.nNw (Kept.refl _) (by omega_only [e]) (by omega_only [e, t6])).1
  have hn92 : nOf m ≤ 92 := by
    unfold nOf
    generalize tOf m = t
    rcases t with _ | _ | _ | _ | _ | _ | t <;> simp [widths]
  ok_split w0_tail with hcs hsi hsp hkd hww hrg
  rcases st1 with ⟨d1, pc1⟩
  dsimp only at hpc1 hm1
  subst hpc1
  have hk1 : Kept m.dmem d1.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem d1.dmem (fun q => (F m).toNat + 472 ≤ q.toNat ∧ q.toNat < (F m).toNat + 512) :=
    (frR hm1 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; exact ⟨h1, h2⟩
  have hsp1 : rspOf d1 = rspOf m := by reg_fast [E0, f512] []
  have hsi1 : d1.regs.get64 .rsi = BitVec.ofNat 64 (nOf m) := by
    rw [reg_of hm1 hsi]
    show (E0 k m).load 1 0 8 = _
    unfold E0
    rw [load_eq (r := 1) rfl mT (by decide), BitVec.add_zero]
    exact hpre.nAt _ t6
  have hdi1 : d1.regs.get64 .rdi = outOf m := by reg_fast [outOf, E0] []
  have hcs1 : ∀ r, calleeSaved r = true → d1.regs.get64 r = m.regs.get64 r := hm1.calleeSaved hcs
  have hdf1 : d1.df = m.df := hm1.df
  have hW' : (rspOf m - BitVec.ofNat 64 (stack + 296)).toNat = (rspOf m).toNat - (stack + 296) :=
    toNat_below (by omega_only [g3])
  have hWd : FromElemF64.W d1 = rspOf m - BitVec.ofNat 64 (stack + 296) := by unfold FromElemF64.W; rw [hsp1]
  have hWn : NoWrap (rspOf m - BitVec.ofNat 64 (stack + 296)) (stack + 304) := by
    unfold NoWrap; omega_only [hW', g1, g3, g4]
  have hG := hpre.wG
  have oW := hpre.oW
  unfold Apart at hG oW
  have ho : FromElemF64.outOf d1 = outOf m := hdi1
  have hnd : FromElemF64.nOf d1 = nOf m := by
    show (d1.regs.get64 .rsi).toNat = _
    rw [hsi1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn92 (by decide))
  have hP : FromElemF64.Pre d1 := by
    refine ⟨by rw [hsp1]; omega_only [g3], by rw [hsp1]; exact hpre.al, ?_, by rw [hWd]; exact hWn,
      by rw [hWd]; unfold Apart; omega_only [hW', g1, g3, hG], by rw [ho]; exact hpre.oMap.of_kept hk1,
      by rw [ho]; exact hpre.oNw, by rw [ho, hWd]; unfold Apart; omega_only [hW', g1, g3, oW],
      by rw [ho]; exact hpre.oG, by rw [hnd]; omega, hdf1.trans hpre.df⟩
    rw [hWd]
    exact (mapped_sub hpre.wMap hpre.wNw (by omega_only [hW', g1, g3]) (by omega_only [hW', g1, g3])).of_kept hk1
  have hFn : (F m).toNat + 520 ≤ 2 ^ 64 := by omega_only [g1, g2, g3, g4]
  have hret : retOf d1 = retOf m := by
    show Int64.ofBitVec (word d1.dmem (rspOf d1)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hsp1, hf1.word fun i hi h => by
      rw [← f512, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
      omega]
  have hnone : ∀ q, d1.dmem.get? q = none → m.dmem.get? q = none := fun q hq => by
    by_cases h : (F m).toNat + 472 ≤ q.toNat ∧ q.toNat < (F m).toNat + 512
    · exfalso
      have hmF : Mapped m.dmem (F m) 520 :=
        (part_ok hpre.wMap hpre.wNw (Kept.refl _) (by omega_only [g1, g2, g3]) (by omega_only [g1, g2, g3, g4])).1
      have e2 : F m + BitVec.ofNat 64 (q.toNat - (F m).toNat) = q := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
      have := hk1 _ (hmF (q.toNat - (F m).toNat) (by omega))
      rw [e2, hq] at this
      exact absurd this (by decide)
    · rw [← hf1 q h]; exact hq
  refine (hfe d1 hP).bind fun st hst => .done _ ?_
  obtain ⟨hpc, hsp, hqV⟩ := hst
  have hlv := hqV.2
  have hq := hqV.1
  obtain ⟨hlen, hcap, hcap8, hfr, hz, hlive, hsame, hsv⟩ := hq
  simp only [FromElemF64.capO, FromElemF64.ptrO] at hcap hcap8 hfr hz hlive
  rw [ho] at hlen hcap hcap8 hfr hz hlive hsame
  rw [hnd] at hcap hz
  have hl1 : ∀ q, live d1.dmem q = live m.dmem q := MallocKit.live_eq hf1 fun i hi h => by
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    rw [toNat_add_ofNat _ _ (by omega)] at h
    omega_only [h, hi, b0, hG, g1, g2, g3]
  have hpo : FromElemF64.ptrO d1 st.data = ptrO m st.data := by unfold FromElemF64.ptrO ptrO; rw [ho]
  refine ⟨hpc.trans hret, hsp.trans (by rw [hsp1]), ⟨hlen.trans hsi1, hcap, hcap8, fun h => ?_, fun i hi => ?_,
    fun q h1 h2 hs => (hlive q h1 h2 (hk1 q hs)).trans (hl1 q), (hf1.trans hsame).mono fun q hq => ?_,
    fun r hr => (hsv.1 r hr).trans (hcs1 r hr), hk1.trans hsv.2.1, hsv.2.2.trans hdf1⟩,
    fun q h1 hs => (hlv q (fun _ => by rw [hpo]; exact h1) (hk1 q hs)).trans (hl1 q)⟩
  · obtain ⟨h0, ⟨hnw, hnn, hmp, hab⟩, hlv⟩ := hfr h
    exact ⟨h0, ⟨hnw, fun i hi => hnone _ (hnn i hi), hmp, hab⟩, hlv⟩
  · show word st.data.dmem (ptrW st.data.dmem (outOf m) + _) = _
    rw [hz i hi]
    unfold rowV
    simp only [ht, false_and, ↓reduceIte]
  · have hWw : NoWrap (W m) (stack + 1192) := by unfold NoWrap; omega_only [g4]
    rcases hq with hq | (hq | hq | hq | hq)
    · right; right; left
      rw [inRange_iff hWw]
      omega_only [hq, g1, g2, g3]
    · exact .inl hq
    · exact .inr (.inl hq)
    · right; right; left
      revert hq
      rw [hWd, inRange_iff (hWn.mono (by omega_only [])), inRange_iff hWw]
      omega_only [hW', g1, g3]
    · exact .inr (.inr (.inr (hnone q hq)))

end

end X86.Pilot.Padding
