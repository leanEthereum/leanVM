module

public import X86.Pilot.RoundGrow

/-!
# `Sumcheck::round`: `St` after `value` is written

From `Pe` through writes to the call's return slot and `value` (`afterF`), `point` as at the entry.
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr

@[expose] public section

variable [AllocModel] [XHostV]

/-- `point`'s block misses `Mid`'s frame. -/
theorem pblk_notFrA {m : MachineData} (hpre : Pre m) (hc : capP m ≠ 0) {j : Nat} (hj : j < capP m * 16) :
    ¬FrA m (ptrP m + BitVec.ofNat 64 j) := by
  obtain ⟨-, -, o3, o4, o5, -⟩ := hpre.vecP.own hc
  rintro (h | h | h | h | h)
  · exact not_inRange_of_apart (hpre.cP hc) o4 hpre.pN hj h
  · exact sOut hpre o4 (fun hs => (hpre.cS hc hs).symm) j hj h
  · exact not_inRange_of_apart o5 o4 base_nw hj h
  · exact out_W (hpre.cW hc) o4 hpre.fN j hj h
  · have : (m.dmem.get? (ptrP m + BitVec.ofNat 64 j)).isSome := o3 j hj
    rw [h] at this; cases this

omit [AllocModel] [XHostV] in
theorem inRange_self {p : BitVec 64} {n i : Nat} (hi : i < n) (hn : n < 2 ^ 64) :
    InRange p n (p + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- The transcript and the tag through writes missing the prover state. -/
theorem Mid.trX {m : MachineData} {t : T} {st : MachineState} (hM : Mid m t st) {d' : DataMem}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d' X) (hX : ∀ i < 232, ¬X (psOf m + BitVec.ofNat 64 i)) :
    TAt d' (psOf m) t ∧ word d' (psOf m) = 0 := by
  have ho : ∀ o i, o + i < 232 → ¬X (psOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact hX (o + i) hi h
  refine ⟨⟨fun j hj => (hf.word fun i hi => ho _ i (by omega_only [hj, hi])).trans (hM.tr.1 j hj),
    (hf.word fun i hi => ho _ i (by omega_only [hi])).trans hM.tr.2⟩, ?_⟩
  rw [← BitVec.add_zero (psOf m), hf.word fun i hi => ho 0 i (by omega_only [hi]), BitVec.add_zero]
  exact hM.gr

/-- **After `value` is written**: `St`, `point` as at the entry. -/
theorem afterF {m : MachineData} (hpre : Pre m) {st st1 : MachineState} (hP : Pe m st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (fun q => InRange (B m) 8 q ∨
      InRange (selfOf m + BitVec.ofNat 64 24) 16 q)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf : st1.data.df = st.data.df) (hbx : reg st1.data .rbx = selfOf m)
    (h12 : reg st1.data .r12 = BitVec.ofNat 64 (lenP m)) (h14 : reg st1.data .r14 = reg st.data .r14)
    (h15 : reg st1.data .r15 = reg st.data .r15)
    (hv24 : word st1.data.dmem (selfOf m + BitVec.ofNat 64 24) = reg st.data .rax)
    (hv32 : word st1.data.dmem (selfOf m + BitVec.ofNat 64 32) = reg st.data .rdx) :
    St m st1 ∧ capAt st1.data.dmem (selfOf m) = capP m ∧ ptrAt st1.data.dmem (selfOf m) = ptrP m := by
  obtain ⟨hB, hW, h0, w0, wG, b0, p0, pW, pG, q0, qW, qG, qP, hv⟩ := geo hpre
  have hM := hP.mid
  have hXs : ∀ q, (InRange (B m) 8 q ∨ InRange (selfOf m + BitVec.ofNat 64 24) 16 q) →
      InRange (psOf m) 232 q ∨ InRange (W 760 m) (stack + 656) q ∨ InRange (selfOf m) 40 q := by
    rintro q (h | h)
    · refine .inr (.inl ?_)
      unfold InRange at h ⊢
      rw [BitVec.toNat_sub] at h ⊢
      have := q.isLt
      omega_only [h, this, hB, hW, h0]
    · exact .inr (.inr (AddScalar.in_below (o := 24) (toNat_add_ofNat _ _ (by omega_only [q0])) (by decide) h))
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hM.mem3 hpre hf1 hXs hk1
  have hqX : ∀ o i, o + i < 24 → ¬(InRange (B m) 8 (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange (selfOf m + BitVec.ofNat 64 24) 16 (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := by
    intro o i hi
    have e : (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (selfOf m).toNat + (o + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [q0, hi])]
    rintro (h | h)
    · rw [inRange_iff (by omega_only [hB, h0, w0]), e] at h; omega_only [h, hB, hW, h0, qW, hi]
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]), e,
        toNat_add_ofNat _ _ (by omega_only [q0])] at h
      omega_only [h, hi]
  have hq : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      word m.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho =>
    (hf1.word fun i hi => hqX o i (by omega_only [ho, hi])).trans (hM.fr.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact q_notFrA hpre (by omega_only [ho, hi]))
  have hc0 : word st1.data.dmem (selfOf m) = word m.dmem (selfOf m) := by
    have := hq 0 (by decide); rwa [BitVec.add_zero] at this
  have hp8 : ptrAt st1.data.dmem (selfOf m) = ptrP m := hq 8 (by decide)
  have hl16 : lenAt st1.data.dmem (selfOf m) = lenP m := by unfold lenAt lenP lenAt; rw [hq 16 (by decide)]
  have hcap : capAt st1.data.dmem (selfOf m) = capP m := by unfold capAt capP capAt; rw [hc0]
  have hlv1 : ∀ q, AllocModel.live st1.data.dmem q = AllocModel.live st.data.dmem q :=
    GrowKit.live_of_same hf1 fun i hi h => by
      have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [b0, hi])
      rcases h with h | h
      · rw [inRange_iff (by omega_only [hB, h0, w0]), e] at h; omega_only [h, hB, hW, h0, wG, hi]
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]), e,
          toNat_add_ofNat _ _ (by omega_only [q0])] at h
        omega_only [h, qG, hi]
  have hblkX : ∀ hc : capP m ≠ 0, ∀ j < capP m * 16, ¬(InRange (B m) 8 (ptrP m + BitVec.ofNat 64 j) ∨
      InRange (selfOf m + BitVec.ofNat 64 24) 16 (ptrP m + BitVec.ofNat 64 j)) := by
    intro hc j hj
    obtain ⟨-, -, -, o4, -, -⟩ := hpre.vecP.own hc
    have a1 := hpre.cW hc
    have a2 := hpre.cQ hc
    have o4' : (ptrP m).toNat + capP m * 16 ≤ 2 ^ 64 := o4
    unfold Apart at a1 a2
    have e : (ptrP m + BitVec.ofNat 64 j).toNat = (ptrP m).toNat + j := toNat_add_ofNat _ _ (by omega_only [o4', hj])
    rintro (h | h)
    · rw [inRange_iff (by omega_only [hB, h0, w0]), e] at h; omega_only [h, a1, hB, hW, h0, hj]
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]), e,
        toNat_add_ofNat _ _ (by omega_only [q0])] at h
      omega_only [h, a2, hj]
  have hpS : ∀ hc : capP m ≠ 0, ∀ j < capP m * 16, ¬InRange (ptrS m) (blkS m) (ptrP m + BitVec.ofNat 64 j) :=
    fun hc j hj => sOut hpre (hpre.vecP.own hc).2.2.2.1 (fun hs => (hpre.cS hc hs).symm) j hj
  have hVP : VecAt st1.data.dmem (selfOf m) 16 := VecAt.keep' hpre.vecP hc0 hp8 hl16
    (fun hc => (hlv1 _).trans (by
      have hc' : capP m ≠ 0 := hc
      have hc2 : capAt m.dmem (selfOf m) ≠ 0 := hc
      have := hM.live (ptrP m)
        (by have := (hpre.vecP.own hc).2.2.1 0 (by omega_only [hc2]); rwa [BitVec.add_zero] at this)
        (by have := hpS hc 0 (by omega_only [hc']); rwa [BitVec.add_zero] at this)
      exact this))
    (fun hc => (keptM hM.ko (hpre.vecP.own hc).2.2.1 (hpS hc)).of_kept hk1)
  have hcapOk : capP m * 16 < 2 ^ 63 := hpre.vecP.capOk
  have htg := hM.trX hf1 fun i hi h => by
    have e : (psOf m + BitVec.ofNat 64 i).toNat = (psOf m).toNat + i := toNat_add_ofNat _ _ (by omega_only [p0, hi])
    rcases h with h | h
    · rw [inRange_iff (by omega_only [hB, h0, w0]), e] at h; omega_only [h, hB, hW, h0, pW, hi]
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]), e,
        toNat_add_ofNat _ _ (by omega_only [q0])] at h
      omega_only [h, qP, hi]
  refine ⟨⟨hbx, h12, h14.trans hP.r14, h15.trans hP.r15, m1, hdf.trans hM.df, hv24.trans hP.rax, hv32.trans hP.rdx,
    hVP, hl16, ?_, fun i hi => ?_, fun q hsq hpq => ?_, ?_, ?_, m2, m3, m4, m5, fun q hq hb => m6 q hq (hb <| .inl ·),
    m7, fun q hq h => m8 q (hq <| .inl ·) h⟩, hcap, hp8⟩
  · rw [hp8]
    have hle := hpre.vecP.le
    refine (elems_keep hf1 fun i hi => ?_).trans (elems_keep hM.fr fun i hi => ?_)
    · have hc : capP m ≠ 0 := by unfold lenP capP at *; omega_only [hle, hi]
      exact hblkX hc i (by unfold lenP capP at *; omega_only [hle, hi])
    · have hc : capP m ≠ 0 := by unfold lenP capP at *; omega_only [hle, hi]
      exact pblk_notFrA hpre hc (by unfold lenP capP at *; omega_only [hle, hi])
  · rw [hcap] at hi
    rw [hp8]
    have hc : capP m ≠ 0 := by omega_only [hi]
    refine .inl (.inr ?_)
    unfold blkP blkAt
    rw [show capAt m.dmem (selfOf m) = capP m from rfl]
    simp only [hc, ↓reduceIte]
    exact inRange_self hi (by omega_only [hcapOk])
  · rw [hcap, hp8] at hpq
    obtain ⟨j, hj, rfl⟩ := in_off hpq
    have hc : capP m ≠ 0 := by omega_only [hj]
    obtain ⟨i, hi, he⟩ := in_off hsq
    rcases m5 i hi with h | h
    · rw [← he] at h; exact hpS hc j hj h
    · rw [← he] at h
      have : (m.dmem.get? (ptrP m + BitVec.ofNat 64 j)).isSome := (hpre.vecP.own hc).2.2.1 j hj
      rw [h] at this; cases this
  · exact htg.1
  · exact htg.2

end

end X86.Pilot.Round
