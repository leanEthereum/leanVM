module

public import X86.Pilot.GrindNGrow
public meta import X86.Code.F.Grind_ce796b59
public meta import X86.Sym

/-! # `ProverState::grind`: back from `grow_one`, the store's point -/

namespace X86.Pilot.GrindN

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrindNWalks
  X86.Code.F.Grind_ce796b59 X86.Pilot.ProverTr
open X86.Pilot.AddScalar (selfOf vOf lenM capM ptrM blkM xsOf mapped_in out_grow)

@[expose] public section

variable [AllocModel] [XHostV]

/-- A byte of `self`'s first 232 misses the header, the registry and `grow_one`'s window. -/
theorem self_out3 {K : Nat} {m d : MachineData} (hpre : Pre K m) (hsp : rspOf d = B m) {o i : Nat}
    (hi : o + i < 232) :
    ¬InRange (vOf m) 16 (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange base size (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange (GrowOne.W d) (stack + 216) (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, sG, b0, hv, kG⟩ := geo hpre
  have hg := gw hpre hsp
  have e : (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (selfOf m).toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [s0, hi])]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [inRange_iff (by rw [hv]; omega_only [s0]), e, hv] at h
    omega_only [h, hi]
  · rw [inRange_iff (by omega_only [b0]), e] at h
    omega_only [h, sG, hi]
  · rw [inRange_iff (by omega_only [hg, hW, h0, w0, kG]), e, hg] at h
    omega_only [h, sW, hW, h0, w0, hi, kG]

/-- A frame word's byte misses the header, the registry and `grow_one`'s window. -/
theorem B_out3 {K : Nat} {m d : MachineData} (hpre : Pre K m) (hsp : rspOf d = B m) {o i : Nat} (ho : 8 ≤ o)
    (hi : o + i < 40) :
    ¬InRange (vOf m) 16 (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange (GrowOne.W d) (stack + 216) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, sG, b0, hv, kG⟩ := geo hpre
  have hg := gw hpre hsp
  have e : (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (B m).toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, hi])]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [inRange_iff (by rw [hv]; omega_only [s0]), e, hv] at h
    omega_only [h, hB, hW, h0, w0, sW, hi]
  · rw [inRange_iff (by omega_only [b0]), e] at h
    omega_only [h, hB, hW, h0, w0, wG, hi]
  · rw [inRange_iff (by omega_only [hg, hW, h0, w0, kG]), e, hg] at h
    omega_only [h, hB, h0, ho, hi, kG]

/-- `grow_one`'s window lies in the stack window. -/
theorem gW_in {K : Nat} {m d : MachineData} (hpre : Pre K m) (hsp : rspOf d = B m) {q : BitVec 64}
    (h : InRange (GrowOne.W d) (stack + 216) q) : InRange (W (K + 32) m) (stack + K + 32) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, kG⟩ := geo hpre
  have hg := gw hpre hsp
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [hg, hW, h0, w0, h, this, kG]

/-- **Back from `grow_one`**: the store's point. -/
theorem afterCall {K n : Nat} {m : MachineData} (hpre : Pre K m) (hfull : lenM m = capM m) {d1 : MachineData}
    (hrdi : reg d1 .rdi = vOf m) (hsp1 : rspOf d1 = B m) (hfr1 : SameOutside m.dmem d1.dmem (XH K m))
    (hk1 : Kept m.dmem d1.dmem) (hl1 : ∀ q, live d1.dmem q = live m.dmem q) (hdf1 : d1.df = m.df)
    (hws1 : WordsAt d1.dmem (B m) (ws m)) (hbx : reg d1 .rbx = selfOf m) (h15 : reg d1 .r15 = BitVec.ofNat 64 (lenM m))
    (h12 : reg d1 .r12 = reg m .r12) (h13 : reg d1 .r13 = reg m .r13) (h14 : reg d1 .r14 = BitVec.ofNat 64 n)
    (hbp : reg d1 .rbp = reg m .rbp) (hgr : Ground d1.dmem (selfOf m) (tIn m) n)
    {st2 : MachineState} (hsp2 : rspOf st2.data = rspOf d1 + 8#64) (hq : GrowOne.Post 8 16 d1 st2.data) :
    St K m n st2 := by
  obtain ⟨hV1, hv0, hv8, hv16⟩ := hdr_keep hpre hfr1 hk1 hl1
  have hcap1 : capAt d1.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  have hblk1 : blkAt d1.dmem (vOf m) 16 = blkM m := by unfold blkM blkAt; rw [hcap1]; rfl
  have hg := gw hpre hsp1
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, sG, b0, hv, kG⟩ := geo hpre
  obtain ⟨hvM, hvN⟩ := hdr_ok hpre
  have hvG : Apart (vOf m) 24 base size := by unfold Apart; rw [hv]; omega_only [sG]
  have hvW : Apart (vOf m) 24 (GrowOne.W d1) (stack + 224) := by
    unfold Apart; rw [hv]; omega_only [hg, hW, h0, w0, sW, kG]
  have hwN : NoWrap (GrowOne.W d1) (stack + 224) := by unfold NoWrap; omega_only [hg, hW, h0, w0, kG]
  obtain ⟨hV2, hcap2, hlen2, hel2, hM, hF, hS⟩ := growPost (w := 2) hrdi hV1 (by rw [hv16, hcap1]; exact hfull)
    (by rw [hcap1]; exact hpre.fit hfull) (by decide) rfl (by decide) (hvM.of_kept hk1) hvN hvG hvW hwN hq
  rw [hcap1] at hcap2
  rw [hv8, hv16] at hel2
  rw [hv8, hblk1, hcap1] at hM
  rw [hv8, hblk1, hcap1] at hF
  rw [hv8, hblk1] at hS
  have hsM1 : Mapped d1.dmem (selfOf m) 232 := (hpre.sM.mono (by decide)).of_kept hk1
  have hwM1 : Mapped d1.dmem (W (K + 32) m) (stack + K + 40) := hpre.stk.wMap.of_kept hk1
  have hBm1 : Mapped d1.dmem (B m) 40 := (frame_ok hpre).1.of_kept hk1
  have hpos : 0 < ncap 16 (capM m) * 16 := Nat.mul_pos (by unfold ncap; omega_only []) (by decide)
  have hR := Realloc.of_moved hM
  have hX : ∀ q, (InRange (selfOf m) 232 q ∨ InRange (W (K + 32) m) (stack + K + 32) q) →
      (m.dmem.get? q).isSome := by
    rintro q (h | h)
    · exact mapped_in (hpre.sM.mono (by decide)) h
    · exact mapped_in (hpre.stk.wMap.mono (by omega_only [])) h
  have hfrX : SameOutside m.dmem d1.dmem (fun q => (InRange (selfOf m) 232 q ∨
      InRange (W (K + 32) m) (stack + K + 32) q) ∨ InRange base size q) :=
    hfr1.mono fun q h => by rcases h with h | h | h <;> simp only [h, true_or, or_true]
  have hsw : ∀ o, o + 8 ≤ 232 → word st2.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      word d1.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho2 => hF.word fun i hi => by
    obtain ⟨a1, a2, a3⟩ := self_out3 hpre hsp1 (o := o) (i := i) (by omega)
    have a0 := oldS hpre (o + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at a0
    exact out_grow hM a1 a0 (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsM1 _ (by omega)) a2 a3
  refine ⟨(hS.1 _ rfl).trans hbx, (hS.1 _ rfl).trans h14, (hS.1 _ rfl).trans h15, (hS.1 _ rfl).trans hbp,
    (hS.1 _ rfl).trans h12, (hS.1 _ rfl).trans h13, by rw [hsp2, hsp1], hV2, hlen2.trans hv16,
    by rw [hcap2]; unfold ncap; omega_only [hfull], ?_, ?_, ?_, ?_, ?_, hS.2.2.trans hdf1,
    fun q hq h => hS.2.1 q hq (hk1 q h), hgr.congr hsw, ?_⟩
  · rw [hel2]
    refine elems_keep hfr1 fun i hi => ?_
    have hc : capM m ≠ 0 := by intro h; rw [h] at hfull; rw [hfull] at hi; omega
    exact blk_outH hpre hc i (by omega)
  · rw [hcap2]
    refine ⟨fun i hi h => none_back2 hX hfrX hk1 ?_ (hR.1 i hi h), hR.2.1,
      fun q a b => (hR.2.2 q a b).trans (hl1 q)⟩
    exact not_inRange_of_apart hM.2.2.2.1 hM.2.1 base_nw hi
  · rw [hcap2]; exact moved_apart hM hsM1 hpos (by decide) (oldS hpre)
  · rw [hcap2]; exact moved_apart hM hwM1 hpos (by omega) (oldW hpre)
  · refine hws1.keep hF fun p hp i hi => ?_
    have ho : 8 ≤ p.1 ∧ p.1 ≤ 32 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨a1, a2, a3⟩ := B_out3 hpre hsp1 (o := p.1) (i := i) ho.1 (by omega)
    have a0 := oldB hpre (p.1 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at a0
    exact out_grow hM a1 a0 (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hBm1 _ (by omega)) a2 a3
  · rw [hcap2]
    refine (hfr1.trans hF).mono fun q h => ?_
    rcases h with (h | h | h) | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (gW_in hpre hsp1 h)))))

end

end X86.Pilot.GrindN
