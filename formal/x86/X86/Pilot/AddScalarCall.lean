module

public import X86.Pilot.AddScalarGrow
public meta import X86.Code.F.Add_scalar_364b598d
public meta import X86.Sym

/-!
# `ProverState::add_scalar`: the call to `grow_one`

`grow_one`'s precondition at the call (`callPre`) and the store's point it returns to (`afterCall`): the header's new
block, the elements, the lanes and the frame words kept.
-/

namespace X86.Pilot.AddScalar

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddScalarWalks
  X86.Code.F.Add_scalar_364b598d

@[expose] public section

theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  unfold InRange at h
  rw [← e]
  exact hm _ h

variable [AllocModel] [XHostV]

/-- `grow_one`'s window as a number. -/
theorem gw {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) :
    (GrowOne.W d).toNat = (rspOf m).toNat - (stack + 264) := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -⟩ := geo hpre
  unfold GrowOne.W
  rw [hsp, toNat_below (by omega_only [hB, h0]), hB]
  omega_only [h0]

/-- The old block misses a range apart from it. -/
theorem oldOut {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (h : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) a n) :
    ∀ i < n, ¬InRange (ptrM m) (blkM m) (a + BitVec.ofNat 64 i) := by
  intro i hi
  unfold blkM blkAt
  split
  · intro hin
    rw [inRange_iff (by have := (ptrAt m.dmem (vOf m)).isLt; omega)] at hin
    omega
  · next hc =>
    obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
    exact not_inRange_of_apart (h hc).symm hn o4 hi

theorem oldS {m : MachineData} (hpre : Pre m) :
    ∀ i < 232, ¬InRange (ptrM m) (blkM m) (selfOf m + BitVec.ofNat 64 i) :=
  oldOut hpre (hpre.sN.mono (by decide)) hpre.bS

theorem oldW {m : MachineData} (hpre : Pre m) :
    ∀ i < stack + 392, ¬InRange (ptrM m) (blkM m) (W 384 m + BitVec.ofNat 64 i) :=
  oldOut hpre hpre.stk.wNw hpre.bW

theorem oldB {m : MachineData} (hpre : Pre m) : ∀ i < 56, ¬InRange (ptrM m) (blkM m) (B m + BitVec.ofNat 64 i) :=
  oldOut hpre (frame_ok hpre).2 fun hc => by
    obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -⟩ := geo hpre
    have := hpre.bW hc
    unfold Apart at this ⊢
    unfold capM ptrM at *
    omega_only [this, hB, hW, h0, w0]

/-- **`grow_one`'s precondition** at the call, the header kept since the entry. -/
theorem callPre {m d : MachineData} (hpre : Pre m) (hrdi : reg d .rdi = vOf m) (hsp : rspOf d = B m)
    (hfr : SameOutside m.dmem d.dmem (XH m)) (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df)
    (hfull : lenM m = capM m) : GrowOne.PreNN 8 16 d := by
  obtain ⟨hV, hv0, hv8, hv16, hl⟩ := hdr_keep hpre hfr hk
  have hcap : capAt d.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  have hg := gw hpre hsp
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, sG, b0, hv⟩ := geo hpre
  have al := hpre.al
  obtain ⟨hvM, hvN⟩ := hdr_ok hpre
  refine growPre hrdi hV (by rw [hcap]; exact hpre.fit hfull) (by rw [hsp, hB]; omega_only [h0])
    (by rw [hsp, hB]; omega_only [h0, al]) ?_ ?_ ?_ (hvM.of_kept hk) hvN ?_ ?_ (fun hc => ?_)
    (hdf.trans hpre.stk.df)
  · exact (part_ok hpre.stk.wMap hpre.stk.wNw hk (b := GrowOne.W d) (n := stack + 224)
      (by omega_only [hg, hW, h0]) (by omega_only [hg, hW, h0])).1
  · unfold NoWrap; omega_only [hg, hW, h0, w0]
  · unfold Apart; omega_only [hg, hW, h0, w0, wG]
  · unfold Apart; rw [hv]; omega_only [sG]
  · unfold Apart; rw [hv]; omega_only [hg, hW, h0, w0, sW]
  · rw [hv8]
    rw [hcap] at hc ⊢
    have := hpre.bW hc
    unfold Apart at this ⊢
    omega_only [this, hg, hW, h0]

omit [XHostV] in
/-- A byte of data memory outside the old block, the header, the registry and `grow_one`'s window misses its frame. -/
theorem out_grow {d1 d2 : DataMem} {v p0 p2 W : BitVec 64} {n0 n2 nW : Nat} (hM : GrowKit.Moved d1 d2 p0 n0 p2 n2 8)
    {q : BitVec 64} (hq1 : ¬InRange v 16 q) (hq2 : ¬InRange p0 n0 q) (hq3 : (d1.get? q).isSome)
    (hq4 : ¬InRange base size q) (hq5 : ¬InRange W nW q) :
    ¬(InRange v 16 q ∨ InRange p0 n0 q ∨ InRange p2 n2 q ∨ InRange base size q ∨ InRange W nW q) := by
  rintro (h | h | h | h | h)
  · exact hq1 h
  · exact hq2 h
  · exact hM.not_new hq3 hq2 h
  · exact hq4 h
  · exact hq5 h

/-- A byte of `self`'s first 232 misses the header, the registry and `grow_one`'s window. -/
theorem self_out3 {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) {o i : Nat} (hi : o + i < 232) :
    ¬InRange (vOf m) 16 (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange base size (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange (GrowOne.W d) (stack + 216) (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, sG, b0, hv⟩ := geo hpre
  have hg := gw hpre hsp
  have e : (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (selfOf m).toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [s0, hi])]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [inRange_iff (by rw [hv]; omega_only [s0]), e, hv] at h
    omega_only [h, hi]
  · rw [inRange_iff (by omega_only [b0]), e] at h
    omega_only [h, sG, hi]
  · rw [inRange_iff (by omega_only [hg, hW, h0, w0]), e, hg] at h
    omega_only [h, sW, hW, h0, w0, hi]

/-- A frame word's byte misses the header, the registry and `grow_one`'s window. -/
theorem B_out3 {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) {o i : Nat} (ho : 16 ≤ o) (hi : o + i < 56) :
    ¬InRange (vOf m) 16 (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange (GrowOne.W d) (stack + 216) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, sG, b0, hv⟩ := geo hpre
  have hg := gw hpre hsp
  have e : (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (B m).toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, hi])]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [inRange_iff (by rw [hv]; omega_only [s0]), e, hv] at h
    omega_only [h, hB, hW, h0, w0, sW, hi]
  · rw [inRange_iff (by omega_only [b0]), e] at h
    omega_only [h, hB, hW, h0, w0, wG, hi]
  · rw [inRange_iff (by omega_only [hg, hW, h0, w0]), e, hg] at h
    omega_only [h, hB, h0, ho, hi]

/-- `grow_one`'s window lies in the stack window. -/
theorem gW_in {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) {q : BitVec 64}
    (h : InRange (GrowOne.W d) (stack + 216) q) : InRange (W 384 m) (stack + 384) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -⟩ := geo hpre
  have hg := gw hpre hsp
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [hg, hW, h0, w0, h, this]

/-- **Back from `grow_one`**: the store's point. -/
theorem afterCall {m : MachineData} (hpre : Pre m) (hfull : lenM m = capM m) {d1 : MachineData}
    (hrdi : reg d1 .rdi = vOf m) (hsp1 : rspOf d1 = B m) (hfr1 : SameOutside m.dmem d1.dmem (XH m))
    (hk1 : Kept m.dmem d1.dmem) (hdf1 : d1.df = m.df) (hws1 : WordsAt d1.dmem (B m) (ws m))
    (hbx : reg d1 .rbx = selfOf m) (h12 : reg d1 .r12 = BitVec.ofNat 64 (lenM m)) (h13 : reg d1 .r13 = reg m .r13)
    (h14 : reg d1 .r14 = c1Of m) (h15 : reg d1 .r15 = c0Of m) (hbp : reg d1 .rbp = reg m .rbp)
    (hla : ∀ j < 25, word d1.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = laneA m j)
    (hcn : word d1.dmem (selfOf m + BitVec.ofNat 64 224) = BitVec.ofNat 64 (nA m))
    {st2 : MachineState} (hsp2 : rspOf st2.data = rspOf d1 + 8#64) (hq : GrowOne.Post 8 16 d1 st2.data) :
    St m st2 := by
  obtain ⟨hV1, hv0, hv8, hv16, hl1⟩ := hdr_keep hpre hfr1 hk1
  have hcap1 : capAt d1.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  have hblk1 : blkAt d1.dmem (vOf m) 16 = blkM m := by unfold blkM blkAt; rw [hcap1]; rfl
  have hg := gw hpre hsp1
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, sG, b0, hv⟩ := geo hpre
  obtain ⟨hvM, hvN⟩ := hdr_ok hpre
  have hvG : Apart (vOf m) 24 base size := by unfold Apart; rw [hv]; omega_only [sG]
  have hvW : Apart (vOf m) 24 (GrowOne.W d1) (stack + 224) := by
    unfold Apart; rw [hv]; omega_only [hg, hW, h0, w0, sW]
  have hwN : NoWrap (GrowOne.W d1) (stack + 224) := by unfold NoWrap; omega_only [hg, hW, h0, w0]
  obtain ⟨hV2, hcap2, hlen2, hel2, hM, hF, hS⟩ := growPost (w := 2) hrdi hV1 (by rw [hv16, hcap1]; exact hfull)
    (by rw [hcap1]; exact hpre.fit hfull) (by decide) rfl (by decide) (hvM.of_kept hk1) hvN hvG hvW hwN hq
  rw [hcap1] at hcap2
  rw [hv8, hv16] at hel2
  rw [hv8, hblk1, hcap1] at hM
  rw [hv8, hblk1, hcap1] at hF
  rw [hv8, hblk1] at hS
  have hsM1 : Mapped d1.dmem (selfOf m) 232 := (hpre.sM.mono (by decide)).of_kept hk1
  have hwM1 : Mapped d1.dmem (W 384 m) (stack + 392) := hpre.stk.wMap.of_kept hk1
  have hBm1 : Mapped d1.dmem (B m) 56 := (frame_ok hpre).1.of_kept hk1
  have hpos : 0 < ncap 16 (capM m) * 16 := Nat.mul_pos (by unfold ncap; omega_only []) (by decide)
  have hR := Realloc.of_moved hM
  have hX : ∀ q, XH m q → (m.dmem.get? q).isSome := by
    rintro q (h | h)
    · exact mapped_in (hpre.sM.shift (o := 24) (n' := 208) (by decide)) h
    · exact mapped_in (hpre.stk.wMap.mono (by omega_only [])) h
  have hsw : ∀ o, 24 ≤ o → o + 8 ≤ 232 → word st2.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      word d1.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho1 ho2 => hF.word fun i hi => by
    obtain ⟨a1, a2, a3⟩ := self_out3 hpre hsp1 (o := o) (i := i) (by omega)
    have a0 := oldS hpre (o + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at a0
    exact out_grow hM a1 a0 (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsM1 _ (by omega)) a2 a3
  refine ⟨(hS.1 _ rfl).trans hbx, (hS.1 _ rfl).trans h14, (hS.1 _ rfl).trans h15, (hS.1 _ rfl).trans hbp,
    (hS.1 _ rfl).trans h13, (hS.1 _ rfl).trans h12, by rw [hsp2, hsp1], hV2, hlen2.trans hv16,
    by rw [hcap2]; unfold ncap; omega_only [hfull], ?_, ?_, ?_, ?_, ?_, hS.2.2.trans hdf1,
    fun q hq h => hS.2.1 q hq (hk1 q h),
    fun j hj => (hsw _ (by omega) (by omega)).trans (hla j hj), (hsw 224 (by decide) (by decide)).trans hcn, ?_⟩
  · rw [hel2]
    refine elems_keep hfr1 fun i hi => ?_
    have hc : capM m ≠ 0 := by intro h; rw [h] at hfull; rw [hfull] at hi; omega
    exact blk_outH hpre hc i (by omega)
  · rw [hcap2]
    exact ⟨fun i hi h => GrowKit.none_back hX hfr1 hk1 (hR.1 i hi h), hR.2.1, fun q a b => (hR.2.2 q a b).trans (hl1 q)⟩
  · rw [hcap2]; exact moved_apart hM hsM1 hpos (by decide) (oldS hpre)
  · rw [hcap2]; exact moved_apart hM hwM1 hpos (by omega) (oldW hpre)
  · refine hws1.keep hF fun p hp i hi => ?_
    have ho : 16 ≤ p.1 ∧ p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    obtain ⟨a1, a2, a3⟩ := B_out3 hpre hsp1 (o := p.1) (i := i) ho.1 (by omega)
    have a0 := oldB hpre (p.1 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at a0
    exact out_grow hM a1 a0 (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hBm1 _ (by omega)) a2 a3
  · rw [hcap2]
    refine (hfr1.trans hF).mono fun q h => ?_
    rcases h with (h | h) | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (gW_in hpre hsp1 h)))))

end

end X86.Pilot.AddScalar
