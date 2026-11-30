module

public import X86.Pilot.STStreamGrow

/-!
# `Hints::stream`: through `grow_one`

`grow_one`'s precondition at the call (`growPre1`) and the point it returns to (`afterGrow`, `St0`).
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit

@[expose] public section

variable [AllocModel]

/-- A frame byte from offset 8 misses the call slot. -/
theorem slot_out' {m : MachineData} (hpre : Pre m) {o j : Nat} (hj : 8 ≤ o + j) (hj' : o + j < 72) :
    ¬InRange (B m) 8 (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  have hn := (frame_ok hpre).2
  unfold NoWrap at hn
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

theorem gW {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) : GrowOne.W d1 = W m := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  unfold GrowOne.W
  rw [hsp, toNat_below (by omega_only [hB, h0]), hB, hW]
  omega_only [h0]

/-- **`grow_one`'s precondition** at the call, the vector full. -/
theorem growPre1 {m d d1 : MachineData} (hpre : Pre m) {q : BitVec 64} (hZ : Z m q d)
    (hf1 : SameOutside d.dmem d1.dmem (InRange (B m) 8)) (hk1 : Kept d.dmem d1.dmem) (hdf1 : d1.df = d.df)
    (hsp1 : rspOf d1 = B m) (hrdi : reg d1 .rdi = vOf m) (hfull : lenM m = capM m) : GrowOne.PreNN 8 48 d1 := by
  obtain ⟨hB, hW, h0, w0, wG, b0, vN, vW, vG⟩ := geo hpre
  obtain ⟨hV, hcap, hptr, -, -, -⟩ := vec1 hpre hZ hf1 hk1
  have hk : Kept m.dmem d1.dmem := hZ.kept.trans hk1
  have hgw := gW hpre hsp1
  have al := hpre.al
  have wM : Mapped m.dmem (W m) (stack + 280 + 8) := hpre.stk.wMap
  have wN : NoWrap (W m) (stack + 280 + 8) := hpre.stk.wNw
  have wGa : Apart (W m) (stack + 280 + 8) base size := hpre.stk.wG
  refine growPre hrdi hV (by rw [hcap]; exact hpre.fit hfull) (by rw [hsp1, hB]; omega_only [h0])
    (by rw [hsp1, hB]; omega_only [h0, al]) ?_ ?_ ?_ (hpre.vM.of_kept hk) hpre.vN hpre.vG ?_ (fun hc => ?_)
    (hdf1.trans (hZ.df.trans hpre.stk.df))
  · rw [hgw]; exact (wM.mono (by omega)).of_kept hk
  · rw [hgw]; exact wN.mono (by omega)
  · rw [hgw]; exact wGa.mono (by omega) (Nat.le_refl _)
  · rw [hgw]; exact hpre.vW.mono (Nat.le_refl _) (by omega)
  · rw [hcap] at hc ⊢
    rw [hptr, hgw]
    exact (hpre.bW hc).mono (Nat.le_refl _) (by omega)

/-- **Back from `grow_one`**: the store's point. -/
theorem afterGrow {m d d1 d2 : MachineData} (hpre : Pre m) {q : BitVec 64} (hZ : Z m q d)
    (hf1 : SameOutside d.dmem d1.dmem (InRange (B m) 8)) (hk1 : Kept d.dmem d1.dmem) (hdf1 : d1.df = d.df)
    (hsp1 : rspOf d1 = B m) (hrdi : reg d1 .rdi = vOf m) (hbx : reg d1 .rbx = vOf m) (h15 : reg d1 .r15 = capW m)
    (h14 : reg d1 .r14 = reg m .rdx) (hbp : reg d1 .rbp = BitVec.ofNat 64 (lenM m))
    (h12 : reg d1 .r12 = BitVec.ofNat 64 (48 * lenM m)) (hfull : lenM m = capM m) (hsp2 : rspOf d2 = rspOf d1 + 8#64)
    (hq : GrowOne.Post 8 48 d1 d2) : St0 m q d2 := by
  obtain ⟨hB, hW, h0, w0, wG, b0, vN, vW, vG⟩ := geo hpre
  obtain ⟨hV1, hcap1, hptr1, hlen1, hblk1, hb1⟩ := vec1 hpre hZ hf1 hk1
  have hk : Kept m.dmem d1.dmem := hZ.kept.trans hk1
  have hgw := gW hpre hsp1
  have wM : Mapped m.dmem (W m) (stack + 280 + 8) := hpre.stk.wMap
  have wN : NoWrap (W m) (stack + 280 + 8) := hpre.stk.wNw
  have hvW : Apart (vOf m) 24 (GrowOne.W d1) (stack + 224) := by
    rw [hgw]; exact hpre.vW.mono (Nat.le_refl _) (by omega)
  have hwN : NoWrap (GrowOne.W d1) (stack + 224) := by rw [hgw]; exact wN.mono (by omega)
  obtain ⟨hV2, hcap2, hlen2, hel2, hM, hF, hS⟩ := growPost (w := 6) hrdi hV1 (by rw [hlen1, hcap1]; exact hfull)
    (by rw [hcap1]; exact hpre.fit hfull) (by decide) rfl (by decide) (hpre.vM.of_kept hk) hpre.vN hpre.vG hvW hwN hq
  rw [hcap1] at hcap2
  rw [hptr1, hlen1] at hel2
  rw [hptr1, hblk1, hcap1] at hM hF
  rw [hptr1, hblk1] at hS
  rw [hgw] at hF
  have hpos : 0 < ncap 48 (capM m) * 48 := Nat.mul_pos (by unfold ncap; omega) (by decide)
  have hcs := hS.1
  -- bytes of data memory at `d1` outside the old block miss `grow_one`'s frame
  have out2 : ∀ a, (d1.dmem.get? a).isSome → ¬InRange (ptrM m) (blkM m) a → ¬InRange (vOf m) 16 a →
      ¬InRange base size a → ¬InRange (W m) (stack + 216) a →
      ¬(InRange (vOf m) 16 a ∨ InRange (ptrM m) (blkM m) a ∨
        InRange (ptrAt d2.dmem (vOf m)) (ncap 48 (capM m) * 48) a ∨ InRange base size a ∨
        InRange (W m) (stack + 216) a) := fun a h1 h2 h3 h4 h5 =>
    PushSiteKit.out_grow hM h3 h2 h1 h4 h5
  -- the point's copy
  have hq2 : nOf m ≠ 0 → ∀ i < nOf m, (d1.dmem.get? (q + BitVec.ofNat 64 i)).isSome ∧
      ¬InRange (ptrM m) (blkM m) (q + BitVec.ofNat 64 i) ∧ ¬InRange (vOf m) 16 (q + BitVec.ofNat 64 i) ∧
      ¬InRange base size (q + BitVec.ofNat 64 i) ∧ ¬InRange (W m) (stack + 216) (q + BitVec.ofNat 64 i) :=
    fun hn i hi => by
      obtain ⟨hF0, -, -⟩ := hZ.q1 hn
      have hnone := hF0.2.1 i hi
      refine ⟨hk1 _ (hF0.2.2.1 i hi), oldOutM hpre hnone, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := PushSiteKit.mapped_in (hpre.vM.mono (by decide)) h
        rw [hnone] at this
        exact absurd this (by decide)
      · exact not_inRange_of_apart hF0.2.2.2 hF0.1 base_nw hi h
      · have := PushSiteKit.mapped_in (wM.mono (by omega)) h
        rw [hnone] at this
        exact absurd this (by decide)
  have hl1 : ∀ a, live d1.dmem a = live d.dmem a := MallocKit.live_eq hf1 fun i hi h => by
    rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
    omega_only [h, wG, hB, hW, h0, hi]
  have nk : ∀ a, d1.dmem.get? a = none → m.dmem.get? a = none := fun a h => by
    rcases e : m.dmem.get? a with _ | x
    · rfl
    · have := hk a (by rw [e]; rfl)
      rw [h] at this
      exact absurd this (by decide)
  have hqo : nOf m ≠ 0 → (blkM m ≠ 0 → q ≠ ptrM m) ∧ q ≠ ptrAt d2.dmem (vOf m) := fun hn => by
    have h0' := hq2 hn 0 (by omega_only [hn])
    simp only [BitVec.add_zero] at h0'
    refine ⟨fun hb hq => h0'.2.1 ?_, fun hq => ?_⟩
    · rw [hq]
      have := inRange_add (a := ptrM m) (n := blkM m) (i := 0) (by
        unfold blkM blkAt at *
        split
        · unfold NoWrap; omega
        · next hc => exact (hpre.vec.own hc).2.2.2.1) (by omega_only [hb])
      simpa only [BitVec.add_zero] using this
    · have := hM.2.2.2.2.2.2.1 0 hpos (by rw [← hq]; simpa only [BitVec.add_zero] using h0'.2.1)
      rw [← hq] at this
      simp only [BitVec.add_zero] at this
      rw [this] at h0'
      exact absurd h0'.1 (by decide)
  have hws : ∀ p ∈ ws m, ∀ i < 8, ¬(InRange (vOf m) 16 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange (ptrM m) (blkM m) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange (ptrAt d2.dmem (vOf m)) (ncap 48 (capM m) * 48) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange base size (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange (W m) (stack + 216) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) :=
    ws_out hpre (X := fun a => InRange (vOf m) 16 a ∨ InRange (ptrM m) (blkM m) a ∨
      InRange (ptrAt d2.dmem (vOf m)) (ncap 48 (capM m) * 48) a ∨ InRange base size a ∨
      InRange (W m) (stack + 216) a) fun a h1 h2 => by
      have ho : ¬InRange (ptrM m) (blkM m) a := by
        unfold blkM blkAt
        split
        · unfold InRange; omega
        · next hc =>
          have bW := hpre.bW hc
          obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
          unfold Apart capM ptrM at bW
          unfold NoWrap at o4
          unfold ptrM
          rw [inRange_iff o4]
          omega_only [bW, h1, h2, hB, hW, h0]
      refine out2 a (hk a (frame_get hpre (by omega) h2)) ho ?_ ?_ ?_
      · rw [inRange_iff (by omega_only [vN])]
        omega_only [vW, h1, h2, hB, hW, h0]
      · rw [inRange_iff b0]
        omega_only [wG, h1, h2, hB, hW, h0]
      · rw [inRange_iff (by omega_only [w0])]
        omega_only [h1, h2, hB, hW, h0]
  have wN' : NoWrap (W m) (stack + 288) := wN.mono (by omega_only [])
  have hslot : word d2.dmem (B m + BitVec.ofNat 64 8) = q := by
    have hs1 : word d1.dmem (B m + BitVec.ofNat 64 8) = q := (hf1.word fun i hi =>
      slot_out' hpre (o := 8) (j := i) (by omega) (by omega)).trans hZ.slot
    refine (hF.word fun i hi => ?_).trans hs1
    have hn := (frame_ok hpre).2
    unfold NoWrap at hn
    have e : (B m + BitVec.ofNat 64 8 + BitVec.ofNat 64 i).toNat = (B m).toNat + (8 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    refine out2 _ (hk _ (frame_get hpre (by rw [e]; omega) (by rw [e]; omega))) ?_ ?_ ?_ ?_
    · have ho : ¬InRange (ptrM m) (blkM m) (B m + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact oldOut hpre (frame_ok hpre).2 (fun hc => by
          have bW := hpre.bW hc
          unfold Apart at bW ⊢
          omega_only [bW, hB, hW, h0]) _ (by omega)
      exact ho
    · rw [inRange_iff (by omega_only [vN]), e]
      omega_only [vW, hB, hW, h0, hi]
    · rw [inRange_iff b0, e]
      omega_only [wG, hB, hW, h0, hi]
    · rw [inRange_iff (by omega_only [w0]), e]
      omega_only [hB, hW, h0, hi]
  refine ⟨(hcs .rbx rfl).trans hbx, (hcs .r15 rfl).trans h15, (hcs .r14 rfl).trans h14, (hcs .rbp rfl).trans hbp,
    (hcs .r12 rfl).trans h12, by rw [hsp2, hsp1], hslot, hV2, hlen2.trans hlen1,
    by rw [hcap2]; unfold ncap; omega_only [hfull], ?_,
    fun i hi h => nk _ (hM.2.2.2.2.2.2.1 i (by rw [hcap2] at hi; exact hi) h), hM.2.2.2.2.2.2.2.2.2.1,
    fun a h1 h2 h3 => (hM.2.2.2.2.2.2.2.2.2.2 a h1 h2).trans ((hl1 a).trans (live_Z hZ h3)),
    (hZ.z0 · |>.1), fun hn => ?_, ?_, fun hn => ?_, (hZ.words.keep hf1 fun p hp i hi => ?_).keep hF hws,
    hS.2.2.trans (hdf1.trans hZ.df), KeptOut.trans' hk hS.2.1, ?_, hZ.none, hZ.qnz⟩
  · rw [hel2]
    exact elems_moved fun i hi => hb1 i (by unfold lenM capM at *; omega)
  · obtain ⟨hF0, f3, f4⟩ := hZ.q1 hn
    obtain ⟨o1, o2⟩ := hqo hn
    refine ⟨⟨hF0.1, hF0.2.1, fun i hi => hS.2.1 _ (hq2 hn i hi).2.1 (hq2 hn i hi).1, hF0.2.2.2⟩,
      by rw [hM.2.2.2.2.2.2.2.2.2.2 q o1 o2, hl1]; exact f3.1, ?_⟩
    rw [hF.bytesOf fun i hi => out2 _ (hq2 hn i hi).1 (hq2 hn i hi).2.1 (hq2 hn i hi).2.2.1 (hq2 hn i hi).2.2.2.1
      (hq2 hn i hi).2.2.2.2, hf1.bytesOf fun i hi h => ?_, f4]
    have := PushSiteKit.mapped_in ((frame_ok hpre).1.mono (n' := 8) (by decide)) h
    rw [hF0.2.1 i hi] at this
    exact absurd this (by decide)
  · rw [hcap2]
    exact moved_apart hM ((wM.mono (by omega_only [])).of_kept hk) hpos (by omega_only []) (oldOut hpre wN' hpre.bW)
  · rw [hcap2]
    exact moved_apart hM (fun i hi => (hq2 hn i hi).1) hpos (by omega_only [hn]) fun i hi => (hq2 hn i hi).2.1
  · have ho : 16 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact slot_out' hpre (o := p.1) (j := i) (by omega_only [ho, hi]) (by omega_only [ho, hi])
  · unfold Fr
    rw [hcap2]
    refine ((hZ.fr.trans hf1).trans hF).mono fun a h => ?_
    rcases h with ((h | h | h) | h) | h | h | h | h | h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inr (.inr (B_in hpre (h.mono (by decide)))))))
    · exact .inl (h.mono (by decide))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (h.mono (by omega_only []))))))

end

end X86.Pilot.STStream
