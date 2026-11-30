module

public import X86.Pilot.STPushDefs
public import X86.Pilot.GrowNNOne
public import X86.Code.F.Grow_one_62a63721
public meta import X86.Code.F.Push_e369d0fd
public meta import X86.Sym

/-!
# `Hints::push`: room for the entry

`T`: at the store (16), against the point `d` back from `Hints::stream`: the stream's vector not full, its elements
`d`'s, its block reallocated. `fromP`: the capacity test from `P`, directly (`noGrowT`) or through `grow_one`
(`growT`).
-/

namespace X86.Pilot.STPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit
  X86.Pilot.STPushWalks X86.Code.F.Push_e369d0fd

@[expose] public section

def growL : Label := X86.Code.F.Grow_one_62a63721.sym

variable [AllocModel]

/-- At the store, against `d` at directive 10. -/
structure T (m : MachineData) (r : BitVec 64) (d d2 : MachineData) : Prop where
  rbx : reg d2 .rbx = r
  r13 : reg d2 .r13 = BitVec.ofNat 64 (lenAt d.dmem r)
  r14 : reg d2 .r14 = word m.dmem (eOf m)
  r15 : reg d2 .r15 = word m.dmem (eOf m + BitVec.ofNat 64 8)
  r12 : reg d2 .r12 = word m.dmem (eOf m + BitVec.ofNat 64 16)
  rbp : reg d2 .rbp = reg m .rbp
  rsp : rspOf d2 = B m + BitVec.ofNat 64 8
  vec : VecAt d2.dmem r 24
  len : lenAt d2.dmem r = lenAt d.dmem r
  lt : lenAt d.dmem r < capAt d2.dmem r
  xs : elems d2.dmem (ptrAt d2.dmem r) 3 (lenAt d.dmem r) = elems d.dmem (ptrAt d.dmem r) 3 (lenAt d.dmem r)
  nb : ∀ i < capAt d2.dmem r * 24, ¬InRange (ptrAt d.dmem r) (blkAt d.dmem r 24) (ptrAt d2.dmem r + BitVec.ofNat 64 i) →
    d.dmem.get? (ptrAt d2.dmem r + BitVec.ofNat 64 i) = none
  ol : blkAt d.dmem r 24 ≠ 0 → ptrAt d.dmem r ≠ ptrAt d2.dmem r → live d2.dmem (ptrAt d.dmem r) = none
  lv : ∀ a, (blkAt d.dmem r 24 ≠ 0 → a ≠ ptrAt d.dmem r) → a ≠ ptrAt d2.dmem r → live d2.dmem a = live d.dmem a
  bW : Apart (ptrAt d2.dmem r) (capAt d2.dmem r * 24) (W m) (stack + 336)
  words : WordsAt d2.dmem (B m) (ws m)
  df : d2.df = false
  ko : KeptOut d.dmem d2.dmem (InRange (ptrAt d.dmem r) (blkAt d.dmem r 24))
  fr : SameOutside d.dmem d2.dmem (fun a => InRange r 24 a ∨ InRange (ptrAt d.dmem r) (blkAt d.dmem r 24) a ∨
    InRange (ptrAt d2.dmem r) (capAt d2.dmem r * 24) a ∨ InRange base size a ∨ InRange (W m) (stack + 328) a)
  fM : Mapped d2.dmem (B m) 56
  rM : Mapped d2.dmem r 24

/-- The old block misses a range apart from it. -/
theorem oldOutP {m : MachineData} {r : BitVec 64} {d : MachineData} (hP : P m r d) {a : BitVec 64} {n : Nat}
    (hn : NoWrap a n) (h : capAt d.dmem r ≠ 0 → Apart (ptrAt d.dmem r) (capAt d.dmem r * 24) a n) :
    ∀ i < n, ¬InRange (ptrAt d.dmem r) (blkAt d.dmem r 24) (a + BitVec.ofNat 64 i) := by
  intro i hi
  unfold blkAt
  split
  · intro hin
    unfold InRange at hin
    omega
  · next hc =>
    obtain ⟨-, -, -, o4, -, -⟩ := hP.vec.own hc
    exact not_inRange_of_apart (h hc).symm hn o4 hi

/-- **Room in the vector**: nothing moved. -/
theorem noGrowT {m : MachineData} {r : BitVec 64} {d d2 : MachineData} (hP : P m r d) (hd : d2.dmem = d.dmem)
    (hdf : d2.df = d.df) (hbx : reg d2 .rbx = r) (h13 : reg d2 .r13 = BitVec.ofNat 64 (lenAt d.dmem r))
    (h14 : reg d2 .r14 = reg d .r14) (h15 : reg d2 .r15 = reg d .r15) (h12 : reg d2 .r12 = reg d .r12)
    (hbp : reg d2 .rbp = reg d .rbp) (hsp : rspOf d2 = B m + BitVec.ofNat 64 8)
    (hne : lenAt d.dmem r ≠ capAt d.dmem r) : T m r d d2 := by
  have hle := hP.vec.le
  have hc : capAt d.dmem r ≠ 0 := by omega
  obtain ⟨-, -, -, o4, -, -⟩ := hP.vec.own hc
  have hfM := (frameP hP).1
  refine ⟨hbx, h13, h14.trans hP.r14, h15.trans hP.r15, h12.trans hP.r12, hbp.trans hP.rbp, hsp,
    by rw [hd]; exact hP.vec,
    by rw [hd], by rw [hd]; omega, by rw [hd], fun i hi h => ?_, fun _ h => absurd (by rw [hd]) h,
    fun a _ _ => by rw [hd], by rw [hd]; exact hP.bW hc, by rw [hd]; exact hP.words, hdf.trans hP.df,
    fun a _ h => by rw [hd]; exact h, by rw [hd]; exact SameOutside.refl _ _, by rw [hd]; exact hfM,
    by rw [hd]; exact hP.rM⟩
  rw [hd] at hi h
  unfold blkAt at h
  simp only [hc, ↓reduceIte] at h
  exact absurd (inRange_add o4 hi) h

/-- A frame byte from offset 8 misses the call slot. -/
theorem slot_outP {m : MachineData} {r : BitVec 64} {d : MachineData} (hP : P m r d) {o j : Nat} (hj : 8 ≤ o + j)
    (hj' : o + j < 56) : ¬InRange (B m) 8 (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  have hn := (frameP hP).2
  unfold NoWrap at hn
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

theorem gWP {m : MachineData} {r : BitVec 64} {d d1 : MachineData} (hP : P m r d) (hsp : rspOf d1 = B m) :
    (GrowOne.W d1).toNat = (W m).toNat + 64 := by
  obtain ⟨hB, hW, h0, -, -, -⟩ := geoP hP
  unfold GrowOne.W
  rw [hsp, toNat_below (by omega_only [hB, h0]), hB, hW]
  omega_only [h0]

/-- **`grow_one`'s precondition** at the call, the vector full. -/
theorem growPreP {m : MachineData} {r : BitVec 64} {d d1 : MachineData} (hP : P m r d)
    (hf1 : SameOutside d.dmem d1.dmem (InRange (B m) 8)) (hk1 : Kept d.dmem d1.dmem) (hdf1 : d1.df = d.df)
    (hsp1 : rspOf d1 = B m) (hrdi : reg d1 .rdi = r) (hfull : lenAt d.dmem r = capAt d.dmem r) :
    GrowOne.PreNN 8 24 d1 := by
  obtain ⟨hB, hW, h0, w0, wG, b0⟩ := geoP hP
  have hgw := gWP hP hsp1
  have rW := hP.rW
  have rN := hP.rN
  unfold Apart at rW
  unfold NoWrap at rN
  have hh : ∀ i < 24, d1.dmem.get? (r + BitVec.ofNat 64 i) = d.dmem.get? (r + BitVec.ofNat 64 i) := fun i hi =>
    hf1 _ fun h => by
      rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [rN, hi])] at h
      omega_only [h, rW, hB, hW, h0, hi]
  have hv0 : word d1.dmem r = word d.dmem r := word_congr fun i hi => hh i (by omega)
  have hw : ∀ o, o + 8 ≤ 24 → word d1.dmem (r + BitVec.ofNat 64 o) = word d.dmem (r + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hh _ (by omega)
  have hcap : capAt d1.dmem r = capAt d.dmem r := by unfold capAt; rw [hv0]
  have hptr : ptrAt d1.dmem r = ptrAt d.dmem r := hw 8 (by decide)
  have hlen : lenAt d1.dmem r = lenAt d.dmem r := by unfold lenAt; rw [hw 16 (by decide)]
  have hl : ∀ q, live d1.dmem q = live d.dmem q := MallocKit.live_eq hf1 fun i hi h => by
    rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
    omega_only [h, wG, hB, hW, h0, hi]
  have hV1 : VecAt d1.dmem r 24 := hP.vec.keep hv0 hptr hlen hl hk1
  have wM := hP.wM
  have al := hP.al
  obtain ⟨gM, gN⟩ := part_ok hP.wM hP.wN hk1 (b := GrowOne.W d1) (n := stack + 224) (by omega_only [hgw])
    (by omega_only [hgw, hW, h0, w0, hB])
  refine growPre hrdi hV1 (by rw [hcap]; exact hP.fit hfull) (by rw [hsp1, hB]; omega_only [h0])
    (by rw [hsp1, hB]; omega_only [h0, al]) gM gN (by unfold Apart; omega_only [hgw, wG]) (hP.rM.of_kept hk1) hP.rN
    hP.rG (by unfold Apart; omega_only [hgw, rW, hW, h0, hB]) (fun hc => ?_) (hdf1.trans hP.df)
  rw [hcap] at hc ⊢
  rw [hptr]
  have bW := hP.bW hc
  unfold Apart at bW ⊢
  omega_only [hgw, bW, hW, h0, hB]

/-- **Back from `grow_one`**: the store's point. -/
theorem growT {m : MachineData} {r : BitVec 64} {d d1 d2 : MachineData} (hP : P m r d)
    (hf1 : SameOutside d.dmem d1.dmem (InRange (B m) 8)) (hk1 : Kept d.dmem d1.dmem) (hdf1 : d1.df = d.df)
    (hsp1 : rspOf d1 = B m) (hrdi : reg d1 .rdi = r) (hbx : reg d1 .rbx = r)
    (h13 : reg d1 .r13 = BitVec.ofNat 64 (lenAt d.dmem r)) (h14 : reg d1 .r14 = reg d .r14)
    (h15 : reg d1 .r15 = reg d .r15) (h12 : reg d1 .r12 = reg d .r12) (hbp : reg d1 .rbp = reg d .rbp)
    (hfull : lenAt d.dmem r = capAt d.dmem r)
    (hsp2 : rspOf d2 = rspOf d1 + 8#64) (hq : GrowOne.Post 8 24 d1 d2) : T m r d d2 := by
  obtain ⟨hB, hW, h0, w0, wG, b0⟩ := geoP hP
  have hgw := gWP hP hsp1
  have rW := hP.rW
  have rN := hP.rN
  unfold Apart at rW
  unfold NoWrap at rN
  have hh : ∀ i < 24, d1.dmem.get? (r + BitVec.ofNat 64 i) = d.dmem.get? (r + BitVec.ofNat 64 i) := fun i hi =>
    hf1 _ fun h => by
      rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [rN, hi])] at h
      omega_only [h, rW, hB, hW, h0, hi]
  have hv0 : word d1.dmem r = word d.dmem r := word_congr fun i hi => hh i (by omega)
  have hw : ∀ o, o + 8 ≤ 24 → word d1.dmem (r + BitVec.ofNat 64 o) = word d.dmem (r + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hh _ (by omega)
  have hcap : capAt d1.dmem r = capAt d.dmem r := by unfold capAt; rw [hv0]
  have hptr : ptrAt d1.dmem r = ptrAt d.dmem r := hw 8 (by decide)
  have hlen : lenAt d1.dmem r = lenAt d.dmem r := by unfold lenAt; rw [hw 16 (by decide)]
  have hblk : blkAt d1.dmem r 24 = blkAt d.dmem r 24 := by unfold blkAt; rw [hcap]
  have hl : ∀ q, live d1.dmem q = live d.dmem q := MallocKit.live_eq hf1 fun i hi h => by
    rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
    omega_only [h, wG, hB, hW, h0, hi]
  have hV1 : VecAt d1.dmem r 24 := hP.vec.keep hv0 hptr hlen hl hk1
  have hgW : Apart r 24 (GrowOne.W d1) (stack + 224) := by unfold Apart; omega_only [hgw, rW, hW, h0, hB]
  have hgN : NoWrap (GrowOne.W d1) (stack + 224) := by unfold NoWrap; omega_only [hgw, hW, h0, w0, hB]
  obtain ⟨hV2, hcap2, hlen2, hel2, hM, hF, hS⟩ := growPost (w := 3) hrdi hV1 (by rw [hlen, hcap]; exact hfull)
    (by rw [hcap]; exact hP.fit hfull) (by decide) rfl (by decide) (hP.rM.of_kept hk1) hP.rN hP.rG hgW hgN hq
  rw [hcap] at hcap2
  rw [hptr, hlen] at hel2
  rw [hptr, hblk, hcap] at hM hF
  rw [hptr, hblk] at hS
  have hpos : 0 < ncap 24 (capAt d.dmem r) * 24 := Nat.mul_pos (by unfold ncap; omega) (by decide)
  have hcs := hS.1
  -- a byte of the frame, the header or the window misses the old block
  have oW : ∀ i < stack + 336, ¬InRange (ptrAt d.dmem r) (blkAt d.dmem r 24) (W m + BitVec.ofNat 64 i) :=
    oldOutP hP hP.wN hP.bW
  have nk : ∀ a, d1.dmem.get? a = none → d.dmem.get? a = none := fun a h => by
    rcases e : d.dmem.get? a with _ | x
    · rfl
    · have := hk1 a (by rw [e]; rfl)
      rw [h] at this
      exact absurd this (by decide)
  have hgF : ∀ a, InRange (GrowOne.W d1) (stack + 216) a → InRange (W m) (stack + 328) a := fun a h => by
    rw [inRange_iff (by omega_only [hgw, hW, h0, w0, hB])] at h
    rw [inRange_iff (by omega_only [w0])]
    omega_only [h, hgw]
  have hBW : ∀ a, InRange (B m) 8 a → InRange (W m) (stack + 328) a := fun a h => by
    rw [inRange_iff (by omega_only [hB, h0, w0])] at h
    rw [inRange_iff (by omega_only [w0])]
    omega_only [h, hB, hW, h0]
  have hfB := frameP hP
  -- the window's bytes in no frame of `grow_one`
  have wOut : ∀ i < stack + 336, (GrowOne.W d1).toNat + (stack + 216) ≤ (W m + BitVec.ofNat 64 i).toNat →
      ¬(InRange r 16 (W m + BitVec.ofNat 64 i) ∨
        InRange (ptrAt d.dmem r) (blkAt d.dmem r 24) (W m + BitVec.ofNat 64 i) ∨
        InRange (ptrAt d2.dmem r) (ncap 24 (capAt d.dmem r) * 24) (W m + BitVec.ofNat 64 i) ∨
        InRange base size (W m + BitVec.ofNat 64 i) ∨ InRange (GrowOne.W d1) (stack + 216) (W m + BitVec.ofNat 64 i)) :=
    fun i hi hge => by
      have e : (W m + BitVec.ofNat 64 i).toNat = (W m).toNat + i := toNat_add_ofNat _ _ (by omega_only [w0, hi])
      refine PushSiteKit.out_grow hM ?_ (oW i hi) (hk1 _ (hP.wM i hi)) ?_ ?_
      · rw [inRange_iff (by omega_only [rN]), e]; omega_only [rW, hi]
      · rw [inRange_iff b0, e]; omega_only [wG, hi]
      · rw [inRange_iff (by omega_only [hgw, hW, h0, w0, hB]), e]; omega_only [hge, e]
  have hwsF : ∀ p ∈ ws m, ∀ i < 8, ¬(InRange r 16 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange (ptrAt d.dmem r) (blkAt d.dmem r 24) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange (ptrAt d2.dmem r) (ncap 24 (capAt d.dmem r) * 24) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange base size (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange (GrowOne.W d1) (stack + 216) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) := fun p hp i hi => by
    have ho : 8 ≤ p.1 ∧ p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i = W m + BitVec.ofNat 64 (stack + 280 + p.1 + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, w0, h0, ho, hi]),
        toNat_add_ofNat _ _ (by omega_only [w0, ho, hi])]
      omega_only [hB, hW, h0]
    rw [e]
    exact wOut _ (by omega_only [ho, hi]) (by
      rw [toNat_add_ofNat _ _ (by omega_only [w0, ho, hi])]; omega_only [hgw, ho])
  refine ⟨(hcs .rbx rfl).trans hbx, (hcs .r13 rfl).trans h13, (hcs .r14 rfl).trans (h14.trans hP.r14),
    (hcs .r15 rfl).trans (h15.trans hP.r15), (hcs .r12 rfl).trans (h12.trans hP.r12),
    (hcs .rbp rfl).trans (hbp.trans hP.rbp), by rw [hsp2, hsp1],
    hV2, hlen2.trans hlen, by rw [hcap2]; unfold ncap; omega_only [hfull], ?_,
    fun i hi h => nk _ (hM.2.2.2.2.2.2.1 i (by rw [hcap2] at hi; exact hi) h), hM.2.2.2.2.2.2.2.2.2.1,
    fun a h1 h2 => (hM.2.2.2.2.2.2.2.2.2.2 a h1 h2).trans (hl a), ?_,
    (hP.words.keep hf1 fun p hp i hi => ?_).keep hF hwsF, hS.2.2.trans (hdf1.trans hP.df),
    fun a ha hs => hS.2.1 a ha (hk1 a hs), ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hel2]
    refine elems_moved fun i hi => hf1 _ fun h => ?_
    have hle := hP.vec.le
    have hc : capAt d.dmem r ≠ 0 := by omega
    obtain ⟨-, -, -, o4, -, -⟩ := hP.vec.own hc
    have bW := hP.bW hc
    unfold NoWrap at o4
    unfold Apart at bW
    rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [o4, hi, hle])] at h
    omega_only [h, bW, hB, hW, h0, hi, hle]
  · rw [hcap2]
    exact moved_apart hM (hP.wM.of_kept hk1) hpos (by omega_only []) oW
  · exact slot_outP hP (o := p.1) (j := i) (by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega) (by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  · rw [hcap2]
    refine (hf1.trans hF).mono fun a h => ?_
    rcases h with h | h | h | h | h | h
    · exact .inr (.inr (.inr (.inr (hBW a h))))
    · exact .inl (h.mono (by decide))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (hgF a h))))
  · refine hS.2.1 _ (oldOutP hP hfB.2 (fun hc => ?_) i hi) (hk1 _ (hfB.1 i hi))
    have bW := hP.bW hc
    unfold Apart at bW ⊢
    omega_only [bW, hB, hW, h0]
  · exact hS.2.1 _ (oldOutP hP hP.rN (fun hc => (hP.vec.own hc).2.2.2.2.2) i hi) (hk1 _ (hP.rM i hi))

end

end X86.Pilot.STPush
