module

public import X86.Pilot.BSJoin

/-!
# `deferred::bytecode_sums`: past `dispatch`

`ax88`: what `dispatch` may change, as ranges (the slots' block, the stack below `B + 8`, the registry, bytes that
were not data memory). `kw88`: a word outside them is kept. `ws88`: the caller's frame words avoid `dispatch`'s change
and are data memory. `after88`: from `AtC` and `dispatch`'s return, `A104`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m d : MachineData} {w bb : BitVec 64}

/-- **What `dispatch` may change**, as ranges. -/
theorem ax88 (hpre : Pre D m) (hA : AtC D m w bb d) {q : BitVec 64} (h : AX D (famB m w bb) d q) :
    InRange bb (24 * nB m) q ∨ InRange (W D m) (Kw D) q ∨ InRange base size q ∨ d.dmem.get? q = none := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk0 : D + stack + 1248 = Kw D + 224 := by unfold Kw; omega
  have hn := nOf_eq hA
  have hsw := win_nat hpre hA
  have wn := hpre.wNw
  unfold NoWrap at wn
  rcases h with ⟨he, h⟩ | h | h | h
  · rw [hn] at he h
    exact .inl (out_sub hA he h)
  · refine .inr (.inl ?_)
    unfold DispatchKit.Win at h
    rw [show (famB m w bb).S = stack + 304 from rfl, inRange_iff (by rw [hsw]; omega_only [h0, h1, hk0]), hsw] at h
    rw [inRange_iff (by omega_only [wn]), hW]
    omega_only [h, h0, hk0]
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **A word outside `dispatch`'s change** is kept. -/
theorem kw88 (hpre : Pre D m) {d2 : DataMem}
    (hso : SameOutside d.dmem d2 (fun q => InRange bb (24 * nB m) q ∨ InRange (W D m) (Kw D) q ∨
      InRange base size q ∨ d.dmem.get? q = none))
    (hbn : NoWrap bb (24 * nB m)) {a : BitVec 64} (ha : a.toNat + 8 ≤ 2 ^ 64)
    (h1 : a.toNat + 8 ≤ bb.toNat ∨ bb.toNat + 24 * nB m ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ (W D m).toNat ∨ (W D m).toNat + Kw D ≤ a.toNat)
    (h3 : a.toNat + 8 ≤ base.toNat ∨ base.toNat + size ≤ a.toNat) (hm : Mapped d.dmem a 8) :
    word d2 a = word d.dmem a :=
  hso.word fun i hi h => by
    have wn := hpre.wNw
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at wn b0 hbn
    have ea : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases h with h | h | h | h
    · rw [inRange_iff hbn, ea] at h; omega
    · rw [inRange_iff (by omega), ea] at h; omega
    · rw [inRange_iff base_nw, ea] at h; omega
    · have := hm i hi
      rw [h] at this
      exact absurd this (by decide)

/-- **The caller's frame words** avoid `dispatch`'s change. -/
theorem ws88 (hpre : Pre D m) (hA : AtC D m w bb d) :
    ∀ p ∈ ws m, ∀ j < 8,
      ¬((famB m w bb).out d 0 (DispatchKit.nOf d) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      Win D (famB m w bb) d (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange base size (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) := fun p hp j hj hx => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hz := hpre.nz hA.nz
  have hbn0 : 0 < 24 * nB m := by have := hz.ps0; unfold nB nW; omega
  have bB := fresh_apart hA.bk.fresh hbn0 hBm (by decide) hBn
  have anw := hA.bk.fresh.1
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at anw b0
  unfold Apart at bB hBg
  have ho : 184 ≤ p.1 ∧ p.1 + 8 ≤ 240 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have ea := fa hpre (o := p.1) (j := j) (by omega)
  have ax : AX D (famB m w bb) d (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    rcases hx with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  rcases ax88 hpre hA ax with c | c | c | c
  · rw [inRange_iff (by omega), ea] at c
    omega_only [c, bB, hB, ho, hj, h0, hk0]
  · have wn := hpre.wNw
    unfold NoWrap at wn
    rw [inRange_iff (by omega_only [wn]), ea, hW] at c
    omega_only [c, ho, h0, hk0]
  · rw [inRange_iff base_nw, ea] at c
    omega_only [c, hBg, hB, ho, hj, h0, hk0]
  · have := (hBm.of_kept hA.cf.kept) (p.1 + j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, c] at this
    exact absurd this (by decide)

/-- The caller's frame words are data memory at the call. -/
theorem wsM88 (hpre : Pre D m) (hA : AtC D m w bb d) :
    ∀ p ∈ ws m, ∀ j < 8, (d.dmem.get? (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)).isSome :=
    fun p hp j hj => by
  obtain ⟨hBm, -, -⟩ := B_ok hpre
  have ho : p.1 + 8 ≤ 240 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have := (hBm.of_kept hA.cf.kept) (p.1 + j) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- **Back from `dispatch`**: `A104`. -/
theorem after88 {k : Nat} (hpre : Pre D m) (hA : AtC D m w bb d) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 104)) (hsp2 : rspOf st2.data = rspOf d + 8#64)
    (hq : APost D (famB m w bb) d st2.data) (hcf2 : CallFrame m (B m) (ws m) st2.data)
    (hbx : st2.data.regs.get64 .rbx = B m + BitVec.ofNat 64 96) (hbp : st2.data.regs.get64 .rbp = bb)
    (h13 : st2.data.regs.get64 .r13 = BitVec.ofNat 64 (24 * nB m)) :
    A104 k D m w bb (spJ st2.data bb) st2 := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hk := hA.cf.kept
  have hz := hpre.nz hA.nz
  have hbn0 : 0 < 24 * nB m := by have := hz.ps0; unfold nB nW; omega
  have hnw0 : 0 < 16 * nW m := by have := hz.ps0; unfold nW; omega
  have bB := fresh_apart hA.bk.fresh hbn0 hBm (by decide) hBn
  have anw := hA.bk.fresh.1
  have wn := hpre.wNw
  unfold NoWrap at anw wn
  unfold Apart at bB hBg
  obtain ⟨hj, hso, hrk, hsv⟩ := hq
  have hso' := hso.mono fun q h => ax88 hpre hA h
  have hk2 : Kept d.dmem st2.data.dmem := hsv.2.1
  -- A frame word from 8 on is kept.
  have fw : ∀ o, 8 ≤ o → o + 8 ≤ 240 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o) := fun o h1' h2' => by
    have e1 := fa0 hpre (o := o) (by omega)
    refine kw88 hpre hso' hA.bk.fresh.1 (by omega_only [e1, h0, h1, h2', hk0]) ?_ ?_ ?_
      (frame_ok hpre hk (o := o) (n := 8) h2' (by decide)).1
    · rw [e1]; rw [hB] at bB; omega_only [bB, h2']
    · rw [e1, hW]; omega_only [h1', h0, hk0]
    · rw [e1]; rw [hB] at hBg; omega_only [hBg, h2', h0, hk0]
  -- A word of a block allocated since the entry, apart from the slots' block, is kept.
  have bw : ∀ q n, NBlk m q n d.dmem → 0 < n → Apart q n bb (24 * nB m) → ∀ i, i + 8 ≤ n →
      word st2.data.dmem (q + BitVec.ofNat 64 i) = word d.dmem (q + BitVec.ofNat 64 i) := fun q n hq hn hqb i hi => by
    have qn := hq.fresh.1
    have qw := hq.apW hpre hn
    have qg := hq.fresh.2.2.2
    unfold NoWrap at qn
    unfold Apart at qw qg hqb
    have ea : (q + BitVec.ofNat 64 i).toNat = q.toNat + i := toNat_add_ofNat _ _ (by omega)
    refine kw88 hpre hso' hA.bk.fresh.1 (by omega) (by rw [ea]; omega) (by rw [ea]; unfold Kw at qw ⊢; omega)
      (by rw [ea]; omega) ?_
    obtain ⟨mm, -⟩ := part_ok hq.fresh.2.2.1 hq.fresh.1 (Kept.refl _) (b := q + BitVec.ofNat 64 i) (n := 8)
      (by rw [ea]; omega) (by rw [ea]; omega)
    exact mm
  have lv : ∀ q n, NBlk m q n d.dmem → 0 < n → live st2.data.dmem q = live d.dmem q := fun q n hq hn =>
    hrk q (by have := hq.fresh.2.2.1 0 hn; rwa [add0] at this)
  have hwb := hA.wts.bk
  refine ⟨hpc2, ⟨rsp_back hA.rsp hsp2, hcf2, (hA.fr.trans hso').mono fun q h => ?_,
    fun q hq => (hrk q (hk q hq)).trans (hA.lv q hq), (fw 80 (by decide) (by decide)).trans hA.out⟩, hA.nz,
    ⟨⟨(fw 152 (by decide) (by decide)).trans hA.wts.hd.1, (fw 160 (by decide) (by decide)).trans hA.wts.hd.2.1,
      (fw 168 (by decide) (by decide)).trans hA.wts.hd.2.2⟩, hwb.keep hk2 (lv _ _ hwb hnw0), fun i hi j hj =>
      (bw _ _ hwb hnw0 hA.ap.symm _ (by omega)).trans (hA.wts.val i hi j hj)⟩,
    fun p hp => ?_, hA.bk.keep hk2 (lv _ _ hA.bk hbn0), hA.ap, slotsB hpre hA hj, hbx, hbp, h13⟩
  · rcases h with (h | h | h) | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inr (.inr (fresh_in hA.bk.fresh h))
    · refine .inl ?_
      rw [inRange_iff (by omega_only [wn]), hW] at h
      rw [inRange_iff (by omega_only [wn]), hW]
      omega_only [h]
    · exact .inr (.inl h)
    · exact .inr (.inr (none_of_kept hk h))
  · have ho : 72 ≤ p.1 ∧ p.1 + 8 ≤ 240 := by
      simp only [cloW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact (fw p.1 (by omega) ho.2).trans (hA.clo p hp)

end

end

end X86.Pilot.BS
