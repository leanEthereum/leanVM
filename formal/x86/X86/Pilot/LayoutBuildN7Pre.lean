module

public import X86.Pilot.LayoutBuildN7View

/-!
# `cpu::layout::build`: `run_blocks`' tasks' precondition

`n7_pre`: on every range's entry, `New_call_7`'s precondition `NC7Img.PreRI` and the closure apart from the range's
slots. The task's window is apart from every input and output (`TaskIn.apart`); the slots are fresh at the entry,
the frame and the tables data memory there; the registry is apart from the window `W`, the buffers and the tables.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
  X86.Pilot.NC7Model
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV] {D : Nat} {TP : MachineData → Prop} {V : Vals} {m d m1 : MachineData} {B : Bufs}
  {T7 : BitVec 64}

/-- **`New_call_7`'s precondition on every range's entry.** -/
theorem n7_pre (h : Pre D TP m) (ht : N7Tab D m) (hD : N7D D V m B T7 d) {s e : Nat}
    (hi : TaskInA (n7F D V m T7) d s e m1) (hs : s < e) (he : e ≤ nOf d) :
    NC7Img.PreRI m1 ∧
      Apart (NC7Inv1.slot m1 (NC7Inv1.sOf m1)) (24 * (NC7Inv1.eOf m1 - NC7Inv1.sOf m1)) (NC7Inv1.clo m1) 32 := by
  obtain ⟨hcl, hdp, hip, hkp, hop, hdep, hkb, hw0, hw1, hw2, hsO, heO, hlen⟩ := n7_view h hD hi.toIn hs he
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have hb := hD.bd
  have hk := hb.cf.kept
  have hf := hN.f
  have top := hN.top
  have hwN := hN.w
  have wg := h.wG
  have wnw := h.wNw
  unfold Apart at wg
  unfold NoWrap at wnw
  rw [hwN] at wg wnw
  have he' : e ≤ nHeld m := by rw [← hD.nn]; exact he
  have hst := hi.toIn.stack
  have knw := stack_nw hst
  have sh : ∀ p, (n7F D V m T7).ro d p → m1.dmem.get? p = d.dmem.get? p := fun p hp => hi.toIn.shared p (.inl hp)
  have sho : ∀ p, n7Out T7 s e p → m1.dmem.get? p = d.dmem.get? p := fun p hp => hi.toIn.shared p (.inr hp)
  -- The frame.
  have frN : ∀ o n, o + n ≤ 744 → NoWrap (F m + BitVec.ofNat 64 o) n := fun o n hon => by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have frT : ∀ o, o < 744 → (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have frB : ∀ o n, o + n ≤ 744 → ∀ p, InRange (F m + BitVec.ofNat 64 o) n p →
      ∃ j < 744, p = F m + BitVec.ofNat 64 j := fun o n hon p hp => by
    obtain ⟨i, hi', rfl⟩ := lbOff hp
    exact ⟨o + i, by omega, addr_add _ _ _⟩
  have frRo : ∀ o n, o + n ≤ 744 → ∀ p, InRange (F m + BitVec.ofNat 64 o) n p → (n7F D V m T7).ro d p :=
    fun o n hon p hp => by
      obtain ⟨j, hj, rfl⟩ := frB o n hon p hp
      exact n7_roF h hD hj
  have frD : ∀ o n, o + n ≤ 744 → ∀ p, InRange (F m + BitVec.ofNat 64 o) n p → (m.dmem.get? p).isSome :=
    fun o n hon p hp => by
      obtain ⟨j, hj, rfl⟩ := frB o n hon p hp
      rw [f_b0]
      exact b0m _ (by omega)
  have frM : ∀ o n, o + n ≤ 744 → Mapped m1.dmem (F m + BitVec.ofNat 64 o) n := fun o n hon i hi' => by
    have hin := inRange_self (frN o n hon) hi'
    rw [sh _ (frRo o n hon _ hin)]
    exact hk _ (frD o n hon _ hin)
  have hsp := h.sp
  have wN64 : 65536 ≤ wN D := by unfold wN; omega
  have frR : ∀ o n, o + n ≤ 744 → 0 < n → Apart base size (F m + BitVec.ofNat 64 o) n := fun o n hon hn => by
    unfold Apart
    rw [frT o (by omega)]
    omega
  -- The inputs' rows.
  obtain ⟨r0, r50⟩ := ht.rows
  have i0 : 200 * nrows m ≠ 0 := by omega
  have t0 : 24 * nHeld m ≠ 0 := by omega
  have iO := hb.own (B.I, 200 * nrows m) (by simp [Bufs.listF])
  obtain ⟨-, -, im, inw, ig, -⟩ := iO.2 i0
  obtain ⟨-, -, -, tnw, tg, -⟩ := hD.t7.2 t0
  have iT : Apart B.I (200 * nrows m) T7 (24 * nHeld m) :=
    disj_idx hD.t7d (i := 4) (j := 5) (by simp [Bufs.listF]) (by simp [Bufs.listF]) (by decide) i0 t0
  have iRo : ∀ p, InRange B.I (200 * nrows m) p → (n7F D V m T7).ro d p := fun p hp =>
    n7_roB h hD iO (fun _ _ => iT) hp
  -- The slots.
  have tnw' := tnw
  unfold NoWrap at tnw'
  have sN : NoWrap (T7 + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) := by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have sOut : ∀ p, InRange (T7 + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) p →
      InRange T7 (24 * nHeld m) p ∧ m.dmem.get? p = none ∧ ¬InRange base size p ∧ (d.dmem.get? p).isSome :=
    fun p hp => n7_out hD he' hp
  have hslot : NC7Inv1.slot m1 (NC7Inv1.sOf m1) = T7 + BitVec.ofNat 64 (24 * s) := by
    unfold NC7Inv1.slot
    rw [hop, hsO]
  have hes : NC7Inv1.eOf m1 - NC7Inv1.sOf m1 = e - s := by rw [hsO, heO]
  have sp0 : 0 < 24 * (e - s) := by omega
  -- The tables.
  have lp : KeccakF.piBytes.length = 200 := by decide +kernel
  have lrh : KeccakF.rhoBytes.length = 100 := by decide +kernel
  have lrc : KeccakF.rcBytes.length = 192 := by decide +kernel
  have lt : Transpose64.maskBytes.length = 48 := by decide +kernel
  have pM : Mapped m.dmem (KeccakF.tbl KeccakF.piL) 200 := by
    have := NC7Rg.mapped_bytes (ImageFacts.keccakF_tables ht.img).2.2
    rwa [lp] at this
  have rhM : Mapped m.dmem (KeccakF.tbl KeccakF.rhoL) 100 := by
    have := NC7Rg.mapped_bytes (ImageFacts.keccakF_tables ht.img).2.1
    rwa [lrh] at this
  have rcM : Mapped m.dmem (KeccakF.tbl KeccakF.rcL) 192 := by
    have := NC7Rg.mapped_bytes (ImageFacts.keccakF_tables ht.img).1
    rwa [lrc] at this
  have tM : Mapped m.dmem Transpose64.tbl 48 := by
    have := NC7Rg.mapped_bytes (ImageFacts2.transpose64_masks ht.img)
    rwa [lt] at this
  have tbRo : ∀ {a : BitVec 64} {n : Nat}, Mapped m.dmem a n → NoWrap a n → Apart a n (W D m) (wN D + 8) →
      Apart base size a n → ∀ p, InRange a n p → (n7F D V m T7).ro d p := fun am anw aw ar p hp =>
    n7_roM h hD (mapAt am hp) (.inr fun hx => apX aw anw h.wNw hp hx) fun hx => apX ar.symm anw base_nw hp hx
  -- The task's window apart from every input and output.
  have apW : ∀ {a : BitVec 64} {n : Nat}, 0 < n →
      (∀ p, InRange a n p → (n7F D V m T7).ro d p ∨ n7Out T7 s e p) →
      Apart (NC7Inv1.WB m1) (NC7Inv1.WIN + 41720) a n := fun hn hX =>
    DispatchKit.apart_of_notIn (by omega) hn fun p h1 h2 => hi.toIn.apart p (by
      have h1' := h1
      unfold InRange NC7Inv1.WB at h1'
      show InRange (stackWin n7S m1) (n7S + 8) p
      unfold InRange stackWin n7S
      omega) (hX p h2)
  -- The slots apart from data memory at the entry and from the inputs' rows.
  have apS : ∀ {a : BitVec 64} {n : Nat}, 0 < n → (∀ p, InRange a n p → (m.dmem.get? p).isSome ∨
      InRange B.I (200 * nrows m) p) → Apart (T7 + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) a n := fun hn hX =>
    DispatchKit.apart_of_notIn sp0 hn fun p h1 h2 => by
      obtain ⟨hT, hfr, -, -⟩ := sOut p h1
      rcases hX p h2 with hx | hx
      · rw [hfr] at hx
        exact absurd hx (by decide)
      · exact apX iT inw tnw hx hT
  have frS : ∀ o n, o + n ≤ 744 → 0 < n → Apart (T7 + BitVec.ofNat 64 (24 * s)) (24 * (e - s))
      (F m + BitVec.ofNat 64 o) n := fun o n hon hn => apS hn fun p hp => .inl (frD o n hon p hp)
  have frW : ∀ o n, o + n ≤ 744 → 0 < n → Apart (NC7Inv1.WB m1) (NC7Inv1.WIN + 41720) (F m + BitVec.ofNat 64 o) n :=
    fun o n hon hn => apW hn fun p hp => .inl (frRo o n hon p hp)
  have tbW : ∀ {a : BitVec 64} {n : Nat}, 0 < n → Mapped m.dmem a n → NoWrap a n → Apart a n (W D m) (wN D + 8) →
      Apart base size a n → Apart (NC7Inv1.WB m1) (NC7Inv1.WIN + 41720) a n := fun hn am anw aw ar =>
    apW hn fun p hp => .inl (tbRo am anw aw ar p hp)
  have tbS : ∀ {a : BitVec 64} {n : Nat}, 0 < n → Mapped m.dmem a n →
      Apart (T7 + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) a n := fun hn am =>
    apS hn fun p hp => .inl (mapAt am hp)
  have sR : Apart (T7 + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) base size := by
    unfold Apart at tg ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hdP : NC7Inv1.dataP m1 = B.I := by simp [NC7Inv1.dataP, hw0, hw1]
  have hdN : NC7Inv1.dataN m1 = 200 * nrows m := by simp [NC7Inv1.dataN, hw0, hw2]
  have eS : n7S + 8 = NC7Inv1.WIN + 41720 := by unfold n7S; omega
  have fM : Mapped m1.dmem (NC7Inv1.WB m1) (NC7Inv1.WIN + 41720) := by
    have := hst.2.2
    change Mapped m1.dmem (rspOf m1 - BitVec.ofNat 64 n7S) (n7S + 8) at this
    rw [eS] at this
    exact this
  have fN : NoWrap (NC7Inv1.WB m1) (NC7Inv1.WIN + 41720) := by
    have := knw
    change NoWrap (rspOf m1 - BitVec.ofNat 64 n7S) (n7S + 8) at this
    rw [eS] at this
    exact this
  have fR : Apart (NC7Inv1.WB m1) (NC7Inv1.WIN + 41720) base size := by
    have := hi.regApart
    change Apart (rspOf m1 - BitVec.ofNat 64 n7S) (n7S + 8) base size at this
    rw [eS] at this
    exact this
  refine ⟨⟨hst.1, fM, fN, hi.toIn.df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, hi.toIn.align, ?_⟩, ?_⟩
  · rw [hcl]; exact frM 264 32 (by decide)
  · rw [hcl]; exact frN 264 32 (by decide)
  · rw [hdp]; exact frM 400 8 (by decide)
  · rw [hdp]; exact frN 400 8 (by decide)
  · rw [hkp]; exact frM 240 1 (by decide)
  · rw [hkp]; exact frN 240 1 (by decide)
  · rw [hip]; exact frM 432 32 (by decide)
  · rw [hip]; exact frN 432 32 (by decide)
  · rw [hdP, hdN]
    intro i hi'
    have hin := inRange_self inw hi'
    rw [sh _ (iRo _ hin)]
    exact mapAt (im.of_kept (Kept.refl _)) hin
  · rw [hdP, hdN]; exact inw
  · exact ht.tNw
  · rw [hslot, hes]
    intro i hi'
    have hin := inRange_self sN hi'
    rw [sho _ hin]
    exact (sOut _ hin).2.2.2
  · rw [hslot, hes]; exact sN
  · rw [hdep]; decide
  · rw [hdep]; decide
  · intro hx; exact absurd hw0 hx
  · rw [heO, hw2]
    have hH : nHeld m ≤ (nrows m + 511) / 512 + 1 := by
      unfold nHeld held
      dsimp only
      split <;> omega
    omega
  · rw [hcl]; exact frW 264 32 (by decide) (by decide)
  · rw [hdp]; exact frW 400 8 (by decide) (by decide)
  · rw [hkp]; exact frW 240 1 (by decide) (by decide)
  · rw [hip]; exact frW 432 32 (by decide) (by decide)
  · rw [hdP, hdN]; exact apW (by omega) fun p hp => .inl (iRo p hp)
  · exact tbW (by decide) tM ht.tNw ht.tW ht.tR
  · rw [hslot, hes]; exact apW sp0 fun p hp => .inr hp
  · exact fR
  · rw [hslot, hes, hdp]; exact frS 400 8 (by decide) (by decide)
  · rw [hslot, hes, hkp]; exact frS 240 1 (by decide) (by decide)
  · rw [hslot, hes, hip]; exact frS 432 32 (by decide) (by decide)
  · rw [hslot, hes, hdP, hdN]; exact apS (by omega) fun p hp => .inr hp
  · rw [hslot, hes]; exact tbS (by decide) tM
  · rw [hslot, hes]; exact sR
  · rw [hcl]; exact frR 264 32 (by decide) (by decide)
  · rw [hdp]; exact frR 400 8 (by decide) (by decide)
  · rw [hkp]; exact frR 240 1 (by decide) (by decide)
  · rw [hip]; exact frR 432 32 (by decide) (by decide)
  · rw [hdP, hdN]; exact ig.symm
  · exact ht.tR
  · rw [hdp, hip]
    unfold Apart
    rw [frT 400 (by decide), frT 432 (by decide)]
    omega
  · rw [hdp, hkp]
    unfold Apart
    rw [frT 400 (by decide), frT 240 (by decide)]
    omega
  · rw [hip, hkp]
    unfold Apart
    rw [frT 432 (by decide), frT 240 (by decide)]
    omega
  · exact ht.piNw
  · exact ht.rhoNw
  · exact ht.rcNw
  · exact ht.rhoPi
  · exact tbW (by decide) pM ht.piNw ht.piW ht.piR
  · exact tbW (by decide) rhM ht.rhoNw ht.rhoW ht.rhoR
  · exact tbW (by decide) rcM ht.rcNw ht.rcW ht.rcR
  · rw [hslot, hes]; exact tbS (by decide) pM
  · rw [hslot, hes]; exact tbS (by decide) rhM
  · rw [hslot, hes]; exact tbS (by decide) rcM
  · exact ht.piR
  · exact ht.rhoR
  · exact ht.rcR
  · refine ht.off m.dmem m1.dmem ht.img fun p hp hx => ?_
    have hro : (n7F D V m T7).ro d p := n7_roM h hD hp (.inr fun h' => hx (.inl h')) fun h' => hx (.inr h')
    rw [sh p hro]
    refine hb.kp.fr p fun hx' => ?_
    rcases hx' with h' | h' | h'
    · exact hx (.inl (inMono h' (by omega)))
    · exact hx (.inr h')
    · rw [h'] at hp
      exact absurd hp (by decide)
  · rw [hslot, hes, hcl]; exact frS 264 32 (by decide) (by decide)

end

end

end X86.Pilot.LayoutBuild
