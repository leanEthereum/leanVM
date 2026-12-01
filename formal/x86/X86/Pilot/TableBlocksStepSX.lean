module

public import X86.Pilot.TableBlocksStepSK

/-!
# `cpu::layout::table_blocks`: the exits

After the last flush (`HeapP` over `fn` flushes): the return when `flushes` has no buffer (`postC_ret`), else the tail
call to `free` of its buffer (`postC_free`). Both give `PostC` through `postC_mk`, from what the exit keeps of the heap.
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem fblk_of {m : MachineData} (hc : fcap m ≠ 0) : fblk m = fcap m * 24 := by
  unfold fblk
  simp [hc]

/-- A byte of `flushes`' buffer: data memory at the entry, outside `out`'s old block. -/
theorem inF {D : Nat} {m : MachineData} (hpre : Pre D m) {q : BitVec 64} (h : InRange (fptr m) (fblk m) q) :
    fcap m ≠ 0 ∧ (m.dmem.get? q).isSome ∧ ¬InRange (ptrM m) (blkM m) q := by
  by_cases hc : fcap m = 0
  · have : fblk m = 0 := by unfold fblk; simp [hc]
    rw [this] at h
    unfold InRange at h
    omega
  · rw [fblk_of hc] at h
    obtain ⟨-, -, fM, fN, -, -, -, -, fB⟩ := hpre.fOwn hc
    obtain ⟨hl, he⟩ := off_of_in h
    rw [← he]
    exact ⟨hc, fM _ hl, oldOut hpre fN (fun hc' => (fB hc').symm) _ hl⟩

/-- A byte new since the entry misses `flushes`' buffer. -/
theorem notF {D : Nat} {m : MachineData} (hpre : Pre D m) {q : BitVec 64}
    (h : ¬InRange (ptrM m) (blkM m) q → m.dmem.get? q = none) : ¬InRange (fptr m) (fblk m) q := fun hq => by
  obtain ⟨-, hs, ho⟩ := inF hpre hq
  rw [h ho] at hs
  exact absurd hs (by decide)

/-- `out`'s header misses `flushes`' buffer. -/
theorem out_notF {D : Nat} {m : MachineData} (hpre : Pre D m) {b : Nat} (hb : b < 24) :
    ¬InRange (fptr m) (fblk m) (outOf m + BitVec.ofNat 64 b) := by
  by_cases hc : fcap m = 0
  · have : fblk m = 0 := by unfold fblk; simp [hc]
    rw [this]
    unfold InRange
    omega
  · rw [fblk_of hc]
    obtain ⟨-, -, -, fN, -, -, fO, -, -⟩ := hpre.fOwn hc
    exact not_inRange_of_apart fO.symm hpre.oNw fN hb

/-- An address outside `flushes`' buffer is not its pointer. -/
theorem ne_fptr {D : Nat} {m : MachineData} (hpre : Pre D m) {a : BitVec 64} (h : ¬InRange (fptr m) (fblk m) a)
    (hc : fcap m ≠ 0) : a ≠ fptr m := by
  rintro rfl
  apply h
  obtain ⟨-, -, -, fN, -⟩ := hpre.fOwn hc
  have := inRange_add fN (i := 0) (by omega)
  rw [add_ofNat_zero] at this
  rw [fblk_of hc]
  exact this

/-- **The postcondition from the heap after the last flush**, through an exit whose writes `Y` lie in `flushes`'
buffer, the registry and the window, keeping the registry but at `flushes`' buffer, and the data memory outside it. -/
theorem postC_mk {D : Nat} {m d d' : MachineData} {ps : Nat → BitVec 64} (hpre : Pre D m)
    (h : HeapP D m d.dmem ps (fn m) (fun _ => False))
    (hkd : ∀ q, ¬InRange (ptrM m) (blkM m) q → (m.dmem.get? q).isSome → (d.dmem.get? q).isSome)
    (hcs : ∀ r, calleeSaved r = true → reg d' r = reg m r) (hdf : d'.df = m.df) {Y : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem Y)
    (hY : ∀ q, Y q → InRange (fptr m) (fblk m) q ∨ InRange base size q ∨ InRange (X D m) (xlo D) q)
    (hko : ∀ q, ¬InRange (fptr m) (fblk m) q → (d.dmem.get? q).isSome → (d'.dmem.get? q).isSome)
    (hlv : ∀ q, (fcap m ≠ 0 → q ≠ fptr m) → live d'.dmem q = live d.dmem q)
    (hgone : ∀ b < fblk m, d'.dmem.get? (fptr m + BitVec.ofNat 64 b) = none)
    (hfl : fcap m ≠ 0 → live d'.dmem (fptr m) = none) : PostC D m d' := by
  have nY : ∀ q, ¬InRange (fptr m) (fblk m) q → ¬InRange base size q → ¬InRange (X D m) (xlo D) q → ¬Y q :=
    fun q h1 h2 h3 hy => by rcases hY q hy with h' | h' | h' <;> contradiction
  have hw : ∀ o, o + 8 ≤ 24 →
      word d'.dmem (outOf m + BitVec.ofNat 64 o) = word d.dmem (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_miss hf ho fun b hb => nY _ (out_notF hpre hb)
      (not_inRange_of_apart hpre.oG hpre.oNw base_nw hb)
      fun hx => (winF hpre (hx.mono (by omega))).2.1 (inRange_add hpre.oNw hb)
  have h0 : word d'.dmem (outOf m) = word d.dmem (outOf m) := by
    have := hw 0 (by decide)
    rwa [add_ofNat_zero] at this
  have hp : ptrAt d'.dmem (outOf m) = ptrAt d.dmem (outOf m) := hw 8 (by decide)
  have hl : lenAt d'.dmem (outOf m) = lenAt d.dmem (outOf m) := by unfold lenAt; rw [hw 16 (by decide)]
  have hc : capAt d'.dmem (outOf m) = capAt d.dmem (outOf m) := by unfold capAt; rw [h0]
  have hle := h.vec.le
  rw [h.len] at hle
  have hcurF : ∀ b < capAt d.dmem (outOf m) * 80,
      ¬InRange (fptr m) (fblk m) (ptrAt d.dmem (outOf m) + BitVec.ofNat 64 b) := fun b hb => notF hpre (h.newB b hb)
  have hcurY : ∀ b < capAt d.dmem (outOf m) * 80, ¬Y (ptrAt d.dmem (outOf m) + BitVec.ofNat 64 b) := fun b hb => by
    have hc0 : capAt d.dmem (outOf m) ≠ 0 := by intro h0; rw [h0] at hb; omega
    obtain ⟨-, -, -, o4, o5, -⟩ := h.vec.own hc0
    exact nY _ (hcurF b hb) (not_inRange_of_apart o5 o4 base_nw hb) (notX (cur_notW hpre h hb))
  have hpadF : ∀ k < fn m, hlen m k ≠ 0 → ∀ b < 8 * hlen m k, ¬InRange (fptr m) (fblk m) (ps k + BitVec.ofNat 64 b) :=
    fun k hk hz b hb => notF hpre ((((h.pads.1 k hk).2 hz).2.1).2.1 b hb)
  have hpadY : ∀ k < fn m, hlen m k ≠ 0 → ∀ b < 8 * hlen m k, ¬Y (ps k + BitVec.ofNat 64 b) := fun k hk hz b hb => by
    obtain ⟨-, hF, -, -⟩ := (h.pads.1 k hk).2 hz
    exact nY _ (hpadF k hk hz b hb) (not_inRange_of_apart hF.2.2.2 hF.1 base_nw hb) (notX (fresh_notW hpre hF hb))
  have hvec : VecAt d'.dmem (outOf m) 80 := by
    refine ⟨by rw [hl, hc]; exact h.vec.le, by rw [hc]; exact h.vec.capOk, fun hc0 => ?_⟩
    rw [hc] at hc0 ⊢
    rw [hp]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.vec.own hc0
    have h0F := hcurF 0 (by omega)
    rw [add_ofNat_zero] at h0F
    refine ⟨o1, by rw [hlv _ (ne_fptr hpre h0F)]; exact o2, fun b hb => hko _ (hcurF b hb) (o3 b hb), o4, o5, o6⟩
  refine ⟨ps, hvec, by rw [hl]; exact h.len, ?_, ⟨fun k hk => ⟨(h.pads.1 k hk).1, fun hz => ?_⟩, h.pads.2⟩,
    fun k hk hz => by rw [hp, hc]; exact h.padB k hk hz (by omega), by rw [hp, hc]; exact h.newB, hgone, hfl,
    fun q hs ho hnf => by rw [hlv q (ne_fptr hpre hnf)]; exact h.live q hs ho, ?_,
    ⟨hcs, fun q hq hs => hko q (fun h' => hq (.inr h')) (hkd q (fun h' => hq (.inl h')) hs), hdf⟩⟩
  · rw [hp, elems_keep hf fun b hb => hcurY b (by omega)]
    exact h.el
  · obtain ⟨p0, hF, hL, hv⟩ := (h.pads.1 k hk).2 hz
    have h0F := hpadF k hk hz 0 (by omega)
    rw [add_ofNat_zero] at h0F
    refine ⟨p0, ⟨hF.1, hF.2.1, fun b hb => hko _ (hpadF k hk hz b hb) (hF.2.2.1 b hb), hF.2.2.2⟩,
      by rw [hlv _ (ne_fptr hpre h0F)]; exact hL, fun j hj => ?_⟩
    rw [word_miss hf (n := 8 * hlen m k) (by omega) (hpadY k hk hz)]
    exact hv j hj
  · refine (h.fr.trans hf).mono fun q hq => ?_
    rcases hq with (hq | hq) | hq
    · unfold Wr
      unfold WrMid at hq
      rw [hp, hc]
      rcases hq with hq | hq | hq | hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr (.inr (.inl hq)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr hq)))))
    · exact hq.elim
    · rcases hY q hq with hq | hq | hq
      · exact .inr (.inr (.inr (.inr (.inl hq))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl hq)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr hq)))))

/-- **The return**, `flushes` without a buffer. -/
theorem postC_ret {D : Nat} {m d : MachineData} {ps : Nat → BitVec 64} (hpre : Pre D m)
    (h : HeapP D m d.dmem ps (fn m) (fun _ => False))
    (hkd : ∀ q, ¬InRange (ptrM m) (blkM m) q → (m.dmem.get? q).isSome → (d.dmem.get? q).isSome)
    (hcs : ∀ r, calleeSaved r = true → reg d r = reg m r) (hdf : d.df = m.df) (hf0 : fcap m = 0) :
    PostC D m d := by
  have hb : fblk m = 0 := by unfold fblk; simp [hf0]
  exact postC_mk hpre h hkd hcs hdf (Y := fun _ => False) (fun _ _ => rfl) (fun _ h => h.elim) (fun _ _ h => h)
    (fun _ _ => rfl) (fun b hb' => absurd hb' (by omega)) fun h => absurd hf0 h

/-- **The tail call to `free`** of `flushes`' buffer, RSP at the entry's, RDI the buffer. -/
theorem postC_free (hfree : Spec (Labels.label "free") FreePre FreePost) {D : Nat} {m d : MachineData}
    {ps : Nat → BitVec 64} (hpre : Pre D m) (h : HeapP D m d.dmem ps (fn m) (fun _ => False))
    (hkd : ∀ q, ¬InRange (ptrM m) (blkM m) q → (m.dmem.get? q).isSome → (d.dmem.get? q).isSome)
    (hcs : ∀ r, calleeSaved r = true → reg d r = reg m r) (hdf : d.df = m.df)
    (hret : word d.dmem (rspOf m) = word m.dmem (rspOf m)) (hf0 : fcap m ≠ 0) (hrsp : rspOf d = rspOf m)
    (hdi : reg d .rdi = fptr m) : Eventually (stepX) (RetC D m) ⟨d, Labels.label "free"⟩ := by
  obtain ⟨gx, -, glo, gtop, -, -, -⟩ := hpre.geo
  obtain ⟨f0, fL, fM, fN, fG, fW, -, -, fB⟩ := hpre.fOwn hf0
  have hs : stack + 424 ≤ xlo D := by unfold xlo; omega
  have hwin : (win d).toNat = (rspOf m).toNat - stack := by
    unfold win
    rw [hrsp, toNat_below (by omega)]
  have wN := hpre.wNw
  unfold NoWrap at wN
  have wM : Mapped d.dmem (X D m) (xlo D + 16) := fun b hb =>
    hkd _ (oldOut hpre hpre.wNw (fun hc => hpre.bW hc) b hb) (hpre.wMap b hb)
  have h1 : (X D m).toNat ≤ (win d).toNat := by rw [hwin, gx]; omega
  have h2 : (win d).toNat + (stack + 8) ≤ (X D m).toNat + (xlo D + 16) := by rw [hwin, gx]; omega
  have hlive : live d.dmem (fptr m) = some (fcap m * 24) := by
    have hs0 := fM 0 (by omega)
    have ho0 := oldOut hpre fN (fun hc' => (fB hc').symm) 0 (by omega)
    rw [add_ofNat_zero] at hs0 ho0
    rw [h.live _ hs0 ho0]
    exact fL
  have hpreF : FreePre d := by
    refine ⟨⟨by rw [hrsp]; omega, mapped_sub wM hpre.wNw h1 h2, by unfold NoWrap; rw [hwin]; omega,
      (apart_sub hpre.wG.symm h1 h2).symm, hdf.trans hpre.df⟩, .inr ⟨fcap m * 24, ?_⟩⟩
    rw [hdi]
    exact ⟨hlive, fun b hb => hkd _ (oldOut hpre fN (fun hc' => (fB hc').symm) b hb) (fM b hb), fN, fG,
      apart_sub fW h1 h2⟩
  refine Eventually.bind (hfree d hpreF) fun st3 ⟨hpc3, hsp3, hq⟩ => .done _ ⟨?_, by rw [hsp3, hrsp], ?_⟩
  · rw [hpc3]
    show Int64.ofBitVec (word d.dmem (rspOf d)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hrsp, hret]
  have hl0 : live d.dmem (reg d .rdi) = some (fcap m * 24) := by rw [hdi]; exact hlive
  obtain ⟨hgone, hnone, hoth, hfr, hsv⟩ := hq.2 _ hl0 (by rw [hdi]; exact f0)
  rw [hdi] at hgone hnone hoth hfr hsv
  refine postC_mk hpre h hkd (fun r hr => (hsv.1 r hr).trans (hcs r hr)) (hsv.2.2.trans hdf) hfr
    (fun q hq => ?_) (fun q hq hs' => hsv.2.1 q (by rw [← fblk_of hf0]; exact hq) hs') (fun q hq => hoth q (hq hf0))
    (fun b hb => hgone b (by rw [fblk_of hf0] at hb; exact hb)) fun _ => hnone
  rcases hq with hq | hq | hq
  · exact .inl (by rw [fblk_of hf0]; exact hq)
  · exact .inr (.inl hq)
  · refine .inr (.inr (inRange_part (by unfold NoWrap; omega) (by unfold NoWrap; rw [hwin]; omega)
      (by rw [hwin, gx]; omega) (by rw [hwin, gx]; omega) hq))

end

end X86.Pilot.TableBlocks
