module

public import X86.Pilot.LayoutOfTurnS245b

/-!
# `cpu::layout::layout_of`: a count column's store

From a count column's `malloc(32)` (`CM`) to the next column's head (`CL`) or, after the last, the first
`table_blocks`' setup (262, `C262`) (`stepT245`): the column's `Vec<Coord>` of one `Coord::Col` in its slot.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS)
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- A slot's bytes lie in its buffer. -/
theorem slot_sub {p a : BitVec 64} {n j : Nat} (hnw : p.toNat + 24 * n ≤ 2 ^ 64) (hj : j < n)
    (h : InRange (p + BitVec.ofNat 64 (24 * j)) 24 a) : InRange p (24 * n) a := by
  have e : (p + BitVec.ofNat 64 (24 * j)).toNat = p.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e]; omega), e] at h
  rw [inRange_iff hnw]
  omega

/-- Two slots' bytes are apart. -/
theorem slot_ne {p : BitVec 64} {n j c : Nat} (hnw : p.toNat + 24 * n ≤ 2 ^ 64) (hj : j < n) (hc : c < n)
    (hne : c ≠ j) {o : Nat} (ho : o < 24) :
    ¬InRange (p + BitVec.ofNat 64 (24 * j)) 24 (p + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 o) := by
  have e : (p + BitVec.ofNat 64 (24 * j)).toNat = p.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e]; omega), e, off2, toNat_add_ofNat _ _ (by omega)]
  omega

variable [XHost] [AllocModel]

/-- **Past the last count column** (262, `.L61`): RBP `t`, R15 the count, every column stored. -/
structure C262 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 262)
  fs : FSC m t d0 (hs3 m) st
  rsp : rspOf st.data = F m
  cb : CB d0 st.data.dmem p (nCc t)
  ap : CBap m st.data.dmem p (nCc t)
  w504 : word st.data.dmem (F m + 504#64) = BitVec.ofNat 64 (nCc t)
  w512 : word st.data.dmem (F m + 512#64) = p
  rbp : reg st.data .rbp = BitVec.ofNat 64 t
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nCc t)
  el : ∀ c < nCc t, VCAt m d0 st.data.dmem (hs3 m) (p + BitVec.ofNat 64 (24 * c)) [colC t c]

/-- **A count column's store.** -/
theorem stepT245 {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost)) {m : MachineData}
    (hpre : Pre m) {t : Nat} {d0 : DataMem} {p : BitVec 64} {j : Nat} (st : MachineState) (h : CM k m t d0 p j st) :
    Eventually stepX (fun s => (j + 1 < nCc t ∧ CL k m t d0 p (j + 1) s) ∨ (j + 1 = nCc t ∧ C262 k m t d0 p s)) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hjl := h.jlt
  have ht6 := h.fs.t6
  have hn := nCc_pos ht6
  have hk0 := h.fs.fx.k0
  have hk1 := h.fs.fx.cf.kept
  have hcnw := h.cb.nw
  unfold NoWrap at hcnw
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  refine call245 hmal hpre st h fun st2 hpc2 hsp2 hfx2 hcs2 hne hfr hnw hmap hrg hlv1 hlv hf2 hk2 => ?_
  refine walk245 hp hpre st h st2 hpc2 hsp2 hfx2 hcs2 hne hfr hnw hmap hrg hk2 fun st3 hpc hsp3 f1 hk3 hlv3 hcf3
    htag hw8 hs0 hs8 hs16 hrk h13 h14 h15 => ?_
  have hnw' := hnw
  unfold NoWrap at hnw'
  -- The change from `st` to `st3`.
  let X : BitVec 64 → Prop := fun a => XA m st.data.dmem a ∨ (InRange (reg st2.data .rax) 32 a ∨
    InRange (p + BitVec.ofNat 64 (24 * j)) 24 a)
  have hf : SameOutside st.data.dmem st3.data.dmem X := hf2.trans f1
  have hXA : XOk m st.data.dmem (XA m st.data.dmem) := fun a ha => by
    rcases ha with ha | ha | ha
    · exact .inr (.inr ha)
    · exact .inr (.inl ha)
    · exact .inl (win_some hpre (xa_win hpre ha).1)
  have hblk : ∀ {a}, (st.data.dmem.get? a).isSome → ¬InRange (reg st2.data .rax) 32 a := fun ha hin => by
    obtain ⟨i, hi, rfl⟩ := in_off' hin
    rw [hfr i hi] at ha; exact absurd ha (by decide)
  have hFr : ∀ o, o + 8 ≤ 944 → ∀ i < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi hx => by
    rcases hx with hx | hx | hx
    · exact xa_frame hpre hk1 ho i hi hx
    · exact hblk (frame_some hpre hk1 (by omega)) hx
    · obtain ⟨i', hi', he⟩ := in_off' hx
      have := frame_some hpre hk0 (o := o) (j := i) (by omega)
      rw [he, off2, h.cb.f0 _ (by omega)] at this
      exact absurd this (by decide)
  have wk : ∀ o, o + 8 ≤ 944 → word st3.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => hf.word (hFr o ho)
  have hc504 : capAt st.data.dmem (F m + 504#64) = nCc t := by unfold capAt; rw [h.w504]; exact lt64 (by omega)
  have hp504 : ptrAt st.data.dmem (F m + 504#64) = p := by unfold PushKit.ptrAt; rw [off2]; exact h.w512
  have hYX : ∀ a, Yn m d0 st.data.dmem (hs3 m) a → ¬X a := fun a ⟨y1, y2, y3, y4, y5⟩ hx => by
    rcases hx with hx | hx | hx
    · rcases hx with hx | hx | hx
      · rw [hx] at y2; exact absurd y2 (by decide)
      · exact y3 hx
      · have := hk0 _ (win_some hpre (xa_win hpre hx).1); rw [y1] at this; exact absurd this (by decide)
    · exact hblk y2 hx
    · refine y5 (F m + 504#64) (by simp [hs3]) (by omega) ?_
      rw [hc504, hp504, Nat.mul_comm]
      exact slot_sub hcnw hjl hx
  have hh : ∀ v ∈ hs3 m, capAt st3.data.dmem v = capAt st.data.dmem v ∧
      ptrAt st3.data.dmem v = ptrAt st.data.dmem v := by
    intro v hv
    simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;>
      exact ⟨by unfold capAt; rw [wk _ (by omega)], by unfold PushKit.ptrAt; rw [off2, wk _ (by omega)]⟩
  have hrc : rowC m st3.data.dmem = rowC m st.data.dmem := by unfold rowC; rw [wk 344 (by omega)]
  have hrp : rowP m st3.data.dmem = rowP m st.data.dmem := wk 352 (by omega)
  have hY : ∀ a, Yn m d0 st.data.dmem (hs3 m) a → Yn m d0 st3.data.dmem (hs3 m) a := fun a ha =>
    ha.keepH hf hrp hrc hh (hYX a ha)
  have hlvS : ∀ x, (st.data.dmem.get? x).isSome → live st3.data.dmem x = live st.data.dmem x := fun x hx =>
    (hlv3 x).trans (hlv x hx)
  have hfx3 : TFix m t d0 st3 := by
    refine TFix.step hpre hfx2 hcf3 (hfx2.fw.keep f1 fun q hq i hi hx => ?_) f1 (fun a ha => ?_)
      (fun i hi hx => ?_) (fun q _ => hlv3 q) (hfx2.kd.trans hk3)
    · exact hFr q.1 (by have := fws_off m q hq; omega) i hi (.inr hx)
    · rcases ha with ha | ha
      · obtain ⟨i, hi, rfl⟩ := in_off' ha
        exact .inl (.inr (.inr (.inr (none_kept h.fs.fx.kd (hfr i hi)))))
      · obtain ⟨i, hi, rfl⟩ := in_off' ha
        rw [off2]
        exact .inl (.inr (.inr (.inr (h.cb.f0 _ (by omega)))))
    · exact hFr (440 + i) (by omega) 0 (by omega) (by rw [BitVec.add_zero]; exact .inr hx)
  have hown : ∀ v ∈ hs1 m, capAt st.data.dmem v ≠ 0 → ptrAt st.data.dmem v ≠ 0 ∧
      live st.data.dmem (ptrAt st.data.dmem v) = some (capAt st.data.dmem v * 24) ∧
      Mapped st.data.dmem (ptrAt st.data.dmem v) (capAt st.data.dmem v * 24) ∧
      NoWrap (ptrAt st.data.dmem v) (capAt st.data.dmem v * 24) ∧
      Apart (ptrAt st.data.dmem v) (capAt st.data.dmem v * 24) base size ∧
      ∀ i < capAt st.data.dmem v * 24, d0.get? (ptrAt st.data.dmem v + BitVec.ofNat 64 i) = none := by
    intro v hv z
    simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact h.fs.push.own z
    · exact h.fs.pull.own z
  have hfs3 : FSC m t d0 (hs3 m) st3 := by
    refine h.fs.keepG hf hYX hY (fun v hv z i hi hx => ?_) (fun i hi hx => ?_)
      (fun o ho => hFr o (by simp [fcW] at ho; omega)) hlvS (hk2.trans hk3) hfx3 h13
    · obtain ⟨-, -, o3, o4, o5, o6⟩ := hown v hv z
      rcases hx with hx | hx | hx
      · exact hXA.missB hk0 o6 o4 o5 o3 i hi hx
      · exact hblk (o3 i hi) hx
      · exact not_inRange_of_apart (h.ap.1 v hv z) o4 h.cb.nw hi (slot_sub hcnw hjl hx)
    · rcases hx with hx | hx | hx
      · exact hXA.missB hk0 h.fs.row.f0 h.fs.row.nw h.fs.row.rg h.fs.row.map i hi hx
      · exact hblk (h.fs.row.map i hi) hx
      · exact not_inRange_of_apart h.ap.2.symm h.fs.row.nw h.cb.nw hi (slot_sub hcnw hjl hx)
  have hcbX : ∀ x < 24 * nCc t, (x < 24 * j ∨ 24 * j + 24 ≤ x) → ¬X (p + BitVec.ofNat 64 x) := fun x hx hx' hX => by
    rcases hX with hX | hX | hX
    · exact hXA.missB hk0 h.cb.f0 h.cb.nw h.cb.rg h.cb.map x hx hX
    · exact hblk (h.cb.map x hx) hX
    · have e : (p + BitVec.ofNat 64 (24 * j)).toNat = p.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e]; omega), e, toNat_add_ofNat _ _ (by omega)] at hX
      omega
  have hYb : ∀ i < 32, Yn m d0 st3.data.dmem (hs3 m) (reg st2.data .rax + BitVec.ofNat 64 i) := fun i hi => by
    refine ⟨none_kept h.fs.fx.kd (hfr i hi), hmap.of_kept hk3 i hi, not_inRange_of_apart hrg hnw hbw hi,
      by rw [hrp, hrc]; exact nin_fresh hfr h.fs.row.map i hi, fun v hv z => ?_⟩
    rw [(hh v hv).1] at z
    rw [(hh v hv).1, (hh v hv).2]
    simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact nin_fresh hfr (h.fs.push.own z).2.2.1 i hi
    · exact nin_fresh hfr (h.fs.pull.own z).2.2.1 i hi
    · rw [hc504, hp504, Nat.mul_comm]; exact nin_fresh hfr h.cb.map i hi
  have w16v : word st2.data.dmem (F m + 16#64) = baseT t + BitVec.ofNat 64 (ccS t) :=
    (hf2.word (xa_frame hpre hk1 (o := 16) (by omega))).trans h.w16
  have hel : ∀ c < j + 1, VCAt m d0 st3.data.dmem (hs3 m) (p + BitVec.ofNat 64 (24 * c)) [colC t c] := by
    intro c hc
    by_cases hcj : c < j
    · have hb : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (p + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 o) =
          word st.data.dmem (p + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 o) := fun o ho =>
        hf.word fun i hi => by rw [off2, off2]; exact hcbX _ (by omega) (by omega)
      have h0 := hb 0 (by omega)
      rw [BitVec.add_zero] at h0
      exact (h.el c hcj).moveH hf hYX hY h0 (hb 8 (by omega)) (hb 16 (by omega))
    · have e : c = j := by omega
      subst e
      refine ⟨by rw [hs0]; rfl, by rw [hs16]; rfl, fun h0 => absurd h0 (by simp), by simp,
        by rw [hs8]; exact hnw, fun i hi => by rw [hs8]; exact hYb i (by simpa using hi), fun i hi => ?_⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rw [hs8, Nat.mul_zero, BitVec.add_zero]
      refine CoordAt.col htag (hmap.of_kept hk3) ?_
      rw [hw8, w16v]
      show _ = baseT t + BitVec.ofNat 64 (ccS t + c)
      rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 c), BitVec.add_assoc]
  have hcb3 : CB d0 st3.data.dmem p (nCc t) := ⟨h.cb.ne, h.cb.nw, h.cb.f0, h.cb.map.of_kept (hk2.trans hk3), h.cb.rg,
    (hlvS p (by have := h.cb.map 0 (by omega); rwa [BitVec.add_zero] at this)).trans h.cb.lv⟩
  have hap3 : CBap m st3.data.dmem p (nCc t) := by
    refine ⟨fun v hv z => ?_, by rw [hrc, hrp]; exact h.ap.2⟩
    have e := hh v (by
      simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
      simp only [hs3, List.mem_cons, List.not_mem_nil, or_false]
      rcases hv with h1 | h1 <;> simp [h1])
    rw [e.1] at z
    rw [e.1, e.2]
    exact h.ap.1 v hv z
  have hbx : reg st3.data .rbx = BitVec.ofNat 64 (nCc t) := (hrk .rbx (by simp)).trans h.rbx
  have hbp : reg st3.data .rbp = BitVec.ofNat 64 t := (hrk .rbp (by simp)).trans h.rbp
  have h12 : reg st3.data .r12 = 1#64 := (hrk .r12 (by simp)).trans h.r12
  rcases hpc with ⟨hpc3, hlt⟩ | ⟨hpc3, heq⟩
  · exact .done _ (.inl ⟨hlt, hpc3, hlt, hfs3, hsp3, hcb3, hap3, (wk 504 (by omega)).trans h.w504,
      (wk 512 (by omega)).trans h.w512, (wk 520 (by omega)).trans h.w520, (wk 16 (by omega)).trans h.w16, hbx, hbp,
      h12, h14, h15, hel⟩)
  · exact .done _ (.inr ⟨heq, hpc3, hfs3, hsp3, hcb3, hap3, (wk 504 (by omega)).trans h.w504,
      (wk 512 (by omega)).trans h.w512, hbp, by rw [h15, heq], fun c hc => hel c (by omega)⟩)

end

end X86.Pilot.LayoutOf
