module

public import X86.Pilot.LayoutOfTurnS146a
public import X86.Pilot.LayoutOfTurnPulled2

/-!
# `cpu::layout::layout_of`: the push side's store and the pulled side's `from_iter`

From the push side's store (146): the walk (`walk146`), `from_iter` over the frame's slots into the frame's 80, to
`R2` (`stepT146`): one more push, the pulled side's `Vec<Coord>`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **The push side's store and the pulled side's `from_iter`.** -/
theorem stepT146 {k : Nat} (hp : Placed code k) (hfi : Spec (Labels.label fiL) FI3.Pre FI3PostS) {m : MachineData}
    (hpre : Pre m) {t : Nat} {d0 : DataMem} {i : Nat} (st : MachineState) (h : ST k m t d0 i st) :
    Eventually stepX (R2 k m t d0 i) st := by
  refine walk146 hp hpre st h fun st1 env hpc1 hfx1 hsp1 hdi1 hsi1 w144 w152 w160 w120 hX1 hsw hkw hlvw hrbp1 hregs =>
    ?_
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.fs.t6
  have hil := h.ilt
  have hk0 := h.fs.fx.k0
  have hk1 := hfx1.cf.kept
  have hroom := h.room
  obtain ⟨-, -, -, hl16, -, -⟩ := hpre.fl t ht6 i hil
  have hc0 : capAt st.data.dmem (F m + 104#64) ≠ 0 := by omega
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.fs.push.own hc0
  have p4' := p4
  unfold NoWrap at p4'
  have hsnN : (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i)).toNat =
      (ptrAt st.data.dmem (F m + 104#64)).toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  have hsn : NoWrap (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i)) 24 := by
    unfold NoWrap; rw [hsnN]; omega
  have tF : ∀ o, o < 944 → (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  -- A frame byte is not in the slot (fresh at `d0`).
  have hfs : ∀ o < 944, ¬InRange (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i)) 24
      (F m + BitVec.ofNat 64 o) := fun o ho hin => by
    obtain ⟨j, hj, e⟩ := in_off' hin
    have := frame_some hpre hk0 (o := o) (j := 0) (by omega)
    rw [BitVec.add_zero, e, off2, p6 _ (by omega)] at this
    exact absurd this (by decide)
  have hX1f : ∀ o < 944, (o < 120 ∨ 128 ≤ o) → (o < 144 ∨ 168 ≤ o) →
      ¬X146 m (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i)) (F m + BitVec.ofNat 64 o) :=
    fun o ho h1 h2 hx => by
      rcases hx with hx | hx | hx | hx
      · rw [tF o ho] at hx; omega
      · rw [tF o ho] at hx; omega
      · rw [tF o ho] at hx; omega
      · exact hfs o ho hx
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m) := (hfx1.bd.fr.trans hfx1.fr).mono fun x hx =>
    hx.elim id fun hx => (miss_Xk hpre hfx1.bd hfx1.k0 x hx).2.2.2
  have hsl1 : ∀ s < 16, ∀ b < 24, st1.data.dmem.get? (F m + BitVec.ofNat 64 (504 + 24 * s + b)) =
      m.dmem.get? (srcP m t i 2 s + BitVec.ofNat 64 b) := fun s hs b hb =>
    (hX1 _ (hX1f _ (by omega) (by omega) (by omega))).trans (h.sl s hs b hb)
  obtain ⟨hlenP, hdep, hcs⟩ := pulled_slots hpre ht6 hil hfr1 hsl1
  have hlen16 : ((flOf m t i).pulled.take (flOf m t i).len).length ≤ 16 := by rw [hlenP]; exact hl16
  obtain ⟨hP, hcsO, hno⟩ := fiPre2 hpre hk1 hfr1 (hfx1.cf.df.trans hpre.df) hsp1 hdi1 hsi1 w144
    (by rw [hlenP]; exact w152) w160 hlen16
    (by unfold NoWrap; rw [hlenP, show (504#64 : BitVec 64) = BitVec.ofNat 64 504 from rfl, tF 504 (by omega)]; omega)
    hcs hdep fun a ha => by
      have hjw : Apart Coord.jtT 40 (W m) (wN + 8) := hpre.obW .cJt trivial
      have hjn : NoWrap Coord.jtT 40 := hpre.obNw .cJt trivial
      have hwG := hpre.wG
      have hbw := AllocModel.base_nw
      have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
      unfold Apart at hjw hwG
      unfold NoWrap at hjn hbw hwn
      rcases ha with hz | hin
      · exact ⟨.inr hz.1, hz.2.1, hz.2.2.2.1⟩
      · rw [show (504#64 : BitVec 64) = BitVec.ofNat 64 504 from rfl, inRange_iff (by rw [tF 504 (by omega)]; omega),
          tF 504 (by omega)] at hin
        refine ⟨.inl (by omega), fun hb => ?_, fun hj => ?_⟩
        · rw [inRange_iff hbw] at hb; omega
        · rw [inRange_iff hjn] at hj; omega
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hFF : (FI3.F st1.data).toNat + FI3.nF st1.data = (F m).toNat - 8 := by
    have := (FI3.geo hP).1; rw [hs1] at this; exact this
  have hFW : (W m).toNat ≤ (FI3.F st1.data).toNat := by
    have := hP.kLo
    have h1 : FI3.nF st1.data ≤ stack + 1168 := by
      unfold FI3.nF FI3.dM; rw [hcsO]; omega
    omega
  have hO : FI3.outOf st1.data = F m + 80#64 := hdi1
  have hXc : ∀ x, FI3.Wr st1.data x → ((F m).toNat + 80 ≤ x.toNat ∧ x.toNat < (F m).toNat + 104) ∨
      ((W m).toNat ≤ x.toNat ∧ x.toNat < (F m).toNat - 8) ∨ InRange base size x ∨ st1.data.dmem.get? x = none := by
    intro x hx
    rcases hx with hx | hx | hx | hx
    · rw [hO, inRange_iff (by rw [tF 80 (by decide)]; omega), tF 80 (by decide)] at hx; exact .inl hx
    · rw [inRange_iff (by omega)] at hx; exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr hx))
  have hXm : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 80 ∨ 104 ≤ o) → ∀ j < 8,
      ¬FI3.Wr st1.data (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho hoo j hj hx => by
    rcases hXc _ hx with hx | hx | hx | hx
    · rw [off2, tF (o + j) (by omega)] at hx; omega
    · rw [off2, tF (o + j) (by omega)] at hx; omega
    · exact word_reg hpre ho j hj hx
    · have := frame_some hpre hk1 (o := o) (j := j) (by omega); rw [hx] at this; exact absurd this (by decide)
  -- The slot misses the callee's writes.
  have hsX : ∀ j < 24, ¬FI3.Wr st1.data (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i) +
      BitVec.ofNat 64 j) := fun j hj hx => by
    have h0 : d0.get? (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) = none := by
      rw [off2]; exact p6 _ (by omega)
    rcases hXc _ hx with hx | hx | hx | hx
    · have := win_some hpre (a := ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j)
        (by rw [inRange_iff (by omega)]; omega)
      have := hk0 _ this; rw [h0] at this; exact absurd this (by decide)
    · have := win_some hpre (a := ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j)
        (by rw [inRange_iff (by omega)]; omega)
      have := hk0 _ this; rw [h0] at this; exact absurd this (by decide)
    · rw [off2] at hx
      exact not_inRange_of_apart p5 p4 AllocModel.base_nw (by omega) hx
    · have := hkw _ (p3 (24 * i + j) (by omega)); rw [← off2, hx] at this; exact absurd this (by decide)
  refine CallFrame.step hfx1.cf hpc1 hfi hP (X := FI3.Wr st1.data)
    (fun d' hq => ⟨hq.1.2.2.2.1, hq.1.2.2.2.2⟩)
    (fun p hp j hj => hXm p.1 (ws_off m p hp).2 (.inr (by have := ws_off m p hp; omega)) j hj)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  have hf2 : SameOutside st1.data.dmem st2.data.dmem (FI3.Wr st1.data) := hq.1.2.2.2.1
  have hlv2 := hq.2
  have hfw2 : WordsAt st2.data.dmem (F m) (fws m) := hfx1.fw.keep hf2 fun p hp j hj =>
    hXm p.1 (by have := fws_off m p hp; omega) (by
      have := fws_off m p hp
      simp only [fws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at hp
      rcases hp with (rfl | rfl | rfl | rfl) | ⟨t', ht', rfl⟩ <;> simp <;> omega) j hj
  have hfx2 : TFix m t d0 st2 := TFix.step hpre hfx1 hcf2 hfw2 hf2 (fun x hx => by
      rcases hXc x hx with hx | hx | hx | hx
      · exact .inl (.inl (by rw [inRange_iff (by omega)]; omega))
      · exact .inl (.inl (by rw [inRange_iff (by omega)]; omega))
      · exact .inl (.inr (.inr (.inl hx)))
      · exact .inr hx)
    (fun j hj => by have h' := hXm 440 (by decide) (.inr (by decide)) j (by omega); rwa [off2] at h')
    hlv2 (hfx1.kd.trans hq.1.2.2.2.2.2.1)
  have hsp2' : rspOf st2.data = F m := by
    rw [hsp2, hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel]
  have h13 : reg st2.data .r13 = F m + 160#64 :=
    (hcs2 .r13 rfl).trans ((hregs .r13 (by simp)).trans h.fs.r13)
  have wk2 : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 80 ∨ 104 ≤ o) →
      word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st1.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf2.word (hXm o h1 h2)
  have wk1 : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 120 ∨ 128 ≤ o) → (o + 8 ≤ 144 ∨ 168 ≤ o) →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o h1 h2 h3 =>
    hX1.word fun j hj => by rw [off2]; exact hX1f _ (by omega) (by omega) (by omega)
  have hsw2 : ∀ o, o + 8 ≤ 24 → word st2.data.dmem (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i) +
      BitVec.ofNat 64 o) = word st1.data.dmem (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i) +
      BitVec.ofNat 64 o) := fun o ho => hf2.word fun j hj => by rw [off2]; exact hsX _ (by omega)
  have hfs2 : FS m t d0 (i + 1) i st2 := by
    refine h.fs.pushS (hX1.trans hf2) (fun a ha => ?_) (fun o ho hne j hj hx => ?_)
      ((wk2 120 (by omega) (.inr (by omega))).trans w120) hroom h.el ?_ ?_ ?_
      (fun q hq => (hlv2 q (hkw q hq)).trans (hlvw q)) (hkw.trans hq.1.2.2.2.2.2.1) hfx2 hsp2' h13
    · rcases ha with ha | ha
      · rcases ha with ha | ha | ha | ha
        · exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega))
        · exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega))
        · exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega))
        · exact .inr (.inr (.inr ha))
      · rcases hXc a ha with h1 | h1 | h1 | h1
        · exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega))
        · exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega))
        · exact .inr (.inl h1)
        · refine .inr (.inr (.inl ?_))
          cases e : st.data.dmem.get? a with
          | none => rfl
          | some y => have := hkw a (by rw [e]; rfl); rw [h1] at this; exact absurd this (by decide)
    · have hfo := ho
      simp only [fsW, List.mem_cons, List.not_mem_nil, or_false] at hfo
      rcases hx with hx | hx
      · rw [off2] at hx
        exact hX1f _ (by omega) (by omega) (by omega) hx
      · exact hXm o (by omega) (by omega) j hj hx
    · rw [show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl]
      have := hsw2 0 (by omega)
      rw [BitVec.add_zero] at this
      rw [this]
      have := hsw 0 (by omega)
      rwa [BitVec.add_zero] at this
    · rw [off2 (F m) 80 8]
      exact (hsw2 8 (by omega)).trans (hsw 8 (by omega))
    · rw [off2 (F m) 80 16]
      exact (hsw2 16 (by omega)).trans (hsw 16 (by omega))
  -- The pulled side's `Vec<Coord>`.
  have hh1 : ∀ v ∈ hs0 m, capAt st1.data.dmem v = capAt st.data.dmem v ∧
      ptrAt st1.data.dmem v = ptrAt st.data.dmem v :=
    hs0_keep fun o ho => wk1 o (by omega) (by omega) (by omega)
  have hh2 : ∀ v ∈ hs0 m, capAt st2.data.dmem v = capAt st1.data.dmem v ∧
      ptrAt st2.data.dmem v = ptrAt st1.data.dmem v :=
    hs0_keep fun o ho => wk2 o (by omega) (by omega)
  have hrow1 : RowAt m t d0 st1.data.dmem := by
    have hrow := h.fs.row
    have hrp := h.fs.rp _ (by simp [hs0]) hc0
    refine hrow.keepG hX1 (fun j hj => ?_) (fun j hj hx => ?_) ((hlvw _))
    · rw [show (344#64 : BitVec 64) = BitVec.ofNat 64 344 from rfl, off2]
      exact hX1f _ (by omega) (by omega) (by omega)
    · have hrn := hrow.nw
      unfold NoWrap at hrn
      have hs : (m.dmem.get? (rowP m st.data.dmem + BitVec.ofNat 64 j)).isSome = false := by
        have := hrow.f0 j hj
        cases e : m.dmem.get? (rowP m st.data.dmem + BitVec.ofNat 64 j) with
        | none => rfl
        | some y => have := hk0 _ (by rw [e]; rfl); rw [hrow.f0 j hj] at this; exact absurd this (by decide)
      rcases hx with hx | hx | hx | hx
      · have := win_some hpre (a := rowP m st.data.dmem + BitVec.ofNat 64 j) (by rw [inRange_iff (by omega)]; omega)
        rw [hs] at this; exact absurd this (by decide)
      · have := win_some hpre (a := rowP m st.data.dmem + BitVec.ofNat 64 j) (by rw [inRange_iff (by omega)]; omega)
        rw [hs] at this; exact absurd this (by decide)
      · have := win_some hpre (a := rowP m st.data.dmem + BitVec.ofNat 64 j) (by rw [inRange_iff (by omega)]; omega)
        rw [hs] at this; exact absurd this (by decide)
      · exact not_inRange_of_apart hrp.symm hrow.nw p4 hj (slot_in p4 hroom hx)
  have hY := yn_of_fresh (m := m) (t := t) hpre hfx1.fr hk1 (d2 := st2.data.dmem) hrow1
    (fun v hv hc0' => by
      rw [(hh1 v hv).1] at hc0'
      rw [(hh1 v hv).1, (hh1 v hv).2]
      simp only [hs0, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · obtain ⟨-, -, o3, o4, -⟩ := h.fs.push.own hc0'
        exact ⟨o3.of_kept hkw, o4⟩
      · obtain ⟨-, -, o3, o4, -⟩ := h.fs.pull.own hc0'
        exact ⟨o3.of_kept hkw, o4⟩)
    (wk2 352 (by decide) (.inr (by decide))) (by unfold rowC; rw [wk2 344 (by decide) (.inr (by decide))]) hh2
  have hbase : FI3.baseOf st1.data = baseT t := by
    have hcpo : FI3.cpOf st1.data = F m + 136#64 := by
      unfold FI3.cpOf FI3.itOf
      rw [show st1.data.regs.get64 .rsi = F m + 144#64 from hsi1, off2]
      exact w160
    unfold FI3.baseOf
    rw [hcpo, wk1 136 (by decide) (.inr (by decide)) (.inl (by decide))]
    exact h.fs.tw (136, baseT t) (by simp [twS])
  refine .done _ ⟨hpc2, hil, hfs2, ?_, ?_, ?_, ?_, fiVC hdi1 hP hcsO hno hbase hq hY⟩
  · exact (hcs2 .rbp rfl).trans hrbp1
  · refine (hcs2 .rbx rfl).trans (((hregs .rbx (by simp)).trans h.rbx).trans ?_)
    exact ((hh2 _ (by simp [hs0])).2.trans (hh1 _ (by simp [hs0])).2).symm
  · exact (hcs2 .r14 rfl).trans ((hregs .r14 (by simp)).trans h.r14)
  · exact (hcs2 .r15 rfl).trans ((hregs .r15 (by simp)).trans h.r15)

end

end X86.Pilot.LayoutOf
