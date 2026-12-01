module

public import X86.Pilot.LayoutBuildSplitExit

/-!
# `cpu::layout::build`: `FeOk` proved

`from_elem`'s precondition at the call (`fePre`: its stack below the frame, its result at frame offset 600, the length
`25 steps` within `isize`), then `CallFrame.step` over `PostLv` to `At159`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExtKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`from_elem`'s precondition** at the call. -/
theorem fePre {D k : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp : BitVec 64}
    {st : MachineState} (hF : AtFE D k m G Q Wp st) : FromElemF64.Pre st.data := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have r0 := hN.r0
  have top := hN.top
  have big := hN.big
  have hb := hN.b0
  have hw := hN.w
  have big2 : stack + 1048 ≤ wN D := by unfold wN; omega
  have hk := hF.kk.cf.kept
  have hsp := hF.rsp
  have hv := h.ck.virt
  have eW : (FromElemF64.W st.data).toNat = (rspOf m).toNat - 752 - (stack + 296) := by
    unfold FromElemF64.W
    rw [hsp, toNat_below (by rw [hb]; omega_only [r0, big2]), hb]
  have eO : FromElemF64.outOf st.data = B0 m + BitVec.ofNat 64 608 := by
    unfold FromElemF64.outOf; rw [hF.rdi, f_b0]
  have eO' : (B0 m + BitVec.ofNat 64 608).toNat = (rspOf m).toNat - 752 + 608 := by
    rw [toNat_add_ofNat _ _ (by rw [hb]; omega_only [r0, big, top]), hb]
  have hg := h.wG
  unfold Apart at hg b0g
  rw [hw] at hg
  rw [hb] at b0g
  have hnO : FromElemF64.nOf st.data = lanes * steps m := by
    unfold FromElemF64.nOf
    rw [hF.rsi, BitVec.toNat_ofNat]
    unfold lanes at hv ⊢
    omega
  have al := h.al
  refine ⟨by rw [hsp, hb]; omega_only [r0, big2], by rw [hsp, hb]; omega_only [al, r0, big2], ?_,
    by unfold NoWrap; rw [eW]; omega_only [r0, big2, top], by unfold Apart; rw [eW]; omega_only [hg, r0, big2],
    by rw [eO]; exact (b0m.shift (o := 608) (n' := 24) (by decide)).of_kept hk,
    by rw [eO]; unfold NoWrap; rw [eO']; omega_only [r0, big, top],
    by rw [eO]; unfold Apart; rw [eO', eW]; omega_only [r0, big2],
    by rw [eO]; unfold Apart; rw [eO']; omega_only [b0g, r0, big],
    by rw [hnO]; unfold lanes at hv ⊢; omega, hF.kk.cf.df.trans h.df⟩
  exact (mapped_sub h.wMap h.wNw (by rw [eW, hw]; omega_only [r0, big2])
    (by rw [eW, hw]; omega_only [r0, big2])).of_kept hk

/-- **`FeOk`**: `from_elem`'s contract. -/
theorem feOk {D k : Nat} {TP : MachineData → Prop}
    (hfe : Spec (Labels.label X86.Code.F.From_elem_3d89b9f5.sym) FromElemF64.Pre FromElemF64.PostLv) : FeOk D TP k := by
  intro m G Q Wp st h hF
  have hN := nums h
  have nc := nc158 h
  have hk := hF.kk.cf.kept
  have hsp := hF.rsp
  have hdi := hF.rdi
  have hv := h.ck.virt
  have hnO : FromElemF64.nOf st.data = lanes * steps m := by
    unfold FromElemF64.nOf
    rw [hF.rsi, BitVec.toNat_ofNat]
    unfold lanes at hv ⊢
    omega
  have hcfx : CallFrame m (F m) (ws m ++ (L14w m G ++ LOw m ++ LSw m Q Wp)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hF.kk.cf.words p) (hF.fw p), hF.kk.cf.df, hk⟩
  have hoff : ∀ p ∈ ws m ++ (L14w m G ++ LOw m ++ LSw m Q Wp), 16 ≤ p.1 ∧ (p.1 + 8 ≤ 600 ∨ 624 ≤ p.1) ∧
      p.1 ≤ 744 := by
    intro p hp
    simp only [ws, L14w, LOw, LSw, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine CallFrame.step (env := Env.ofMachine st.data [] (fun _ => 0) 0) hcfx ⟨hF.pc, hF.ret⟩ hfe (fePre h hF)
    (X := feX st.data) (fun d' hq => ⟨hq.1.2.2.2.2.2.2.1, hq.1.2.2.2.2.2.2.2⟩)
    (fun p hp j hj => frameFE h hsp hdi hk (hoff p hp) hj) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨hw16, hnle, hc8, hfr, hz, -, hsame, hsv⟩ := hq.1
  rw [hnO] at hnle hz
  have hcap0 : FromElemF64.capO st.data st2.data ≠ 0 := by
    have : 0 < steps m := Nat.two_pow_pos _
    unfold lanes at hnle
    omega
  obtain ⟨hP0, hF2, hl2⟩ := hfr hcap0
  have eO : FromElemF64.outOf st.data = F m + 600#64 := hdi
  -- A buffer's words and the registry through the call.
  have bW : ∀ {b : BitVec 64} {n : Nat}, Own m st.data.dmem b n → ∀ i, 8 * i + 8 ≤ n →
      word st2.data.dmem (b + BitVec.ofNat 64 (8 * i)) = word st.data.dmem (b + BitVec.ofNat 64 (8 * i)) :=
    fun bO i hi => hsame.word fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact bufNot h hsp hdi bO (by omega)
  have bNe : ∀ {b : BitVec 64} {n : Nat}, Own m st.data.dmem b n → n ≠ 0 →
      b ≠ FromElemF64.ptrO st.data st2.data := fun bO hn e => by
    obtain ⟨-, -, bm, -, -, -⟩ := bO.2 hn
    have h1 := bm 0 (by omega)
    have h2 := hF2.2.1 0 (by omega)
    rw [BitVec.add_zero] at h1 h2
    rw [e, h2] at h1
    exact absurd h1 (by decide)
  have lvK : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq' =>
    hq.2 q (fun _ e => by
      subst e
      have h2 := hF2.2.1 0 (by omega)
      rw [BitVec.add_zero] at h2
      rw [h2] at hq'
      exact absurd hq' (by decide)) hq'
  have bMap : ∀ b ∈ bs3 m G Q Wp, b.2 ≠ 0 → (st.data.dmem.get? b.1).isSome := fun b hb hn => by
    have := ((hF.kk.own b hb).2 hn).2.2.1 0 (by omega)
    rwa [BitVec.add_zero] at this
  have wO : Own m st.data.dmem Wp (16 * ncol m) := hF.kk.own (Wp, 16 * ncol m) (by simp [bs3])
  have gO : Own m st.data.dmem G (8 * gpn m) := hF.kk.own (G, 8 * gpn m) (by simp [bs3])
  have qO : Own m st.data.dmem Q (8 * qn m) := hF.kk.own (Q, 8 * qn m) (by simp [bs3])
  refine .done _ ⟨FromElemF64.ptrO st.data st2.data, FromElemF64.capO st.data st2.data, hpc2,
    hsp2.trans (by rw [hsp]; exact fB hN), (hcs2 .rbx rfl).trans hF.rbx, (hcs2 .rbp rfl).trans hF.rbp,
    (hcs2 .r12 rfl).trans hF.r12, (hcs2 .r13 rfl).trans hF.r13, (hcs2 .r14 rfl).trans hF.r14,
    (hcs2 .r15 rfl).trans hF.r15, fun p hp => ?_, fun c hc => ?_, ⟨hnle, hc8⟩, hz,
    ⟨⟨fun p hp => hcf2.words p (List.mem_append_left _ hp), hcf2.df, hcf2.kept⟩, fun b hb => ?_, ?_,
      fun i hi => (bW gO i (by omega)).trans (hF.kk.gV i hi), fun j hj => (bW qO j (by omega)).trans (hF.kk.qZ j hj),
      ⟨(hF.kk.kp.fr.trans hsame).mono fun a ha => ha.elim id fun hx => ?_, fun q hq' => ?_⟩⟩⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact hcf2.words p (List.mem_append_right _ hp)
    · simp only [LPw, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · show word st2.data.dmem (F m + BitVec.ofNat 64 600) =
          BitVec.ofNat 64 (capW st2.data.dmem (FromElemF64.outOf st.data))
        rw [eO, capW, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show word st2.data.dmem (F m + BitVec.ofNat 64 608) = ptrW st2.data.dmem (FromElemF64.outOf st.data)
        rw [eO, ptrW, BitVec.add_assoc, ← BitVec.ofNat_add]
      · rw [show F m + BitVec.ofNat 64 616 = FromElemF64.outOf st.data + BitVec.ofNat 64 16 by
          rw [eO, BitVec.add_assoc, ← BitVec.ofNat_add], hw16]
        exact hF.rsi
  · have h0 := bW wO (2 * c) (by omega)
    have h8 := bW wO (2 * c + 1) (by omega)
    rw [show 8 * (2 * c) = 16 * c by omega] at h0
    rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega] at h8
    exact ⟨h0.trans (hF.win c hc).1, h8.trans (hF.win c hc).2⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact (hF.kk.own b hb).keep (fun hn => lvK _ (bMap b hb hn)) hsv.2.1
    · rw [List.mem_singleton] at hb
      subst hb
      refine ⟨fun h0 => absurd (by omega) hcap0, fun _ => ⟨hP0, by rw [Nat.mul_comm]; exact hl2,
        by rw [Nat.mul_comm]; exact hF2.2.2.1, by rw [Nat.mul_comm]; exact hF2.1, by rw [Nat.mul_comm]; exact hF2.2.2.2,
        fun i hi => ?_⟩⟩
      rcases hm : m.dmem.get? (FromElemF64.ptrO st.data st2.data + BitVec.ofNat 64 i) with _ | x
      · rfl
      · have := hk _ (by rw [hm]; rfl)
        rw [hF2.2.1 i (by omega)] at this
        exact absurd this (by decide)
  · refine List.pairwise_append.mpr ⟨hF.kk.dj, List.pairwise_singleton _ _, fun a ha b hb h1 _ => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨-, -, am, anw, -, -⟩ := (hF.kk.own a ha).2 h1
    rw [show 8 * FromElemF64.capO st.data st2.data = FromElemF64.capO st.data st2.data * 8 by omega]
    exact (AllocZeroed.fresh_apart hF2 (by omega) am (by omega) anw).symm
  · rcases feX_in h hsp hdi hk hx with (h0 | h0) | h0 | h0
    · exact .inl (b0W h h0)
    · exact .inl h0
    · exact .inr (.inl h0)
    · exact .inr (.inr h0)
  · exact (lvK q (hk q hq')).trans (hF.kk.kp.lv q hq')

end

end

end X86.Pilot.LayoutBuild
