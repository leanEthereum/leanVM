module

public import X86.Pilot.NewCall0XKit10
public import X86.Pilot.NewCall0XKit16
public import X86.Code.F.Drop_01ade6b1

/-!
# `__aggregate_with`'s witness task (`New_call`): the hints' streams dropped from a walk

`drop_call`: from a walk (writing the frame away from `XB`'s words and the hints' header) to a call of
`<Vec<(String, Vec<Vec<E>>)> as Drop>::drop(entries, count)` over the hints at frame 176 (one stream at least): back at
the return with `XB`, the callee-saved registers, the frame's bytes, the hints' header and their entries' block kept.
-/

namespace X86.Pilot.NewCall0XKit17

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit10
  X86.Pilot.NewCall0XKit16

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The hints' streams dropped** from a walk's leaf. -/
theorem drop_call {k ret : Nat} {env : Env}
    (hdv : Spec (Labels.label X86.Code.F.Drop_01ade6b1.sym) Drop5.Pre Drop5.Post)
    (hpre : Pre m) {st st1 : MachineState} (hB : XB m i d0 st) {hs : List Strm}
    (hH : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 176) hs) (hne : 0 < hs.length) {lim : List (Nat × Nat × Nat)}
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hl : xbLim lim = true) (hh : hdLim lim = true) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8)
    (hrdi : reg st1.data .rdi = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176))
    (hrsi : (reg st1.data .rsi).toNat = lenAt st.data.dmem (SP m + BitVec.ofNat 64 176))
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Drop_01ade6b1.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ o, 16 ≤ o → o < 3392 →
        st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st1.data.dmem.get? (R m + BitVec.ofNat 64 o)) →
      ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 176) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176) →
      capAt st2.data.dmem (SP m + BitVec.ofNat 64 176) = capAt st.data.dmem (SP m + BitVec.ofNat 64 176) →
      FB d0 st2.data.dmem (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176))
        (capAt st.data.dmem (SP m + BitVec.ofNat 64 176) * 48) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 :=
      fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hh' : ∀ q ∈ lim, q.2.2 ≤ 192 ∨ 216 ≤ q.2.1 := fun q hq => by
    have := List.all_eq_true.mp hh q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at this
    exact this.2
  have hF : inF lim = true := List.all_eq_true.mpr fun q hq => by
    have := hl' q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨this.1, this.2.1⟩
  have kG := hpre.kG
  unfold Apart at kG
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 hF
  have H1 := hat_walk hpre hB hH hf1 hh hlv1
  -- The header through the walk.
  have hso : ∀ o, o + 16 < 3392 → (SP m + BitVec.ofNat 64 o).toNat = (R m).toNat + (16 + o) :=
    fun o ho => by rw [sp_r]; exact r_off hpre (by omega)
  have hhd : ∀ o, 176 ≤ o → o + 8 ≤ 200 →
      word st1.data.dmem (SP m + BitVec.ofNat 64 o) = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => keepW hf1 (by rw [hso o (by omega)]; omega_only [g0, g3, g6, hK, h2])
      fun q ⟨p, hp, q1, q2⟩ => by
        rw [hso o (by omega)]
        have := hh' p hp
        omega
  have hp1 : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 176) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176) := by
    unfold ptrAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hhd 184 (by decide) (by decide)
  have hn1 : lenAt st1.data.dmem (SP m + BitVec.ofNat 64 176) = lenAt st.data.dmem (SP m + BitVec.ofNat 64 176) := by
    unfold lenAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hhd 192 (by decide) (by decide)]
  have hc1 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 176) = capAt st.data.dmem (SP m + BitVec.ofNat 64 176) := by
    unfold capAt
    rw [hhd 176 (by decide) (by decide)]
  -- The drop's stack range.
  have hWt : (Drop5.W st1.data).toNat = (R m).toNat + 8 - Drop5.K := by
    unfold Drop5.W Drop5.K
    have hst : stack + 64 < 2 ^ 64 := by omega_only [g3, g6, hK]
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst]
    omega_only [g0, g3, g6, hK]
  have hWm := part_ok hpre.kMap hpre.kNw hkm1 (b := Drop5.W st1.data) (n := Drop5.K + 8)
    (by rw [hWt]; unfold Drop5.K; omega_only [g0, g2, g3, hK])
    (by rw [hWt]; unfold Drop5.K; omega_only [g0, g2, g3, hK])
  have hW0 := part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := Drop5.W st1.data) (n := Drop5.K + 8)
    (by rw [hWt]; unfold Drop5.K; omega_only [g0, g2, g3, hK])
    (by rw [hWt]; unfold Drop5.K; omega_only [g0, g2, g3, hK])
  obtain ⟨hpre1, hmem⟩ := drop_pre H1 hne (hrdi.trans hp1.symm)
    (hrsi.trans (hn1.symm.trans H1.1.2.1)) (by rw [hsp1, hR8]; unfold Drop5.K; omega_only [g0, g3, hK]) hWm.1 hWm.2
    (by unfold Apart; rw [hWt]; unfold Drop5.K; omega_only [g0, g2, g3, hK, kG]) hW0.1
    (hdf1.trans (hB.cf.df.trans hpre.df))
  -- The hints' entries' block.
  have hlen : lenAt st1.data.dmem (SP m + BitVec.ofNat 64 176) = hs.length := H1.1.2.1
  have hc0 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 176) ≠ 0 := by have := H1.1.1.le; omega
  have hFv : FB d0 st1.data.dmem (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 176))
      (capAt st1.data.dmem (SP m + BitVec.ofNat 64 176) * 48) := by
    have := H1.2.2 (blkR st1.data.dmem (SP m + BitVec.ofNat 64 176) 48) (List.mem_cons_self ..)
    simp only [blkR, blkAt, hc0, ↓reduceIte] at this
    exact this (Nat.mul_ne_zero hc0 (by decide))
  rw [hp1, hc1] at hFv hmem
  have hpd0 : d0.get? (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176)) = none := by
    have := hFv.fresh 0 hFv.pos
    rwa [BitVec.add_zero] at this
  have hRm0 : Mapped d0 (R m) 3392 ∧ NoWrap (R m) 3392 :=
    part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (by omega_only [g0, g2, g3, hK]) (by omega_only [g0, g2, g3, hK])
  refine call_leaf hpc hdv hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨hfree, hlive, hf2, hk2, hdf2⟩, hcs⟩ := hQ
  have hfb : ∀ b ∈ Drop5.blkM st1.data, FB d0 st1.data.dmem b.1 b.2 := fun b hb =>
    H1.2.2 b (List.mem_cons_of_mem _ (hmem b hb).1) (hmem b hb).2.1
  have hWt' : (rspOf st1.data - BitVec.ofNat 64 Drop5.K).toNat = (R m).toNat + 8 - Drop5.K := hWt
  -- The frame's bytes.
  have hfr : ∀ o, 16 ≤ o → o < 3392 →
      st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st1.data.dmem.get? (R m + BitVec.ofNat 64 o) := fun o h1 h2 => by
    have hq : (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := r_off hpre h2
    refine hf2 _ fun hy => ?_
    rcases hy with ⟨b, hb, hin⟩ | hin | hin
    · have h' := hRm0.1 o h2
      rw [fresh_at (hfb b hb).fresh hin] at h'
      exact absurd h' (by decide)
    · rw [inRange_iff hbnw, hq] at hin
      omega_only [hin, kG, g0, g2, g3, hK, h2]
    · rw [inRange_iff (by rw [hWt']; unfold Drop5.K; omega_only [g0, g3, g6, hK]), hq, hWt'] at hin
      unfold Drop5.K at hin
      omega_only [hin, h1, g0, g3, hK]
  have hhd2 : ∀ o, 176 ≤ o → o + 8 ≤ 200 →
      word st2.data.dmem (SP m + BitVec.ofNat 64 o) = word st.data.dmem (SP m + BitVec.ofNat 64 o) := fun o h1 h2 => by
    refine Eq.trans (word_congr fun j hj => ?_) (hhd o h1 h2)
    rw [sp_add]
    exact hfr _ (by omega) (by omega)
  have hp2 : ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 176) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176) := by
    unfold ptrAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hhd2 184 (by decide) (by decide)
  have hc2 : capAt st2.data.dmem (SP m + BitVec.ofNat 64 176) = capAt st.data.dmem (SP m + BitVec.ofNat 64 176) := by
    unfold capAt
    rw [hhd2 176 (by decide) (by decide)]
  have hvn := hFv.nw
  unfold NoWrap at hvn
  have hRA : ∀ q, (d0.get? q).isSome → ∀ b ∈ Drop5.blkM st1.data, ¬InRange b.1 b.2 q := fun q hq b hb hin => by
    rw [fresh_at (hfb b hb).fresh hin] at hq
    exact absurd hq (by decide)
  have hne1 : ∀ q, (d0.get? q).isSome → ∀ b ∈ Drop5.blkM st1.data, q ≠ b.1 := fun q hq b hb e => by
    have := (hfb b hb).fresh 0 (hfb b hb).pos
    rw [BitVec.add_zero, ← e] at this
    rw [this] at hq
    exact absurd hq (by decide)
  refine cont st2 hpc2 (xb_move hpre hB (hf1.trans hf2) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
    (hdf2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) (fun q hq => ?_)) hcs hfr hp2 hc2 ?_
  · rcases hq with ⟨p, hp, h1, h2⟩ | ⟨b, hb, hin⟩ | hq | hq
    · exact .inl (r_in_Z hpre (by omega) (by have := (hl' p hp).2.1; omega))
    · exact .inr (.inr (fresh_at (hfb b hb).fresh hin))
    · exact .inr (.inl hq)
    · rw [inRange_iff (by rw [hWt']; unfold Drop5.K; omega_only [g0, g3, g6, hK]), hWt'] at hq
      unfold Drop5.K at hq
      exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
  · rcases hq with ⟨p, hp, h1, h2⟩ | ⟨b, hb, hin⟩ | hq | hq
    · intro o ho
      have := (hl' p hp).2.2 o ho
      omega
    · exact fresh_xbO hpre hB (hfb b hb).pos (hfb b hb).nw (hfb b hb).fresh hin
    · intro o ho
      have : o + 8 ≤ 3392 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rw [inRange_iff hbnw] at hq
      omega_only [hq, kG, g0, g2, g3, hK, this]
    · intro o ho
      have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rw [inRange_iff (by rw [hWt']; unfold Drop5.K; omega_only [g0, g3, g6, hK]), hWt'] at hq
      unfold Drop5.K at hq
      omega_only [hq, this, g0, g3, hK]
  · exact hk2 q (fun ⟨b, hb, hin⟩ => hRA q hq b hb hin) (hk01 q hq)
  · rw [hlive q (hne1 q hq), hlv1]
  · refine ⟨hFv.pos, hFv.nw, fun j hj => hk2 _ (fun ⟨b, hb, hin⟩ => ?_) (hFv.map j hj), hFv.rg, hFv.fresh, ?_⟩
    · have hA := (hmem b hb).2.2
      have hbn := (hfb b hb).nw
      unfold NoWrap at hbn
      unfold Apart at hA
      rw [inRange_iff hbn, toNat_add_ofNat _ _ (by omega)] at hin
      omega
    · refine (hlive _ fun b hb e => ?_).trans hFv.lv
      have hA := (hmem b hb).2.2
      have hb0 := (hfb b hb).pos
      unfold Apart at hA
      rw [e] at hA
      omega

end

end X86.Pilot.NewCall0XKit17
