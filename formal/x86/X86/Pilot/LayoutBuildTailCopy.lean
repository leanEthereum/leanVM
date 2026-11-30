module

public import X86.Pilot.LayoutBuildTailOut
public import X86.Pilot.Memcpy

/-!
# `cpu::layout::build`: the inputs copied to the outputs (`CopyOk`)

`wT5` from 274: 281 for no rows, or `memcpy(O, I, 200 nrows)` (its red zone below the frame, in the window); on its
return the outputs' words are the inputs'.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildTWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel]

/-- **`memcpy`'s red zone** called from the frame's base: data memory at the entry inside the window, below the
frame's words. -/
theorem zoneOk {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) :
    Mapped m.dmem (B0 m - BitVec.ofNat 64 40) 48 ∧ NoWrap (B0 m - BitVec.ofNat 64 40) 48 ∧
      (∀ a, InRange (B0 m - BitVec.ofNat 64 40) 48 a → InRange (W D m) (wN D) a ∧ (m.dmem.get? a).isSome) ∧
      ∀ o j, 16 ≤ o → o ≤ 744 → j < 8 →
        ¬InRange (B0 m - BitVec.ofNat 64 40) 40 (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have big : 65536 ≤ wN D := by unfold wN; omega
  have hw := hN.w
  have hb := hN.b0
  have hf := hN.f
  have wnw := h.wNw
  unfold NoWrap at wnw
  rw [hw] at wnw
  have hz : (B0 m - BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 792 := by
    rw [toNat_below (by rw [hb]; omega), hb]; omega
  have e : B0 m - BitVec.ofNat 64 40 = W D m + BitVec.ofNat 64 (wN D - 792) := by
    apply BitVec.eq_of_toNat_eq
    rw [hz, toNat_add_ofNat _ _ (by rw [hw]; omega), hw]
    omega
  have zm : Mapped m.dmem (B0 m - BitVec.ofNat 64 40) 48 := by
    rw [e]; exact h.wMap.shift (by omega)
  have znw : NoWrap (B0 m - BitVec.ofNat 64 40) 48 := by unfold NoWrap; rw [hz]; omega
  refine ⟨zm, znw, fun a ha => ⟨?_, mapAt zm ha⟩, fun o j h1 h2 hj hx => ?_⟩
  · have ha' := (inRange_iff znw).mp ha
    rw [hz] at ha'
    exact (inRange_iff (h.wNw.mono (by omega))).mpr (by rw [hw]; omega)
  · have hx' := (inRange_iff (znw.mono (by omega))).mp hx
    rw [hz, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]; omega),
      toNat_add_ofNat _ _ (by rw [hf]; omega), hf] at hx'
    omega

variable [XHost]

/-- **`CopyOk`**: 274 to 281, `memcpy`'s contract. -/
theorem copyOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : CopyOk D TP V k := by
  intro m G Q Wp P cap I O st h hA
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.tk
  have hk0 := hT.kk.cf.kept
  have hb200 : 200 * nrows m < 2 ^ 64 := by have := h.ck.inSz; omega
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 281)).toBitVec).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 281)).toBitVec)
      LayoutBuildTWalks.ST st.data := by
    match_with using [LayoutBuildTWalks.ST] [hrsp] []
  ok_split wT5_ok with a_cs a_sp a_ww a_rg b_cs b_dx b_si b_di b_sp b_ww b_rg
  have cfx : CallFrame m (F m) (ws m ++ (LV m G Q Wp P cap ++ LO m I O)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.kk.cf.words p) (hT.fw p), hT.kk.cf.df, hT.kk.cf.kept⟩
  walk_open hp wT5 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- No rows.
    have c : (SBool.cmp .ult .W64 (.reg .rbx) (.lit 29)).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 281)).toBitVec) = true := hc1.1
    have c' : (reg st.data .rbx).ult (BitVec.ofNat 64 29) = true := c
    rw [hA.rbx] at c'
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at c'
    have hz : nrows m = 0 := by
      have := rowsL_le h
      unfold nrows maxRow
      omega
    have hk01 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
      have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, LV, L14w, LOw, LSw, LPw, LO]) (by decide)
    have hcs1 := hm1.calleeSaved a_cs
    exact .done _ ⟨hpc1, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (hcs1 .r12 rfl).trans hA.r12, (hcs1 .r13 rfl).trans hA.r13, (hcs1 .r15 rfl).trans hA.r15,
      TK.step h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
        fun p hp => cf1.words p (List.mem_append_right _ hp),
      inAt_keep hA.inp (TK.stepBuf h hT hf1 (by simp)), fun x hx => absurd hx (by omega)⟩
  · -- `memcpy(O, I, 200 nrows)`.
    have c : (SBool.cmp .ult .W64 (.reg .rbx) (.lit 29)).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 281)).toBitVec) = false := hc1.1
    have c' : (reg st.data .rbx).ult (BitVec.ofNat 64 29) = false := c
    rw [hA.rbx] at c'
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at c'
    have hnz : 200 * nrows m ≠ 0 := by
      have := rowsL_le h
      unfold nrows maxRow
      omega
    have hk01 := hm1.kept hwf
    have hsp1 : rspOf st1.data = B0 m := (hm1.regs .rsp _ b_sp).trans (ptr0 rfl)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
      have h' := hm1.sameOutside_range hwf b_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have cf1 := cfW cfx hm1 hwf b_ww rfl (by simp [wordsAvoid, sh, ws, LV, L14w, LOw, LSw, LPw, LO]) (by decide)
    have hT1 := TK.step h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
      fun p hp => cf1.words p (List.mem_append_right _ hp)
    have inp1 := inAt_keep hA.inp (TK.stepBuf h hT hf1 (by simp))
    have hcs1 := hm1.calleeSaved b_cs
    -- The arguments.
    have fw0 : ∀ o v, (o, v) ∈ LO m I O → o + 16 ≤ 760 →
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 281)).toBitVec).load 0 (o + 8) 8 = v := by
      intro o v hov ho
      rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
      exact hT.fw _ (List.mem_append_right _ hov)
    have hdst : Memcpy.dst st1.data = O :=
      (hm1.regs .rdi _ b_di).trans (fw0 40 O (by simp [LO]) (by decide))
    have hsrc : Memcpy.src st1.data = I :=
      (hm1.regs .rsi _ b_si).trans (fw0 88 I (by simp [LO]) (by decide))
    have hlen : Memcpy.len st1.data = 200 * nrows m := by
      unfold Memcpy.len
      rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ b_dx]
      show (reg st.data .r14).toNat = _
      rw [hA.r14, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hb200
    have hzone : Memcpy.zone st1.data = B0 m - BitVec.ofNat 64 40 := by unfold Memcpy.zone; rw [hsp1]
    obtain ⟨zm, znw, zin, zfr⟩ := zoneOk h
    have iO := hT1.kk.own (I, 200 * nrows m) (by simp)
    have oO := hT1.kk.own (O, 200 * nrows m) (by simp)
    obtain ⟨-, -, im, inw, -, inone⟩ := iO.2 hnz
    obtain ⟨-, -, om, onw, -, onone⟩ := oO.2 hnz
    have hIO : Apart I (200 * nrows m) O (200 * nrows m) := by
      have p2 := (List.pairwise_append.mp hT1.kk.dj).2.1
      exact (List.pairwise_cons.mp p2).1 (O, 200 * nrows m) (by simp) hnz hnz
    have hpreM : Memcpy.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm1.df.trans (hT.kk.cf.df.trans h.df)⟩
      · rw [hdst, hlen]; exact om
      · rw [hdst, hlen]; exact onw
      · rw [hsrc, hlen]; exact im
      · rw [hsrc, hlen]; exact inw
      · rw [hdst, hsrc, hlen]; exact hIO.symm
      · rw [hzone]; exact zm.of_kept (hk0.trans hk01)
      · rw [hzone]; exact znw
      · rw [hdst, hlen, hzone]; exact fApart onone onw zm (by omega) (by decide)
      · rw [hsrc, hlen, hzone]; exact fApart inone inw zm (by omega) (by decide)
      · rw [hsp1, hN.b0]; have := h.al; have := hN.r0; have := hN.big; omega
    have offs : ∀ p ∈ ws m ++ (LV m G Q Wp P cap ++ LO m I O), 16 ≤ p.1 ∧ p.1 ≤ 744 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact wsx_off p (List.mem_append_left _ hp)
      · rcases List.mem_append.mp hp with hp | hp
        · exact lv_off p hp
        · simp only [LO, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> simp
    refine CallFrame.step (X := fun p => InRange O (200 * nrows m) p ∨ InRange (B0 m - BitVec.ofNat 64 40) 40 p)
      cf1 hpc1 hmc hpreM (fun d' hq => ⟨by have := hq.2.2.1; rw [hdst, hlen, hzone] at this; exact this, hq.2.2.2⟩)
      (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq cf2 hcs2 => ?_
    · obtain ⟨hs, -, -⟩ := frameByteR h (offs p hp) hj
      rcases hx with hx | hx
      · rw [oO.none hx] at hs
        exact absurd hs (by decide)
      · exact zfr p.1 j (offs p hp).1 (offs p hp).2 hj hx
    obtain ⟨hcp, -, hfr, hsv⟩ := hq
    rw [hdst, hsrc, hlen] at hcp
    rw [hdst, hlen, hzone] at hfr
    have hk12 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
    have zin' : ∀ a, InRange (B0 m - BitVec.ofNat 64 40) 40 a → InRange (W D m) (wN D) a ∧ (m.dmem.get? a).isSome :=
      fun a ha => zin a (inMono ha (by decide))
    have hT2 := TK.write h hT1 ⟨fun p hp => cf2.words p (List.mem_append_left _ hp), cf2.df, cf2.kept⟩
      (fun p hp => cf2.words p (List.mem_append_right _ hp)) hk12 hfr (b := O) (nb := 200 * nrows m) (by simp)
      fun a hx => hx.elim .inl fun hz => .inr (zin' a hz)
    have inp2 := inAt_keep inp1 (bufKeep inw hfr fun a hx hin => by
      rcases hx with hx | hx
      · exact apX hIO inw onw hin hx
      · have := (zin' a hx).2
        rw [iO.none hin] at this
        exact absurd this (by decide))
    have c12 : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := fun q hq =>
      (hcs2 q hq).trans (hcs1 q hq)
    refine .done _ ⟨hpc2, hsp2.trans (by rw [hsp1]; exact fB hN), (c12 .r12 rfl).trans hA.r12,
      (c12 .r13 rfl).trans hA.r13, (c12 .r15 rfl).trans hA.r15, hT2, inp2, fun x hx l hl => ?_⟩
    rw [word_of_bytesOf hcp im (om.of_kept hk12) (o := 200 * x + 8 * l) (by unfold lanes at hl; omega)]
    exact inp1 x hx l hl

end

end

end X86.Pilot.LayoutBuild
