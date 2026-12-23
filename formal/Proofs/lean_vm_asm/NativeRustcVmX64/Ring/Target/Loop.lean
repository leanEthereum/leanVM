module

public import NativeRustcVmX64.Ring.Target.Basic

/-! Read the 64 inputs once, copying each to Psi's private mutable scratch. -/
namespace NativeRustcVmX64.Ring.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript LeafFrame
open NativeRustcVmX64.Vm.RingTarget
open NativeRustcVm.Transcript (off off_add off_off off_zero toNat_off)
open NativeRustcVm (EWAt EWsAt WordAt ewOf ewOf_of_ewAt)
open NativeVm.Model

@[expose] public section

abbrev imgPrefix (m0 m : MachineData) (i : Nat) := EWsAt m.dmem (loc m0 128) ((images m0).toList.take i)

structure ImageRegs (m0 m : MachineData) (i : Nat) : Prop where
  s : reg m .r15 = sA m0
  f : reg m .rbp = fA m0
  g : reg m .rbx = gA m0
  input : reg m .r13 = loc m0 8
  output : reg m .r12 = loc m0 88
  index : reg m .r14 = BitVec.ofNat 64 (24 * i)

structure ImageLoop (m0 m : MachineData) (i : Nat) : Prop where
  fr : Ctx m0 8 m
  regs : ImageRegs m0 m i
  out : OutAt m0 m
  imgs : imgPrefix m0 m i

structure Turns (m0 m : MachineData) : Prop where
  fr : Ctx m0 8 m
  f : reg m .rbp = fA m0
  out : OutAt m0 m
  imgs : ImagesAt m0 m

end

public section

variable [Host] {m0 m : MachineData} {k : Nat}

omit [Host] in
private lemma imageSize {i : Nat} (hi : i ≤ 64) :
    (((images m0).toList.take i).flatMap NativeRustcVm.ewBytes).length = 24 * i := by
  rw [NativeRustcVm.length_ewsBytes, List.length_take, Array.length_toList, images_size, Nat.min_eq_left hi]

omit [Host] in
private lemma prefixPush {m : MachineData} {i : Nat} (hi : i < 64) (h : imgPrefix m0 m i)
    (hn : EWAt m.dmem (loc m0 (128 + 24 * i)) (img m0 i)) : imgPrefix m0 m (i + 1) := by
  have hidx : i < (images m0).toList.length := by simpa only [Array.length_toList, images_size] using hi
  unfold imgPrefix at *
  rw [List.take_add_one, List.getElem?_eq_getElem hidx, Option.toList_some, NativeRustcVm.ewsAt_append_iff,
    NativeRustcVm.ewsAt_singleton_iff, List.length_take, Nat.min_eq_left (by omega)]
  refine ⟨h, ?_⟩
  change EWAt m.dmem (off (loc m0 128) (24 * i)) (images m0).toList[i]
  rw [off_off, Array.getElem_toList, img_read _ _ hi]
  exact hn

omit [Host] in
private lemma keepAt {R : BitVec 64 → Prop} {m' : MachineData} {i : Nat}
    (hs : SameOutside m.dmem m'.dmem R) (hi : i ≤ 64)
    (hmiss : ∀ j, 120 ≤ j → j < 128 + 24 * i → ¬ R (loc m0 j)) (ho : OutAt m0 m)
    (hp : imgPrefix m0 m i) : OutAt m0 m' ∧ imgPrefix m0 m' i :=
  ⟨keepLocal hs (fun j hl hr ↦ hmiss j hl (by rw [NativeRustcVm.length_wordBytes] at hr; omega)) ho,
    keepLocal hs (fun j hl hr ↦ hmiss j (by omega) (by rwa [imageSize hi] at hr)) hp⟩

/-- The prologue records the output and preserves the three independent read-only inputs. -/
theorem image_entry (hp : Placed code k) (h : RingTargetPre m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b1Offset) ∧ ImageLoop m0 st.data 0)
      ⟨m0, Labels.label entryLabel⟩ := by
  rw [hp.label (j := b0Offset) entry_at]
  have hwf := wfBare (m := m0) (vals := fun _ ↦ 0) (ret := 0) h (fun _ hm ↦ hm)
  have hm : Match (frameEnv m0 m0 F [] (fun _ ↦ 0) 0) entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf nofun hm fun st hm hpc ↦ ?_
  obtain ⟨hok, hmem, ho, hf, hg, hs, hi, h12, h13⟩ := ok_b0
  have hso := lowFrame hwf hm (n := F) (by native_decide)
    (fun w hw ↦ ⟨hmem w hw, belowRet_spec (NativeRustcVmX64.Sumcheck.belowRet_of_pro hok) w hw (hmem w hw)⟩)
  have ht := Frame.of_prologue Frame.entry hwf hm hok slots_le slots_cs
  have hfr : Ctx m0 8 st.data := ⟨ht, fun q hq ↦ hso q fun hq' ↦ hq (.inr (inRange_frame_stack h.1.2.1 h.1.1 F_le hq'))⟩
  refine .done _ ⟨hpc.trans (by rw [Nat.add_assoc, b0_next]), hfr, ?_, ?_, NativeRustcVm.ewsAt_nil _ _⟩
  · exact ⟨hm.regs _ _ hs, hm.regs _ _ hf, hm.regs _ _ hg, (hm.regs _ _ h13).trans (eval_ptr0 8),
      (hm.regs _ _ h12).trans (eval_ptr0 88), hm.regs _ _ hi⟩
  · exact NativeRustcVmX64.Sumcheck.wordAt_written hm (r := 0) rfl (by native_decide) ho rfl

private theorem readCall (hp : Placed code k) (h : RingTargetPre m0)
    (hpsi : Spec (Labels.label NativeRustcVmX64.Vm.RingPsi.entryLabel) RingPsiPre RingPsiPost)
    {i : Nat} (hi : i < 64) (hh : ImageLoop m0 m i) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b2Offset) ∧ ImageLoop m0 st.data i ∧
      EWAt st.data.dmem (loc m0 88) (img m0 i)) ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  let sa := off (sA m0) (24 * i)
  let ra := (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  let E := frameEnv m0 m F [(sa, 24)] (fun _ ↦ 0) ra
  have hmapped : Readable m sa 24 :=
    ⟨fun j hj ↦ hh.fr.frame.kept _ (mapped_off h.2.1.1.1 (by change 24 * i + 24 ≤ 1536; omega) j hj),
      NativeRustcVm.NoWrap.sub h.2.1.1.2 (by change 24 * i + 24 ≤ 1536; omega)⟩
  have hApart : Apart sa 24 (fb m0) (F + 8) := by
    have H := apart_frame h.2.1.2 h.1.1 F_le
    have Hn : (sA m0).toNat + 1536 ≤ 2 ^ 64 := h.2.1.1.2
    unfold Apart at H ⊢
    rw [show sa.toNat = (sA m0).toNat + 24 * i from toNat_off (by omega)]
    change (sA m0).toNat + 1536 ≤ (fb m0).toNat ∨ (fb m0).toNat + (F + 8) ≤ (sA m0).toNat at H
    omega
  have hwf : E.WF := wf h hh.fr.frame.kept
    (fun b hb ↦ by rw [List.mem_singleton] at hb; subst b; exact hmapped) (List.pairwise_pair.mpr hApart.symm)
  have hc : cursor.eval E = sa := by
    change reg m .r15 + reg m .r14 = _
    rw [hh.regs.s, hh.regs.index]
  have hc' (j : Nat) : (.bin .add .W64 cursor (.lit j) : Sym).eval E = sa + BitVec.ofNat 64 j := by
    change cursor.eval E + BitVec.ofNat 64 j = _
    rw [hc]
  have hin : Match E imgReadS m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hh.fr.frame.rsp_eval, hh.regs.input.trans (eval_ptr0 8).symm,
      hh.regs.output.trans (eval_ptr0 88).symm, trivial⟩ trivial trivial
    ⟨by change _ = sa + BitVec.ofInt 64 0; rw [ofInt_zero64, BitVec.add_zero]; exact hc, hc' 8, hc' 16, trivial⟩
  refine exec_then (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf (fun _ _ ↦ rfl) hin fun st hm hpc ↦ ?_
  obtain ⟨hok, hmem, h0, h1, h2, hd, hx, hg, h12, h13, h14, h15, hbp, hbx⟩ := ok_b1
  obtain ⟨hf, hs⟩ := blockLow h hh.fr hwf hm hok (n := 32) (by native_decide) hmem
  obtain ⟨ho, hi'⟩ := keepAt hs (show i ≤ 64 by omega) (fun j hl hr ↦ by
    have hj : j < F + 8 := by change j < 1720; omega
    simpa only [loc, off_zero] using localNoByte h (o := 0) (len := 32) (by native_decide) hj (Or.inr (by omega))) hh.out hh.imgs
  have eDi : reg st.data .rdi = loc m0 88 := (hm.regs .rdi _ hd).trans (eval_ptr0 88)
  have eSi : reg st.data .rsi = loc m0 8 := (hm.regs .rsi _ hx).trans (eval_ptr0 8)
  have eDx : reg st.data .rdx = gA m0 := (hm.regs .rdx _ hg).trans hh.regs.g
  have hPsi : RingPsiPre st.data := by
    unfold RingPsiPre
    dsimp only
    rw [eDi, eSi, eDx]
    refine ⟨stackOk h psi_le hf, localArgAt h psi_le hf (by native_decide) (by native_decide), ?_,
      localArgAt h psi_le hf (by native_decide) (by native_decide), ?_, localApart h (by native_decide) (by native_decide) (Or.inl (by native_decide))⟩
    · change Readable st.data (gA m0) 192 ∧ OffStack st.data (gA m0) 192 ringPsiStack
      simpa only [off_zero] using exteriorArg (o := 0) h.1 psi_le hf.frame h.2.2.2.1.1.1
        h.2.2.2.1.1.2 h.2.2.2.1.2 (by decide : 0 < 192) (by decide : 0 + 192 ≤ 192)
    · have hA := apart_frame h.2.2.2.1.2 h.1.1 F_le
      have hN : (fb m0).toNat + 1720 ≤ 2 ^ 64 := frame_noWrap h.1 F_le
      have hto : (loc m0 8).toNat = (fb m0).toNat + 8 := toNat_off (by omega)
      change (loc m0 8).toNat + 24 ≤ (gA m0).toNat ∨ (gA m0).toNat + 192 ≤ (loc m0 8).toNat
      change (gA m0).toNat + 192 ≤ (fb m0).toNat ∨ (fb m0).toNat + 1720 ≤ (gA m0).toNat at hA
      rw [hto]
      rcases hA with hA | hA
      · exact .inr (by omega)
      · exact .inl (by omega)
  have hinEW : EWAt st.data.dmem (loc m0 8) (ewOf m0.dmem sa) := by
    have hcopy := NativeRustcVmX64.Arrays.ewAt_of_writes hm (r := 0) (o := 8) (b := fb m0) rfl (by native_decide)
      h0 h1 h2
    change EWAt st.data.dmem (loc m0 8)
      (ewArg (E.load 1 0 8) (E.load 1 8 8) (E.load 1 16 8)) at hcopy
    rw [← NativeRustcVmX64.Arrays.ewOf_loads E 1 0, BitVec.add_zero] at hcopy
    exact sSame h hh.fr i hi ▸ hcopy
  refine call_then hpc hpsi hPsi fun st' hpc' hsp ⟨himg, _hmut, hso, hsv⟩ ↦ ?_
  rw [eDi, eSi, eDx, ewOf_of_ewAt hinEW, gSame h hf] at himg
  rw [eDi, eSi] at hso
  have hArea := (localAllow h (by decide : 88 + 24 ≤ L)).union
    ((localAllow h (by decide : 8 + 24 ≤ L)).union (stackAllow h psi_le hf))
  have hf' := hf.call hArea L_le hsv hsp hso slots_bounds
  obtain ⟨ho', hprefix⟩ := keepAt hso (show i ≤ 64 by omega) (fun j hl hr ↦ by
    have hj : j < F + 8 := by change j < 1720; omega
    rintro (ha | ha | ha)
    · exact localNoByte h (by decide : 88 + 24 ≤ F + 8) hj (Or.inr (by omega)) ha
    · exact localNoByte h (by decide : 8 + 24 ≤ F + 8) hj (Or.inr (by omega)) ha
    · exact calleeNoByte h psi_le hf hj ha) ho hi'
  exact .done _ ⟨hpc'.trans (by rw [Nat.add_assoc, b1_next]), ⟨hf',
    ⟨(hsv.1 .r15 rfl).trans ((hm.regs _ _ h15).trans hh.regs.s),
      (hsv.1 .rbp rfl).trans ((hm.regs _ _ hbp).trans hh.regs.f),
      (hsv.1 .rbx rfl).trans ((hm.regs _ _ hbx).trans hh.regs.g),
      (hsv.1 .r13 rfl).trans ((hm.regs _ _ h13).trans (eval_ptr0 8)),
      (hsv.1 .r12 rfl).trans ((hm.regs _ _ h12).trans (eval_ptr0 88)),
      (hsv.1 .r14 rfl).trans ((hm.regs _ _ h14).trans hh.regs.index)⟩, ho', hprefix⟩, himg⟩

private theorem store (hp : Placed code k) (h : RingTargetPre m0) {i : Nat} (hi : i < 64)
    (hh : ImageLoop m0 m i) (hx : EWAt m.dmem (loc m0 88) (img m0 i)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + b3Offset) ∧ Turns m0 st.data) ∨
      st.pc = Host.addrOf (k + b1Offset) ∧ i + 1 < 64 ∧ ImageLoop m0 st.data (i + 1))
      ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  let I : Fin 64 := ⟨i, hi⟩
  let E := frameEnv m0 m F [] (fun _ ↦ 0) 0
  have hwf : E.WF := wfBare h hh.fr.frame.kept
  have hin : Match E (imgStoreS I) m := match_ofMachine ⟨rfl, trivial⟩
    ⟨hh.fr.frame.rsp_eval, hh.regs.index, trivial⟩ trivial trivial trivial
  obtain ⟨hRun, hMid, hMem, h0, h1, h2, hIdx, h12, h13, h15, hbp, hbx⟩ := imgStoreCert I
  refine exec_then (infix_of b2_in_code (by simp [b2]) hp) hRun hwf nofun hin fun st hm hpc ↦ ?_
  let o := 128 + 24 * i
  have hn := nw h o 24 (by change o + 24 ≤ 1720; dsimp [o]; omega)
  have hs : SameOutside m.dmem st.data.dmem (InRange (loc m0 o) 24) := by
    apply writesOutside hm hwf
    intro w hw b sz hb q h1 h2
    rw [(hMem w hw).1] at hb
    cases hb
    have hb0 : (fb m0).toNat + 1720 ≤ 2 ^ 64 := frame_noWrap h.1 F_le
    have hto : (loc m0 o).toNat = (fb m0).toNat + o := toNat_off (by dsimp [o]; omega)
    have hlo := (hMem w hw).2.1
    have hhi := (hMem w hw).2.2
    change o ≤ w.off at hlo
    change w.off + w.n ≤ 128 + 24 * (i + 1) at hhi
    change (fb m0).toNat + w.off ≤ q.toNat at h1
    change q.toNat < (fb m0).toNat + w.off + w.n at h2
    rw [Sym.inRange_iff hn, hto]
    dsimp [o] at hlo ⊢
    omega
  have ho : o + 24 ≤ L := by change o + 24 ≤ 1664; dsimp [o]; omega
  have hf := hh.fr.block hwf hm hMid slots_le (fun q hq ↦ hs q fun hq' ↦ hq ((localAllow h ho).own q hq'))
  obtain ⟨hout, hprev⟩ := keepAt hs (show i ≤ 64 by omega) (fun j hl hr ↦
    localNoByte h (o := o) (len := 24) (by change o + 24 ≤ 1720; dsimp [o]; omega)
      (by change j < 1720; omega) (Or.inl hr)) hh.out hh.imgs
  have ht : EWAt st.data.dmem (loc m0 o) (img m0 i) := by
    obtain ⟨w0, w1, w2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hx
    exact NativeRustcVmX64.Sumcheck.ewAt_written hm (r := 0) (o := o) rfl (by change o + 24 ≤ 1720; dsimp [o]; omega)
      h0 h1 h2 (load_ofMachine (o := 88) rfl w0)
      (load_ofMachine (o := 96) rfl (by rwa [off_off] at w1)) (load_ofMachine (o := 104) rfl (by rwa [off_off] at w2))
  have hprefix := prefixPush hi hprev ht
  have hr : ImageRegs m0 st.data (i + 1) :=
    ⟨(hm.regs _ _ h15).trans hh.regs.s, (hm.regs _ _ hbp).trans hh.regs.f, (hm.regs _ _ hbx).trans hh.regs.g,
      (hm.regs _ _ h13).trans hh.regs.input, (hm.regs _ _ h12).trans hh.regs.output, hm.regs _ _ hIdx⟩
  simp only [PcOk, SBool.eval] at hpc
  change st.pc = (if i + 1 != 64 then _ else _) at hpc
  by_cases hend : i + 1 = 64
  · have hb : (i + 1 != 64) = false := by simp [hend]
    rw [hb] at hpc
    change st.pc = Host.addrOf (k + b2Offset + b2.length) at hpc
    refine .done _ (.inl ⟨hpc.trans (by rw [Nat.add_assoc, b2_next]), hf, hr.f, hout, ?_⟩)
    rw [hend] at hprefix
    have hw : (images m0).toList.length = 64 := by rw [Array.length_toList, images_size]
    rw [← hw] at hprefix
    simpa only [imgPrefix, List.take_length] using hprefix
  · have hb : (i + 1 != 64) = true := by simp [show i ≠ 63 by omega]
    rw [hb] at hpc
    change st.pc = Labels.label label_1 at hpc
    exact .done _ (.inr ⟨hpc.trans (hp.label label_1_at), by omega, hf, hr, hout, hprefix⟩)

/-- The loop may stop only after all 64 images have been written. -/
theorem imageLoop (hp : Placed code k) (h : RingTargetPre m0)
    (hpsi : Spec (Labels.label NativeRustcVmX64.Vm.RingPsi.entryLabel) RingPsiPre RingPsiPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset)) (hh : ImageLoop m0 st.data 0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b3Offset) ∧ Turns m0 st.data) st := by
  refine Sym.loop (fun c q ↦ q.pc = Host.addrOf (k + b1Offset) ∧ ∃ i, 64 - i = c ∧ i < 64 ∧ ImageLoop m0 q.data i)
    (fun c q ⟨hpc, i, hc, hi, hh⟩ ↦ ?_) ⟨hpc, 0, rfl, by native_decide, hh⟩
  obtain ⟨d, z⟩ := q
  change z = _ at hpc
  subst z
  refine (readCall hp h hpsi hi hh).bind fun q ⟨hpc, hh, hx⟩ ↦ ?_
  obtain ⟨d, z⟩ := q
  change z = _ at hpc
  subst z
  refine (store hp h hi hh hx).mono fun q h ↦ ?_
  rcases h with h | ⟨hpc, hi', hh⟩
  · exact .inl h
  · exact .inr ⟨64 - (i + 1), by omega, hpc, i + 1, rfl, hi', hh⟩

end
end NativeRustcVmX64.Ring.Target
