module

public import NativeRustcVmArm.Ring.Target.Env

namespace NativeRustcVmArm.Ring.Target

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVmArm.Vm.RingTarget

public section

variable [Host] {m0 m : MachineData} {k : Nat}

theorem hb {ds : List Directive} {i : Nat} (h : ds.IsInfixAt code i) (hne : ds ≠ [])
    (hp : Placed code k) : ds.IsInfixAt Host.prog (k+i) := h.trans hp.1 hne

theorem step_entry (hp : Placed code k) (h : P m0) {R : MachineState → Prop}
    (cont : ∀ m', Inv m0 0 m' → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k+b1Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k+b0Offset)⟩ := by
  have hwf : (envT m0 m0).WF := Env.wf_of ⟨h.frame, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (envT m0 m0) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st (by decide : 1712 ≤ ringTargetStack) (by native_decide), trivial⟩
      (by change m0.regs.SP.toBitVec = fb m0 + BitVec.ofNat 64 1712; exact base_add_eq.symm)
      trivial trivial trivial trivial
  refine exec_then (hb b0_in_code (by native_decide) hp) run_b0 hwf hm fun st hm' hpc ↦ ?_
  have hf : TFr m0 st.data := Fr.ofPrologue h.hN (by native_decide) hm' hwf rfl (by native_decide) slots_le (by native_decide)
    (fun r hr ↦ by rcases (show r = .X27 ∨ r = .X28 by simpa [keep] using hr) with rfl | rfl <;> rfl)
  have hi : Inv m0 0 st.data := ⟨hf, hm'.regs .X19 (.reg .X0) rfl, hm'.regs .X20 (.reg .X2) rfl,
    hm'.regs .X21 (.reg .X3) rfl, hm'.regs .X22 (.reg .X1) rfl, hm'.regs .X23 (.lit 0) rfl,
    hm'.regs .X24 (.ptr 0 48) rfl, by rw [List.take_zero]; exact NativeRustcVm.ewsAt_nil _ _⟩
  have hpc : st.pc = Host.addrOf (k+b0Offset+b0.length) := hpc
  rw [Nat.add_assoc, b0_next] at hpc
  cases st with | mk d pc => cases hpc; exact cont d hi

omit [Host] in
private theorem keep_image_prefix (h : P m0) {i : Nat} (hi : i < 64) {m m' : MachineData}
    (hf : TFr m0 m) {N : Nat} (hN : 1712 + N ≤ ringTargetStack)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ InRange (stackBelow m N) N q ∨ InRange (atF m0 1584) 48 q)
    (hv : NativeRustcVm.EWsAt m.dmem (atF m0 48) ((imgs m0).toList.take i)) :
    NativeRustcVm.EWsAt m'.dmem (atF m0 48) ((imgs m0).toList.take i) := by
  refine keep_call h hf hN hv (n := 1536) (by rw [NativeRustcVm.length_ewsBytes, List.length_take, imgs_length]; omega)
    (by native_decide) hs fun j hj hw ↦ ?_
  exact NativeRustcVm.Apart.not_inRange_add
    (apart_frame_range h (by decide : 48+1536 ≤ 1712) (by decide : 1584+48 ≤ 1712) (.inl (by native_decide)))
    (NativeRustcVm.NoWrap.sub h.frame.2 (by native_decide)) (NativeRustcVm.NoWrap.sub h.frame.2 (by native_decide)) hj hw

theorem step_psi (hp : Placed code k) (h : P m0)
    (hs : Spec (Labels.label Vm.RingPsi.entryLabel) RingPsiPre RingPsiPost)
    {i : Nat} (hi : i < 64) (b : Inv m0 i m) {R : MachineState → Prop}
    (cont : ∀ m', Inv m0 i m' → NativeRustcVm.EWAt m'.dmem (atF m0 1584) (img m0 i) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k+b2Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b1Offset)⟩ := by
  let si := sA m0 + BitVec.ofNat 64 (24*i)
  let env := Env.ofMachine m [(fb m0,1712),(si,24)]
  have se : Readable m si 24 :=
    (h.argExt b.fr h.s h.ss (by omega : 24*i+24 ≤ 1536) (by native_decide) (N := 0) (by native_decide)).1
  have hsp := apart_frame h.hN (by decide : 1712 ≤ ringTargetStack) h.ss
  have hap : Apart (fb m0) 1712 si 24 := by
    have hz : si.toNat = (sA m0).toNat + 24*i := NativeRustcVm.toNat_add_ofNat
      (by have := h.s.2; unfold NoWrap at this; omega)
    change Apart (sA m0) 1536 (fb m0) 1712 at hsp
    unfold Apart
    rw [hz]
    rcases hsp with hsp | hsp <;> omega
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun j hj ↦ b.fr.kept _ (h.frame.1 j hj), h.frame.2⟩, se, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match env psiS m :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st (by decide : 1712 ≤ ringTargetStack) (by native_decide),
      rfl, fun he ↦ False.elim (by contradiction), trivial⟩
      (by simpa [Sym.eval] using b.fr.sp) trivial trivial trivial
      ⟨by simp [Sym.eval, BinOp.apply, Env.ofMachine_regs, b.x22, b.x23, si], trivial⟩
  refine exec_then (hb b1_in_code (by native_decide) hp) run_b1 hwf hm fun st hm' hpc ↦ ?_
  have hf : TFr m0 st.data := b.fr.ofBlockW hm hm' hwf rfl rfl
    (fun r hr ↦ by
      rcases (show r = .X27 ∨ r = .X28 by simpa [keep] using hr) with rfl | rfl <;> exact ⟨_,rfl,rfl⟩)
    rfl (by native_decide) h.hN slots_le (by
      intro w hw
      apply Or.inl
      exact (by decide : ∀ w ∈ ([⟨0,1616,8,.load 1 8 8⟩,⟨0,1608,8,.load 1 0 8⟩,
        ⟨0,1624,8,.load 1 16 8⟩] : List Write), w.r = 0 ∧ w.off+w.n ≤ 1712 ∧
        ∀ p ∈ slots, w.off+w.n ≤ p.1 ∨ p.1+8 ≤ w.off) w hw)
  have e0 : st.data.regs.X0.toBitVec = atF m0 1584 := hm'.regs .X0 (.ptr 0 1584) rfl
  have e1 : st.data.regs.X1.toBitVec = atF m0 1608 := hm'.regs .X1 (.ptr 0 1608) rfl
  have e2 : st.data.regs.X2.toBitVec = gA m0 := (hm'.regs .X2 (.reg .X21) rfl).trans b.x21
  have hn : 1712 + ringPsiStack ≤ ringTargetStack := by native_decide
  have a0 := h.argF hf (lo := 1584) (n := 24) (by native_decide) hn
  have a1 := h.argF hf (lo := 1608) (n := 24) (by native_decide) hn
  have a2 : Readable st.data (gA m0) 192 ∧ OffStack st.data (gA m0) 192 ringPsiStack := by
    have hh := h.argExt hf h.g h.gs (lo := 0) (n := 192) (by native_decide) (by native_decide) hn
    rwa [NativeRustcVm.addr_add_zero] at hh
  have hg : Apart (atF m0 1608) 24 (gA m0) 192 := by
    have ha := apart_frame h.hN (by decide : 1712 ≤ ringTargetStack) h.gs
    change Apart (gA m0) 192 (fb m0) 1712 at ha
    unfold Apart at *
    rw [h.atF_nat (by native_decide), base_toNat (Nat.le_trans (by decide : 1712 ≤ ringTargetStack) h.hN)] at *
    omega
  have hpre : RingPsiPre st.data := by
    unfold RingPsiPre ArrOk
    rw [e0,e1,e2]
    exact ⟨hf.stackOk h.st (by native_decide) hn, a0, a1, a2, hg,
      apart_frame_range h (by native_decide) (by native_decide) (.inl (by native_decide))⟩
  have hv := h.inputEW b.fr h.s h.ss (o := 24*i) (by omega)
  have hl := KeccakGkr.load_ew (env := env) (r := 1) (o := 0) (by rw [NativeRustcVm.addr_add_zero]; exact hv)
  have ha : NativeRustcVm.EWAt st.data.dmem (atF m0 1608) (NativeRustcVm.ewOf m0.dmem si) := by
    have hc := KeccakGkr.Match.ewAt_write hm' (r := 0) (o := 1608) (b := fb m0) (sz := 1712) rfl (by native_decide)
      (v0 := .load 1 0 8) (v1 := .load 1 8 8) (v2 := .load 1 16 8)
      (fun j hj ↦ by interval_cases j <;> rfl) (fun j hj ↦ by interval_cases j <;> rfl)
      (fun j hj ↦ by interval_cases j <;> rfl)
    simpa [Sym.eval, hl.1, hl.2.1, hl.2.2] using hc
  have hgl : arr st.data st.data.regs.X2 ringWidth = gl m0 := by
    unfold arr
    rw [e2]
    change (NativeRustcVm.ewsOf st.data.dmem (gA m0) 8).toArray = (NativeRustcVm.ewsOf m0.dmem (gA m0) 8).toArray
    apply congrArg List.toArray
    apply NativeRustcVm.ewsOf_congr (a := gA m0) (n := 8)
    intro j hj
    have hh := h.input hf h.g h.gs (o := 0) (k := 192) (by native_decide) j hj
    rwa [NativeRustcVm.addr_add_zero] at hh
  have hprefix : NativeRustcVm.EWsAt st.data.dmem (atF m0 48) ((imgs m0).toList.take i) := by
    refine NativeRustcVm.BytesAt.of_sameOutside b.pref (hm'.sameOutside hwf) fun j hj ⟨w, hw, a, n, hb, h0, h1⟩ ↦ ?_
    rw [NativeRustcVm.length_ewsBytes, List.length_take, imgs_length] at hj
    have hw' : ∀ w ∈ ([⟨0,1616,8,.load 1 8 8⟩,⟨0,1608,8,.load 1 0 8⟩,⟨0,1624,8,.load 1 16 8⟩] : List Write),
        w.r = 0 ∧ 1608 ≤ w.off := by native_decide
    obtain ⟨hr, hh⟩ := hw' _ hw
    rw [hr] at hb
    change some (fb m0,1712) = some (a,n) at hb
    cases hb
    rw [NativeRustcVm.addr_add_add, h.atF_nat (by omega), base_toNat (Nat.le_trans (by decide : 1712 ≤ ringTargetStack) h.hN)] at h0
    omega
  have joinWin {q : BitVec 64} (hq : InRange (atF m0 1584) 24 q ∨ InRange (atF m0 1608) 24 q) :
      InRange (atF m0 1584) 48 q := by
    rcases hq with hq | hq
    · exact range_sub h (a := 1584) (b := 0) (by native_decide) (by native_decide) hq
    · exact range_sub h (a := 1584) (b := 24) (by native_decide) (by native_decide) hq
  refine Fr.leafIn hf h.hN hn (by decide : 1584+48 ≤ 1712) keep_cs ?_ (fun _ hx ↦ hx.elim) hs hpc hpre
    (fun _ hq ↦ ?_) fun m' hf' hq hc ↦ ?_
  · exact fun a ha ↦ ⟨slots_le a ha, .inr (slots_ge a ha)⟩
  · refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 ?_, hq.2.2⟩
    intro q hh
    rw [e0,e1] at hh
    rcases hh with hh | hh | hh
    · exact .inr (.inl (joinWin (.inl hh)))
    · exact .inr (.inl (joinWin (.inr hh)))
    · exact .inl hh
  · have hs' : SameOutside st.data.dmem m'.dmem fun q ↦ InRange (stackBelow st.data ringPsiStack) ringPsiStack q ∨
        InRange (atF m0 1584) 48 q := by
      intro q hh
      apply hq.2.1 q
      rw [e0,e1]
      rintro (hh' | hh' | hh')
      · exact hh (.inr (joinWin (.inl hh')))
      · exact hh (.inr (joinWin (.inr hh')))
      · exact hh (.inl hh')
    have he := hq.1
    rw [e0, e1, NativeRustcVm.ewOf_of_ewAt ha, hgl] at he
    rw [Nat.add_assoc, b1_next]
    refine cont m' ⟨hf',?_,?_,?_,?_,?_,?_,keep_image_prefix h hi hf hn hs' hprefix⟩ he
    · rw [hc .X19 rfl, Match.reg_eq hm hm' rfl rfl]; exact b.x19
    · rw [hc .X20 rfl, Match.reg_eq hm hm' rfl rfl]; exact b.x20
    · rw [hc .X21 rfl, Match.reg_eq hm hm' rfl rfl]; exact b.x21
    · rw [hc .X22 rfl, Match.reg_eq hm hm' rfl rfl]; exact b.x22
    · rw [hc .X23 rfl, Match.reg_eq hm hm' rfl rfl]; exact b.x23
    · rw [hc .X24 rfl, Match.reg_eq hm hm' rfl rfl]; exact b.x24

end

end NativeRustcVmArm.Ring.Target
