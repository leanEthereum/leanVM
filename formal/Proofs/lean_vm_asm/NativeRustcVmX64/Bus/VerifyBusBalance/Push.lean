module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Pull
public import NativeRustcVmX64.Bus.VerifyBusBalance.Share

/-! Initialize the eighteen empty forms and prove the push accumulation. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr NativeRustcVmX64.Bus
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt)

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData} {k : Nat}

private theorem push_acc (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hfs : FingerprintsSpec) (hacc : AccumulateSpec) (hext : ExtendPointSpec)
    {d : MachineData} {w pt tv mem bp : Array EW} {beta mf bf value : EW} {s : TState}
    (fr : St m0 40 d) (A : SideMem m0 L pub w pt tv mem beta mf bf value d.dmem)
    (hout : SideOutputs a s m0 (resultOf L pub w beta pt tv mem mf bf value bp) d.dmem)
    (hrun : (verifyBusBalance L pub).run s0 = some (resultOf L pub w beta pt tv mem mf bf value bp, s))
    (H : SideRegs m0 d) (hWt : reg d .rbp = loc m0 3880)
    (hBus : reg d .r15 = reg m0 .rcx) (hSc : reg d .rbx = off (reg m0 .rcx) busScratchOff)
    (hf : FormsAt d.dmem (reg m0 .rcx) forms0)
    (hc : WordAt d.dmem (loc m0 112) (gpow (2 ^ L.logBytecode - 1)).c0)
    (hfP : EWsAt d.dmem (loc m0 2192) (fpOf L pub w pt mem value (gpow 0) (gpow 1) 1 1).toList) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d, Host.addrOf (k + b52Offset)⟩ := by
  have hS := pre_stack h
  let E := frameEnv m0 d 6976 [] (fun _ ↦ 0) (Host.addrOf (k + b52Offset + b52.length)).toBitVec
  have hwf : E.WF := wf0 h fr.frame.kept
  refine exec_then (infix_of b52_in_code (by simp [b52]) hp) exit_b52 hwf (fun _ _ ↦ rfl)
    (match_fS fr) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hW, hwr, hdi, hsi, hdx, hcx, h8, h9, h12, h15, hk⟩ := ok_b52
  have hfr : St m0 0 st.data := fr.blk hS hwf hm hmid (fun _ ↦ wr0 hS hW (by decide))
  have hs := NativeRustcVm.SameOutside.mono (blk_same hS hwf hm hW (by decide)) fun _ ↦ frame_stack hS
  have hK : KeepIv (sideIv ++ [(112, 120), (2192, 2288)]) m0 d.dmem st.data.dmem :=
    keepIv_block hwf hm (writesIn_of_mid hmid) hW.reg0 (by decide) (by decide)
  have A' := A.of_keep (keep_side_append hK)
  have hout' := stack_outputs h hout (hm.kept hwf) hs
  have hf' := forms_stack h hf hs
  have hp' : WordAt st.data.dmem (loc m0 112) (gpow (2 ^ L.logBytecode - 1)).c0 :=
    WordAt.of_same hc (hK.sameIn (by decide : (112, 120) ∈ sideIv ++ [(112, 120), (2192, 2288)])
      (by decide) (by decide)) (le_refl 8)
  have hfp' := NativeRustcVm.Tables.EWsAt.of_same hfP
    (hK.sameIn (n := 96) (by decide : (2192, 2288) ∈ sideIv ++ [(112, 120), (2192, 2288)])
      (by decide) (by decide)) (Nat.le_refl 96)
  have hpc' : st.pc = Labels.label NativeRustcVmX64.Vm.AccumulateSide.entryLabel ∧
      retOf st.data = Host.addrOf (k + b53Offset) := by
    change st.pc = _ ∧ retOf st.data = Host.addrOf (k + b52Offset + b52.length) at hpc
    rwa [Nat.add_assoc, show b52Offset + b52.length = b53Offset by decide +kernel] at hpc
  have hsz : (pushL L).tables.size = (sideBlocks 0).length := by
    obtain ⟨rows, _, _, _, hbb⟩ := (pre_lay h).rows
    rw [busLayout_tables_size, show L.push = sideOf L 0 from rfl, ← sideOf_eq hbb 0, List.size_toArray, List.length_map]
  refine active_acc h hacc hm hfr hpc' (side := 0) (by decide) (it := .pushBlocks) rfl (by decide) (by decide)
    A'.pushLayout hsz hf' fits_forms0 hwr A' A H.layout (eval_loc _) hWt H.point hfp' rfl
    ((hm.regs .rdi _ hdi).trans (eval_loc _)) ((hm.regs .rsi _ hsi).trans hBus)
    ((hm.regs .rdx _ hdx).trans hSc) (congrArg BitVec.toNat (hm.regs .rcx _ hcx))
    (hm.regs .r8 _ h8)
    ((congrArg BitVec.toNat (hm.regs .r9 _ h9)).trans side0_len.symm) fun m fm ho hF ht hsame hke hregs ↦ ?_
  change OptEWAt m.dmem (loc m0 152) (some (acc0 L pub w beta pt tv mem value).2) at ho
  change FormsAt m.dmem (reg m0 .rcx) (acc0 L pub w beta pt tv mem value).1 at hF
  change FitsUpTo (acc0 L pub w beta pt tv mem value).1 1 at ht
  have hk' := keep_acc_call h hfr.frame.sp (by decide : 152 + 32 ≤ 6976) hsame
    (ivs := sideIv ++ [(112, 120)]) (by decide) (by decide) (by decide)
  have A'' := A'.of_keep (keep_side_append hk')
  have hout'' := acc_outputs h hfr.frame.sp (by decide) hout' hke hsame
  have hPC : WordAt m.dmem (loc m0 112) (gpow (2 ^ L.logBytecode - 1)).c0 :=
    WordAt.of_same hp' (hk'.sameIn (by decide : (112, 120) ∈ sideIv ++ [(112, 120)])
      (by decide) (by decide)) (le_refl 8)
  have hfp : reg m .r12 = loc m0 2192 := (hregs .r12 rfl).trans ((hm.regs .r12 _ h12).trans (eval_loc _))
  have hsc : reg m .r15 = off (reg m0 .rcx) busScratchOff :=
    (hregs .r15 rfl).trans ((hm.regs .r15 _ h15).trans hSc)
  have hl : reg m .r14 = reg m0 .rsi := (hregs .r14 rfl).trans ((hk.reg hm (by simp)).trans H.layout)
  refine side_test hp h b53_in_code (by simp [b53]) (next := b54Offset) (by decide +kernel) exit_b53 ok_b53
    fm (tag32_false ho.1) fun m' fm' hd hregs' ↦ ?_
  exact pull_spec hp h hfs hacc hext ⟨fm', hd.symm ▸ A'', hd.symm ▸ hout'', hrun,
    (hregs' .r14 (by simp [nsp])).trans hl, (hregs' .r12 (by simp [nsp])).trans hfp,
    (hregs' .r15 (by simp [nsp])).trans hsc,
    hd.symm ▸ hF, ht, hd.symm ▸ (by have he := ho.2; rw [off_off] at he; exact he), hd.symm ▸ hPC⟩

/-- The post-value path initializes forms, fingerprints both boundaries, and commits the bus. -/
theorem push_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hkp : Spec (Labels.label NativeRustcVmX64.Vm.Kpow.entryLabel) KpowPre KpowPost)
    (hfs : FingerprintsSpec) (hacc : AccumulateSpec) (hext : ExtendPointSpec)
    {d : MachineData} {w pt tv mem bp : Array EW} {beta mf bf value : EW} {s : TState}
    (hi : AtPush a s0 L pub m0 w beta pt tv mem mf bf value bp s d) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d, Host.addrOf (k + b50Offset)⟩ := by
  have hS := pre_stack h
  have hb := pre_bus h
  let E := frameEnv m0 d 6976 [(reg m0 .rcx, busBytes)] (fun _ ↦ 0) (Host.addrOf (k + b50Offset + b50.length)).toBitVec
  have hwf : E.WF := wfBus h hi.fr.frame.kept
  refine exec_then (infix_of b50_in_code (by simp [b50]) hp) exit_b50 hwf (fun _ _ ↦ rfl)
    (match_sideBus hi.fr hi.locals.busPtr) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hW, hMiss, hwr, hzero, hdi, h15, hbx, hk⟩ := ok_b50
  have hBW : lit% busPointOff ≤ busBytes := by rw [busBytes_eq]; decide
  have hf : St m0 80 st.data := hi.fr.blk hS hwf hm hmid
    (fun q hq ↦ wr1 hS hW (by decide) hBW hb.2.1 (fun _ hz ↦ .inr (.inl hz)) hq)
  have hs : NativeRustcVm.SameOutside d.dmem st.data.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨ NativeRustcVm.InRange (reg m0 .rcx) formsBytes q) :=
    fun _ hq ↦ hm.get?_mem0 hwf (fun hh ↦ hq (by
      have he := side_bus_written h hW (by decide) hBW hh
      rwa [off_zero, ← busPointOff_eq] at he))
  have hK := keepIv_block' hwf hm (writesIn_of_mid hmid) (by decide) hMiss
  have A := hi.locals.of_keep hK
  have hout := hi.outputs.keep h (hm.kept hwf) hs fun _ hh ↦ hh.elim .inl fun hh ↦
    .inr (.inl (inRange_mono hh (by change busPointOff ≤ busBytecodePointOff; rw [busPointOff_eq, busBytecodePointOff_eq]; decide)))
  have hF : FormsAt st.data.dmem (reg m0 .rcx) forms0 := forms0_at fun j hj ↦ by
    have hL : formBufBytes * j + 8 ≤ busBytes := by
      change lit% formBufBytes * j + 8 ≤ busBytes
      rw [busBytes_eq]
      omega
    have hI : (formBufBytes * j, Sym.lit 0) ∈ (List.range 18).map (fun i ↦ (lit% formBufBytes * i, Sym.lit 0)) :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    exact wordAt_write_eq hm rfl hL _ (hzero.find hI) rfl
  have hpcV : WordAt st.data.dmem (loc m0 112) (gpow (2 ^ L.logBytecode - 1)).c0 :=
    write_loc hm (by decide) (hwr.find (List.mem_cons_self ..)) hi.pc
  have hBusR : reg st.data .r15 = reg m0 .rcx := by
    refine (hm.regs .r15 _ h15).trans ?_
    rw [NativeRustcVmX64.Arrays.eval_load, load_loc hi.locals.busPtr, UInt64.toBitVec_ofBitVec]
  have hScR : reg st.data .rbx = off (reg m0 .rcx) busScratchOff := by
    refine (hm.regs .rbx _ hbx).trans ?_
    rw [NativeRustcVmX64.Arrays.eval_add, NativeRustcVmX64.Arrays.eval_load,
      load_loc hi.locals.busPtr, UInt64.toBitVec_ofBitVec, NativeRustcVmX64.Arrays.eval_lit,
      busScratchOff_eq]
  have regs : ∀ r ∈ [.rbp, .r12, .r13, .r14], reg st.data r = reg d r := fun r hr ↦ hk.reg hm hr
  have hpc' : st.pc = Labels.label NativeRustcVmX64.Vm.Kpow.entryLabel ∧
      retOf st.data = Host.addrOf (k + b51Offset) := by
    change st.pc = _ ∧ retOf st.data = Host.addrOf (k + b50Offset + b50.length) at hpc
    rwa [Nat.add_assoc, show b50Offset + b50.length = b51Offset by decide +kernel] at hpc
  have exp1 : (reg st.data .rdi).toNat = 1 := congrArg BitVec.toNat (hm.regs .rdi _ hdi)
  refine callF h (c := 80) (Nc := kpowStack) (lo := 0) (len := 0) (X := fun _ ↦ False)
    (by decide) le_kpow (by decide) (fun _ hq ↦ hq.elim) hkp hf hpc'
    (cal_stack h hf (by decide) le_kpow)
    (fun d' hd ↦ ⟨NativeRustcVm.SameOutside.mono hd.2.1 (fun _ hq ↦ .inl hq), hd.2.2⟩) ?_
  intro m1 fm1 hpow hs1 hsv1
  have hu1 := NativeRustcVm.SameOutside.mono hs1 (R' := NativeRustcVm.InRange (stackBelow m0 NN) NN)
    fun _ hq ↦ hq.elim (callee_stack hS hf.frame.sp (by decide) le_kpow) False.elim
  have keep1 : KeepIv (sideIv ++ [(112, 120)]) m0 st.data.dmem m1.dmem :=
    keepIv_call hS hf.frame.sp (by decide) le_kpow hs1 (by decide) (by decide) (fun _ _ hq ↦ hq)
  have A1 := A.of_keep (keep_side_append keep1)
  have hout1 := stack_outputs h hout hpow.2.2.2 hu1
  have hF1 := forms_stack h hF hu1
  have hpc1 := WordAt.of_same hpcV
    (keep1.sameIn (by decide : (112, 120) ∈ sideIv ++ [(112, 120)]) (o := 112) (n := 8)
      (by decide) (by decide)) (le_refl 8)
  have hrax : reg m1 .rax = (gpowK 1).toBitVec := by rw [hpow.1, exp1]
  -- `b51`: the push side's constants and `fingerprints`.
  obtain ⟨hmid, hW, hMiss, hwr, hdi, hsi, hdx, hcx, h8, h9, hbp, hk⟩ := ok_b51
  refine claimBlock h (infix_of b51_in_code (by simp [b51]) hp) exit_b51 hmid hW (by decide) fm1
    fun t ft ht hst hpct ↦ ?_
  have hwft := wf0 h fm1.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b51Offset + b51.length)).toBitVec)
  have hus := NativeRustcVm.SameOutside.mono hst (R' := NativeRustcVm.InRange (stackBelow m0 NN) NN)
    fun _ ↦ frame_stack hS
  have keept := keepIv_block' hwft ht (writesIn_of_mid hmid) (by decide) hMiss
  have A2 := A1.of_keep (keep_side_append keept)
  have hout2 := stack_outputs h hout1 (ht.kept hwft) hus
  have hF2 := forms_stack h hF1 hus
  have hpc2 := WordAt.of_same hpc1
    (keept.sameIn (by decide : (112, 120) ∈ sideIv ++ [(112, 120)]) (o := 112) (n := 8)
      (by decide) (by decide)) (le_refl 8)
  have ar := fp_args ht ft (fun p hq ↦ hwr p (List.mem_append_left _ hq))
    ((ht.regs .rdi _ hdi).trans (eval_loc _)) ((ht.regs .rsi _ hsi).trans (eval_loc _))
    ((ht.regs .rdx _ hdx).trans (eval_loc _)) ((ht.regs .rcx _ hcx).trans (eval_loc _))
    ((ht.regs .r8 _ h8).trans (eval_loc _)) ((ht.regs .r9 _ h9).trans (eval_loc _))
  have pb {o : Nat} {v : Sym} {x : UInt64} (hI : (o,v) ∈ pushConstWords) (hL : o + 8 ≤ 6984)
      (he : v.eval (frameEnv m0 m1 6976 [] (fun _ ↦ 0)
        (Host.addrOf (k + b51Offset + b51.length)).toBitVec) = x.toBitVec) :
      WordAt t.data.dmem (loc m0 o) x :=
    write_loc ht hL (hwr.find (List.mem_append_right _ hI)) he
  have zw {o : Nat} (hI : (o, Sym.lit 0) ∈ pushConstWords) (hL : o + 8 ≤ 6984) :
      WordAt t.data.dmem (loc m0 o) 0 := pb hI hL rfl
  have one {o : Nat} (h0 : (o, Sym.lit 1) ∈ pushConstWords) (h1 : (o + 8, Sym.lit 0) ∈ pushConstWords)
      (h2 : (o + 16, Sym.lit 0) ∈ pushConstWords) (hl : o + 24 ≤ 6984) : EWAt t.data.dmem (loc m0 o) 1 := by
    refine NativeRustcVm.ewAt_iff.mpr ⟨pb (x := 1) h0 (by omega) rfl, ?_, ?_⟩
    · rw [off_add (i := 8)]; exact zw h1 (by omega)
    · rw [off_add (i := 16)]; exact zw h2 hl
  have hpC : EWAt t.data.dmem (loc m0 416) (gpow 0) :=
    one (o := 416) (by decide) (by decide) (by decide) (by decide)
  have hmC := one (o := 464) (by decide) (by decide) (by decide) (by decide)
  have hbC := one (o := 488) (by decide) (by decide) (by decide) (by decide)
  have hiC : EWAt t.data.dmem (loc m0 440) (gpow 1) := by
    refine NativeRustcVm.ewAt_iff.mpr ⟨pb (v := .reg .rax) (x := gpowK 1) (by decide) (by decide) hrax,
      ?_, ?_⟩
    · rw [off_add (i := 8)]; exact zw (by decide) (by decide)
    · rw [off_add (i := 16)]; exact zw (by decide) (by decide)
  have regs2 : ∀ r ∈ [.rbx, .r12, .r14, .r15], reg t.data r = reg m1 r := fun r hr ↦ hk.reg ht hr
  have hpct' : t.pc = Labels.label NativeRustcVmX64.Vm.Fingerprints.entryLabel ∧
      retOf t.data = Host.addrOf (k + b52Offset) := by
    simpa only [PcOk, Nat.add_assoc, b51_next] using hpct
  refine fpCall h hfs ft hpct' ar fun m fm hpost hsame hk' hregs ↦ ?_
  have hu := local_call_stack h ft.frame.sp (by decide) (by decide) (by decide) hsame
  have keepf := keep_local_call h ft.frame.sp (by decide) (by decide) (by decide) hsame
    (ivs := sideIv ++ [(112, 120)]) (by decide) (by decide) (by decide)
  have hpc3 := WordAt.of_same hpc2
    (keepf.sameIn (by decide : (112, 120) ∈ sideIv ++ [(112, 120)]) (o := 112) (n := 8)
      (by decide) (by decide)) (le_refl 8)
  have all {r : Reg64} (hr : r ∈ [.r12, .r14]) : reg m r = reg d r := by
    have hc : calleeSaved r = true ∧ r ∈ [.rbx, .r12, .r14, .r15] ∧ r ∈ [.rbp, .r12, .r13, .r14] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨rfl, by simp, by simp⟩
    exact (hregs r hc.1).trans ((regs2 r hc.2.1).trans ((hsv1 r hc.1).trans (regs r hc.2.2)))
  have H : SideRegs m0 m := ⟨(all (by simp)).trans hi.regs.point, (all (by simp)).trans hi.regs.layout⟩
  exact push_acc hp h hfs hacc hext fm (A2.of_keep (keep_side_append keepf)) (stack_outputs h hout2 hk' hu)
    hi.run H
    ((hregs .rbp rfl).trans ((ht.regs .rbp _ hbp).trans (eval_loc _)))
    ((hregs .r15 rfl).trans ((regs2 .r15 (by simp)).trans ((hsv1 .r15 rfl).trans hBusR)))
    ((hregs .rbx rfl).trans ((regs2 .rbx (by simp)).trans ((hsv1 .rbx rfl).trans hScR)))
    (forms_stack h hF2 hu) hpc3 (fp_model A2 ar hpost hpC hiC hmC hbC)

end

end NativeRustcVmX64.Bus.VerifyBusBalance
