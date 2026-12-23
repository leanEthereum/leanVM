module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Pull

/-! Initialize the eighteen empty forms and prove the push accumulation. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr NativeRustcVmX64.Bus
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt)

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

private theorem push_acc (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hfs : FingerprintsSpec) (hacc : AccumulateSpec) (hext : ExtendPointSpec)
    {d : MachineData} {w pt tv mem bp : Array EW} {beta mf bf value : EW} {s : TState}
    (fr : St m0 56 d) (A : SideMem m0 L w pt tv mem beta mf bf value d.dmem)
    (hout : SideOutputs a s m0 (resultOf L w beta pt tv mem mf bf value bp) d.dmem)
    (hrun : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf value bp, s))
    (H : SideRegs m0 d) (hFp : reg d .r15 = loc m0 3680) (hWt : reg d .rbp = loc m0 3752)
    (hBus : reg d .rbx = reg m0 .rdx) (hSc : reg d .r13 = off (reg m0 .rdx) busScratchOff)
    (hf : FormsAt d.dmem (reg m0 .rdx) forms0)
    (hc : WordAt d.dmem (loc m0 128) (gpow (2 ^ L.logBytecode - 1)).c0)
    (hfP : EWsAt d.dmem (loc m0 3680)
      (fingerprints w mem (pt.extract 0 L.logMemory) (pt.extract 0 L.logBytecode) value (gpow 0) 1 1).toList) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b46Offset)⟩ := by
  have hS := pre_stack h
  let E := frameEnv m0 d 7088 [] (fun _ ↦ 0) (Host.addrOf (k + b46Offset + b46.length)).toBitVec
  have hwf : E.WF := wf0 h fr.frame.kept
  refine exec_then (infix_of b46_in_code (by simp [b46]) hp) exit_b46 hwf (fun _ _ ↦ rfl)
    (match_fS fr) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hW, hwr⟩ := ok_b46
  have hfr : St m0 0 st.data := fr.blk hS hwf hm hmid (fun _ ↦ wr0 hS hW (by native_decide))
  have hs := NativeRustcVm.SameOutside.mono (blk_same hS hwf hm hW (by native_decide)) fun _ ↦ frame_stack hS
  have hk : KeepIv (sideIv ++ [(128, 136), (3680, 3752)]) m0 d.dmem st.data.dmem :=
    keepIv_block hwf hm (writesIn_of_mid hmid) hW.reg0 (by native_decide) (by native_decide)
  have A' := A.of_keep (keep_side_append hk)
  have hout' := stack_outputs h hout (hm.kept hwf) hs
  have hf' := forms_stack h hf hs
  have hp' : WordAt st.data.dmem (loc m0 128) (gpow (2 ^ L.logBytecode - 1)).c0 :=
    WordAt.of_same hc (hk.sameIn (by decide : (128, 136) ∈ sideIv ++ [(128, 136), (3680, 3752)])
      (by native_decide) (by native_decide)) (le_refl 8)
  have hfp' := NativeRustcVm.Tables.EWsAt.of_same hfP
    (hk.sameIn (n := 72) (by decide : (3680, 3752) ∈ sideIv ++ [(128, 136), (3680, 3752)])
      (by native_decide) (by native_decide)) (Nat.le_refl 72)
  have hpc' : st.pc = Labels.label NativeRustcVmX64.Vm.AccumulateSide.entryLabel ∧
      retOf st.data = Host.addrOf (k + b47Offset) := by
    change st.pc = _ ∧ retOf st.data = Host.addrOf (k + b46Offset + b46.length) at hpc
    rwa [Nat.add_assoc, show b46Offset + b46.length = b47Offset by native_decide] at hpc
  have hsz : (pushL L).tables.size = (sideBlocks 0).length := by
    obtain ⟨rows, _, _, _, hbb⟩ := (pre_lay h).rows
    rw [busLayout_tables_size, show L.push = sideOf L 0 from rfl, ← sideOf_eq hbb 0, List.size_toArray, List.length_map]
  refine active_acc h hacc hm hfr hpc' (side := 0) (by native_decide) (it := .pushBlocks) rfl (by native_decide) (by native_decide)
    A'.pushLayout hsz hf' fits_forms0 (fun p hp ↦ hwr p (List.mem_append_left _ hp)) A' A H hFp hWt H.point hfp' rfl
    ((hm.regs .rdi _ rfl).trans (eval_loc _)) ((hm.regs .rsi _ rfl).trans hBus)
    ((hm.regs .rdx _ rfl).trans hSc) (congrArg BitVec.toNat (hm.regs .rcx (Sym.lit 0) rfl))
    (hm.regs .r8 (Sym.label (NativeRustcVmX64.itemLabel .pushBlocks)) rfl)
    (congrArg BitVec.toNat (hm.regs .r9 (Sym.lit 56) rfl)) fun m fm ho hF ht hsame hke hregs ↦ ?_
  change OptEWAt m.dmem (loc m0 160) (some (acc0 L w beta pt tv mem value).2) at ho
  change FormsAt m.dmem (reg m0 .rdx) (acc0 L w beta pt tv mem value).1 at hF
  change FitsUpTo (acc0 L w beta pt tv mem value).1 1 at ht
  have hk' := keep_acc_call h hfr.frame.sp (by decide : 160 + 32 ≤ 7088) hsame
    (ivs := sideIv ++ [(128, 136), (96, 104)]) (by native_decide) (by native_decide) (by native_decide)
  have A'' := A'.of_keep (keep_side_append hk')
  have hout'' := acc_outputs h hfr.frame.sp (by native_decide) hout' hke hsame
  have hPC : WordAt m.dmem (loc m0 128) (gpow (2 ^ L.logBytecode - 1)).c0 :=
    WordAt.of_same hp' (hk'.sameIn (by decide : (128, 136) ∈ sideIv ++ [(128, 136), (96, 104)])
      (by native_decide) (by native_decide)) (le_refl 8)
  have H' := (show SideRegs m0 st.data from
    ⟨(hm.regs .r12 _ rfl).trans H.point, (hm.regs .r14 _ rfl).trans H.layout⟩).call hregs
  have hwsc : WordAt st.data.dmem (loc m0 96) (UInt64.ofBitVec (off (reg m0 .rdx) busScratchOff)) :=
    write_loc hm (by native_decide) (hwr.find (List.mem_append_right _ (List.mem_cons_self ..))) hSc
  have hs' := WordAt.of_same hwsc
    (hk'.sameIn (by decide : (96, 104) ∈ sideIv ++ [(128, 136), (96, 104)]) le_rfl le_rfl) le_rfl
  have hfp : reg m .rbx = loc m0 3680 := (hregs .rbx rfl).trans ((hm.regs .rbx _ rfl).trans hFp)
  refine side_test hp h b47_in_code (by simp [b47]) (next := b48Offset) (by native_decide) exit_b47 ok_b47
    fm (tag32_false ho.1) fun m' fm' hd hregs' ↦ ?_
  exact pull_spec hp h hfs hacc hext ⟨fm', hd.symm ▸ A'', hd.symm ▸ hout'', hrun,
    H'.keep (fun r hr ↦ hregs' r (by
      rcases (show r = .r12 ∨ r = .r14 from by simpa using hr) with rfl | rfl <;> simp [nsp])),
    hd.symm ▸ hs', (hregs' .rbx (by simp [nsp])).trans hfp,
    hd.symm ▸ hF, ht, hd.symm ▸ (by have he := ho.2; rw [off_off] at he; exact he), hd.symm ▸ hPC⟩

private theorem match_sideInit {d : MachineData} {ret : BitVec 64}
    (fr : St m0 88 d) (hb : reg d .r13 = reg m0 .rdx) :
    Match (frameEnv m0 d 7088 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0) ret) sideInitS d := by
  rw [busBytes_eq]
  refine match_ofMachine (regions := [(fb m0, 7096), (reg m0 .rdx, 153560)])
    (known := [(.rsp, .ptr 0 88), (.r13, .ptr 1 0)])
    ⟨rfl, rfl, trivial⟩ ⟨fr.frame.rsp_eval, ?_, trivial⟩ trivial trivial trivial
  simpa [Sym.eval, frameEnv, ofInt_zero64] using hb

/-- The post-value path initializes forms, fingerprints both boundaries, and commits the bus. -/
theorem push_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hfs : FingerprintsSpec) (hacc : AccumulateSpec) (hext : ExtendPointSpec)
    {d : MachineData} {w pt tv mem bp : Array EW} {beta mf bf value : EW} {s : TState}
    (hi : AtPush a s0 L m0 w beta pt tv mem mf bf value bp s d) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b45Offset)⟩ := by
  have hS := pre_stack h
  have hb := pre_bus h
  let E := frameEnv m0 d 7088 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0) (Host.addrOf (k + b45Offset + b45.length)).toBitVec
  have hwf : E.WF := wfBus h hi.fr.frame.kept
  refine exec_then (infix_of b45_in_code (by simp [b45]) hp) exit_b45 hwf (fun _ _ ↦ rfl)
    (match_sideInit hi.fr hi.bus) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hW, hMiss, hwr, hzero⟩ := ok_b45
  have hBW : 142416 ≤ busBytes := by rw [busBytes_eq]; native_decide
  have hf : St m0 48 st.data := hi.fr.blk hS hwf hm hmid
    (fun q hq ↦ wr1 hS hW (by native_decide) hBW hb.2.1 (fun _ hz ↦ .inr (.inl hz)) hq)
  have hs : NativeRustcVm.SameOutside d.dmem st.data.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨ NativeRustcVm.InRange (reg m0 .rdx) formsBytes q) :=
    fun _ hq ↦ hm.get?_mem0 hwf (fun hh ↦ hq (by
      have he := side_bus_written h hW (by native_decide) hBW hh
      rwa [off_zero, ← busPointOff_eq] at he))
  have hK := keepIv_block' hwf hm (writesIn_of_mid hmid) (by native_decide) hMiss
  have A := hi.locals.of_keep hK
  have hout := hi.outputs.keep h (hm.kept hwf) hs fun _ hh ↦ hh.elim .inl fun hh ↦
    .inr (.inl (inRange_mono hh (by change busPointOff ≤ busBytecodePointOff; rw [busPointOff_eq, busBytecodePointOff_eq]; native_decide)))
  have hF : FormsAt st.data.dmem (reg m0 .rdx) forms0 := forms0_at fun j hj ↦ by
    have hL : formBufBytes * j + 8 ≤ busBytes := by
      change 7912 * j + 8 ≤ busBytes
      rw [busBytes_eq]
      omega
    have hI : (formBufBytes * j, Sym.lit 0) ∈ (List.range 18).map (fun i ↦ (7912 * i, Sym.lit 0)) :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    exact wordAt_write_eq hm rfl hL _ (hzero.find hI) rfl
  have hpcV : WordAt st.data.dmem (loc m0 128) (gpow (2 ^ L.logBytecode - 1)).c0 :=
    write_loc hm (by native_decide) (hwr.find (List.mem_append_right _ (List.mem_cons_self ..))) hi.pc
  have ar := fp_args hm hf (fun p hq ↦ hwr p (List.mem_append_left _ (List.mem_append_left _ hq)))
    ((hm.regs .rdi _ rfl).trans (eval_loc _)) ((hm.regs .rsi _ rfl).trans (eval_loc _))
    ((hm.regs .rdx _ rfl).trans (eval_loc _)) ((hm.regs .rcx _ rfl).trans (eval_loc _))
    ((hm.regs .r8 _ rfl).trans (eval_loc _)) ((hm.regs .r9 _ rfl).trans (eval_loc _))
  have pb {o : Nat} {v : Sym} {x : UInt64} (hI : (o,v) ∈ pushConstWords) (hL : o + 8 ≤ 7096)
      (he : v.eval E = x.toBitVec) : WordAt st.data.dmem (loc m0 o) x :=
    write_loc hm hL (hwr.find (List.mem_append_left _ (List.mem_append_right _ hI))) he
  have one {o : Nat} (h0 : (o, Sym.lit 1) ∈ pushConstWords) (h1 : (o + 8, Sym.lit 0) ∈ pushConstWords)
      (h2 : (o + 16, Sym.lit 0) ∈ pushConstWords) (hl : o + 24 ≤ 7096) : EWAt st.data.dmem (loc m0 o) 1 := by
    refine NativeRustcVm.ewAt_iff.mpr ⟨pb h0 (by omega) rfl, ?_, ?_⟩
    · rw [off_add (i := 8)]; exact pb h1 (by omega) rfl
    · rw [off_add (i := 16)]; exact pb h2 hl rfl
  have h1 := one (o := 408) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have hmC := one (o := 432) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have hbC := one (o := 456) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have hpC : EWAt st.data.dmem (loc m0 408) (gpow 0) := h1
  have hpc' : st.pc = Labels.label NativeRustcVmX64.Vm.Fingerprints.entryLabel ∧
      retOf st.data = Host.addrOf (k + b46Offset) := by
    change st.pc = _ ∧ retOf st.data = Host.addrOf (k + b45Offset + b45.length) at hpc
    rwa [Nat.add_assoc, show b45Offset + b45.length = b46Offset by native_decide] at hpc
  refine fpCall h hfs hf hpc' ar fun m fm hpost hsame hk hregs ↦ ?_
  have hu := local_call_stack h hf.frame.sp (by native_decide) (by native_decide) (by native_decide) hsame
  have hk' := keep_local_call h hf.frame.sp (by native_decide) (by native_decide) (by native_decide) hsame
    (ivs := sideIv ++ [(128, 136)]) (by native_decide) (by native_decide) (by native_decide)
  have hpcV' : WordAt m.dmem (loc m0 128) (gpow (2 ^ L.logBytecode - 1)).c0 :=
    WordAt.of_same hpcV (hk'.sameIn (by decide : (128, 136) ∈ sideIv ++ [(128, 136)])
      (by native_decide) (by native_decide)) (le_refl 8)
  have H := (show SideRegs m0 st.data from
    ⟨(hm.regs .r12 _ rfl).trans hi.regs.point, (hm.regs .r14 _ rfl).trans hi.regs.layout⟩).call hregs
  have hc : reg st.data .rbx = reg m0 .rdx := by
    calc
      _ = (Sym.ptr 1 0).eval E := hm.regs .rbx _ rfl
      _ = off (reg m0 .rdx) 0 := eval_bus 0
      _ = _ := off_zero _
  have hsc : reg st.data .r13 = off (reg m0 .rdx) busScratchOff := by
    calc
      _ = (Sym.ptr 1 145648).eval E := hm.regs .r13 _ rfl
      _ = off (reg m0 .rdx) 145648 := eval_bus 145648
      _ = _ := congrArg (off (reg m0 .rdx)) busScratchOff_eq.symm
  exact push_acc hp h hfs hacc hext fm (A.of_keep (keep_side_append hk')) (stack_outputs h hout hk hu) hi.run H
    ((hregs .r15 rfl).trans ((hm.regs .r15 _ rfl).trans (eval_loc _)))
    ((hregs .rbp rfl).trans ((hm.regs .rbp _ rfl).trans (eval_loc _)))
    ((hregs .rbx rfl).trans hc) ((hregs .r13 rfl).trans hsc) (forms_stack h hF hu) hpcV'
    (fp_model A ar hpost hpC hmC hbC)

end

end NativeRustcVmX64.Bus.VerifyBusBalance
