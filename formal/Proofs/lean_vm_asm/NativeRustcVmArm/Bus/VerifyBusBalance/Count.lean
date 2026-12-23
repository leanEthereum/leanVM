module

public import NativeRustcVmArm.Bus.VerifyBusBalance.Tail

/-! Accumulate the count side, which has no framework fingerprints. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

theorem forms_after_local (h : VerifyBusBalancePre a s0 L m0) {d d' : Mem 64}
    {F : Array (Array FormW)} (H : FormsAt d m0.regs.X2.toBitVec F)
    (hs : SameOutside d d' (fun q ↦ StackWrite m0 q ∨ BusWrite m0 0 0 q)) :
    FormsAt d' m0.regs.X2.toBitVec F := by
  have hw := bus_window_same h hs (o := 0) (n := formsBytes)
    (by simpa only [Nat.zero_add] using forms_le_bus) (fun _ hx ↦ False.elim (Bus.not_inRange_zero _ _ hx))
  exact FormsAt.of_same H (by simpa only [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hw)

/-- The nonzero option tag makes the low-bit rejection branch fall through. -/
theorem opt_bit_test {m : MachineData} {o : Nat} {x : EW}
    (ht : OptEWAt m.dmem (loc m0 o) (some x)) :
    (SBool.not (.bit .W32 (.load 0 o 4) 0)).eval (Env.ofMachine m [(base m0 7072,7072)]) = false := by
  have ht := Transcript.load4_of_tag (env := Env.ofMachine m [(base m0 7072,7072)]) (r := 0)
    (o := o) (w := 1) (.inr rfl) ht.1
  change (!(low .W32 ((Env.ofMachine m [(base m0 7072,7072)]).load 0 o 4)).getLsbD 0) = false
  rw [ht]; rfl

/-- The third accumulation reuses the temporary form and reads the static coefficients. -/
theorem count_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63))
    {d0 : Mem 64} {m : MachineData} (hf : Body m0 m) (T : SideTrack m0 d0 m.dmem)
    {res : BusResultW} {s : TState} (hr : (verifyBusBalance L).run s0 = some (res,s))
    (ts : TStateAt d0 m0.regs.X0.toBitVec a s) (cl : ClaimsWAt d0 m0.regs.X3.toBitVec res.claims)
    (hbp : NativeRustcVm.BufEWAt d0 (busPointBuf m0) 67 res.bytecodePoint.toList)
    (hbv : NativeRustcVm.EWAt d0 (busPointValue m0) res.bytecodeValue)
    (B : SideRegs m0 m res.point) {sp w tv : Array EW} {beta : EW} (I0 : ClaimInputs m0 L sp w res.point tv beta d0)
    {F : Array (Array FormW)} (hF : FormsAt m.dmem m0.regs.X2.toBitVec F) (hfit : FitsUpTo F 2)
    {u v : EW} (hu : NativeRustcVm.EWAt m.dmem (loc m0 6728) u)
    (hv : OptEWAt m.dmem (loc m0 6752) (some v))
    (hform : (accumulateSide F 2 L.count (countL L) #[] #[1] 0 res.point (tv.getD 2 0)).1 = res.forms)
    (htot : res.totals = #[u,v,(accumulateSide F 2 L.count (countL L) #[] #[1] 0 res.point (tv.getD 2 0)).2]) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k+b54Offset)⟩ := by
  have hS := pre_stack h
  have hwf := side_wf h hf
  have hm : Match (sideEnv m0 m) sCount m := match_side h hf trivial
  refine exec_then (b54_in_code.trans hp.1 (by simp [b54])) run_b54 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨sp, wr, miss, regs, ww⟩ := cert50
  obtain ⟨hf',hs⟩ := side_block h hf hm hm' sp (by native_decide) wr
  have T' := SideTrack.block h T hf hm' (by native_decide) hs (by native_decide)
  have I := I0.sideKeep T'.frame
  have hKeep := keepIv_block hm' hwf rfl (by native_decide) miss
  have hu' := NativeRustcVm.Layout.EWAt.of_same hu
    (hKeep.sameIn (lo := 6728) (hi := 6752) (n := 24) (by native_decide) (by native_decide) (by native_decide)) le_rfl
  have hPayload : NativeRustcVm.EWAt m.dmem (loc m0 6760) v := by
    simpa only [loc, off, NativeRustcVm.addr_add_add] using hv.2
  have hv' := copy_ew hm' (r := 0) (b := base m0 7072) (size := 7072) (dst := 6856) (src := 6760) rfl (by native_decide)
    (ww.sub (fun p hp ↦ List.mem_append_right _ hp)) hPayload
  have hF' := forms_after_local h hF hs
  have A := acc_ready hm' B (regs.sub (fun _ hx ↦ List.mem_append_left _ hx))
    (by decide : (2 : Nat) < 3) (by native_decide : (49 : Nat) = (sideBlocks 2).length) (by native_decide)
  have wa : WordValues a50 0 accCountSlots := ww.sub (fun _ hx ↦ List.mem_append_left _ hx)
  have e8 : stackArg st.data 8 = 0 := write_arg hm' hf' wa (o := 8) (v := .lit 0) (by simp [accCountSlots,accSlots]) (by native_decide)
  have e16 : (stackArg st.data 16).toBitVec = rodataAddr .one := by
    rw [write_arg hm' hf' wa (o := 16) (v := .label (itemLabel .one)) (by simp [accCountSlots,accSlots]) (by native_decide), UInt64.toBitVec_ofBitVec]
    rfl
  have e24 : stackArg st.data 24 = 1 := write_arg hm' hf' wa (o := 24) (v := .lit 1) (by simp [accCountSlots,accSlots]) (by native_decide)
  have e32 : (stackArg st.data 32).toBitVec = rodataAddr .zero := by
    rw [write_arg hm' hf' wa (o := 32) (v := .label (itemLabel .zero)) (by simp [accCountSlots,accSlots]) (by native_decide), UInt64.toBitVec_ofBitVec]
    rfl
  have e40 : (stackArg st.data 40).toBitVec = loc m0 3560 := by
    rw [write_arg hm' hf' wa (o := 40) (v := .reg .X23) (by simp [accCountSlots,accSlots]) (by native_decide)]
    exact B.point
  have e48 : (stackArg st.data 48).toNat = res.point.size := by
    rw [write_arg hm' hf' wa (o := 48) (v := .reg .X21) (by simp [accCountSlots,accSlots]) (by native_decide)]
    exact B.count
  have e56 : (stackArg st.data 56).toBitVec = loc m0 3528 := by
    rw [write_arg hm' hf' wa (o := 56) (v := .ptr 0 3528) (by simp [accCountSlots,accSlots]) (by native_decide), UInt64.toBitVec_ofBitVec]
    exact read_ptr _
  have hpsz := I.pt_size
  obtain ⟨rows, _, _, _, hbb⟩ := (pre_lay h).rows
  have hLen : (countL L).tables.size = (sideBlocks 2).length := tables_size hbb #[] 2
  have h1 := ro_ok h hf' le_acc .one
  have h0 := ro_ok h hf' le_acc .zero
  have h1at : NativeRustcVm.EWsAt st.data.dmem (rodataAddr .one) [1] := by
    rw [NativeRustcVm.EWsAt, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact h1.1
  have h0at : NativeRustcVm.EWAt st.data.dmem (rodataAddr .zero) 0 := h0.1
  refine acc_call h hacc hf' hpc A (fps := #[]) (w := #[1]) (beta := 0)
    (pt := res.point) (tree := tv.getD 2 0) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) I.count hLen hF' hfit (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e8]; simp
  · rw [e16,e24]
    exact acc_ro h hf' (by native_decide) .one
  · rw [e32]; exact acc_ro h hf' (by native_decide) .zero
  · rw [e40,e48]; exact acc_local h hf' (by native_decide) (by omega) (.inl (by omega))
  · rw [e56]; exact acc_local h hf' (by native_decide) (by native_decide) (.inl (by native_decide))
  · have fps : slice st.data (stackArg st.data 0) (stackArg st.data 8) = #[] := by rw [e8]; rfl
    have ws : slice st.data (stackArg st.data 16) (stackArg st.data 24) = #[1] := by
      apply slice_of_ewsAt
      · rw [e16]; exact h1at
      · rw [e24]; rfl
    have ps : slice st.data (stackArg st.data 40) (stackArg st.data 48) = res.point :=
      slice_of_ewsAt (e40 ▸ I.pointAt) e48
    have z : NativeRustcVm.ewOf st.data.dmem (stackArg st.data 32).toBitVec = 0 := by
      rw [e32]; exact NativeRustcVm.ewOf_of_ewAt h0at
    have ht : NativeRustcVm.EWAt st.data.dmem (loc m0 3528) (tv.getD 2 0) :=
      tv_at I (i := 2) (by native_decide)
    have tree : NativeRustcVm.ewOf st.data.dmem (stackArg st.data 56).toBitVec = tv.getD 2 0 := by
      rw [e56]; exact NativeRustcVm.ewOf_of_ewAt ht
    unfold accArgs
    rw [fps, ws, z, ps, tree]
  · intro d hf2 opt forms fit sv hs2
    have B2 := (B.keep (regsEq_block hm' (by native_decide))).keep (regs_saved sv)
    have T2 := acc_track h hf' T' (by native_decide) (by native_decide) sv hs2
    have keepUV := acc_keep h hf' (by native_decide) (ivs := [(6728,6752),(6856,6880)])
      (by native_decide) (by native_decide) hs2
    have hu2 := NativeRustcVm.Layout.EWAt.of_same hu'
      (keepUV.sameIn (lo := 6728) (hi := 6752) (n := 24) (by native_decide) (by native_decide) (by native_decide)) le_rfl
    have hv2 := NativeRustcVm.Layout.EWAt.of_same hv'
      (keepUV.sameIn (lo := 6856) (hi := 6880) (n := 24) (by native_decide) (by native_decide) (by native_decide)) le_rfl
    change FormsAt d.dmem m0.regs.X2.toBitVec
      (accumulateSide F 2 L.count (countL L) #[] #[1] 0 res.point (tv.getD 2 0)).1 at forms
    change OptEWAt d.dmem (loc m0 5072)
      (some (accumulateSide F 2 L.count (countL L) #[] #[1] 0 res.point (tv.getD 2 0)).2) at opt
    rw [hform] at forms
    have hn : Host.addrOf (k+b54Offset+b54.length) = Host.addrOf (k+b55Offset) := by rw [Nat.add_assoc,b54_next]
    apply at_pc hn
    refine Fr.runBlock hS N_ge rfl hf2 (b55_in_code.trans hp.1 (by simp [b55])) run_b55
      rfl rfl (by native_decide) (by native_decide) fun g hfg hd hmG hpcG ↦ ?_
    have hnext := (pass_cond hpcG (opt_bit_test opt)).trans (by rw [Nat.add_assoc,b55_next])
    have B3 := B2.keep (regsEq_block hmG (by native_decide))
    exact at_pc hnext (tail_spec hp h hext hfg (hd ▸ T2) hr ts cl hbp hbv B3 hpsz
      (hd ▸ (I0.sideKeep T2.frame).pointAt) (hd ▸ forms) htot (hd ▸ hu2) (hd ▸ hv2) (by rw [hd]; simpa only [loc, off, NativeRustcVm.addr_add_add] using opt.2))

end

end NativeRustcVmArm.Bus.VerifyBusBalance
