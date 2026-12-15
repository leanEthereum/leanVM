module

public import NativeRustcVmArm.Bus.VerifyBusBalance.Count
public import NativeRustcVmArm.Bus.VerifyBusBalance.PushPre

/-! Save the push total and evaluate the pull fingerprints at the final bytecode index. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

theorem pull_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hfp : Spec (Labels.label NativeRustcVmArm.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63))
    {d0 : Mem 64} {m : MachineData} (hf : Body m0 m) (T : SideTrack m0 d0 m.dmem)
    {w pt tv mem bp : Array EW} {beta mf bf share bv : EW} {s : TState}
    (hr : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf share bp bv,s))
    (ts : TStateAt d0 m0.regs.X0.toBitVec a s)
    (cl : ClaimsWAt d0 m0.regs.X3.toBitVec (claimsOf L pt mem mf bf))
    (hbp : NativeRustcVm.BufEWAt d0 (busPointBuf m0) 67 bp.toList)
    (hbv : NativeRustcVm.EWAt d0 (busPointValue m0) bv)
    (I0 : ClaimInputs m0 L w pt tv beta d0) (S0 : ClaimScalars m0 mem mf bf d0)
    (mi : NativeRustcVm.EWAt d0 (loc m0 6632) (indexMle (pt.extract 0 L.logMemory)))
    (bi : NativeRustcVm.EWAt d0 (loc m0 6656) (indexMle (pt.extract 0 L.logBytecode)))
    (sh : NativeRustcVm.EWAt d0 (loc m0 6608) share)
    (B : SideRegs m0 m pt)
    (x24 : (m.regs.getXReg .X24).toBitVec = loc m0 6736)
    (x27 : (m.regs.getXReg .X27).toBitVec = loc m0 3336)
    (x26 : m.regs.getXReg .X26 = gpowK (2^L.logBytecode-1))
    (x28 : (m.regs.getXReg .X28).toBitVec = loc m0 6856)
    (hF : FormsAt m.dmem m0.regs.X2.toBitVec (acc0 L w beta pt tv mem share).1)
    (hfit : FitsUpTo (acc0 L w beta pt tv mem share).1 1)
    (hu : OptEWAt m.dmem (loc m0 6704) (some (acc0 L w beta pt tv mem share).2)) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k+b47Offset)⟩ := by
  have hS := pre_stack h
  have hwf := side_wf h hf
  have hm : Match (sideEnv m0 m) sFpPull m := match_side h hf ⟨x28.trans (read_ptr _).symm, trivial⟩
  refine exec_then (b47_in_code.trans hp.1 (by simp [b47])) run_b47 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨sp, wr, miss, regs, ww⟩ := cert47
  obtain ⟨hf',hs⟩ := side_block h hf hm hm' sp (by decide) wr
  have T' := SideTrack.block h T hf hm' (by decide) hs (by decide)
  have I := I0.sideKeep T'.frame
  have S := S0.sideKeep T'.frame
  have mi' := NativeRustcVm.Layout.EWAt.of_same mi
    (T'.frame.sameIn (lo := 6608) (hi := 6680) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have bi' := NativeRustcVm.Layout.EWAt.of_same bi
    (T'.frame.sameIn (lo := 6608) (hi := 6680) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have sh' := NativeRustcVm.Layout.EWAt.of_same sh
    (T'.frame.sameIn (lo := 6608) (hi := 6680) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have hPayload : NativeRustcVm.EWAt m.dmem (loc m0 6712) (acc0 L w beta pt tv mem share).2 := by
    simpa only [loc, off, NativeRustcVm.addr_add_add] using hu.2
  have u' := copy_ew hm' (r := 0) (b := base m0 7120) (size := 7120) (dst := 6680) (src := 6712) rfl (by decide)
    (ww.sub (by simp [copyWords,triple])) hPayload
  have p' : NativeRustcVm.EWAt st.data.dmem (loc m0 6808) (gpow (2^L.logBytecode-1)) := by
    apply write_ew hm' (r := 0) (b := base m0 7120) (size := 7120) (v0 := .reg .X26) (v1 := .lit 0) (v2 := .lit 0) rfl (by decide)
      (ww.sub (by simp [copyWords,triple]))
    · exact congrArg UInt64.toBitVec x26
    · rfl
    · rfl
  have mc' := copy_ew hm' (r := 0) (b := base m0 7120) (size := 7120) (dst := 6832) (src := 6952) rfl (by decide)
    (ww.sub (by simp [copyWords,triple])) (S0.sideKeep T.frame).mfAt
  have bc' := copy_ew hm' (r := 0) (b := base m0 7120) (size := 7120) (dst := 6856) (src := 6976) rfl (by decide)
    (ww.sub (by simp [copyWords,triple])) (S0.sideKeep T.frame).bfAt
  have FA := fp_ready hm' hf' (regs.sub (fun p hp ↦ List.mem_append_left _ hp)) (ww.sub (by simp [copyWords,triple]))
  have F' := forms_after_local h hF hs
  refine fp_call h hfp hf' hpc FA I S mi' bi' sh' p' mc' bc' ?_
  intro d hfd fp sv hs2
  have B' := (B.keep (regsEq_block hm' (by decide))).keep (regs_saved sv)
  have T2 := fp_track h hf' T' sv hs2
  have u2 := NativeRustcVm.Layout.EWAt.of_same u'
    ((keepIv_call hS hf'.sp le_fp hs2 (ivs := [(6680,6704)]) (by decide)
      (not_iv hS (by decide) (by decide) (by decide))).sameIn
        (lo := 6680) (hi := 6704) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have F2 := forms_after_local h F' (NativeRustcVm.SameOutside.mono hs2 fun _ hx ↦ .inl
    (hx.elim (side_callee h hf' le_fp) (fun hx ↦ Bus.frame_inRange hS.2.1 N_ge (loc_frame hS (by decide) hx))))
  have hnext : Host.addrOf (k+b47Offset+b47.length) = Host.addrOf (k+b48Offset) := by rw [Nat.add_assoc,b47_next]
  apply at_pc hnext
  have he : Match (sideEnv m0 d) sAccPull d := match_side h hfd
    ⟨by
      change (d.regs.getXReg .X24).toBitVec = _
      rw [sv.1 .X24 rfl, reg_of hm' (r' := .X24) (by decide)]
      exact x24.trans (read_ptr _).symm,
      by
        change (d.regs.getXReg .X27).toBitVec = _
        rw [sv.1 .X27 rfl, reg_of hm' (r' := .X27) (by decide)]
        exact x27.trans (read_ptr _).symm,
      trivial⟩
  refine exec_then (b48_in_code.trans hp.1 (by simp [b48])) run_b48 (side_wf h hfd) he fun st2 he' hpc2 ↦ ?_
  obtain ⟨s48, w48, r48, a48⟩ := cert48
  obtain ⟨hf3, hs3⟩ := side_block h hfd he he' s48 (by decide) w48
  have T3 := SideTrack.block h T2 hfd he' (by decide) hs3 (by decide)
  have hkeep := keepIv_block he' (side_wf h hfd) (sizes := [7120,153560]) rfl (ivs := [(6680,6704),(6736,6808)]) (by decide) (by decide)
  have u3 := NativeRustcVm.Layout.EWAt.of_same u2
    (hkeep.sameIn (lo := 6680) (hi := 6704) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have fp3 := NativeRustcVm.Tables.EWsAt.of_same fp
    (hkeep.sameIn (lo := 6736) (hi := 6808) (n := 72) (by decide) (by decide) (by decide))
    (by rw [Array.length_toList]; rfl)
  obtain ⟨rows, _, _, _, hbb⟩ := (pre_lay h).rows
  refine front_call h hacc hf3 hpc2 he' (i := 1) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (r48.sub (fun p hp ↦ List.mem_append_left _ hp)) a48 B' (I0.sideKeep T3.frame) fp3 rfl
    (I0.sideKeep T3.frame).pull (tables_size hbb (fwRows L) 1) (forms_after_local h F2 hs3) hfit ?_
  intro f hff opt form fit sv4 hs4
  change OptEWAt f.dmem (loc m0 6704) (some (acc1 L w beta pt tv mem mf bf share).2) at opt
  change FormsAt f.dmem m0.regs.X2.toBitVec (acc1 L w beta pt tv mem mf bf share).1 at form
  change FitsUpTo (acc1 L w beta pt tv mem mf bf share).1 2 at fit
  have B4 := (B'.keep (regsEq_block he' (by decide))).keep (regs_saved sv4)
  have T4 := acc_track h hf3 T3 (by decide) (by decide) sv4 hs4
  have u4 := NativeRustcVm.Layout.EWAt.of_same u3
    ((acc_keep h hf3 (by decide) (ivs := [(6680,6704)]) (by decide) (by decide) hs4).sameIn
      (lo := 6680) (hi := 6704) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have h49 : Host.addrOf (k+b48Offset+b48.length) = Host.addrOf (k+b49Offset) := by rw [Nat.add_assoc,b48_next]
  apply at_pc h49
  refine Fr.runBlock hS N_ge rfl hff (b49_in_code.trans hp.1 (by simp [b49])) run_b49
    rfl rfl (by decide) (by decide) fun g hfg hd hg hp49 ↦ ?_
  have hp50 := (pass_cond hp49 (opt_bit_test opt)).trans (by rw [Nat.add_assoc,b49_next])
  exact at_pc hp50 (count_spec hp h hacc hext hfg (hd ▸ T4) hr ts cl hbp hbv
    (B4.keep (regsEq_block hg (by decide))) I0 (hd ▸ form) fit (hd ▸ u4) (hd ▸ opt) rfl rfl)

end

end NativeRustcVmArm.Bus.VerifyBusBalance
