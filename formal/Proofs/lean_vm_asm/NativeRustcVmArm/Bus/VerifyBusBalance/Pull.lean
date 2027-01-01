module

public import NativeRustcVmArm.Bus.VerifyBusBalance.Count
public import NativeRustcVmArm.Bus.VerifyBusBalance.PushPre

/-! Save the push total and evaluate the pull fingerprints at the final bytecode index. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4}
  {m0 : MachineData} {k : Nat}

theorem pull_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hfp : Spec (Labels.label NativeRustcVmArm.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63))
    {d0 : Mem 64} {m : MachineData} (hf : Body m0 m) (T : SideTrack m0 d0 m.dmem)
    {sp w pt tv mem : Array EW} {beta mf bf value : EW} {s : TState}
    (hr : (verifyBusBalance L pub).run s0 = some (resultOf L pub sp w beta pt tv mem mf bf value, s))
    (ts : TStateAt d0 m0.regs.X0.toBitVec a s)
    (cl : ClaimsWAt d0 m0.regs.X4.toBitVec (claimsOf L pt mem mf bf))
    (hbp : NativeRustcVm.BufEWAt d0 (busPointBuf m0) 67 (bytecodeLow L pt ++ sp).toList)
    (hbv : NativeRustcVm.EWAt d0 (busPointValue m0) value)
    (I0 : ClaimInputs m0 L sp w pt tv beta d0) (S0 : ClaimScalars m0 mem mf bf d0)
    (input : NativeRustcVm.EWsAt d0 (loc m0 6576) (inputLimbs pub (pt.getD 0 0)).toList)
    (ii : NativeRustcVm.EWAt d0 (loc m0 6648) (indexMle (pt.extract 0 1)))
    (mi : NativeRustcVm.EWAt d0 (loc m0 6672) (indexMle (pt.extract 0 L.logMemory)))
    (bi : NativeRustcVm.EWAt d0 (loc m0 6696) (indexMle (pt.extract 0 L.logBytecode)))
    (sh : NativeRustcVm.EWAt d0 (loc m0 6552) value)
    (B : SideRegs m0 m pt)
    (x25 : (m.regs.getXReg .X25).toBitVec = loc m0 3376)
    (x29 : (m.regs.getXReg .X29).toBitVec = loc m0 6776)
    (x21 : m.regs.getXReg .X21 = gpowK (2^L.logBytecode-1))
    (x26 : (m.regs.getXReg .X26).toBitVec = loc m0 4968)
    (hF : FormsAt m.dmem m0.regs.X3.toBitVec (acc0 L pub w beta pt tv mem value).1)
    (hfit : FitsUpTo (acc0 L pub w beta pt tv mem value).1 1)
    (hu : OptEWAt m.dmem (loc m0 6744) (some (acc0 L pub w beta pt tv mem value).2)) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨m, Host.addrOf (k+b57Offset)⟩ := by
  have hS := pre_stack h
  have hwf := side_wf h hf
  have hm : Match (sideEnv m0 m) sFpPull m := match_side h hf ⟨x26.trans (read_ptr _).symm, trivial⟩
  refine exec_then (b57_in_code.trans hp.1 (by simp [b57])) run_b57 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨sp57, wr, miss, regs, ww⟩ := cert57
  obtain ⟨hf',hs⟩ := side_block h hf hm hm' sp57 (by decide) wr
  have T' := SideTrack.block h T hf hm' miss hs (by decide)
  have I := I0.sideKeep T'.frame
  have S := S0.sideKeep T'.frame
  have keep {o n : Nat} {lo hi : Nat} (hm : (lo, hi) ∈ sharedIv) (h1 : lo ≤ o) (h2 : o + n ≤ hi) :
      NativeRustcVm.Layout.Same d0 st.data.dmem (loc m0 o) n := T'.frame.sameIn hm h1 h2
  have in' := NativeRustcVm.Tables.EWsAt.of_same input
    (keep (lo := 6480) (hi := 6720) (o := 6576) (n := 72) (by decide) (by decide) (by decide))
    (by rw [Array.length_toList]; rfl)
  have ii' := NativeRustcVm.Layout.EWAt.of_same ii
    (keep (lo := 6480) (hi := 6720) (o := 6648) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have mi' := NativeRustcVm.Layout.EWAt.of_same mi
    (keep (lo := 6480) (hi := 6720) (o := 6672) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have bi' := NativeRustcVm.Layout.EWAt.of_same bi
    (keep (lo := 6480) (hi := 6720) (o := 6696) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have sh' := NativeRustcVm.Layout.EWAt.of_same sh
    (keep (lo := 6480) (hi := 6720) (o := 6552) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have hPayload : NativeRustcVm.EWAt m.dmem (loc m0 6752) (acc0 L pub w beta pt tv mem value).2 := by
    simpa only [loc, off, NativeRustcVm.addr_add_add] using hu.2
  have u' := copy_ew hm' (r := 0) (b := base m0 7088) (size := 7088) (dst := 6720) (src := 6752) rfl (by decide)
    (ww.sub (by simp [copyWords,triple])) hPayload
  have p' : NativeRustcVm.EWAt st.data.dmem (loc m0 4968) (gpow (2^L.logBytecode-1)) := by
    apply write_ew hm' (r := 0) (b := base m0 7088) (size := 7088) (v0 := .reg .X21) (v1 := .lit 0) (v2 := .lit 0) rfl (by decide)
      (ww.sub (by simp [copyWords,triple]))
    · exact congrArg UInt64.toBitVec x21
    · rfl
    · rfl
  have ic' : NativeRustcVm.EWAt st.data.dmem (loc m0 4992) 1 :=
    write_ew hm' (r := 0) (b := base m0 7088) (size := 7088) (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) rfl (by decide)
      (ww.sub (by simp [copyWords, oneWords, triple])) rfl rfl rfl
  have mc' := copy_ew hm' (r := 0) (b := base m0 7088) (size := 7088) (dst := 5016) (src := 6920) rfl (by decide)
    (ww.sub (by simp [copyWords,triple])) (S0.sideKeep T.frame).mfAt
  have bc' := copy_ew hm' (r := 0) (b := base m0 7088) (size := 7088) (dst := 5040) (src := 6944) rfl (by decide)
    (ww.sub (by simp [copyWords,triple])) (S0.sideKeep T.frame).bfAt
  have FA := fp_ready hm' hf' (regs.sub (fun p hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)))
    (ww.sub (by simp [copyWords,triple]))
  have F' := forms_after_local h hF hs
  refine fp_call h hfp hf' hpc FA I S in' rfl ii' mi' bi' sh' p' ic' mc' bc' ?_
  intro d hfd fp sv hs2
  have B' := (B.keep (regsEq_block hm' (by decide))).keep (regs_saved sv)
  have T2 := fp_track h hf' T' sv hs2
  have u2 := NativeRustcVm.Layout.EWAt.of_same u'
    ((keepIv_call hS hf'.sp le_fp hs2 (ivs := [(6720,6744)]) (by decide)
      (not_iv hS (by decide) (by decide) (by decide))).sameIn
        (lo := 6720) (hi := 6744) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have F2 := forms_after_local h F' (NativeRustcVm.SameOutside.mono hs2 fun _ hx ↦ .inl
    (hx.elim (side_callee h hf' le_fp) (fun hx ↦ Bus.frame_inRange hS.2.1 N_ge (loc_frame hS (by decide) hx))))
  have hnext : Host.addrOf (k+b57Offset+b57.length) = Host.addrOf (k+b58Offset) := by rw [Nat.add_assoc,b57_next]
  apply at_pc hnext
  have he : Match (sideEnv m0 d) sAccPull d := match_side h hfd
    ⟨by
      change (d.regs.getXReg .X25).toBitVec = _
      rw [sv.1 .X25 rfl, reg_of hm' (r' := .X25) (regs.get (by simp))]
      exact x25.trans (read_ptr _).symm,
      by
        change (d.regs.getXReg .X29).toBitVec = _
        rw [sv.1 .X29 rfl, reg_of hm' (r' := .X29) (regs.get (by simp))]
        exact x29.trans (read_ptr _).symm,
      trivial⟩
  refine exec_then (b58_in_code.trans hp.1 (by simp [b58])) run_b58 (side_wf h hfd) he fun st2 he' hpc2 ↦ ?_
  obtain ⟨s58, w58, r58, a58⟩ := cert58
  obtain ⟨hf3, hs3⟩ := side_block h hfd he he' s58 (by decide) w58
  have T3 := SideTrack.block h T2 hfd he' (by decide) hs3 (by decide)
  have hkeep := keepIv_block he' (side_wf h hfd) (sizes := [7088,lit% busBytes]) rfl
    (ivs := [(6720,6744),(6776,6872)]) (by decide) (by decide)
  have u3 := NativeRustcVm.Layout.EWAt.of_same u2
    (hkeep.sameIn (lo := 6720) (hi := 6744) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have fp3 := NativeRustcVm.Tables.EWsAt.of_same fp
    (hkeep.sameIn (lo := 6776) (hi := 6872) (n := 96) (by decide) (by decide) (by decide))
    (by rw [Array.length_toList]; rfl)
  obtain ⟨rows, _, _, _, hbb⟩ := (pre_lay h).rows
  refine front_call h hacc hf3 hpc2 he' (i := 1) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (r58.sub (fun p hp ↦ List.mem_append_left _ hp)) a58 B' (I0.sideKeep T3.frame) fp3 rfl
    (I0.sideKeep T3.frame).pull (tables_size hbb (fwRows L) 1) (forms_after_local h F2 hs3) hfit ?_
  intro f hff opt form fit sv4 hs4
  change OptEWAt f.dmem (loc m0 6744) (some (acc1 L pub w beta pt tv mem mf bf value).2) at opt
  change FormsAt f.dmem m0.regs.X3.toBitVec (acc1 L pub w beta pt tv mem mf bf value).1 at form
  change FitsUpTo (acc1 L pub w beta pt tv mem mf bf value).1 2 at fit
  have B4 := (B'.keep (regsEq_block he' (by decide))).keep (regs_saved sv4)
  have T4 := acc_track h hf3 T3 (by decide) (by decide) sv4 hs4
  have u4 := NativeRustcVm.Layout.EWAt.of_same u3
    ((acc_keep h hf3 (by decide) (ivs := [(6720,6744)]) (by decide) (by decide) hs4).sameIn
      (lo := 6720) (hi := 6744) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have h59 : Host.addrOf (k+b58Offset+b58.length) = Host.addrOf (k+b59Offset) := by rw [Nat.add_assoc,b58_next]
  apply at_pc h59
  refine Fr.runBlock hS N_ge rfl hff (b59_in_code.trans hp.1 (by simp [b59])) run_b59
    rfl rfl (by decide) (by decide) fun g hfg hd hg hp59 ↦ ?_
  have hp60 := (pass_cond hp59 (opt_bit_test opt)).trans (by rw [Nat.add_assoc,b59_next])
  exact at_pc hp60 (count_spec hp h hacc hext hfg (hd ▸ T4) hr ts cl hbp hbv
    (B4.keep (regsEq_block hg (by decide))) I0 (hd ▸ form) fit (hd ▸ u4) (hd ▸ opt) rfl rfl)

end

end NativeRustcVmArm.Bus.VerifyBusBalance
