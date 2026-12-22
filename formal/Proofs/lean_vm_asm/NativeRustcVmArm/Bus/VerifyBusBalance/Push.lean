module

public import NativeRustcVmArm.Bus.VerifyBusBalance.Pull

/-! Clear the forms, run the push side, then hand off to the pull and count sides. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

theorem tablesW_size' : tablesW.size = nTables := by simp [tablesW]; native_decide

/-- The emptied forms' slots. -/
theorem slot_forms0 (t side : Nat) : (forms0.getD t #[]).getD side #[] = #[] := by
  simp only [forms0, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases tablesW[t]? with
  | none => rfl
  | some _ => rcases side with _ | _ | _ | side <;> rfl

/-- **The emptied forms**: a count `0` at each form's first word. -/
theorem forms0_at {d : Mem 64} {a : BitVec 64}
    (h : ∀ j < 18, NativeRustcVm.WordAt d (off a (7912 * j)) 0) : FormsAt d a forms0 := by
  have hs : forms0.size = nTables := by simp [forms0, tablesW_size']
  have hrow : ∀ t (ht : t < forms0.size), forms0[t] = #[#[], #[], #[]] := fun t ht ↦ by
    simp [forms0]
  refine ⟨hs, fun t ht ↦ by rw [hrow t ht]; rfl, fun t ht s hs' ↦ ?_⟩
  have h3 : s < 3 := by rw [hrow t ht] at hs'; simpa using hs'
  have hf : forms0[t][s] = #[] := by
    have e := slot_forms0 t s
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht,
      Option.getD_some, Array.getElem?_eq_getElem hs', Option.getD_some] at e
    exact e
  rw [hf]
  have ht' : t < 6 := by rw [hs] at ht; exact Nat.lt_of_lt_of_le ht (by native_decide)
  exact ⟨by simp, h (3 * t + s) (by omega), fun i h' ↦ absurd h' (by simp)⟩

/-- **The emptied forms fit** before side `0`. -/
theorem fits_forms0 : FitsUpTo forms0 0 := by
  refine ⟨⟨by simp [forms0, tablesW_size'], fun row hr ↦ ?_⟩, fun o _ s _ ↦
    ⟨fun h ↦ absurd h (by omega), fun _ ↦ ?_⟩⟩
  · simp only [forms0, Array.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    rfl
  · unfold slot
    rw [slot_forms0]
    rfl

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

theorem sides_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hfp : Spec (Labels.label NativeRustcVmArm.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63))
    {sp w pt tv mem : Array EW} {beta mf bf value : EW} {s : TState} {m : MachineData}
    (A : AtFinal a s0 L m0 sp w pt tv mem beta mf bf value s m) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k+b48Offset)⟩ := by
  have hS := pre_stack h
  have hwf := side_wf h A.fr
  have B : SideRegs m0 m pt := ⟨A.x19,A.x20,A.x21,A.x23,A.x22⟩
  have hm : Match (sideEnv m0 m) sClear m := match_side h A.fr
    ⟨congrArg UInt64.toBitVec A.x19 |>.trans (by rw [eval_ptr_off (by rfl)]; simp),
      congrArg UInt64.toBitVec A.x24, A.x25.trans (read_ptr _).symm, congrArg UInt64.toBitVec A.x28, trivial⟩
  refine exec_then (b48_in_code.trans hp.1 (by simp [b48])) run_b48 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨sp, wr, miss, regs, ww, wz⟩ := cert44
  obtain ⟨hf',hs⟩ := side_block h A.fr hm hm' sp (by native_decide) wr
  have T' := SideTrack.block h (SideTrack.rfl' m0 m.dmem) A.fr hm' miss hs (by native_decide)
  have I := A.inputs.sideKeep T'.frame
  have S := A.scalars.sideKeep T'.frame
  have mi' := NativeRustcVm.Layout.EWAt.of_same A.mi
    (T'.frame.sameIn (lo := 6584) (hi := 6728) (n := 24) (by native_decide) (by native_decide) (by native_decide)) le_rfl
  have bi' := NativeRustcVm.Layout.EWAt.of_same A.bi
    (T'.frame.sameIn (lo := 6584) (hi := 6728) (n := 24) (by native_decide) (by native_decide) (by native_decide)) le_rfl
  have sh' := NativeRustcVm.Layout.EWAt.of_same A.valueAt
    (T'.frame.sameIn (lo := 6584) (hi := 6728) (n := 24) (by native_decide) (by native_decide) (by native_decide)) le_rfl
  have p' : NativeRustcVm.EWAt st.data.dmem (loc m0 5072) (gpow 0) :=
    write_ew hm' (r := 0) (b := base m0 7072) (size := 7072) (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) rfl (by native_decide)
      (ww.sub (by simp [oneWords, triple])) rfl rfl rfl
  have mc' : NativeRustcVm.EWAt st.data.dmem (loc m0 5096) 1 :=
    write_ew hm' (r := 0) (b := base m0 7072) (size := 7072) (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) rfl (by native_decide)
      (ww.sub (by simp [oneWords, triple])) rfl rfl rfl
  have bc' : NativeRustcVm.EWAt st.data.dmem (loc m0 5120) 1 :=
    write_ew hm' (r := 0) (b := base m0 7072) (size := 7072) (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) rfl (by native_decide)
      (ww.sub (by simp [oneWords, triple])) rfl rfl rfl
  have FA := fp_ready hm' hf' (regs.sub (fun p hp ↦ List.mem_append_left _ (List.mem_append_left _ hp))) (ww.sub (by simp [oneWords,triple]))
  have F' : FormsAt st.data.dmem m0.regs.X2.toBitVec forms0 := forms0_at fun j hj ↦
    Transcript.wordAt_write hm' (r := 1) (b := m0.regs.X2.toBitVec) (sz := 153560)
      (o := 7912*j) (v := .lit 0) rfl (by omega) (wz.get (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
  have B' : SideRegs m0 st.data pt := by
    refine ⟨UInt64.toBitVec_inj.mp ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm'.regs .X19 (.ptr 1 0) (by native_decide), eval_ptr_off (by rfl)]; simp
    · exact (reg_of hm' (r' := .X20) (by native_decide)).trans B.layout
    · exact (congrArg UInt64.toNat (reg_of hm' (r' := .X21) (by native_decide))).trans B.count
    · exact (congrArg UInt64.toBitVec (reg_of hm' (r' := .X23) (by native_decide))).trans B.point
    · exact (congrArg UInt64.toBitVec (reg_of hm' (r' := .X22) (by native_decide))).trans B.buf
  have x26' := (reg_of hm' (r := .X26) (r' := .X0) (regs.get (by simp [fpRegs, fpOutRegs, sideAtoms, sideRegs]))).trans A.x0
  have x28' : (st.data.regs.getXReg .X28).toBitVec = loc m0 5120 := reg_ptr (x := .X28) 5120 hm' (regs.get (by simp [fpRegs, fpOutRegs, sideAtoms, sideRegs]))
  refine fp_call h hfp hf' hpc FA I S mi' bi' sh' p' mc' bc' ?_
  intro d hfd fp sv hs2
  have B2 := B'.keep (regs_saved sv)
  have T2 := fp_track h hf' T' sv hs2
  have F2 := forms_after_local h F' (NativeRustcVm.SameOutside.mono hs2 fun _ hx ↦ .inl
    (hx.elim (side_callee h hf' le_fp) (fun hx ↦ Bus.frame_inRange hS.2.1 N_ge (loc_frame hS (by native_decide) hx))))
  have h45 : Host.addrOf (k+b48Offset+b48.length) = Host.addrOf (k+b49Offset) := by rw [Nat.add_assoc,b48_next]
  apply at_pc h45
  have he : Match (sideEnv m0 d) sAccPush d := match_side h hfd
    ⟨by
      change (d.regs.getXReg .X24).toBitVec = _
      rw [sv.1 .X24 rfl]
      exact reg_lit (r := .X24) (n := 145648) hm' (regs.get (by simp [fpRegs, fpOutRegs, sideAtoms, sideRegs])),
      by
        change (d.regs.getXReg .X25).toBitVec = _
        rw [sv.1 .X25 rfl]
        exact (reg_ptr (x := .X25) 3096 hm' (regs.get (by simp [fpRegs, fpOutRegs, sideAtoms, sideRegs]))).trans
          (read_ptr _).symm,
      by
        change (d.regs.getXReg .X29).toBitVec = _
        rw [sv.1 .X29 rfl]
        exact (reg_ptr (x := .X29) 6784 hm' (regs.get (by simp [fpRegs, fpOutRegs, sideAtoms, sideRegs]))).trans
          (read_ptr _).symm, trivial⟩
  refine exec_then (b49_in_code.trans hp.1 (by simp [b49])) run_b49 (side_wf h hfd) he fun st2 he' hpc2 ↦ ?_
  obtain ⟨s45, w45, r45, a45⟩ := cert45
  obtain ⟨hf3, hs3⟩ := side_block h hfd he he' s45 (by native_decide) w45
  have T3 := SideTrack.block h T2 hfd he' (by native_decide) hs3 (by native_decide)
  have hkeep := keepIv_block he' (side_wf h hfd) (sizes := [7072,153560]) rfl (ivs := [(6784,6856)]) (by native_decide) (by native_decide)
  have fp3 := NativeRustcVm.Tables.EWsAt.of_same fp
    (hkeep.sameIn (lo := 6784) (hi := 6856) (n := 72) (by native_decide) (by native_decide) (by native_decide))
    (by rw [Array.length_toList]; rfl)
  obtain ⟨rows, _, _, _, hbb⟩ := (pre_lay h).rows
  refine front_call h hacc hf3 hpc2 he' (i := 0) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (r45.sub (fun p hp ↦ List.mem_append_left _ (List.mem_append_left _ hp))) a45 B2 (A.inputs.sideKeep T3.frame) fp3 rfl
    (A.inputs.sideKeep T3.frame).push (tables_size hbb (fwRows L) 0) (forms_after_local h F2 hs3) fits_forms0 ?_
  intro f hff opt form fit sv4 hs4
  change OptEWAt f.dmem (loc m0 6752) (some (acc0 L w beta pt tv mem value).2) at opt
  change FormsAt f.dmem m0.regs.X2.toBitVec (acc0 L w beta pt tv mem value).1 at form
  change FitsUpTo (acc0 L w beta pt tv mem value).1 1 at fit
  have B4 := (B2.keep (regsEq_block he' (by native_decide))).keep (regs_saved sv4)
  have T4 := acc_track h hf3 T3 (by native_decide) (by native_decide) sv4 hs4
  have x24f : (f.regs.getXReg .X24).toBitVec = loc m0 6784 := by
    rw [sv4.1 .X24 rfl]
    exact reg_ptr (x := .X24) 6784 he' (r45.get (by simp [accRegs,sideAtoms,sideRegs]))
  have x27f : (f.regs.getXReg .X27).toBitVec = loc m0 3480 := by
    rw [sv4.1 .X27 rfl]
    exact reg_ptr (x := .X27) 3480 he' (r45.get (by simp [accRegs,sideAtoms,sideRegs]))
  have x26f := (sv4.1 .X26 rfl).trans ((reg_of he' (r' := .X26) (by native_decide)).trans
    ((sv.1 .X26 rfl).trans x26'))
  have x28f : (f.regs.getXReg .X28).toBitVec = loc m0 5120 := by
    rw [sv4.1 .X28 rfl, reg_of he' (r' := .X28) (by native_decide), sv.1 .X28 rfl]
    exact x28'
  have h46 : Host.addrOf (k+b49Offset+b49.length) = Host.addrOf (k+b50Offset) := by rw [Nat.add_assoc,b49_next]
  apply at_pc h46
  refine Fr.runBlock hS N_ge rfl hff (b50_in_code.trans hp.1 (by simp [b50])) run_b50
    rfl rfl (by native_decide) (by native_decide) fun g hfg hd hg hp46 ↦ ?_
  have test : (SBool.cmp .eq .W64 (.load 0 6752 8) (.lit 0)).eval
      (Env.ofMachine f [(base m0 7072,7072)]) = false := by
    have hl := Transcript.load_ofMachine (m := f) (rs := [(base m0 7072,7072)]) (vs := fun _ ↦ 0)
      (r := 0) (n := 7072) rfl opt.1
    change (low .W64 ((Env.ofMachine f [(base m0 7072,7072)]).load 0 6752 8) == 0#64) = false
    rw [hl]; rfl
  have hp47 := (pass_cond hp46 test).trans (by rw [Nat.add_assoc,b50_next])
  exact at_pc hp47 (pull_spec hp h hfp hacc hext hfg (hd ▸ T4) A.hr A.ts A.cl A.hbp A.hbv A.inputs A.scalars
    A.mi A.bi A.valueAt (B4.keep (regsEq_block hg (by native_decide)))
    ((congrArg UInt64.toBitVec (reg_of hg (r' := .X24) (by native_decide))).trans x24f)
    ((congrArg UInt64.toBitVec (reg_of hg (r' := .X27) (by native_decide))).trans x27f)
    ((reg_of hg (r' := .X26) (by native_decide)).trans x26f)
    ((congrArg UInt64.toBitVec (reg_of hg (r' := .X28) (by native_decide))).trans x28f) (hd ▸ form) fit (hd ▸ opt))

end

end NativeRustcVmArm.Bus.VerifyBusBalance
