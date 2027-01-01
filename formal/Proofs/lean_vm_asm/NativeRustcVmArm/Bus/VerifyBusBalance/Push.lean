module

public import NativeRustcVmArm.Bus.VerifyBusBalance.Pull

/-! Clear the forms, run the push side, then hand off to the pull and count sides. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

theorem tablesW_size' : tablesW.size = nTables := by simp [tablesW]; decide +kernel

/-- The emptied forms' slots. -/
theorem slot_forms0 (t side : Nat) : (forms0.getD t #[]).getD side #[] = #[] := by
  simp only [forms0, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases tablesW[t]? with
  | none => rfl
  | some _ => rcases side with _ | _ | _ | side <;> rfl

/-- **The emptied forms**: a count `0` at each form's first word. -/
theorem forms0_at {d : Mem 64} {a : BitVec 64}
    (h : ∀ j < 18, NativeRustcVm.WordAt d (off a (lit% formBufBytes * j)) 0) : FormsAt d a forms0 := by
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
  have ht' : t < 6 := by rw [hs] at ht; exact Nat.lt_of_lt_of_le ht (by decide +kernel)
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

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4}
  {m0 : MachineData} {k : Nat}

/-- **The push side** (`b53` to `b56`): the emptied forms, `kpow(1)`, the fingerprints at the
initial state and the accumulation. -/
theorem sides_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hkp : Spec (Labels.label NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost)
    (hfp : Spec (Labels.label NativeRustcVmArm.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63))
    {sp w pt tv mem : Array EW} {beta mf bf value : EW} {s : TState} {m : MachineData}
    (A : AtFinal a s0 L pub m0 sp w pt tv mem beta mf bf value s m) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨m, Host.addrOf (k+b53Offset)⟩ := by
  have hS := pre_stack h
  have hwf := side_wf h A.fr
  have B : SideRegs m0 m pt := ⟨A.x19,A.x20,A.x22,A.x23,A.x24⟩
  have hm : Match (sideEnv m0 m) sClear m := match_side h A.fr
    ⟨congrArg UInt64.toBitVec A.x19 |>.trans (by rw [eval_ptr_off (by rfl)]; simp),
      A.x29.trans ((eval_ptr_off (by rfl) _).trans
        (congrArg (_ + ·) (BitVec.ofInt_natCast 64 lit% (2 * formBufBytes)))).symm, trivial⟩
    (allOf_of (List.forall_mem_map.mpr fun j hj ↦
      (read_word (A.spill j (List.mem_range.mp hj))).trans
        (congrArg (_ + ·) (BitVec.ofInt_natCast 64 (lit% formBufBytes * (j + 3)))).symm))
  refine exec_then (b53_in_code.trans hp.1 (by simp [b53])) run_b53 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨sp53, wr, miss, regs, wz⟩ := cert53
  obtain ⟨hf',hs⟩ := side_block h A.fr hm hm' sp53 (by decide) wr
  have T' := SideTrack.block h (SideTrack.rfl' m0 m.dmem) A.fr hm' miss hs (by decide)
  have F' : FormsAt st.data.dmem m0.regs.X3.toBitVec forms0 := forms0_at fun j hj ↦
    Transcript.wordAt_write hm' (r := 1) (b := m0.regs.X3.toBitVec) (sz := lit% busBytes)
      (o := lit% formBufBytes*j) (v := .lit 0) rfl (by omega) (wz.get (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
  have B' : SideRegs m0 st.data pt := by
    refine ⟨UInt64.toBitVec_inj.mp ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm'.regs .X19 (.ptr 1 0) (by decide), eval_ptr_off (by rfl)]; simp
    · exact (reg_of hm' (r' := .X20) (by decide)).trans B.layout
    · exact (congrArg UInt64.toNat (reg_of hm' (r' := .X22) (by decide))).trans B.count
    · exact (congrArg UInt64.toBitVec (reg_of hm' (r' := .X23) (by decide))).trans B.point
    · exact (congrArg UInt64.toBitVec (reg_of hm' (r' := .X24) (by decide))).trans B.buf
  have x21' := (reg_of hm' (r := .X21) (r' := .X0) (regs.get (by simp))).trans A.x0
  have x25' : (st.data.regs.getXReg .X25).toBitVec = 1#64 :=
    reg_lit hm' (r := .X25) (n := 1) (regs.get (by simp))
  have x26' : (st.data.regs.getXReg .X26).toBitVec = loc m0 4968 :=
    (congrArg UInt64.toBitVec (reg_of hm' (r := .X26) (r' := .X26) (regs.get (by simp)))).trans A.x26
  have x29' : (st.data.regs.getXReg .X29).toBitVec = (BitVec.ofNat 64 lit% busScratchOff) :=
    reg_lit hm' (r := .X29) (n := lit% busScratchOff) (regs.get (by simp))
  have x0' : st.data.regs.X0.toNat = 1 := by
    rw [show st.data.regs.X0 = st.data.regs.getXReg .X0 from rfl, ← UInt64.toNat_toBitVec,
      reg_lit hm' (r := .X0) (n := 1) (regs.get (by simp))]; rfl
  refine kpow_call h hkp hf' hpc x0' fun y hfy y0 hsY hkY hcsY ↦ ?_
  have RY : RegsEq sideRegs st.data y := regsEq_call hcsY (by decide)
  have B2 := B'.keep RY
  have kY : KeepIv sharedIv m0 st.data.dmem y.dmem :=
    keepIv_call hS hf'.sp le_kpow (X := fun _ ↦ False)
      (NativeRustcVm.SameOutside.mono hsY fun _ hq ↦ .inl hq) (by decide) (fun _ _ hn ↦ hn.elim)
  have T2 := T'.step kY hkY (NativeRustcVm.SameOutside.mono hsY fun _ hq ↦
    .inl (side_callee h hf' le_kpow hq))
  have F2 := forms_after_local h F' (NativeRustcVm.SameOutside.mono hsY fun _ hq ↦
    .inl (side_callee h hf' le_kpow hq))
  have y21 : y.regs.getXReg .X21 = gpowK (2 ^ L.logBytecode - 1) := (hcsY .X21 rfl).trans x21'
  have y25 : (y.regs.getXReg .X25).toBitVec = 1#64 := by rw [hcsY .X25 rfl]; exact x25'
  have y26 : (y.regs.getXReg .X26).toBitVec = loc m0 4968 := by rw [hcsY .X26 rfl]; exact x26'
  have y29 : (y.regs.getXReg .X29).toBitVec = (BitVec.ofNat 64 lit% busScratchOff) := by rw [hcsY .X29 rfl]; exact x29'
  -- `b54`: the fingerprints' arguments.
  have hmF : Match (sideEnv m0 y) sFpPush y := match_side h hfy
    ⟨y25, y26.trans (read_ptr _).symm, trivial⟩
  have h54 : Host.addrOf (k+b53Offset+b53.length) = Host.addrOf (k+b54Offset) := by
    rw [Nat.add_assoc,b53_next]
  apply at_pc h54
  refine exec_then (b54_in_code.trans hp.1 (by simp [b54])) run_b54 (side_wf h hfy) hmF
    fun q hq qpc ↦ ?_
  obtain ⟨sp54, wr54, miss54, regs54, ww⟩ := cert54
  obtain ⟨qf,qs⟩ := side_block h hfy hmF hq sp54 (by decide) wr54
  have T3 := SideTrack.block h T2 hfy hq miss54 qs (by decide)
  have I := A.inputs.sideKeep T3.frame
  have S := A.scalars.sideKeep T3.frame
  have keep {o n : Nat} {lo hi : Nat} (hm : (lo, hi) ∈ sharedIv) (h1 : lo ≤ o) (h2 : o + n ≤ hi) :
      NativeRustcVm.Layout.Same m.dmem q.data.dmem (loc m0 o) n := T3.frame.sameIn hm h1 h2
  have in' := NativeRustcVm.Tables.EWsAt.of_same A.input
    (keep (lo := 6480) (hi := 6720) (o := 6576) (n := 72) (by decide) (by decide) (by decide))
    (by rw [Array.length_toList]; rfl)
  have ii' := NativeRustcVm.Layout.EWAt.of_same A.ii
    (keep (lo := 6480) (hi := 6720) (o := 6648) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have mi' := NativeRustcVm.Layout.EWAt.of_same A.mi
    (keep (lo := 6480) (hi := 6720) (o := 6672) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have bi' := NativeRustcVm.Layout.EWAt.of_same A.bi
    (keep (lo := 6480) (hi := 6720) (o := 6696) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have sh' := NativeRustcVm.Layout.EWAt.of_same A.valueAt
    (keep (lo := 6480) (hi := 6720) (o := 6552) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have p' : NativeRustcVm.EWAt q.data.dmem (loc m0 4968) (gpow 0) :=
    write_ew hq (r := 0) (b := base m0 7088) (size := 7088) (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) rfl (by decide)
      (ww.sub (by simp [oneWords, triple, fpArgs])) rfl rfl rfl
  have ic' : NativeRustcVm.EWAt q.data.dmem (loc m0 4992) (gpow 1) := by
    apply write_ew hq (r := 0) (b := base m0 7088) (size := 7088) (v0 := .reg .X0) (v1 := .lit 0) (v2 := .lit 0) rfl (by decide)
      (ww.sub (by simp [oneWords, triple, fpArgs]))
    · exact congrArg UInt64.toBitVec y0
    · rfl
    · rfl
  have mc' : NativeRustcVm.EWAt q.data.dmem (loc m0 5016) 1 :=
    write_ew hq (r := 0) (b := base m0 7088) (size := 7088) (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) rfl (by decide)
      (ww.sub (by simp [oneWords, triple, fpArgs])) rfl rfl rfl
  have bc' : NativeRustcVm.EWAt q.data.dmem (loc m0 5040) 1 :=
    write_ew hq (r := 0) (b := base m0 7088) (size := 7088) (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) rfl (by decide)
      (ww.sub (by simp [oneWords, triple, fpArgs])) rfl rfl rfl
  have FA := fp_ready hq qf (regs54.sub (fun p hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)))
    (ww.sub (by simp [oneWords,triple]))
  have F3 := forms_after_local h F2 qs
  have B3 := B2.keep (regsEq_block hq (by decide))
  refine fp_call h hfp qf qpc FA I S in' rfl ii' mi' bi' sh' p' ic' mc' bc' ?_
  intro d hfd fp sv hs2
  have B4 := B3.keep (regs_saved sv)
  have T4 := fp_track h qf T3 sv hs2
  have F4 := forms_after_local h F3 (NativeRustcVm.SameOutside.mono hs2 fun _ hx ↦ .inl
    (hx.elim (side_callee h qf le_fp) (fun hx ↦ Bus.frame_inRange hS.2.1 N_ge (loc_frame hS (by decide) hx))))
  -- `b55`: the push side's accumulation.
  have d27 : (d.regs.getXReg .X27).toBitVec = loc m0 6776 := by
    rw [sv.1 .X27 rfl]; exact reg_ptr (x := .X27) 6776 hq (regs54.get (by simp))
  have d28 : (d.regs.getXReg .X28).toBitVec = loc m0 2992 := by
    rw [sv.1 .X28 rfl]; exact reg_ptr (x := .X28) 2992 hq (regs54.get (by simp))
  have d29 : (d.regs.getXReg .X29).toBitVec = (BitVec.ofNat 64 lit% busScratchOff) := by
    rw [sv.1 .X29 rfl, reg_of hq (r := .X29) (r' := .X29) (regs54.get (by simp))]; exact y29
  have h55 : Host.addrOf (k+b54Offset+b54.length) = Host.addrOf (k+b55Offset) := by
    rw [Nat.add_assoc,b54_next]
  apply at_pc h55
  have he : Match (sideEnv m0 d) sAccPush d := match_side h hfd
    ⟨d27.trans (read_ptr _).symm, d28.trans (read_ptr _).symm, d29, trivial⟩
  refine exec_then (b55_in_code.trans hp.1 (by simp [b55])) run_b55 (side_wf h hfd) he fun st2 he' hpc2 ↦ ?_
  obtain ⟨s55, w55, r55, a55⟩ := cert55
  obtain ⟨hf3, hs3⟩ := side_block h hfd he he' s55 (by decide) w55
  have T5 := SideTrack.block h T4 hfd he' (by decide) hs3 (by decide)
  have hkeep := keepIv_block he' (side_wf h hfd) (sizes := [7088,lit% busBytes]) rfl (ivs := [(6776,6872)])
    (by decide) (by decide)
  have fp3 := NativeRustcVm.Tables.EWsAt.of_same fp
    (hkeep.sameIn (lo := 6776) (hi := 6872) (n := 96) (by decide) (by decide) (by decide))
    (by rw [Array.length_toList]; rfl)
  obtain ⟨rows, _, _, _, hbb⟩ := (pre_lay h).rows
  refine front_call h hacc hf3 hpc2 he' (i := 0) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (r55.sub (fun p hp ↦ List.mem_append_left _ (List.mem_append_left _ hp))) a55 B4
    (A.inputs.sideKeep T5.frame) fp3 rfl
    (A.inputs.sideKeep T5.frame).push (tables_size hbb (fwRows L) 0) (forms_after_local h F4 hs3) fits_forms0 ?_
  intro f hff opt form fit sv4 hs4
  change OptEWAt f.dmem (loc m0 6744) (some (acc0 L pub w beta pt tv mem value).2) at opt
  change FormsAt f.dmem m0.regs.X3.toBitVec (acc0 L pub w beta pt tv mem value).1 at form
  change FitsUpTo (acc0 L pub w beta pt tv mem value).1 1 at fit
  have B5 := (B4.keep (regsEq_block he' (by decide))).keep (regs_saved sv4)
  have T6 := acc_track h hf3 T5 (by decide) (by decide) sv4 hs4
  have f25 : (f.regs.getXReg .X25).toBitVec = loc m0 3376 := by
    rw [sv4.1 .X25 rfl]
    exact reg_ptr (x := .X25) 3376 he' (r55.get (by simp [accRegs,sideAtoms,sideRegs]))
  have f29 : (f.regs.getXReg .X29).toBitVec = loc m0 6776 := by
    rw [sv4.1 .X29 rfl]
    exact reg_ptr (x := .X29) 6776 he' (r55.get (by simp [accRegs,sideAtoms,sideRegs]))
  have f21 : f.regs.getXReg .X21 = gpowK (2 ^ L.logBytecode - 1) :=
    (sv4.1 .X21 rfl).trans ((reg_of he' (r' := .X21) (r55.get (by simp [accRegs,sideAtoms,sideRegs]))).trans
      ((sv.1 .X21 rfl).trans ((reg_of hq (r' := .X21) (regs54.get (by simp))).trans y21)))
  have f26 : (f.regs.getXReg .X26).toBitVec = loc m0 4968 := by
    rw [sv4.1 .X26 rfl, reg_of he' (r := .X26) (r' := .X26) (r55.get (by simp [accRegs,sideAtoms,sideRegs])),
      sv.1 .X26 rfl]
    exact reg_ptr (x := .X26) 4968 hq (by decide)
  have h56 : Host.addrOf (k+b55Offset+b55.length) = Host.addrOf (k+b56Offset) := by
    rw [Nat.add_assoc,b55_next]
  apply at_pc h56
  refine Fr.runBlock hS N_ge rfl hff (b56_in_code.trans hp.1 (by simp [b56])) run_b56
    rfl rfl (by decide) (by decide) fun g hfg hd hg hp56 ↦ ?_
  have test : (SBool.cmp .eq .W64 (.load 0 6744 8) (.lit 0)).eval
      (Env.ofMachine f [(base m0 7088,7088)]) = false := by
    have hl := Transcript.load_ofMachine (m := f) (rs := [(base m0 7088,7088)]) (vs := fun _ ↦ 0)
      (r := 0) (n := 7088) rfl opt.1
    change (low .W64 ((Env.ofMachine f [(base m0 7088,7088)]).load 0 6744 8) == 0#64) = false
    rw [hl]; rfl
  have hp57 := (pass_cond hp56 test).trans (by rw [Nat.add_assoc,b56_next])
  exact at_pc hp57 (pull_spec hp h hfp hacc hext hfg (hd ▸ T6) A.hr A.ts A.cl A.hbp A.hbv A.inputs
    A.scalars A.input A.ii A.mi A.bi A.valueAt (B5.keep (regsEq_block hg (by decide)))
    ((congrArg UInt64.toBitVec (reg_of hg (r' := .X25) (by decide))).trans f25)
    ((congrArg UInt64.toBitVec (reg_of hg (r' := .X29) (by decide))).trans f29)
    ((reg_of hg (r' := .X21) (by decide)).trans f21)
    ((congrArg UInt64.toBitVec (reg_of hg (r' := .X26) (by decide))).trans f26)
    (hd ▸ form) fit (hd ▸ opt))

end

end NativeRustcVmArm.Bus.VerifyBusBalance
