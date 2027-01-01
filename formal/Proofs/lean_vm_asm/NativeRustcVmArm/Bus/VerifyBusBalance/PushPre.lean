module

public import NativeRustcVmArm.Bus.VerifyBusBalance.Locs
public import Bridge.NativeRustcVmArm.Code.Vm.Fingerprints.Names

/-! The two framework sides use the same fingerprint and accumulator argument geometry. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

@[expose] public section

structure FpReady (m0 m : MachineData) : Prop where
  x0 : m.regs.X0.toBitVec = loc m0 6776
  x1 : m.regs.X1.toBitVec = loc m0 2992
  x2 : m.regs.X2.toBitVec = loc m0 6576
  x3 : m.regs.X3.toBitVec = loc m0 6648
  x4 : m.regs.X4.toBitVec = loc m0 6480
  x5 : m.regs.X5.toBitVec = loc m0 6672
  x6 : m.regs.X6.toBitVec = loc m0 6696
  x7 : m.regs.X7.toBitVec = loc m0 6552
  pc : (stackArg m 0).toBitVec = loc m0 4968
  ic : (stackArg m 8).toBitVec = loc m0 4992
  mc : (stackArg m 16).toBitVec = loc m0 5016
  bc : (stackArg m 24).toBitVec = loc m0 5040

end

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

theorem fp_ready {m m' : MachineData} {S : SState} (hm : Match (sideEnv m0 m) S m') (hf : Body m0 m')
    (hr : RegValues S fpRegs) (hw : WordValues S 0 fpArgs) : FpReady m0 m' := by
  have arg : ∀ o p : Nat, o + 8 ≤ 7088 → (o, Sym.ptr 0 (p : Int)) ∈ fpArgs →
      (stackArg m' o).toBitVec = loc m0 p := fun o p ho hv ↦ by
    rw [write_arg hm hf hw hv ho, UInt64.toBitVec_ofBitVec]
    exact read_ptr p
  exact ⟨reg_ptr (x := .X0) 6776 hm (hr.get (by simp [fpRegs])),
    reg_ptr (x := .X1) 2992 hm (hr.get (by simp [fpRegs])),
    reg_ptr (x := .X2) 6576 hm (hr.get (by simp [fpRegs])),
    reg_ptr (x := .X3) 6648 hm (hr.get (by simp [fpRegs])),
    reg_ptr (x := .X4) 6480 hm (hr.get (by simp [fpRegs])),
    reg_ptr (x := .X5) 6672 hm (hr.get (by simp [fpRegs])),
    reg_ptr (x := .X6) 6696 hm (hr.get (by simp [fpRegs])),
    reg_ptr (x := .X7) 6552 hm (hr.get (by simp [fpRegs])),
    arg 0 4968 (by decide) (by simp [fpArgs]), arg 8 4992 (by decide) (by simp [fpArgs]),
    arg 16 5016 (by decide) (by simp [fpArgs]), arg 24 5040 (by decide) (by simp [fpArgs])⟩

omit [Host] in
private theorem weights_prefix {d : Mem 64} {p : BitVec 64} {w : Array EW}
    (h : NativeRustcVm.EWsAt d p w.toList) (hw : w.size = 16) {n : Nat} (hn : n ≤ 16) :
    (NativeRustcVm.ewsOf d p n).toArray = w.extract 0 n := by
  have h1 := NativeRustcVm.ewsOf_of_ewsAt (NativeRustcVm.EWsAt.take h n)
  have he : (w.toList.take n).length = n := by simp [hw, Nat.min_eq_left hn]
  rw [he] at h1
  rw [h1]
  apply Array.ext'
  simp

/-- The non-inlined fingerprint kernel consumes the already evaluated indices and public input. -/
theorem fp_call (h : VerifyBusBalancePre a s0 L pub m0)
    (hfp : Spec (Labels.label NativeRustcVmArm.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop} (hf : Body m0 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.Fingerprints.entryLabel ∧ retOf st.data = next)
    (A : FpReady m0 st.data) {sp w pt tv mem input : Array EW} {beta ii mi bi share pc ic mc bc mf bf : EW}
    (I : ClaimInputs m0 L sp w pt tv beta st.data.dmem) (S : ClaimScalars m0 mem mf bf st.data.dmem)
    (hin : NativeRustcVm.EWsAt st.data.dmem (loc m0 6576) input.toList) (hins : input.size = 3)
    (hii : NativeRustcVm.EWAt st.data.dmem (loc m0 6648) ii)
    (hmi : NativeRustcVm.EWAt st.data.dmem (loc m0 6672) mi)
    (hbi : NativeRustcVm.EWAt st.data.dmem (loc m0 6696) bi)
    (hshare : NativeRustcVm.EWAt st.data.dmem (loc m0 6552) share)
    (hpcV : NativeRustcVm.EWAt st.data.dmem (loc m0 4968) pc)
    (hic : NativeRustcVm.EWAt st.data.dmem (loc m0 4992) ic)
    (hmc : NativeRustcVm.EWAt st.data.dmem (loc m0 5016) mc)
    (hbc : NativeRustcVm.EWAt st.data.dmem (loc m0 5040) bc)
    (cont : ∀ m', Body m0 m' → NativeRustcVm.EWsAt m'.dmem (loc m0 6776)
        (fingerprintsAtIndices w input mem ii mi bi share pc ic mc bc).toList →
      Saved st.data m' →
      SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data fingerprintsStack)
        fingerprintsStack q ∨ InRange (loc m0 6776) 96 q) →
      Eventually (step1 Host.exe) R ⟨m',next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have localIn : ∀ o n, o+n ≤ 7088 → InOk st.data (loc m0 o) n fingerprintsStack :=
    fun _ _ hle ↦ loc_inOk h hf le_fp hle
  have inEW : ∀ o n, o + 24*n ≤ 7088 → (6776+96 ≤ o ∨ o+24*n ≤ 6776) →
      EWsOk st.data (loc m0 o) n fingerprintsStack ∧ Apart (loc m0 6776) 96 (loc m0 o) (24*n) :=
    fun _ _ hle hap ↦ ⟨localIn _ _ hle, loc_apart' hS (by decide) hle hap⟩
  have hP : FingerprintsPre st.data := by
    unfold FingerprintsPre
    simp only [A.x0, A.x1, A.x2, A.x3, A.x4, A.x5, A.x6, A.x7, A.pc, A.ic, A.mc, A.bc]
    refine ⟨hf.stackOk hS rfl le_fp, ?_, localIn 6776 96 (by decide), ?_⟩
    · rw [hf.sp, ← show loc m0 0 = base m0 7088 from Bus.add_zero' _]
      exact (localIn 0 32 (by decide)).1
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inEW 2992 6 (by decide) (by decide)
      · exact inEW 6576 3 (by decide) (by decide)
      · exact inEW 6648 1 (by decide) (by decide)
      · exact inEW 6480 3 (by decide) (by decide)
      · exact inEW 6672 1 (by decide) (by decide)
      · exact inEW 6696 1 (by decide) (by decide)
      · exact inEW 6552 1 (by decide) (by decide)
      · exact inEW 4968 1 (by decide) (by decide)
      · exact inEW 4992 1 (by decide) (by decide)
      · exact inEW 5016 1 (by decide) (by decide)
      · exact inEW 5040 1 (by decide) (by decide)
  refine Fr.callLocal (o := 6776) (n := 96) (X := InRange (loc m0 6776) 96)
    hf hS.2.1 le_fp keep_callee (slots_lo (by decide)) (by decide) (outs_not_frame h)
    (fun _ hx ↦ .inr hx) hfp hpc hP ?_ ?_
  · intro m' hq
    unfold FingerprintsPost Changes at hq
    rw [A.x0] at hq
    exact ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hx ↦ hx.elim .inr .inl, hq.2.2⟩
  · intro m' hf' hq _ hs
    unfold FingerprintsPost at hq
    simp only [A.x0, A.x1, A.x2, A.x3, A.x4, A.x5, A.x6, A.x7, A.pc, A.ic, A.mc, A.bc] at hq
    have hm : (NativeRustcVm.ewsOf st.data.dmem (loc m0 6480) 3).toArray = mem := by
      have hh := NativeRustcVm.ewsOf_of_ewsAt S.memAt
      rw [Array.length_toList, S.mem_size] at hh
      rw [hh]
    have hi : (NativeRustcVm.ewsOf st.data.dmem (loc m0 6576) 3).toArray = input := by
      have hh := NativeRustcVm.ewsOf_of_ewsAt hin
      rw [Array.length_toList, hins] at hh
      rw [hh]
    have hf'out := hq.1
    rw [weights_prefix I.weights I.w_size (by decide : 3 ≤ 16),
      weights_prefix I.weights I.w_size (by decide : 6 ≤ 16), hm, hi,
      NativeRustcVm.ewOf_of_ewAt hii, NativeRustcVm.ewOf_of_ewAt hmi,
      NativeRustcVm.ewOf_of_ewAt hbi, NativeRustcVm.ewOf_of_ewAt hshare,
      NativeRustcVm.ewOf_of_ewAt hpcV, NativeRustcVm.ewOf_of_ewAt hic,
      NativeRustcVm.ewOf_of_ewAt hmc, NativeRustcVm.ewOf_of_ewAt hbc] at hf'out
    exact cont m' hf' hf'out hq.2.2 hs

theorem fp_track (h : VerifyBusBalancePre a s0 L pub m0) {start : Mem 64} {m m' : MachineData}
    (hf : Body m0 m) (T : SideTrack m0 start m.dmem) (sv : Saved m m')
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m fingerprintsStack)
      fingerprintsStack q ∨ InRange (loc m0 6776) 96 q)) : SideTrack m0 start m'.dmem := by
  refine T.step (keepIv_call (pre_stack h) hf.sp le_fp hs (by decide) (not_iv (pre_stack h)
    (by decide) (by decide) (by decide))) sv.2.2 ?_
  exact NativeRustcVm.SameOutside.mono hs fun _ hx ↦ .inl (hx.elim (side_callee h hf le_fp)
    (fun hx ↦ Bus.frame_inRange (pre_stack h).2.1 N_ge (loc_frame (pre_stack h) (by decide) hx)))

/-- The common register/stack setup for the push and pull calls. -/
theorem front_call (h : VerifyBusBalancePre a s0 L pub m0)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    {m : MachineData} {st : MachineState} {next : Int64} {R : MachineState → Prop} (hf : Body m0 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel ∧ retOf st.data = next)
    {Sy : SState} (hm : Match (sideEnv m0 m) Sy st.data) {i ol : Nat} (hi : i < 2)
    {it : NativeRustcVm.Data.Item} (hit : it.bytes = (sideBlocks i).flatMap NativeRustcVm.Data.Block.bytes)
    (hol : ol + busLayoutBytes ≤ 6744) (hlen : (sideBlocks i).length = lit% maxBlocks)
    (hr : RegValues Sy (accRegs i 6744 ol it 50))
    (hw : WordValues Sy 0 (accFrontSlots (3376+24*i))) {sp w pt tv fps : Array EW} {beta : EW}
    (B : SideRegs m0 m pt) (I : ClaimInputs m0 L sp w pt tv beta st.data.dmem)
    (fp : NativeRustcVm.EWsAt st.data.dmem (loc m0 6776) fps.toList) (hfps : fps.size = 4)
    {F : Array (Array FormW)} {SL : BusLayoutW} (hSL : BusLayoutWAt st.data.dmem (loc m0 ol) SL)
    (hSLs : SL.tables.size = (sideBlocks i).length)
    (hF : FormsAt st.data.dmem m0.regs.X3.toBitVec F) (hfit : FitsUpTo F i)
    (cont : ∀ m', Body m0 m' →
      OptEWAt m'.dmem (loc m0 6744) (some (accumulateSide F i (sideOf L i) SL fps w beta pt (tv.getD i 0)).2) →
      FormsAt m'.dmem m0.regs.X3.toBitVec (accumulateSide F i (sideOf L i) SL fps w beta pt (tv.getD i 0)).1 →
      FitsUpTo (accumulateSide F i (sideOf L i) SL fps w beta pt (tv.getD i 0)).1 (i+1) →
      Saved st.data m' → SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data accumulateSideStack)
        accumulateSideStack q ∨ AccWritten m0 6744 q) → Eventually (step1 Host.exe) R ⟨m',next⟩) :
    Eventually (step1 Host.exe) R st := by
  have A := acc_ready hm B hr (by omega) hlen.symm (by decide)
  have p0 : (stackArg st.data 0).toBitVec = loc m0 6776 := by
    rw [write_arg hm hf hw (o := 0) (v := .ptr 0 6776) (by simp [accFrontSlots,accSlots]) (by decide), UInt64.toBitVec_ofBitVec]
    exact read_ptr _
  have n0 : stackArg st.data 8 = 4 := write_arg hm hf hw (o := 8) (v := .lit 4) (by simp [accFrontSlots,accSlots]) (by decide)
  have p1 : (stackArg st.data 16).toBitVec = loc m0 2992 := by
    rw [write_arg hm hf hw (o := 16) (v := .ptr 0 2992) (by simp [accFrontSlots,accSlots]) (by decide), UInt64.toBitVec_ofBitVec]
    exact read_ptr _
  have n1 : stackArg st.data 24 = 16 := write_arg hm hf hw (o := 24) (v := .lit 16) (by simp [accFrontSlots,accSlots]) (by decide)
  have pb : (stackArg st.data 32).toBitVec = loc m0 6968 := by
    rw [write_arg hm hf hw (o := 32) (v := .ptr 0 6968) (by simp [accFrontSlots,accSlots]) (by decide), UInt64.toBitVec_ofBitVec]
    exact read_ptr _
  have pp : (stackArg st.data 40).toBitVec = loc m0 3456 := by
    rw [write_arg hm hf hw (o := 40) (v := .reg .X23) (by simp [accFrontSlots,accSlots]) (by decide)]
    exact B.point
  have np : (stackArg st.data 48).toNat = pt.size := by
    rw [write_arg hm hf hw (o := 48) (v := .reg .X22) (by simp [accFrontSlots,accSlots]) (by decide)]
    exact B.count
  have pr : (stackArg st.data 56).toBitVec = loc m0 (3376+24*i) := by
    rw [write_arg hm hf hw (o := 56) (v := .ptr 0 (3376+24*(i : Int))) (by simp [accFrontSlots,accSlots]) (by decide), UInt64.toBitVec_ofBitVec]
    exact (by
      rw [show (3376+24*(i : Int)) = ((3376+24*i : Nat) : Int) from by push_cast; rfl]
      exact read_ptr _)
  have hp := I.pt_size
  refine acc_call h hacc hf hpc A (by omega) hit (by decide) hol (by decide) hSL hSLs hF hfit
    (by omega) ?_ ?_ ?_ ?_ ?_ ?_ cont
  · intro _
    rw [p0,n0]
    exact acc_local h hf (by decide) (by decide) (.inr (by decide))
  · rw [p1,n1]
    exact acc_local h hf (by decide) (by decide) (.inl (by decide))
  · rw [pb]; exact acc_local h hf (by decide) (by decide) (.inr (by decide))
  · rw [pp,np]; exact acc_local h hf (by decide) (by omega) (.inl (by omega))
  · rw [pr]; exact acc_local h hf (by decide) (by omega) (.inl (by omega))
  · unfold accArgs
    rw [slice_of_ewsAt (p0 ▸ fp) (by rw [n0,hfps]; rfl),
      slice_of_ewsAt (p1 ▸ I.weights) (by rw [n1,I.w_size]; rfl), pb,
      NativeRustcVm.ewOf_of_ewAt I.betaAt, slice_of_ewsAt (pp ▸ I.pointAt) np, pr,
      NativeRustcVm.ewOf_of_ewAt (tv_at I (by omega : i < 3))]

end

end NativeRustcVmArm.Bus.VerifyBusBalance
