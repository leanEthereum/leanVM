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
  x0 : m.regs.X0.toBitVec = loc m0 6784
  x1 : m.regs.X1.toBitVec = loc m0 3096
  x2 : m.regs.X2.toBitVec = loc m0 6584
  x3 : m.regs.X3.toBitVec = loc m0 6680
  x4 : m.regs.X4.toBitVec = loc m0 6704
  x5 : m.regs.X5.toBitVec = loc m0 6656
  x6 : m.regs.X6.toBitVec = loc m0 5072
  x7 : m.regs.X7.toBitVec = loc m0 5096
  arg : (stackArg m 0).toBitVec = loc m0 5120

end

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData}

theorem fp_ready {m m' : MachineData} {S : SState} (hm : Match (sideEnv m0 m) S m') (hf : Body m0 m')
    (hr : RegValues S fpRegs) (hw : WordValues S 0 [(0, .ptr 0 5120)]) : FpReady m0 m' := by
  refine ⟨reg_ptr (x := .X0) 6784 hm (hr.get (by simp [fpRegs])), reg_ptr (x := .X1) 3096 hm (hr.get (by simp [fpRegs])),
    reg_ptr (x := .X2) 6584 hm (hr.get (by simp [fpRegs])), reg_ptr (x := .X3) 6680 hm (hr.get (by simp [fpRegs])),
    reg_ptr (x := .X4) 6704 hm (hr.get (by simp [fpRegs])), reg_ptr (x := .X5) 6656 hm (hr.get (by simp [fpRegs])),
    reg_ptr (x := .X6) 5072 hm (hr.get (by simp [fpRegs])), reg_ptr (x := .X7) 5096 hm (hr.get (by simp [fpRegs])), ?_⟩
  rw [write_arg hm hf hw (by decide : (0, Sym.ptr 0 5120) ∈ [(0, Sym.ptr 0 5120)]) (by native_decide),
    UInt64.toBitVec_ofBitVec]
  exact read_ptr 5120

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

/-- The non-inlined fingerprint kernel consumes the already evaluated indices. -/
theorem fp_call (h : VerifyBusBalancePre a s0 L m0)
    (hfp : Spec (Labels.label NativeRustcVmArm.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop} (hf : Body m0 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.Fingerprints.entryLabel ∧ retOf st.data = next)
    (A : FpReady m0 st.data) {sp w pt tv mem : Array EW} {beta mi bi share pc mc bc mf bf : EW}
    (I : ClaimInputs m0 L sp w pt tv beta st.data.dmem) (S : ClaimScalars m0 mem mf bf st.data.dmem)
    (hmi : NativeRustcVm.EWAt st.data.dmem (loc m0 6680) mi)
    (hbi : NativeRustcVm.EWAt st.data.dmem (loc m0 6704) bi)
    (hshare : NativeRustcVm.EWAt st.data.dmem (loc m0 6656) share)
    (hpcV : NativeRustcVm.EWAt st.data.dmem (loc m0 5072) pc)
    (hmc : NativeRustcVm.EWAt st.data.dmem (loc m0 5096) mc)
    (hbc : NativeRustcVm.EWAt st.data.dmem (loc m0 5120) bc)
    (cont : ∀ m', Body m0 m' → NativeRustcVm.EWsAt m'.dmem (loc m0 6784)
        (fingerprintsAtIndices w mem mi bi share pc mc bc).toList →
      Saved st.data m' →
      SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data fingerprintsStack)
        fingerprintsStack q ∨ InRange (loc m0 6784) 72 q) →
      Eventually (step1 Host.exe) R ⟨m',next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have localIn : ∀ o n, o+n ≤ 7072 → InOk st.data (loc m0 o) n fingerprintsStack :=
    fun _ _ hle ↦ loc_inOk h hf le_fp hle
  have inEW : ∀ o n, o + 24*n ≤ 7072 → (6784+72 ≤ o ∨ o+24*n ≤ 6784) →
      EWsOk st.data (loc m0 o) n fingerprintsStack ∧ Apart (loc m0 6784) 72 (loc m0 o) (24*n) :=
    fun _ _ hle hap ↦ ⟨localIn _ _ hle, loc_apart' hS (by native_decide) hle hap⟩
  have hP : FingerprintsPre st.data := by
    unfold FingerprintsPre
    simp only [A.x0, A.x1, A.x2, A.x3, A.x4, A.x5, A.x6, A.x7, A.arg]
    refine ⟨hf.stackOk hS rfl le_fp, ?_, localIn 6784 72 (by native_decide), ?_⟩
    · rw [hf.sp, ← show loc m0 0 = base m0 7072 from Bus.add_zero' _]
      exact (localIn 0 8 (by native_decide)).1
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inEW 3096 6 (by native_decide) (by native_decide)
      · exact inEW 6584 3 (by native_decide) (by native_decide)
      · exact inEW 6680 1 (by native_decide) (by native_decide)
      · exact inEW 6704 1 (by native_decide) (by native_decide)
      · exact inEW 6656 1 (by native_decide) (by native_decide)
      · exact inEW 5072 1 (by native_decide) (by native_decide)
      · exact inEW 5096 1 (by native_decide) (by native_decide)
      · exact inEW 5120 1 (by native_decide) (by native_decide)
  refine Fr.callLocal (o := 6784) (n := 72) (X := InRange (loc m0 6784) 72)
    hf hS.2.1 le_fp keep_callee (slots_lo (by native_decide)) (by native_decide) (outs_not_frame h)
    (fun _ hx ↦ .inr hx) hfp hpc hP ?_ ?_
  · intro m' hq
    unfold FingerprintsPost Changes at hq
    rw [A.x0] at hq
    exact ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hx ↦ hx.elim .inr .inl, hq.2.2⟩
  · intro m' hf' hq _ hs
    unfold FingerprintsPost at hq
    simp only [A.x0, A.x1, A.x2, A.x3, A.x4, A.x5, A.x6, A.x7, A.arg] at hq
    have hm : (NativeRustcVm.ewsOf st.data.dmem (loc m0 6584) 3).toArray = mem := by
      have hh := NativeRustcVm.ewsOf_of_ewsAt S.memAt
      rw [Array.length_toList, S.mem_size] at hh
      rw [hh]
    have hf'out := hq.1
    rw [weights_prefix I.weights I.w_size (by decide : 3 ≤ 16),
      weights_prefix I.weights I.w_size (by decide : 6 ≤ 16), hm,
      NativeRustcVm.ewOf_of_ewAt hmi, NativeRustcVm.ewOf_of_ewAt hbi,
      NativeRustcVm.ewOf_of_ewAt hshare, NativeRustcVm.ewOf_of_ewAt hpcV,
      NativeRustcVm.ewOf_of_ewAt hmc, NativeRustcVm.ewOf_of_ewAt hbc] at hf'out
    exact cont m' hf' hf'out hq.2.2 hs

theorem fp_track (h : VerifyBusBalancePre a s0 L m0) {start : Mem 64} {m m' : MachineData}
    (hf : Body m0 m) (T : SideTrack m0 start m.dmem) (sv : Saved m m')
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m fingerprintsStack)
      fingerprintsStack q ∨ InRange (loc m0 6784) 72 q)) : SideTrack m0 start m'.dmem := by
  refine T.step (keepIv_call (pre_stack h) hf.sp le_fp hs (by native_decide) (not_iv (pre_stack h)
    (by native_decide) (by native_decide) (by native_decide))) sv.2.2 ?_
  exact NativeRustcVm.SameOutside.mono hs fun _ hx ↦ .inl (hx.elim (side_callee h hf le_fp)
    (fun hx ↦ Bus.frame_inRange (pre_stack h).2.1 N_ge (loc_frame (pre_stack h) (by native_decide) hx)))

/-- The common register/stack setup for the push and pull calls. -/
theorem front_call (h : VerifyBusBalancePre a s0 L m0)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    {m : MachineData} {st : MachineState} {next : Int64} {R : MachineState → Prop} (hf : Body m0 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel ∧ retOf st.data = next)
    {Sy : SState} (hm : Match (sideEnv m0 m) Sy st.data) {i ol : Nat} (hi : i < 2)
    {it : NativeRustcVm.Data.Item} (hit : it.bytes = (sideBlocks i).flatMap NativeRustcVm.Data.Block.bytes)
    (hol : ol + busLayoutBytes ≤ 6752) (hlen : (sideBlocks i).length = 56)
    (hr : RegValues Sy (accRegs i 6752 ol it 56))
    (hw : WordValues Sy 0 (accFrontSlots (3480+24*i))) {sp w pt tv fps : Array EW} {beta : EW}
    (B : SideRegs m0 m pt) (I : ClaimInputs m0 L sp w pt tv beta st.data.dmem)
    (fp : NativeRustcVm.EWsAt st.data.dmem (loc m0 6784) fps.toList) (hfps : fps.size = 3)
    {F : Array (Array FormW)} {SL : BusLayoutW} (hSL : BusLayoutWAt st.data.dmem (loc m0 ol) SL)
    (hSLs : SL.tables.size = (sideBlocks i).length)
    (hF : FormsAt st.data.dmem m0.regs.X2.toBitVec F) (hfit : FitsUpTo F i)
    (cont : ∀ m', Body m0 m' →
      OptEWAt m'.dmem (loc m0 6752) (some (accumulateSide F i (sideOf L i) SL fps w beta pt (tv.getD i 0)).2) →
      FormsAt m'.dmem m0.regs.X2.toBitVec (accumulateSide F i (sideOf L i) SL fps w beta pt (tv.getD i 0)).1 →
      FitsUpTo (accumulateSide F i (sideOf L i) SL fps w beta pt (tv.getD i 0)).1 (i+1) →
      Saved st.data m' → SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data accumulateSideStack)
        accumulateSideStack q ∨ AccWritten m0 6752 q) → Eventually (step1 Host.exe) R ⟨m',next⟩) :
    Eventually (step1 Host.exe) R st := by
  have A := acc_ready hm B hr (by omega) hlen.symm (by native_decide)
  have p0 : (stackArg st.data 0).toBitVec = loc m0 6784 := by
    rw [write_arg hm hf hw (o := 0) (v := .ptr 0 6784) (by simp [accFrontSlots,accSlots]) (by native_decide), UInt64.toBitVec_ofBitVec]
    exact read_ptr _
  have n0 : stackArg st.data 8 = 3 := write_arg hm hf hw (o := 8) (v := .lit 3) (by simp [accFrontSlots,accSlots]) (by native_decide)
  have p1 : (stackArg st.data 16).toBitVec = loc m0 3096 := by
    rw [write_arg hm hf hw (o := 16) (v := .ptr 0 3096) (by simp [accFrontSlots,accSlots]) (by native_decide), UInt64.toBitVec_ofBitVec]
    exact read_ptr _
  have n1 : stackArg st.data 24 = 16 := write_arg hm hf hw (o := 24) (v := .lit 16) (by simp [accFrontSlots,accSlots]) (by native_decide)
  have pb : (stackArg st.data 32).toBitVec = loc m0 6952 := by
    rw [write_arg hm hf hw (o := 32) (v := .ptr 0 6952) (by simp [accFrontSlots,accSlots]) (by native_decide), UInt64.toBitVec_ofBitVec]
    exact read_ptr _
  have pp : (stackArg st.data 40).toBitVec = loc m0 3560 := by
    rw [write_arg hm hf hw (o := 40) (v := .reg .X23) (by simp [accFrontSlots,accSlots]) (by native_decide)]
    exact B.point
  have np : (stackArg st.data 48).toNat = pt.size := by
    rw [write_arg hm hf hw (o := 48) (v := .reg .X21) (by simp [accFrontSlots,accSlots]) (by native_decide)]
    exact B.count
  have pr : (stackArg st.data 56).toBitVec = loc m0 (3480+24*i) := by
    rw [write_arg hm hf hw (o := 56) (v := .ptr 0 (3480+24*(i : Int))) (by simp [accFrontSlots,accSlots]) (by native_decide), UInt64.toBitVec_ofBitVec]
    exact (by
      rw [show (3480+24*(i : Int)) = ((3480+24*i : Nat) : Int) from by push_cast; rfl]
      exact read_ptr _)
  have hp := I.pt_size
  refine acc_call h hacc hf hpc A (by omega) hit (by native_decide) hol (by native_decide) hSL hSLs hF hfit
    (by omega) ?_ ?_ ?_ ?_ ?_ ?_ cont
  · intro _
    rw [p0,n0]
    exact acc_local h hf (by native_decide) (by native_decide) (.inr (by native_decide))
  · rw [p1,n1]
    exact acc_local h hf (by native_decide) (by native_decide) (.inl (by native_decide))
  · rw [pb]; exact acc_local h hf (by native_decide) (by native_decide) (.inr (by native_decide))
  · rw [pp,np]; exact acc_local h hf (by native_decide) (by omega) (.inl (by omega))
  · rw [pr]; exact acc_local h hf (by native_decide) (by omega) (.inl (by omega))
  · unfold accArgs
    rw [slice_of_ewsAt (p0 ▸ fp) (by rw [n0,hfps]; rfl),
      slice_of_ewsAt (p1 ▸ I.weights) (by rw [n1,I.w_size]; rfl), pb,
      NativeRustcVm.ewOf_of_ewAt I.betaAt, slice_of_ewsAt (pp ▸ I.pointAt) np, pr,
      NativeRustcVm.ewOf_of_ewAt (tv_at I (by omega : i < 3))]

end

end NativeRustcVmArm.Bus.VerifyBusBalance
