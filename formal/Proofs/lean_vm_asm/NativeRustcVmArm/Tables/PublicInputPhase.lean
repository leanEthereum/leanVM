module

public import Bridge.NativeRustcVmArm.Code.Vm.LayoutWPlacement.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import NativeRustcVmArm.Tables.PublicInputPhase.Limb1

/-! `public_input_phase` samples once, clears the point's tail, and appends three claims. -/

namespace NativeRustcVmArm.Tables.PublicInputPhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PublicInputPhase
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Layout (claimsBytes ClaimsWAt columnCountW)
open LeanVM.Protocol.Verifier (memory0)

set_option linter.concreteInstances false

private theorem tail_words {d : DataMem} {b : BitVec 64}
    (hz : NativeRustcVm.BytesAt d (b + 56#64) (List.replicate 720 (0 : UInt8))) :
    Bus.FrameWords d b ptTail := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have hj' := List.mem_range.mp hj
  change NativeRustcVm.BytesAt d (b + BitVec.ofNat 64 (56 + 8 * j)) (NativeRustcVm.wordBytes 0)
  rw [show NativeRustcVm.wordBytes 0 = List.replicate 8 (0 : UInt8) by native_decide]
  intro i hi
  rw [List.length_replicate] at hi
  rw [NativeRustcVm.addr_add_add, show 56 + 8 * j + i = 56 + (8 * j + i) by omega, ← NativeRustcVm.addr_add_add]
  have he := hz (8 * j + i) (by rw [List.length_replicate]; omega)
  simpa only [List.getElem_replicate] using he

public section

variable [Host] {k : Nat}

/-- The pinned `public_input_phase` samples one cubic element and appends the three digest claims. -/
theorem publicInputPhase_spec (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpl : ∀ L, Spec (Labels.label NativeRustcVmArm.Vm.LayoutWPlacement.entryLabel) (LayoutWPlacementPre L)
      (LayoutWPlacementPost L))
    (hmle : Spec (Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (hpush : ∀ cs, Spec (Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel) (PushClaimPre cs) (PushClaimPost cs))
    {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {pub : Vector UInt64 4} {cs : Array ColumnClaimW} :
    Spec (Labels.label NativeRustcVmArm.Vm.PublicInputPhase.entryLabel) (PublicInputPhasePre a s L pub cs)
      (PublicInputPhasePost a s L pub cs) := by
  intro m0 hpre
  rw [show Labels.label NativeRustcVmArm.Vm.PublicInputPhase.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label (j := entryOffset) entry_at]
  have hpre' := hpre
  obtain ⟨hS, hrc, hts, htok, hco, hcs, hLin, hL, hvc, -, -, -⟩ := hpre'
  have hN := hS.2.1
  have c : Sumcheck.Ctx m0 m0.regs.X0.toBitVec a N 896 := Bus.Gkr.ctx_of hS hrc hts htok le_N rfl
  have hwf := Bus.wf_env0 hS (F := 896) le_N
  have hm : Match (Bus.env0 m0 896) entryS m0 := Bus.match_entry hS le_N rfl
  -- Squeeze into the frame at offset 8.
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun st hm1 hpc ↦ ?_
  have hm1' : Match (Bus.env0 m0 896) (Bus.after b0 entryS) st.data := by
    rw [Bus.after_eq run_b0]; exact hm1
  obtain ⟨hsp0, hsl0, hmem0, hk0, hr0⟩ := ok_b0
  have hf0' : Fr m0 896 N slots keep (fun _ ↦ False) st.data :=
    Fr.ofPrologue hN le_N hm1' hwf hsp0 hsl0 slots_le hmem0 hk0
  have hf0 : Fr m0 896 N slots keep (fun q ↦ InRange m0.regs.X0.toBitVec tstateBytes q) st.data :=
    Bus.Fr.mono hf0' fun _ h ↦ h.elim
  have hts1 := tstate_fr hf0' hS htok (fun _ h ↦ h.elim) hts
  have e0 : st.data.regs.X0.toBitVec = base m0 896 + 8#64 := by
    rw [show st.data.regs.X0 = st.data.regs.getXReg .X0 from rfl,
      hm1'.regs .X0 _ (hr0 (.X0, .ptr 0 8) (by simp))]
    rfl
  have e1 : st.data.regs.X1.toBitVec = m0.regs.X0.toBitVec := hm1'.regs .X1 _ (hr0 (.X1, .reg .X0) (by simp))
  refine squeeze_call c hsq hf0 (fun _ hq ↦ c.not_rc_tstate hq) le_squeeze keep_callee
    (by native_decide) (by native_decide) (fun _ hq ↦ Bus.Gkr.tstate_not_frame c hq) (fun _ h ↦ h) hpc e0 e1 hts1
    fun m2 hf2 hts2 hch2 hsave2 _ ↦ ?_
  have hk2 := hf2.kept
  have hS2 := StackOk.rebase hS hk2
  have hf2' := Fr.rebase hf2
  have hnT := hts.footprint.1.2
  have hcs2 : ClaimsWAt m2.dmem m0.regs.X3.toBitVec cs :=
    NativeRustcVm.Tables.ClaimsWAt.of_same hcs (same_in hf2 hS hco.2.1 hco.2.2.2.2.1
      fun _ h ↦ Bus.not_inRange_of_apart hco.2.2.1 hco.2.1 hnT h)
  have hL2 : NativeRustcVm.Layout.LayoutWAt m2.dmem m0.regs.X1.toBitVec L :=
    NativeRustcVm.Tables.LayoutWAt.of_same hL (same_in hf2 hS hLin.1.2 hLin.2.1 fun _ h ↦
      Bus.not_inRange_of_apart (hLin.2.2 ⟨m0.regs.X0.toBitVec, tstateBytes⟩ (by simp)) hLin.1.2 hnT h)
  -- Zero the remaining 30 cubic coordinates.
  refine Bus.Gkr.Fr.runBlock hS2 le_N rfl hf2' (b1_in_code.trans hp.1 (by simp [b1])) run_b1
    rfl rfl (by native_decide) (by native_decide) fun st3 hf3 hd3 hm3 hpc3 ↦ ?_
  have e03 : st3.data.regs.X0.toBitVec = base m0 896 + 56#64 := by
    rw [show st3.data.regs.X0 = st3.data.regs.getXReg .X0 from rfl,
      hm3.regs .X0 (.ptr 0 56) rfl, eval_ptr0]; rfl
  have e23 : st3.data.regs.X2.toNat = 720 := by
    change (st3.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [Bus.Gkr.reg_lit hm3 (r := .X2) (n := 720) rfl]; rfl
  have e13 : st3.data.regs.X1.toUInt8 = 0 := by
    have e : st3.data.regs.getXReg .X1 = 0 := UInt64.toBitVec_inj.mp (Bus.Gkr.reg_lit hm3 (r := .X1) (n := 0) rfl)
    change (st3.data.regs.getXReg .X1).toUInt8 = 0
    rw [e]; rfl
  refine memset_call hms hS2 hf3 le_N keep_callee (by native_decide) (by native_decide) (fun _ h ↦ h.elim)
    hpc3 e03 e23 fun m4 hf4 hz4 hsave4 hs4 _ ↦ ?_
  have hpt4 : Bus.FrameWords m4.dmem (base m0 896) ptTail := tail_words (by rwa [e13] at hz4)
  have hch4 : NativeRustcVm.EWAt m4.dmem (base m0 896 + 8#64) s.sponge.squeeze.1 := by
    refine NativeRustcVm.BytesAt.of_sameOutside (by rw [hd3]; exact hch2) hs4 fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hi
    rw [NativeRustcVm.addr_add_add] at hq
    exact Bus.Gkr.not_loc (le_trans le_N hN) (by native_decide) (by omega) (.inl (by omega)) hq
  -- Get the memory placement's variable count, then take its maximum with one.
  refine Bus.Gkr.Fr.runBlock hS2 le_N rfl hf4 (b2_in_code.trans hp.1 (by simp [b2])) run_b2
    rfl rfl (by native_decide) (by native_decide) fun st5 hf5 hd5 hm5 hpc5 ↦ ?_
  have x05 : st5.data.regs.X0 = m0.regs.X1 := by
    change st5.data.regs.getXReg .X0 = _
    rw [Bus.Gkr.reg_of hm5 (r := .X0) (r' := .X20) rfl, hsave4 .X20 rfl,
      Bus.Gkr.reg_of hm3 (r := .X20) (r' := .X20) rfl, hsave2 .X20 rfl,
      Bus.Gkr.reg_of hm1' (hr0 (.X20, .reg .X1) (by simp))]
    rfl
  have x15 : st5.data.regs.X1.toNat = 0 := by
    change (st5.data.regs.getXReg .X1).toBitVec.toNat = _
    rw [Bus.Gkr.reg_lit hm5 (r := .X1) (n := 0) rfl]; rfl
  have hplace : LayoutWPlacementPre L st5.data := by
    refine ⟨?_, ?_, ?_⟩
    · rw [x15]; native_decide
    · rw [x05]
      exact NativeRustcVm.Tables.LayoutWAt.of_same hL2 (same_fr hf5 hS2 hLin.1.2 hLin.2.1)
    · rw [x05]
      exact Bus.Fr.readable hf5 ⟨fun i h ↦ hk2 _ (hLin.1.1 i h), hLin.1.2⟩
  refine Fr.leaf hf5 hN le_place keep_callee slots_le (fun _ h ↦ h.elim) (hpl L)
    (fun m m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ h ↦ h.elim, hq.2.2.2⟩) hpc5 hplace
    fun m6 hf6 hq6 hsave6 ↦ ?_
  have hd6 : m6.dmem = st5.data.dmem := by
    ext p v
    change (m6.dmem.get? p = some v) ↔ (st5.data.dmem.get? p = some v)
    rw [hq6.2.2.1 p (by simp)]
  have hvc' : vcOf L ≤ 31 := hvc
  have hv : (m6.regs.getXReg .X0).toNat = vcOf L := by
    change m6.regs.X0.toNat = _
    rw [hq6.1, x15]
    exact toNat_toUInt64 (lt_of_le_of_lt hvc' (by decide : 31 < 2 ^ 64))
  refine Bus.Gkr.Fr.runBlock hS2 le_N rfl hf6 (b3_in_code.trans hp.1 (by simp [b3])) run_b3
    rfl rfl (by native_decide) (by native_decide) fun st7 hf7 hd7 hm7 hpc7 ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, cmp_ult_lit _ _ (by decide : 31 < 2 ^ 64),
    cmp_eq_lit _ _ (by decide : 31 < 2 ^ 64), hv] at hpc7
  have hp7 : st7.pc = Host.addrOf (k + b4Offset) := by
    split at hpc7
    next h => simp at h; omega
    next _ => exact hpc7
  have x20 : (st7.data.regs.getXReg .X20).toNat = max (vcOf L) 1 := by
    change (st7.data.regs.getXReg .X20).toBitVec.toNat = _
    rw [hm7.regs .X20 _ (Bus.after_eq run_b3 ▸ ok_b3)]
    simp only [Sym.eval, SBool.eval, Env.ofMachine_regs, cmp_ult_lit _ _ (by decide : 1 < 2 ^ 64),
      cmp_eq_lit _ _ (by decide : 1 < 2 ^ 64), hv]
    split
    next h =>
      rw [show (m6.regs.getXReg .X0).toBitVec.toNat = vcOf L from hv]
      simp at h
      omega
    next h => simp at h ⊢; omega
  refine Bus.Gkr.at_pc hp7 (append_claims hp hpre hmle hpush ⟨Fr.rebase (m0 := reb m0 m2.dmem) hf7, ⟨?_, x20, ?_⟩,
    NativeRustcVm.Tables.ClaimsWAt.of_same hcs2 (same_fr hf7 hS2 hco.2.1 hco.2.2.2.2.1),
    tstate_fr hf7 hS2 htok (fun _ h ↦ h.elim) hts2, fun p h ↦ hf7.kept p (hk2 p h), ?_⟩
    (by rw [hd7, hd6, hd5]; exact hch4) (by rw [hd7, hd6, hd5]; exact hpt4))
  · rw [Bus.Gkr.reg_of hm7 (r := .X19) (r' := .X19) rfl, hsave6 .X19 rfl,
      Bus.Gkr.reg_of hm5 (r := .X19) (r' := .X19) rfl, hsave4 .X19 rfl,
      Bus.Gkr.reg_of hm3 (r := .X19) (r' := .X19) rfl, hsave2 .X19 rfl,
      Bus.Gkr.reg_of hm1' (hr0 (.X19, .reg .X3) (by simp))]
    rfl
  · rw [Bus.Gkr.reg_of hm7 (r := .X21) (r' := .X21) rfl, hsave6 .X21 rfl,
      Bus.Gkr.reg_of hm5 (r := .X21) (r' := .X21) rfl, hsave4 .X21 rfl,
      Bus.Gkr.reg_of hm3 (r := .X21) (r' := .X21) rfl, hsave2 .X21 rfl,
      Bus.Gkr.reg_of hm1' (hr0 (.X21, .reg .X2) (by simp))]
    rfl
  · exact NativeRustcVm.SameOutside.mono (NativeRustcVm.SameOutside.trans hf2.same hf7.same)
      fun _ hq ↦ hq.elim (fun h ↦ h.elim .inl (.inr ∘ .inl)) (fun h ↦ h.elim .inl False.elim)

end

end NativeRustcVmArm.Tables.PublicInputPhase
