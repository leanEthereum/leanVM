module

public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import NativeRustcVmArm.Whir.FinalLevel.Rotate

/-! After sumcheck the original point is already in the workspace. Save the claim in the
callee-saved registers, clear the rotation buffer, then run the rotation, weights and verdict. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVm (EWAt EWsAt WordAt)

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : LeanVM.Parameters.Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {m0 : MachineData} {k : Nat}

private theorem prepare (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hmemset : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {st : MachineState} {folded tail : Array EW} {claim : EW} {s5 : TState}
    (hpc : st.pc = Host.addrOf (k + b22Offset)) (h : AfterSum m0 st.data w folded tail claim)
    (hts : TStateAt st.data.dmem (tA m0) a s5)
    (cont : ∀ u : MachineState, u.pc = Host.addrOf (k + b24Offset) → RotData a m0 u.data w folded tail claim s5 →
      u.data.regs.X2.toNat = (w.alphas ++ tail).size - m0.regs.X6.toNat →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) u) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  refine c.fblock hp b22_in_code (by simp [b22]) run_b22 rfl rfl hpc h.fr fun u hu hpu hfu hdu hku ↦ ?_
  have hl : EWAt st.data.dmem (loc m0 1360) claim := by rw [← loc_off m0 1352 8]; exact h.opt.2
  obtain ⟨l0, l1, l2⟩ := frame_load_ew (rs := []) hl
  have x28 : u.data.regs.X28 = claim.c0 := reg_of hu (r := .X28) (v := .load 0 1360 8) rfl l0
  have x27 : u.data.regs.X27 = claim.c1 := reg_of hu (r := .X27) (v := .load 0 1368 8) rfl l1
  have x25 : u.data.regs.X25 = claim.c2 := reg_of hu (r := .X25) (v := .load 0 1376 8) rfl l2
  have x24 : u.data.regs.X24.toBitVec = loc m0 1360 := by
    rw [show u.data.regs.X24.toBitVec = _ from hu.regs .X24 (.bin .add .W64 (.reg .X24) (.lit 8)) rfl]
    sym_simp
    rw [show (fenv m0 st.data []).regs .X24 = _ from h.x24]
    exact loc_off m0 1352 8
  have x0 : u.data.regs.X0.toBitVec = loc m0 1360 := by
    rw [show u.data.regs.X0.toBitVec = _ from hu.regs .X0 (.bin .add .W64 (.reg .X24) (.lit 8)) rfl]
    sym_simp
    rw [show (fenv m0 st.data []).regs .X24 = _ from h.x24]
    exact loc_off m0 1352 8
  have x2 : u.data.regs.X2.toNat = 720 := congrArg BitVec.toNat (hu.regs .X2 (.lit 720) rfl)
  have hpre : MemsetPre u.data := by
    unfold MemsetPre
    rw [x0, x2]
    exact (c.locIn hfu (N' := 0) (by native_decide) (by native_decide)).1
  have hap : PcOk (fenv m0 st.data []) (.call NativeRustcVmArm.Vm.Memset.entryLabel)
      (Host.addrOf (k + b23Offset)) u := by simpa only [← b22_next, ← Nat.add_assoc] using hpu
  have du : RotData a m0 u.data w folded tail claim s5 := by
    refine ⟨hfu, (hku .X19 rfl).trans h.x19, (congrArg UInt64.toNat (hku .X20 rfl)).trans h.x20,
      (congrArg UInt64.toBitVec (hku .X21 rfl)).trans (congrArg UInt64.toBitVec h.x21),
      (congrArg UInt64.toNat (hku .X22 rfl)).trans (congrArg UInt64.toNat h.x22), ?_, x24, x25, ?_, x27, x28,
      (congrArg UInt64.toBitVec (hku .X29 rfl)).trans h.x29, h.size, h.tail_size, hdu ▸ h.fold,
      hdu ▸ h.point, hdu ▸ h.point_ptr, hdu ▸ hts⟩
    · exact (congrArg UInt64.toBitVec (hku .X23 rfl)).trans (h.x23.trans (NativeRustcVm.addr_add_add _ _ _).symm)
    · rw [Array.size_append, h.tail_size]
      exact (congrArg UInt64.toNat (hku .X26 rfl)).trans h.x26
  have hs : ∀ m', MemsetPost u.data m' → SameOutside u.data.dmem m'.dmem (InRange (loc m0 1360) 720) := by
    intro m' hm'
    have h' := hm'.2.2.1
    rwa [x0, x2] at h'
  refine c.call hfu (N' := 0) (lo := 1360) (n := 720) (by native_decide) (by native_decide) hmemset hap hpre
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono (hs m' hq) fun _ hh ↦ .inr (.inl hh), hq.2.2.2⟩)
    fun m hfm hq _ ↦ ?_
  have dm := du.call c hfm (N := 0) (by native_decide) (by native_decide) (by native_decide)
    (NativeRustcVm.SameOutside.mono (hs m hq) fun _ hh ↦ .inr hh) hq.2.2.2
  refine c.fblock hp b23_in_code (by simp [b23]) run_b23 rfl rfl rfl hfm fun v hv hpv hfv hdv hkv ↦ ?_
  have hh : m0.regs.X6.toNat ≤ (w.alphas ++ tail).size := by rw [Array.size_append, dm.tail_size]; exact c.lane
  have hcmp : ((fenv m0 m []).regs .X26).ult ((fenv m0 m []).regs .X22) = false := by
    rw [bv_ult_toNat, show ((fenv m0 m []).regs .X26).toNat = _ from dm.x26,
      show ((fenv m0 m []).regs .X22).toNat = _ from dm.x22]
    exact decide_eq_false (by omega)
  simp only [PcOk] at hpv
  sym_simp at hpv
  rw [hcmp] at hpv
  simp only [Bool.false_eq_true, ↓reduceIte] at hpv
  refine cont v (hpv.trans (by rw [Nat.add_assoc, b23_next]))
    (dm.regs hfv hdv (fun r hr ↦ hkv r (kept_of (by native_decide) r hr))) ?_
  rw [← UInt64.toNat_toBitVec, show v.data.regs.X2.toBitVec = _ from
    hv.regs .X2 (.bin .sub .W64 (.reg .X26) (.reg .X22)) rfl]
  sym_simp
  rw [BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def]
    change m.regs.X22.toNat ≤ m.regs.X26.toNat
    rwa [dm.x22, dm.x26]),
    show ((fenv m0 m []).regs .X26).toNat = _ from dm.x26,
    show ((fenv m0 m []).regs .X22).toNat = _ from dm.x22]

/-- The suffix from the successful plain sumcheck to the actual return instruction. -/
theorem point (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hmemset : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hbw : ∀ ba' b', Spec (Labels.label NativeRustcVmArm.Vm.BasisWEval.entryLabel) (BasisWEvalPre ba' b') (BasisWEvalPost b'))
    (hge : ∀ g, Spec (Labels.label NativeRustcVmArm.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g))
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hmle : Spec (Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    {st : MachineState} {folded tail : Array EW} {claim : EW} {s5 : TState}
    (hpc : st.pc = Host.addrOf (k + b22Offset)) (h : AfterSum m0 st.data w folded tail claim)
    (hts : TStateAt st.data.dmem (tA m0) a s5)
    (hrun : runF s0 level b w m0 = (C6 m0.regs.X6.toNat b w folded (tail, claim)).run s5) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st :=
  prepare hp c hmemset hpc h hts fun _ hp' hd hdiff ↦
    rotate hp c hext hbw hp' hd hdiff fun _ hp' hf h29 h26 hw ↦
      glued hp c hge hp' hf h29 h26 hw fun _ hp' hf h0 h1 h2 ↦
        finish hp c hmul hmle hp' hf h0 h1 h2 hrun

end
end NativeRustcVmArm.Whir.FinalLevel
