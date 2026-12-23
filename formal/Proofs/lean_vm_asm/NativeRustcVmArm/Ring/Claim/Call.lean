module

public import Bridge.NativeRustcVmArm.Code.Vm.RingWeight.Names
public import NativeRustcVmArm.Ring.Claim.Basic

/-!
# `ring_claim_weight`: `ring_weight`

From `Mid1` (after `eq_eval_fn`), `b1` keeps the equality weight at SP and computes
`ring_weight(r, x.get(..vc).unwrap_or(x), coefficients)` at byte `24` of the frame (`Mid2`).
-/

namespace NativeRustcVmArm.Ring.Claim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.RingClaimWeight NativeRustcVmArm.Whir NativeRustcVm.Ring

set_option linter.concreteInstances false

@[expose] public section

/-- `ring_weight(r, x.get(..vc).unwrap_or(x), coefficients)`. -/
def wOf (m0 : MachineData) : EW :=
  ringWeight (slice m0 m0.regs.X3 m0.regs.X4) ((xOf m0).extract 0 m0.regs.X1.toNat)
    (arr m0 m0.regs.X5 coeffCount)

/-- The two weights in the frame and the output pointer in X19. -/
structure Mid2 (m0 m : MachineData) : Prop where
  fr : CFr m0 m
  x19 : m.regs.getXReg .X19 = m0.regs.X0
  eqv : NativeRustcVm.EWAt m.dmem (fb m0) (eqOf m0)
  w : OptEWAt m.dmem (fb m0 + BitVec.ofNat 64 24) (some (wOf m0))

end

public section

variable {m0 : MachineData} [Host] {k : Nat}

/-- **`ring_weight`** (`b1`). -/
theorem stepWeight (hp : Placed code k) (h : RingClaimWeightPre m0)
    (hrw : Spec (Labels.label NativeRustcVmArm.Vm.RingWeight.entryLabel) RingWeightPre RingWeightPost)
    {R : MachineState → Prop} {m1 : MachineData} (hM : Mid1 m0 m1)
    (cont : ∀ m2, Mid2 m0 m2 → Eventually (step1 Host.exe) R ⟨m2, Host.addrOf (k + NativeRustcVmArm.Vm.RingClaimWeight.b2Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m1, Host.addrOf (k + NativeRustcVmArm.Vm.RingClaimWeight.b1Offset)⟩ := by
  have hwf := envM_wf h hM.fr
  have hm := matchM h hM.fr
  have hf : Readable m0 (fb m0) 144 := ⟨frame_mapped h.1 (by native_decide), fbw h⟩
  refine exec_then (hb b1_in_code (by simp [b1]) hp) run_b1 hwf hm fun st hm2 hpc ↦ ?_
  have hfr2 : CFr m0 st.data :=
    hM.fr.ofBlock hm hm2 hwf rfl rfl rfl fun r hr ↦
      ⟨.reg r, keep_regs rfl rfl rfl rfl rfl hr, keep_regs rfl rfl rfl rfl rfl hr⟩
  have e0 : st.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 24 := by
    change (st.data.regs.getXReg .X0).toBitVec = _
    rw [hm2.regs .X0 (.ptr 0 24) rfl]
    simp [Sym.eval]
  have e1 : st.data.regs.X1 = m0.regs.X3 :=
    reg_of hm2 (r := .X1) (v := .reg .X23) rfl (by simp [Sym.eval, hM.x23])
  have e2 : st.data.regs.X2 = m0.regs.X4 :=
    reg_of hm2 (r := .X2) (v := .reg .X22) rfl (by simp [Sym.eval, hM.x22])
  have e3 : st.data.regs.X3 = m0.regs.X6 :=
    reg_of hm2 (r := .X3) (v := .reg .X20) rfl (by simp [Sym.eval, hM.x20])
  have e4 : st.data.regs.X4.toNat = min m0.regs.X1.toNat m0.regs.X7.toNat := by
    rw [show st.data.regs.X4 = st.data.regs.getXReg .X4 from rfl,
      reg_of hm2 (r := .X4) (v := .reg .X24) rfl rfl]
    exact hM.x24
  have e5 : st.data.regs.X5 = m0.regs.X5 :=
    reg_of hm2 (r := .X5) (v := .reg .X21) rfl (by simp [Sym.eval, hM.x21])
  have hr := h.2.2.2.1
  have hc := h.2.2.2.2.1
  have hx := h.2.2.2.2.2.1
  have hpre : RingWeightPre st.data := by
    unfold RingWeightPre SliceOk ArrOk OptOutOk
    rw [e0, e1, e2, e3, e4, e5]
    refine ⟨hfr2.stackOk h.1 (by native_decide) (by native_decide), h.2.1,
      ⟨readable_of hfr2 hr.1, hfr2.apart (hN h) hr.2 (by native_decide)⟩,
      ⟨Readable.mono (readable_of hfr2 hx.1) (by omega), ?_⟩,
      ⟨readable_of hfr2 hc.1, hfr2.apart (hN h) hc.2 (by native_decide)⟩,
      Readable.sub (readable_of hfr2 hf) (by native_decide),
      apart_callee h hfr2 (by native_decide) (by native_decide)⟩
    have := hfr2.apart (hN h) hx.2 (N' := ringWeightStack) (by native_decide)
    unfold OffStack Apart at *
    omega
  refine Fr.leafIn hfr2 (hN h) (N' := ringWeightStack) (lo := 24) (n := 32) (by native_decide)
    (by native_decide) keep_cs (by native_decide) (fun _ h ↦ h.elim) hrw hpc hpre
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun q hq ↦ hq.elim
      (fun hq ↦ .inr (.inl (e0 ▸ hq))) .inl, hq.2.2⟩)
    fun m2 hfr3 hq hcs ↦ ?_
  rw [show k + NativeRustcVmArm.Vm.RingClaimWeight.b1Offset + b1.length = k + NativeRustcVmArm.Vm.RingClaimWeight.b2Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.RingClaimWeight.b1_next]]
  refine cont m2 ⟨hfr3, ?_, ?_, ?_⟩
  · rw [hcs .X19 rfl, ← hM.x19]
    exact reg_of hm2 (v := .reg .X19) rfl rfl
  · have hs := hq.2.1
    rw [e0] at hs
    have hd : st.data.dmem = m1.dmem := hm2.dmem_eq hwf rfl
    have he : NativeRustcVm.EWAt st.data.dmem (fb m0) (eqOf m0) := hd.symm ▸ hM.eqv
    refine NativeRustcVm.BytesAt.of_sameOutside he hs fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hi
    have hfb := fbN h
    have hN0 : 144 + ringWeightStack ≤ m0.regs.SP.toNat := hN h
    have hsb := stackBelow_eq hfr2.sp (N' := ringWeightStack) hN0
    have hsbN : (stackBelow st.data ringWeightStack).toNat = m0.regs.SP.toNat - 1824 := by
      rw [hsb, base_toNat hN0]
      rfl
    have hnf := fbw h
    have hN' := hN h
    rw [stack_eq] at hN'
    have hiN : (fb m0 + BitVec.ofNat 64 i).toNat = (fb m0).toNat + i :=
      NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hnf; omega)
    rcases hq with hq | hq
    · have h24 : (fb m0 + BitVec.ofNat 64 24).toNat = (fb m0).toNat + 24 :=
        NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hnf; omega)
      have hn : NoWrap (fb m0 + BitVec.ofNat 64 24) 32 := by unfold NoWrap at *; omega
      rw [Sym.inRange_iff hn, hiN, h24] at hq
      omega
    · have hns : NoWrap (stackBelow st.data ringWeightStack) ringWeightStack :=
        base_noWrap (m0 := st.data) hpre.1.2.1
      rw [Sym.inRange_iff hns, hsbN, hiN, hfb] at hq
      have : ringWeightStack = 1680 := rfl
      omega
  · have harr : arr st.data m0.regs.X5 coeffCount = arr m0 m0.regs.X5 coeffCount := by
      unfold arr
      rw [NativeRustcVm.ewsOf_congr fun j hj ↦ same_of h hfr2 hc.2 hc.1.2 hj]
    have hw := hq.1
    rw [e0, e1, e2, e5, harr, slice_same h hfr2 hr, e3, slice_low e4,
      slice_same h hfr2 hx] at hw
    exact hw

end

end NativeRustcVmArm.Ring.Claim
