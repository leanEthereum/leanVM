module

public import NativeRustcVmArm.Code.Vm.EqKernel.Names
public import NativeRustcVmArm.KeccakGkr.FirstClaim.Keep
public import NativeVm.Math.Keccak.Facts

/-! `first_claim` blocks `b16`–`b18`: check the instance length and compute its four-coordinate kernel. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model LeanVM.Protocol.Verifier
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVm (Region)
open NativeRustcVm.KeccakGkr (weightsBytes)

@[expose] public section

/-- The frame, saved arguments, and completed bit weights shared by the final blocks. -/
structure ClaimCtx (m0 : MachineData) (outputWeights : Array EW) (st : MachineData) : Prop where
  body : Body m0 st
  args : Args m0 st
  weights : ElemsAt st.dmem (firstWeights m0) ((keccakOutputWeights outputWeights).getD · 0) 1600

/-- At `b19`, the kernel's entries are in the frame and its count is in X1. -/
structure MDone (m0 : MachineData) (inst outputWeights : Array EW) (st : MachineData) : Prop where
  ctx : ClaimCtx m0 outputWeights st
  x25 : st.regs.X25.toNat = inst.size - 4
  x1 : st.regs.X1.toNat = 16
  mu : NativeRustcVm.EWsAt st.dmem (fbA m0 + BitVec.ofNat 64 104)
    (eqKernel (inst.extract 0 4)).toList

end

public section

variable {inst segment outputWeights : Array EW} {m0 st st' : MachineData}

/-- Preservation through a block with unchanged data memory. -/
theorem ClaimCtx.of_dmem (hc : ClaimCtx m0 outputWeights st) (hb : Body m0 st')
    (hd : st'.dmem = st.dmem) : ClaimCtx m0 outputWeights st' :=
  ⟨hb, fun i hi ↦ hd ▸ hc.args i hi, hd ▸ hc.weights⟩

/-- Preserve the completed bit weights and arguments when only a local above the arguments and
callee stack bytes change. -/
theorem ClaimCtx.keep [Labels] (hc : ClaimCtx m0 outputWeights st)
    (hpre : FirstClaimPre inst segment outputWeights m0) (hb : Body m0 st') {n o k : Nat}
    (hn : 944 + n ≤ firstClaimStack) (hon : o + k ≤ 944) (ho : 96 ≤ o)
    {R : BitVec 64 → Prop} (hs : SameOutside st.dmem st'.dmem R)
    (hR : ∀ p, R p → InRange (fbA m0 + BitVec.ofNat 64 o) k p ∨
      InRange (stackBelow st n) n p) : ClaimCtx m0 outputWeights st' := by
  have hn' : n < 2 ^ 63 := by rw [stack_eq] at hn; omega
  exact ⟨hb, hc.args.keep hpre hc.body hn' hon (Or.inl ho) hs
    (fun p h ↦ (hR p h).elim (fun h ↦ Or.inr (Or.inr h)) Or.inl),
    ws_keep hpre hc.body (w := ⟨firstWeights m0, weightsBytes⟩) (by simp) hn hon
      (show 16 * 1600 ≤ weightsBytes by decide)
      hc.weights hs (fun p h ↦ (hR p h).symm)⟩

/-- The initial four coordinates yield sixteen instance weights. -/
theorem mu_size (hi : 4 ≤ inst.size) : (eqKernel (inst.extract 0 4)).size = 16 := by
  rw [NativeVm.Math.Keccak.eqKernel_size, Array.size_extract, Nat.min_eq_left hi]
  rfl

variable [NativeRustcArm.Host] {k : Nat}

/-- **`b16` to `b19`**: initialize the instance buffer and compute its kernel. -/
theorem mid (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b16Offset)) (hb : Body m0 s.data)
    (ha : Args m0 s.data)
    (hw : ElemsAt s.data.dmem (firstWeights m0) ((keccakOutputWeights outputWeights).getD · 0) 1600) :
    Eventually (step1 Host.exe)
      (fun s' ↦ s'.pc = Host.addrOf (k + b19Offset) ∧ MDone m0 inst outputWeights s'.data) s := by
  have hS := hpre.1
  have hws := wsOff hpre
  have hn : inst.size = m0.regs.X2.toNat := hpre.2.2.1
  have hn4 : 4 ≤ inst.size := hpre.2.2.2.1
  have hinst : NativeRustcVm.EWsAt m0.dmem m0.regs.X1.toBitVec inst.toList :=
    hpre.2.2.2.2.2.1
  have hir : ewsRegion m0.regs.X1.toBitVec inst.size ∈ rsOf m0 inst.size := by simp
  have hl64 := ha.load 6 (by show 6 < 10; decide)
  change (Env.ofMachine s.data [(fbA m0, 960)]).load 0 64 8 = m0.regs.X2.toBitVec at hl64
  have hlen : 4 ≤ m0.regs.X2.toBitVec.toNat := by
    change 4 ≤ m0.regs.X2.toNat
    rwa [← hn]
  have hlt : m0.regs.X2.toBitVec.ult 4#64 = false := by simpa [BitVec.ult] using hlen
  have hwf := body_wf hpre hb
  have hm := body_match hpre hb
  refine exec_at (b16_in_code.trans hp.1 (by simp [b16])) e16 hwf hpc hm fun s1 hm1 hpc1 ↦ ?_
  simp only [PcOk, b16_length, b16Length] at hpc1
  sym_simp at hpc1
  simp only [hl64, hlt, Bool.false_eq_true, ite_false] at hpc1
  have hfw := (frame_word_ok hpre).2
  have hb1 : Body m0 s1.data :=
    hb.write_local (lo := 848) hS (by decide) slots_le (by decide) hws hm hm1 hwf rfl all_slots
      (by decide) fun p hw' ↦ Or.inr (Written.inRange_le (r := 0) rfl hfw (by decide)
        (by decide +kernel) hw')
  have hc : ClaimCtx m0 outputWeights s.data := ⟨hb, ha, hw⟩
  have hc1 := hc.keep hpre hb1 (n := 0) (o := 96) (k := 264) (by decide) (by decide) (by decide)
    (hm1.sameOutside hwf) fun _ h ↦ Or.inl
      (Written.inRange_sub (r := 0) (lo := 96) (hi := 360) rfl hfw (by decide)
        (by decide +kernel) h)
  have h25 : s1.data.regs.X25.toNat = inst.size - 4 := by
    show (s1.data.regs.getXReg .X25).toBitVec.toNat = _
    rw [hm1.regs .X25 _ rfl]
    sym_simp
    rw [hl64, toNat_sub_ofNat hlen]
    show m0.regs.X2.toNat - 4 = _
    rw [hn]
  have hwf1 := body_wf hpre hb1
  have hm1' := body_match hpre hb1
  refine exec_at (b17_in_code.trans hp.1 (by simp [b17])) e17 hwf1 hpc1 hm1' fun s2 hm2 hpc2 ↦ ?_
  have hb2 := hb1.of_block hm1' hm2 hwf1 rfl all_slots (by decide)
  have hc2 := hc1.of_dmem hb2 (hm2.dmem_eq hwf1 rfl)
  have hx0 : s2.data.regs.X0.toBitVec = m0.regs.X1.toBitVec :=
    (hm2.regs .X0 _ rfl).trans (hc1.args.load 5 (by show 5 < 10; decide))
  have hx1 : s2.data.regs.X1.toNat = 4 := by
    show (s2.data.regs.getXReg .X1).toBitVec.toNat = _
    rw [hm2.regs .X1 _ rfl]; rfl
  have hx2 : s2.data.regs.X2.toBitVec = fbA m0 + BitVec.ofNat 64 104 := hm2.regs .X2 _ rfl
  have hx3 : s2.data.regs.X3.toNat = 16 := by
    show (s2.data.regs.getXReg .X3).toBitVec.toNat = _
    rw [hm2.regs .X3 _ rfl]; rfl
  obtain ⟨hi, hsi, hvi⟩ := arg_sub hpre hb2 hir hinst (o := 0) (l := 4) (by omega)
    (n := eqKernelStack) (by decide)
  rw [Nat.mul_zero, NativeRustcVm.addr_add_zero] at hi hsi hvi
  have hslice : slice s2.data s2.data.regs.X0 s2.data.regs.X1 = inst.extract 0 4 := by
    unfold slice
    rw [hx0, hx1, hvi]
    apply Array.toList_inj.mp
    simp [Array.toList_extract, List.extract]
  refine call_then hpc2 heq ⟨hb2.stackOk hS (by decide) (by decide), by rw [hx1]; decide,
    ⟨by rw [hx0, hx1]; exact hi, by rw [hx0, hx1]; exact hsi⟩,
    ⟨by rw [hx2, hx3]; exact local_readable hpre hb2 (by decide),
      by rw [hx2, hx3]; exact local_offStack hpre hb2 (by decide) (by decide)⟩,
    by
      rw [hx0, hx1, hx2, hx3]
      have hap := arg_local_apart' hpre hir (o := 0) (o' := 104) (n' := 256)
        (by show 0 + 16 * 4 ≤ 16 * inst.size; omega) (by decide)
      rwa [NativeRustcVm.addr_add_zero] at hap⟩
      fun s3 hpc3 hpost3 ↦ ?_
  obtain ⟨hpost, hch, hsv⟩ := hpost3
  rw [hx1, hx3, ite_eq_left (by decide), hx2, hslice] at hpost
  obtain ⟨hret, hcount, hmu⟩ := hpost
  rw [hx2, hx3] at hch
  have hb3 : Body m0 s3.data :=
    hb2.call_local (n := eqKernelStack) (lo := 848) hS (by decide) slots_le (by decide) hws hch
      (fun _ h ↦ h.elim (fun h ↦ Or.inr (Or.inr (inRange_mono h (by decide)))) Or.inl) hsv
  have hc3 := hc2.keep hpre hb3 (n := eqKernelStack) (o := 104) (k := 256) (by decide) (by decide)
    (by decide) hch fun _ h ↦ h
  have hret' : (s3.data.regs.getXReg .X0).toBitVec = 1#64 := congrArg UInt64.toBitVec hret
  refine exec_at (b18_in_code.trans hp.1 (by simp [b18])) e18 (Env.wf_nil _) hpc3 (match_nil _)
    fun s4 hm4 hpc4 ↦ ?_
  simp only [PcOk, b18_length, b18Length] at hpc4
  sym_simp at hpc4
  simp only [Env.ofMachine_regs, hret'] at hpc4
  rw [ite_eq_right (by decide)] at hpc4
  have hb4 := hb3.of_block (match_nil _) hm4 (Env.wf_nil _) rfl all_slots (by decide)
  have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq (Env.wf_nil _) rfl
  have hk2 := KeccakGkr.Match.regs_keep hm1' hm2 [.X25] (by decide)
  have hk4 := KeccakGkr.Match.regs_keep (match_nil _) hm4 [.X1, .X25] (by decide)
  refine .done _ ⟨hpc4, hc3.of_dmem hb4 hd4, ?_, ?_, hd4 ▸ hmu⟩
  · show (s4.data.regs.getXReg .X25).toNat = _
    rw [hk4 .X25 (by simp), hsv.1 .X25 rfl, hk2 .X25 (by simp)]
    exact h25
  · show (s4.data.regs.getXReg .X1).toNat = _
    rw [hk4 .X1 (by simp)]
    exact hcount

end

end NativeRustcVmArm.KeccakGkr.FirstClaim
