module

public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import NativeRustcVmArm.KeccakGkr.FirstClaim.Keep

/-! Initialize the local instance buffer and compute its four-coordinate kernel. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVm (Region)
open NativeRustcVm.KeccakGkr (weightsBytes)

@[expose] public section

/-- The state shared by the final blocks: the frame, arguments, and completed bit weights. -/
structure ClaimCtx (m0 : MachineData) (output : Array EW) (st : MachineData) : Prop where
  body : Body m0 st
  args : Args m0 st
  weights : ElemsAt st.dmem (firstWeights m0) ((keccakOutputWeights output).getD · 0) 1600

/-- At `b24`, the instance kernel is in the frame and its count is in X1. -/
structure MDone (m0 : MachineData) (inst output : Array EW) (st : MachineData) : Prop where
  ctx : ClaimCtx m0 output st
  x24 : st.regs.X24.toNat = inst.size - 4
  x1 : st.regs.X1.toNat = 16
  mu : NativeRustcVm.EWsAt st.dmem (fbA m0 + BitVec.ofNat 64 112)
    (eqKernel (inst.extract 0 4)).toList

end

public section

variable {inst segment output : Array EW} {m0 st st' : MachineData}

/-- Preservation through a block with unchanged data memory. -/
theorem ClaimCtx.of_dmem (hc : ClaimCtx m0 output st) (hb : Body m0 st')
    (hd : st'.dmem = st.dmem) : ClaimCtx m0 output st' :=
  ⟨hb, fun p hp => hd.symm ▸ hc.args p hp, hd.symm ▸ hc.weights⟩

/-- Preserve arguments and bit weights across writes above the argument slots and below SP. -/
theorem ClaimCtx.keep [Labels] (hc : ClaimCtx m0 output st)
    (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st') {n o k : Nat}
    (hn : 1344 + n ≤ firstClaimStack) (hon : o + k ≤ 1344) (ho : 80 ≤ o)
    {R : BitVec 64 → Prop} (hs : SameOutside st.dmem st'.dmem R)
    (hR : ∀ p, R p → InRange (fbA m0 + BitVec.ofNat 64 o) k p ∨
      InRange (stackBelow st n) n p) : ClaimCtx m0 output st' := by
  have hn' : n < 2 ^ 63 := by rw [stack_eq] at hn; omega
  have hargs : ∀ p ∈ argSlots, p.1 + 8 ≤ 80 := by native_decide
  exact ⟨hb, hc.args.keep hpre hc.body hn' hon (fun p hp => Or.inl (Nat.le_trans (hargs p hp) ho)) hs
    (fun p h => (hR p h).elim (fun h => Or.inr (Or.inr h)) Or.inl),
    ws_keep hpre hc.body (w := ⟨firstWeights m0, weightsBytes⟩) (by simp) hn hon
      (by decide : 24 * 1600 ≤ weightsBytes) hc.weights hs (fun p h => (hR p h).symm)⟩

/-- A call overwriting one of the local ranges above the arguments and below the saved registers. -/
theorem ClaimCtx.local_call [Labels] (hc : ClaimCtx m0 output st)
    (hpre : FirstClaimPre inst segment output m0) {n o k : Nat}
    (hn : 1344 + n ≤ firstClaimStack) (hok : o + k ≤ 1248) (ho : 80 ≤ o)
    {R : BitVec 64 → Prop} (hs : SameOutside st.dmem st'.dmem R)
    (hR : ∀ p, R p → InRange (fbA m0 + BitVec.ofNat 64 o) k p ∨ InRange (stackBelow st n) n p)
    (hsv : Saved st st') : ClaimCtx m0 output st' := by
  have hb := hc.body.call_local (n := n) (lo := 1248) hpre.1 hn slots_le (by native_decide) (wsOff hpre) hs
    (fun p h => (hR p h).elim (fun h => Or.inr (Or.inr (Arrays.inRange_mono h hok))) Or.inl) hsv
  exact hc.keep hpre hb hn (by omega) ho hs hR

/-- The initial four coordinates yield sixteen instance weights. -/
theorem mu_size (hi : 4 ≤ inst.size) : (eqKernel (inst.extract 0 4)).size = 16 := by
  rw [NativeVm.Math.Keccak.eqKernel_size, Array.size_extract, Nat.min_eq_left hi]
  rfl

/-- A successful call's bit test falls through. -/
theorem some_pc [Host] {e : Env} {L : Label} {n : Int64} {s : MachineState}
    (h0 : e.regs .X0 = 1#64) (hp : PcOk e (.cond (.not (.bit .W32 (.reg .X0) 0)) L) n s) :
    s.pc = n := by
  simp only [PcOk, SBool.eval, Sym.eval, h0] at hp
  rw [show (!BitVec.getLsbD (low .W32 1#64) 0) = false from by native_decide] at hp
  exact hp

variable [Host] {k : Nat}

/-- **`b20`–`b23`**: initialize the instance buffer and compute its kernel. -/
theorem mid (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hset : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b20Offset)) (hc : ClaimCtx m0 output s.data) :
    Eventually (step1 Host.exe)
      (fun s' => s'.pc = Host.addrOf (k + b24Offset) ∧ MDone m0 inst output s'.data) s := by
  have hS := hpre.1
  have hws := wsOff hpre
  have hn : inst.size = m0.regs.X2.toNat := hpre.2.2.1
  have hn4 : 4 ≤ inst.size := hpre.2.2.2.1
  have hinst : NativeRustcVm.EWsAt m0.dmem m0.regs.X1.toBitVec inst.toList := hpre.2.2.2.2.2.1
  have hir : ewsRegion m0.regs.X1.toBitVec inst.size ∈ rsOf m0 inst.size := by simp
  have hwf := body_wf hpre hc.body
  have hm := body_match hpre hc.body
  have hfw := (frame_word_ok hpre).2
  refine exec_at (b20_in_code.trans hp.1 (by simp [b20])) e20 hwf hpc hm fun s1 hm1 hpc1 => ?_
  have hb1 : Body m0 s1.data := hc.body.write_local (lo := 1248) hS (by native_decide) slots_le (by native_decide)
    hws hm hm1 hwf rfl all_slots (by native_decide) fun p hw' => Or.inr
      (Written.inRange_le (r := 0) rfl hfw (by native_decide) (by native_decide) hw')
  have hc1 := hc.keep hpre hb1 (n := 0) (o := 104) (k := 8) (by native_decide) (by native_decide) (by native_decide)
    (hm1.sameOutside hwf) fun _ h => Or.inl
      (Written.inRange_sub (r := 0) (lo := 104) (hi := 112) rfl hfw (by native_decide) (by native_decide) h)
  have h19 : s1.data.regs.X19.toBitVec = fbA m0 + BitVec.ofNat 64 104 := hm1.regs .X19 _ rfl
  have hx0 : s1.data.regs.X0.toBitVec = fbA m0 + BitVec.ofNat 64 112 := hm1.regs .X0 _ rfl
  have hx2 : s1.data.regs.X2.toNat = 384 := congrArg BitVec.toNat (hm1.regs .X2 (.lit 384) rfl)
  refine call_then hpc1 hset (by rw [MemsetPre, hx0, hx2]; exact local_readable hpre hb1 (by native_decide))
    fun s2 hpc2 ⟨_, _, hs2, hsv2⟩ => ?_
  rw [hx0, hx2] at hs2
  have hc2 := hc1.local_call hpre (n := 0) (by native_decide) (by native_decide) (by native_decide) hs2 (fun _ h => Or.inl h) hsv2
  have hm2 := body_match hpre hc2.body
  have hwf2 := body_wf hpre hc2.body
  refine exec_at (b21_in_code.trans hp.1 (by simp [b21])) e21 hwf2 hpc2 hm2 fun s3 hm3 hpc3 => ?_
  have hl40 := hc2.args.load (o := 40) (r := .X2) (by simp [argSlots])
  have hlen : 4 ≤ m0.regs.X2.toBitVec.toNat := by change 4 ≤ m0.regs.X2.toNat; omega
  have hlt : (m0.regs.getXReg .X2).toBitVec.ult 4#64 = false := by
    change m0.regs.X2.toBitVec.ult 4#64 = false
    simpa [BitVec.ult] using hlen
  simp only [PcOk, b21_length, b21Length] at hpc3
  sym_simp at hpc3
  simp only [hl40, hlt, Bool.false_eq_true, ite_false] at hpc3
  have hb3 := hc2.body.of_block hm2 hm3 hwf2 rfl all_slots (by native_decide)
  have hc3 := hc2.of_dmem hb3 (hm3.dmem_eq hwf2 rfl)
  have h24 : s3.data.regs.X24.toNat = inst.size - 4 := by
    show (s3.data.regs.getXReg .X24).toBitVec.toNat = _
    rw [hm3.regs .X24 _ rfl]
    sym_simp
    rw [hl40]
    change (m0.regs.X2.toBitVec - BitVec.ofNat 64 4).toNat = _
    rw [toNat_sub_ofNat hlen]
    exact congrArg (· - 4) hn.symm
  have h19' : s3.data.regs.X19.toBitVec = fbA m0 + BitVec.ofNat 64 104 := by
    have hk := KeccakGkr.Match.regs_keep hm2 hm3 [.X19] (by native_decide)
    change (s3.data.regs.getXReg .X19).toBitVec = _
    rw [hk _ (by simp), hsv2.1 _ rfl]; exact h19
  have hm3' := body_match hpre hb3
  have hwf3 := body_wf hpre hb3
  refine exec_at (b22_in_code.trans hp.1 (by simp [b22])) e22 hwf3 hpc3 hm3' fun s4 hm4 hc4 => ?_
  have hb4 := hb3.of_block hm3' hm4 hwf3 rfl all_slots (by native_decide)
  have hc4' := hc3.of_dmem hb4 (hm4.dmem_eq hwf3 rfl)
  have hy0 : s4.data.regs.X0.toBitVec = m0.regs.X1.toBitVec :=
    (hm4.regs .X0 _ rfl).trans (hc3.args.load (o := 32) (r := .X1) (by simp [argSlots]))
  have hy1 : s4.data.regs.X1.toNat = 4 := congrArg BitVec.toNat (hm4.regs .X1 (.lit 4) rfl)
  have hy2 : s4.data.regs.X2.toBitVec = fbA m0 + BitVec.ofNat 64 112 := by
    show (s4.data.regs.getXReg .X2).toBitVec = _
    rw [hm4.regs .X2 _ rfl]
    sym_simp
    change s3.data.regs.X19.toBitVec + BitVec.ofNat 64 8 = _
    rw [h19', addr_add]
  have hy3 : s4.data.regs.X3.toNat = 16 := congrArg BitVec.toNat (hm4.regs .X3 (.lit 16) rfl)
  obtain ⟨hi, hsi, hvi⟩ := arg_sub hpre hb4 hir hinst (o := 0) (l := 4) (by omega) (n := eqKernelStack) (by native_decide)
  rw [Nat.mul_zero, NativeRustcVm.addr_add_zero] at hi hsi hvi
  have hslice : slice s4.data s4.data.regs.X0 s4.data.regs.X1 = inst.extract 0 4 := by
    unfold slice
    rw [hy0, hy1, hvi]
    apply Array.toList_inj.mp
    simp [Array.toList_extract, List.extract]
  refine call_then hc4 heq ⟨hb4.stackOk hS (by native_decide) (by native_decide), by rw [hy1]; native_decide,
    ⟨by rw [hy0, hy1]; exact hi, by rw [hy0, hy1]; exact hsi⟩,
    ⟨by rw [hy2, hy3]; exact local_readable hpre hb4 (by native_decide),
      by rw [hy2, hy3]; exact local_offStack hpre hb4 (by native_decide) (by native_decide)⟩,
    by
      rw [hy0, hy1, hy2, hy3]
      have hap := arg_local_apart' hpre hir (o := 0) (o' := 112) (n' := 384)
        (by show 0 + 24 * 4 ≤ 24 * inst.size; omega) (by native_decide)
      rwa [NativeRustcVm.addr_add_zero] at hap⟩ fun s5 hpc5 ⟨hpost, hch, hsv⟩ => ?_
  rw [hy1, hy3, ite_eq_left (by native_decide), hy2, hslice] at hpost
  obtain ⟨hret, hcount, hmu⟩ := hpost
  rw [hy2, hy3] at hch
  have hc5 := hc4'.local_call hpre (n := eqKernelStack) (by native_decide) (by native_decide) (by native_decide) hch (fun _ h => h) hsv
  refine exec_at (b23_in_code.trans hp.1 (by simp [b23])) e23 (Env.wf_nil _) hpc5 (match_nil _)
    fun s6 hm6 hpc6 => ?_
  have hb6 := hc5.body.of_block (match_nil _) hm6 (Env.wf_nil _) rfl all_slots (by native_decide)
  have hd6 : s6.data.dmem = s5.data.dmem := hm6.dmem_eq (Env.wf_nil _) rfl
  have hk4 := KeccakGkr.Match.regs_keep hm3' hm4 [.X24] (by native_decide)
  have hk6 := KeccakGkr.Match.regs_keep (match_nil _) hm6 [.X1, .X24] (by native_decide)
  refine .done _ ⟨?_, hc5.of_dmem hb6 hd6, ?_, ?_, hd6.symm ▸ hmu⟩
  · have hh := some_pc (congrArg UInt64.toBitVec hret) hpc6
    simpa [Nat.add_assoc, b23_next] using hh
  · show (s6.data.regs.getXReg .X24).toNat = _
    rw [hk6 .X24 (by simp), hsv.1 .X24 rfl, hk4 .X24 (by simp)]
    exact h24
  · show (s6.data.regs.getXReg .X1).toNat = _
    rw [hk6 .X1 (by simp)]
    exact hcount

end

end NativeRustcVmArm.KeccakGkr.FirstClaim
