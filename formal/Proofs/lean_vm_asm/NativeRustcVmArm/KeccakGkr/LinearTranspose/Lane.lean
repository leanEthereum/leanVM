module

public import Bridge.NativeRustcVmArm.Code.Vm.KeccakPi.Names
public import NativeRustcVmArm.KeccakGkr.LinearTranspose.Copy

/-! Calling `keccak_pi` and reading the pinned `ρ` word sets up each lane. -/
namespace NativeRustcVmArm.KeccakGkr.LinearTranspose

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Sumcheck
open NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.LinearTranspose LeanVM.Parameters

public section

variable [Host] {m0 : MachineData} {ws : Array EW} {k : Nat}

theorem copy_loop (hp : Placed code k) (hpre : LinearTransposePre ws m0) {l z : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b3Offset)) (h : Copy m0 ws l z s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b4Offset) ∧ AfterLane m0 ws l s'.data) s :=
  Sym.loop (fun n s ↦ ∃ z, n = 64 - z ∧ s.pc = Host.addrOf (k + b3Offset) ∧ Copy m0 ws l z s.data)
    (fun _ s ⟨z, hn, hc, h⟩ ↦ (copy_step hp hpre hc h).mono fun s' h' ↦ by
      rcases h' with ⟨hc', h'⟩ | he
      · exact .inr ⟨64 - (z + 1), by have := h.z_lt; omega, z + 1, rfl, hc', h'⟩
      · exact .inl he)
    ⟨z, rfl, hpc, h⟩

omit [Host] in
private theorem trunc32 (x : BitVec 64) (hx : x.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 x = x := by
  apply BitVec.eq_of_toNat_eq
  change ((x.take 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth]
  change x.toNat % 2 ^ 32 % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]

/-- The prologue's lane registers are preserved by the `keccak_pi` call. -/
theorem lane_step (hp : Placed code k) (hpre : LinearTransposePre ws m0)
    (hpi : Spec (Labels.label NativeRustcVmArm.Vm.KeccakPi.entryLabel) KeccakPiPre KeccakPiPost)
    {l : Nat} {s : MachineState} (hpc : s.pc = Host.addrOf (k + b1Offset)) (h : Head m0 ws l s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b4Offset) ∧ AfterLane m0 ws l s'.data) s := by
  have hl := h.regs.lt
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) e1 (Env.wf_nil _) hpc (match_nil _)
    fun s1 hm1 hc ↦ ?_
  have hb1 := h.regs.ctx.body.of_block (match_nil _) hm1 (Env.wf_nil _) rfl free_ok (by native_decide)
  have hr1 := h.regs.keep hb1 (KeccakGkr.Match.regs_keep (match_nil _) hm1 _ (by native_decide))
  have he0 : s1.data.regs.X0.toBitVec = BitVec.ofNat 64 l := (hm1.regs .X0 (.reg .X23) rfl).trans h.regs.x23
  have he0' : s1.data.regs.X0.toNat = l := by
    change s1.data.regs.X0.toBitVec.toNat = l
    rw [he0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine call_then hc hpi (show s1.data.regs.X0.toNat < 25 by omega) fun s2 hc2 ⟨hpi0, hd2, hsv⟩ ↦ ?_
  have hb2 := hb1.call hpre.1 (n := 0) (by native_decide) slots_le (wsOff hpre) (R := fun _ ↦ False)
    (fun p _ ↦ by rw [hd2]) (fun _ h ↦ h.elim) hsv
  have hr2 := hr1.keep hb2 fun r hr ↦ hsv.1 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have hpi' : s2.data.regs.X0.toBitVec.toNat = keccakPi l := by
    change s2.data.regs.X0.toNat = _
    rw [hpi0, he0']
  have hrok := Areas.ok (pre_areas hpre) (r := rhoRegion) (Or.inr (by simp [rsR]))
  have hrho := rho_at hpre hb2
  let env := Env.ofMachine s2.data [(rhoAddr, 100)]
  have hwf : env.WF := wf_one (by have hm := hrho.mapped; rwa [rhoBytes_length] at hm) hrok.2
  have hlBV : (env.regs .X23).toNat = l := by
    change s2.data.regs.X23.toBitVec.toNat = l
    rw [hr2.x23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm : Match env rhoS s2.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨hr2.x24.trans (BitVec.add_zero _).symm, trivial⟩
      trivial ⟨by change (env.regs .X23).toNat < 25; simpa only [hlBV] using hl, trivial⟩ trivial
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) e2 hwf hc2 hm fun s3 hm3 hc3 ↦ ?_
  have hb3 := hb2.of_block hm hm3 hwf rfl free_ok (by native_decide)
  have hr3 := hr2.keep hb3 (KeccakGkr.Match.regs_keep hm hm3 _ (by native_decide))
  refine copy_loop hp hpre (l := l) (z := 0) hc3 ⟨hr3, by native_decide, ?_, ?_, hm3.regs .X10 _ rfl, ?_⟩
  · have h8 := hm3.regs .X8 _ rfl
    change (s3.data.regs.getXReg .X8).toBitVec = _
    rw [h8]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    have he22 : env.regs .X22 = wA m0 := congrArg UInt64.toBitVec hr2.ctx.x22
    have he25 : env.regs .X25 = 1536#64 := hr2.x25
    change (env.regs .X0).toNat = _ at hpi'
    have hpi := pi_lt hl
    rw [trunc32 _ (show (env.regs .X0).toNat < 2 ^ 32 by rw [hpi']; omega),
      natBV hpi', he25, he22]
    change BitVec.ofNat 64 (keccakPi l) * BitVec.ofNat 64 1536 + wA m0 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm, BitVec.add_comm]
  · have he9 := hm3.regs .X9 _ rfl
    change (s3.data.regs.getXReg .X9).toBitVec = _
    rw [he9]
    change env.load 0 (0 + (BitVec.ofInt 64 ((env.regs .X23).apply_mem_extend ⟨.UXTX, .E2⟩)).toNat) 4 = _
    rw [memExtend2_toNat, hlBV, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      load_rho rfl hrho hl, Nat.add_zero]
  · rw [Nat.add_zero, hm3.dmem_eq hwf rfl]
    change ElemsAt s2.data.dmem _ _ _
    rw [hd2, hm1.dmem_eq (Env.wf_nil _) rfl]
    exact h.g

end

end NativeRustcVmArm.KeccakGkr.LinearTranspose
