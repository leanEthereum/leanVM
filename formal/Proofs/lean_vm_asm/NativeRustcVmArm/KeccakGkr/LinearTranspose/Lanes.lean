module

public import NativeRustcVmArm.KeccakGkr.LinearTranspose.Lane

/-! From the first lane to all 1600 `g` elements. -/
namespace NativeRustcVmArm.KeccakGkr.LinearTranspose

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Sumcheck
open NativeRustcVmArm.Vm.LinearTranspose

public section

variable [Host] {m0 : MachineData} {ws : Array EW} {k : Nat}

theorem next_lane (hp : Placed code k) {l : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b4Offset)) (h : AfterLane m0 ws l s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + b1Offset) ∧ Head m0 ws (l + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b5Offset) ∧ GDone m0 ws s'.data)) s := by
  have hl := h.regs.lt
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) e4 (Env.wf_nil _) hpc (match_nil _)
    fun s' hm hc ↦ ?_
  have hb := h.regs.ctx.body.of_block (match_nil _) hm (Env.wf_nil _) rfl free_ok (by decide +kernel)
  have hk := KeccakGkr.Match.regs_keep (match_nil _) hm [.X19, .X20, .X21, .X22, .X24, .X25, .X26]
    (by decide +kernel)
  have hctx := ctx_keep h.regs.ctx hb (fun r hr ↦ hk r (List.mem_append_left _ hr))
  have hd := hm.dmem_eq (Env.wf_nil _) rfl
  have h23 := hm.regs .X23 _ rfl
  have h27 := hm.regs .X27 _ rfl
  simp only [PcOk] at hc
  sym_simp at hc h23 h27
  simp only [Env.ofMachine_regs] at hc h23 h27
  have e23 : (s.data.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 l := h.regs.x23
  simp only [e23, BitVec.ofNat_add_ofNat] at hc h23
  by_cases hlast : l = 24
  · subst l
    simp only [show (BitVec.ofNat 64 (24 + 1) == 25#64) = true from rfl, Bool.not_true,
      Bool.false_eq_true, ite_false, b4_length, b4Length] at hc
    exact .done _ (.inr ⟨hc, hctx, by rw [hd]; exact h.g⟩)
  · have hc' : (BitVec.ofNat 64 (l + 1) == 25#64) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      have e := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      change l + 1 = 25 at e
      omega
    simp only [hc', Bool.not_false, ite_true] at hc
    have e27 : (s.data.regs.getXReg .X27).toBitVec = gA m0 + BitVec.ofNat 64 (1536 * l) := h.regs.x27
    rw [e27, show 1536#64 = BitVec.ofNat 64 1536 from rfl, NativeRustcVm.addr_add_add,
      show 1536 * l + 1536 = 1536 * (l + 1) by omega] at h27
    refine .done _ (.inl ⟨hc.trans (hp.label label_1_at), ⟨hctx, by omega, h23, ?_, ?_, ?_, h27⟩, ?_⟩)
    · exact (congrArg UInt64.toBitVec (hk .X24 (by simp))).trans h.regs.x24
    · exact (congrArg UInt64.toBitVec (hk .X25 (by simp))).trans h.regs.x25
    · exact (congrArg UInt64.toBitVec (hk .X26 (by simp))).trans h.regs.x26
    · rw [hd, show 64 * (l + 1) = 64 * l + 64 by omega]; exact h.g

theorem lanes_loop (hp : Placed code k) (hpre : LinearTransposePre ws m0)
    (hpi : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.KeccakPi.entryLabel) KeccakPiPre KeccakPiPost)
    {l : Nat} {s : MachineState} (hpc : s.pc = Host.addrOf (k + b1Offset)) (h : Head m0 ws l s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b5Offset) ∧ GDone m0 ws s'.data) s :=
  Sym.loop (fun n s ↦ ∃ l, n = 25 - l ∧ s.pc = Host.addrOf (k + b1Offset) ∧ Head m0 ws l s.data)
    (fun _ s ⟨l, hn, hc, h⟩ ↦ (lane_step hp hpre hpi hc h).bind fun s' ⟨hc', h'⟩ ↦
      (next_lane hp hc' h').mono fun s'' h'' ↦ by
        rcases h'' with ⟨hc'', h''⟩ | he
        · exact .inr ⟨25 - (l + 1), by have := h.regs.lt; omega, l + 1, rfl, hc'', h''⟩
        · exact .inl he)
    ⟨l, rfl, hpc, h⟩

end

end NativeRustcVmArm.KeccakGkr.LinearTranspose
