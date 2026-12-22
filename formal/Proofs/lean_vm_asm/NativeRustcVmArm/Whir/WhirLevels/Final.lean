module

public import Bridge.NativeRustcVmArm.Code.Vm.FinalLevel.Names
public import NativeRustcVmArm.Whir.WhirLevels.Next

/-! The last rung calls `final_level`, then returns its verdict through the shared epilogue. -/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Layout.Ladder
open NativeRustcVmArm.Vm.WhirLevels

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k0 : Nat}

/-- The final call's `μ ≤ 5` and basis rotation bounds follow from the deployed ladder. -/
theorem final_call (hp : Placed code k0)
    (hfl : ∀ a s level ba b w, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.FinalLevel.entryLabel)
      (FinalLevelPre a s level ba b w) (FinalLevelPost a s level b w))
    (c : Ctx a s0 levels ba b claim m0 rate) {k : Nat} {s : TState} {w : WhirStateW}
    {st0 : MachineData} {st : MachineState} (hm : Mid a s0 levels b claim m0 rate k s w st0)
    (hf : WFr m0 st.data) (hts : TStateAt st.data.dmem (tA m0) a s)
    (hwa : WhirAt st.data.dmem (pA m0) w) (hk : k + 1 = levels.length)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.FinalLevel.entryLabel ∧
      retOf st.data = Host.addrOf (k0 + b5Offset))
    (hx0 : st.data.regs.X0 = m0.regs.X0) (hx1 : st.data.regs.X1.toNat = k)
    (hx2 : st.data.regs.X2.toNat = rate + 3 * k)
    (hx3 : st.data.regs.X3.toNat = qAt (logN m0) rate k)
    (hx4 : st.data.regs.X4.toNat = alphasAt k)
    (hx5 : st.data.regs.X5.toNat = logN m0 - w.alphas.size)
    (hx6 : st.data.regs.X6 = m0.regs.X2) (hx7 : st.data.regs.X7 = m0.regs.X3)
    (hpp : (whirStackArg st.data 0).toBitVec = pA m0) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  obtain ⟨hv, -, -, hv3⟩ := stack_val
  have hle : 112 + finalLevelStack ≤ whirLevelsStack := by omega
  have hlog := c.logN_le
  have hsum := c.alpha_add_mu hm
  have ht : st.data.regs.X0.toBitVec = tA m0 := by rw [hx0]
  have hb : st.data.regs.X7.toBitVec = bA m0 := by rw [hx7]
  obtain ⟨hread, hap⟩ := c.stackArg_ok hf
  have hpre : FinalLevelPre a s (lvl (logN m0) rate k) ba b w st.data := by
    refine ⟨?_, ?_, hm.openOk, ?_, hx2.symm, hx3.symm, ?_, ?_, ?_, ?_, ?_, ?_,
      c.rate_lt hm.lt, qAt_le_cap _ _ _, hread, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht]; exact c.whirT hf (by omega) rfl hle
    · rw [ht]; exact hts
    · rw [hpp]; exact hwa
    · rw [hb]; exact c.basis_at hf
    · rw [hx4, hm.alphas, ← alphasAt_succ]; omega
    · rw [hx5, hm.alphas, hk, c.len_eq]; exact mu_final hlog.1 hlog.2
    · rw [hx5, hsum]; exact hlog.2
    · rw [hx5, hsum, hx6]; show lf m0 ≤ logN m0; rw [c.laneFolds_eq]; omega
    · rw [hx5]; exact fun g hg ↦ (hm.starts g hg).trans (Nat.le_add_right _ _)
    · rw [ht]; exact hap
    · rw [ht, hpp]; exact c.whirOut hf (by omega) rfl hle c.pout
    · rw [hb, hpp]; exact c.basisIn hf hle c.bp
    · rw [hb, ht]; exact c.basisIn hf hle c.bt
    · rw [hb]; exact c.bap
  refine Fr.leafAt hf c.hN hle keep_saved slots_le (fun q hq ↦ c.outs_not_frame (by omega) hq)
    (hfl a s _ ba b w) hpc hpre (fun m' hq ↦
      ⟨changesFor ht hpp le_rfl c.pout.1.2.1 hq.2.2.1, hq.2.2.2⟩)
    fun m2 hf2 hq _ ↦ ?_
  obtain ⟨hval, hnext, -, -⟩ := hq
  rw [hx1, hx4, hx5, hx6, ← hm.fin hk] at hval hnext
  rw [ht] at hnext
  refine hf2.regsBlock (inf hp b5_in_code (by simp [b5])) run_b5 rfl rfl rfl (by decide)
    fun st' hf' hd' hm' hpc' ↦ ?_
  have h0 : st'.data.regs.X0 = m2.regs.X0 := reg_of hm' (r := .X0) rfl rfl
  simp only [PcOk] at hpc'
  rw [hp.label (j := b42Offset) label_30_at] at hpc'
  exact exit hp c hf' hpc' (h0.trans hval) (hd'.symm ▸ hnext)

end

end NativeRustcVmArm.Whir.WhirLevels
