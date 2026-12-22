module

public import NativeRustcVmX64.Whir.LanesOf.Rev
public import NativeRustcVmX64.Whir.LanesOf.Pairs
public import Bridge.NativeRustcVmX64.Code.Vm.LanesOf.Names

namespace NativeRustcVmX64.Whir.LanesOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LanesOf NativeVm.Model
open NativeRustcVmX64.Transcript (frameEnv)

public section

variable [Host] {k : Nat}

/-- The placed x64 routine reverses level-zero rows and packs triples at subsequent levels. -/
theorem lanesOf_spec (hp : Placed code k) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost := by
  intro m0 hpre
  rw [show Kraken.Labels.label! NativeRustcVmX64.Vm.LanesOf.entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  have hwf := wf1 (st := m0) (vars := fun _ ↦ 0) (ret := 0) hpre fun _ h ↦ h
  refine exec_then (inf hp b0_in_code (by simp [b0])) run_b0 hwf (by intro l h; cases h)
    Field.match_frame fun st hm hpc ↦ ?_
  have hf := Transcript.Frame.entry.of_prologue hwf hm (after_eq run_b0 ▸ pro_b0)
    slots_le (by decide : ∀ p ∈ slots, calleeSaved p.2 = true)
  have hsame := pro_same hpre hm (after_eq run_b0 ▸ pro_writes)
  have hb (f : Nat → EW) : Body m0 f 0 st.data := ⟨hf, hsame, lanes_zero f⟩
  have hsi : reg st.data .rsi = rowOf m0 := hm.regs .rsi _ rfl
  have hcx : reg st.data .rcx = outOf m0 := hm.regs .rcx _ rfl
  have hdx : reg st.data .rdx = reg m0 .rdx := hm.regs .rdx _ rfl
  simp only [PcOk, Arrays.eval_test, Arrays.eval_reg, Env.ofMachine_regs] at hpc
  change st.pc = (if (reg m0 .rdi == 0#64) = true then _ else _) at hpc
  rw [bv_beq_ofNat _ (by decide)] at hpc
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc
  by_cases h0 : (reg m0 .rdi).toNat = 0
  · exact continueAt ((hT (decide_eq_true h0)).trans (hp.label label_4_at))
      (rev hp hpre h0 (hb (revL m0)) hsi hcx hdx)
  · exact continueAt (hF (fun h ↦ h0 (of_decide_eq_true h)))
      (pairs hp hpre h0 (hb (tripleL m0)) hsi hcx hdx)

end

end NativeRustcVmX64.Whir.LanesOf
