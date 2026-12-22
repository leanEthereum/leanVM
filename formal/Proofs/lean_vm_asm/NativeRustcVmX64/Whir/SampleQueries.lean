module

public import NativeRustcVmX64.Whir.SampleQueries.Entry
public import NativeRustcVmX64.Whir.SampleQueries.Fin

/-! `sample_queries` squeezes a cubic challenge, samples at most `192 / depth`
positions, and advances the transcript even when no position fits. -/

namespace NativeRustcVmX64.Whir.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Whir NativeRustcVmX64.Vm.SampleQueries
open NativeRustcVmX64.Transcript (Frame frameEnv)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s0 : TState} {m : MachineData}

private theorem guard (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    {st : MachineState} {j r : Nat} {s : TState} {qs : List UInt64}
    (hpc : st.pc = Kraken.Labels.label! label_4) (hh : Outer m a s0 j r s qs st.data) :
    Eventually (step1 Host.exe) (fun d ↦
      d.pc = (if r = 0 then Kraken.Labels.label! label_14 else Host.addrOf (k + b6Offset)) ∧
      Outer m a s0 j r s qs d.data) st := by
  have hwf : (frameEnv m st.data 144 []).WF := (context h).wf0 hh.body.fr.kept
  refine exec_at (Transcript.infix_of b5_in_code (by decide) hp) run_b5 hwf (fun _ hl ↦ nomatch hl)
    (hpc.trans (hp.label label_4_at)) hh.body.mid fun d hm hpc' ↦ .done _ ?_
  rw [← after_eq run_b5] at hm
  obtain ⟨hb, hd⟩ := noWrites h hh.body hwf hm (by decide) (by decide)
  have keep : ∀ t ∈ [Reg64.rbx, .r15, .rbp, .r12, .r13, .rax, .rcx, .r14], reg d.data t = reg st.data t :=
    fun t ht ↦ hm.regs _ _ (kept_spec (by decide) ht)
  refine ⟨?_, ⟨hb,
    ⟨(keep .rbx (by simp)).trans hh.static.out, (keep .r15 (by simp)).trans hh.static.dep,
      (keep .rbp (by simp)).trans hh.static.regPer, (keep .r12 (by simp)).trans hh.static.fuel,
      (keep .r13 (by simp)).trans hh.static.ts, hd.symm ▸ hh.static.locPer,
      hd.symm ▸ hh.static.locT, hd.symm ▸ hh.static.locFuel⟩,
    (keep .rax (by simp)).trans hh.idx, (keep .rcx (by simp)).trans hh.rem,
    (keep .r14 (by simp)).trans hh.len, hh.fuel, hh.total, hd.symm ▸ hh.ts, hd.symm ▸ hh.buf, hh.model⟩⟩
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at hpc'
  have he : (frameEnv m st.data 144 []).regs .rcx = u r := hh.rem
  rw [he, Nat.add_assoc, b5_next] at hpc'
  have hcnt : count m ≤ 226 := count_le h
  have ht := hh.total
  have hzero : (u r == 0#64) = true ↔ r = 0 := by
    simp only [beq_iff_eq]
    constructor
    · intro he
      have hx := congrArg BitVec.toNat he
      change r % 2 ^ 64 = 0 at hx
      rwa [Nat.mod_eq_of_lt (by omega)] at hx
    · intro hz; rw [hz]
  simpa only [hzero] using hpc'

private theorem finishFuel (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    {st : MachineState} {j r : Nat} {s : TState} {qs : List UInt64}
    (hh : Outer m a s0 j r s qs st.data) (hj : j = count m)
    (hpc : st.pc = Kraken.Labels.label! label_14) : Eventually (step1 Host.exe) (Post a s0 m) st := by
  apply finish hp h hpc hh.body hh.buf hh.ts
  have hm := hh.model
  unfold ModelAt at hm
  simpa only [hj, Nat.sub_self, auxP_zero_left, Array.append_empty] using hm

private theorem outerLoop (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hqb : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost)
    {st : MachineState} {j r : Nat} {s : TState} {qs : List UInt64}
    (hpc : st.pc = Kraken.Labels.label! label_4) (hh : Outer m a s0 j r s qs st.data) (hfuel : j < count m) :
    Eventually (step1 Host.exe) (Post a s0 m) st := by
  refine (guard hp h hpc hh).bind fun st0 ⟨hp0, h0⟩ ↦ ?_
  by_cases hr : r = 0
  · have hp' : st0.pc = Kraken.Labels.label! label_14 := by simpa only [hr, ite_true] using hp0
    apply finish hp h hp' h0.body h0.buf h0.ts
    have hm := h0.model
    unfold ModelAt at hm
    simpa only [hr, auxP_zero_right, Array.append_empty] using hm
  · have hp' : st0.pc = Host.addrOf (k + b6Offset) := by simpa only [hr, ite_false] using hp0
    refine (squeezeStep hp h hsq h0 hp').bind fun st1 ⟨hp1, ch, hb, hv, hf, ht, hl⟩ ↦ ?_
    refine (setupChunk hp h ch hb hv hf ht hl hr h0.total hp1).bind fun st2 h2 ↦ ?_
    by_cases hz : per m = 0
    · obtain ⟨hp2, he⟩ := ite_eq_left hz ▸ h2
      refine (advanceEmpty hp h he hfuel hr hz h0.total h0.model hp2).bind fun e ⟨hpe, hh'⟩ ↦ ?_
      by_cases hj : j + 1 = count m
      · exact finishFuel hp h hh' hj (by simpa only [hj, ite_true] using hpe)
      · exact outerLoop hp h hsq hqb (by simpa only [hj, ite_false] using hpe) hh' (by omega)
    · obtain ⟨hp2, hi⟩ := ite_eq_right hz ▸ h2
      have hn : 0 < nOf m r := Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero hz, Nat.pos_of_ne_zero hr⟩
      refine (innerLoop hp h hqb hi hn h0.total hp2).bind fun st3 ⟨hp3, hi3⟩ ↦ ?_
      refine (advanceChunk hp h hi3 hfuel hr h0.total h0.model hp3).bind fun e ⟨hpe, hh'⟩ ↦ ?_
      by_cases hj : j + 1 = count m
      · exact finishFuel hp h hh' hj (by simpa only [hj, ite_true] using hpe)
      · exact outerLoop hp h hsq hqb (by simpa only [hj, ite_false] using hpe) hh' (by omega)
termination_by count m - j

/-- The placed sampler returns exactly the model positions and advanced transcript. -/
theorem sampleQueries_spec (hp : Placed code k)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hqb : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost)
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SampleQueries.entryLabel) (SampleQueriesPre a s) (SampleQueriesPost a s) := by
  intro m h
  refine (enter hp h rfl).bind fun st hst ↦ ?_
  rcases hst with hdone | ⟨hpc, hh, hn⟩
  · exact .done _ hdone
  · exact outerLoop hp h hsq hqb hpc hh hn

end

end NativeRustcVmX64.Whir.SampleQueries
