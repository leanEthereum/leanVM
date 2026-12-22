module

public import NativeRustcVmArm.Program.Evaluate.Basic

/-!
# `evaluate`'s exits (AArch64)

The epilogue `b14` from a body with `out` holding the result returns with the contract's
postcondition (`exit14`); `b13` stores `none` through `out`'s spilled address (`fail13`), `b11`
`some` total (`done11`), both then to the epilogue.
-/

namespace NativeRustcVmArm.Program.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Whir
open NativeRustcVmArm.Vm.ProgramEvaluate
open NativeRustcVm (Region wordOf WordAt EWAt)
open NativeRustcVm.Transcript (OptEWAt off)

public section

variable {m0 : MachineData} [Host] {k : Nat}

/-- **The epilogue** `b14`: back at the entry's return address with `out` holding the result. -/
theorem exit14 (hp : Placed code k) (h : P m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b14Offset)) (hfr : Fr m0 st.data)
    (hres : OptEWAt st.data.dmem (oA m0) (resE m0)) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  have hwf := wf_fr h hfr
  have hk : b14.IsInfixAt Host.prog (k + b14Offset) := b14_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk run_b14 hwf hpc (match_fr h hfr) fun st' hm' hpc' ↦ Eventually.done _ ?_
  obtain ⟨hsaved, hx30⟩ := hfr.ret hm' hwf x30_mem (after_eq run_b14 ▸ f_b14.1)
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf (after_eq run_b14 ▸ f_b14.2)
  refine ⟨hpc'.trans (by simp only [retOf, hx30]), by rw [hd]; exact hres, fun q hq ↦ ?_, hsaved⟩
  rw [hd]
  refine hfr.same q fun h' ↦ hq ?_
  rcases h' with ⟨r, hr, hq'⟩ | hq'
  · simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .inl hq'
    · exact .inr (.inl hq')
    · exact .inr (.inr (.inl hq'))
  · exact .inr (.inr (.inr hq'))

/-- `out`'s first 8 bytes as a range among the outputs, apart from the slots. -/
theorem out_block {st st' : MachineData} {env : Env} {S₀ S₁ : SState} (h : P m0)
    (hfr : Fr m0 st) (hm₀ : Match env S₀ st) (hm : Match env S₁ st') (hwf : env.WF)
    (hd : st.dmem = env.mem0) (hk : keepsRegs S₀ S₁ (freeRegs slots) = true)
    (hr : env.regions[1]? = some (oA m0, 32)) {len : Nat} (hlen : len ≤ 32)
    (hall : ∀ w ∈ S₁.mem, w.r = 1 ∧ w.off + w.n ≤ len) : Fr m0 st' := by
  have hnw : NativeRustcVm.NoWrap (oA m0) len := by
    have := h.o.1.2; simp only [NoWrap, NativeRustcVm.NoWrap] at *; omega
  refine hfr.of_block hm₀ hm hwf hd hk hr hlen hall
    (fun p hp ↦ .inl ⟨⟨oA m0, 32⟩, by simp [outs], ?_⟩) (fun q hq i hi hin ↦ ?_)
  · show InRange (oA m0) 32 p
    exact NativeRustcVm.InRange.mono hp hnw h.o.1.2 (le_refl _) (by omega)
  · have hq' := slots_le q hq
    have hap := in_frame h h.o.2
    have := not_inRange_of_apart (NativeRustcVm.Apart.symm hap) (fb_ok h).2 h.o.1.2
      (j := q.1 + i) (by omega)
    rw [← NativeRustcVm.addr_add_add] at this
    exact this (NativeRustcVm.InRange.mono hin hnw h.o.1.2 (le_refl _) (by omega))

/-- **`b13`**: `none` stored through `out`'s spilled address, to the epilogue. -/
theorem fail13 (hp : Placed code k) (h : P m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b13Offset)) (hfr : Fr m0 st.data)
    (hout : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 8) m0.regs.X0) (hres : resE m0 = none) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  have hwf := wf_out h hfr
  have hm₀ := match_out h hfr hout
  have hk : b13.IsInfixAt Host.prog (k + b13Offset) := b13_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨-, -, -, hk13, hall13, hw13⟩ := f_out
  refine exec_at hk run_b13 hwf hpc hm₀ fun st' hm hpc' ↦ ?_
  rw [← after_eq run_b13] at hm
  have hfr' := out_block h hfr hm₀ hm hwf rfl hk13 rfl (by native_decide) hall13
  refine exit14 hp h (hpc'.trans (by rw [Nat.add_assoc, b13_next])) hfr' ?_
  rw [hres]
  have := Match.wordAt_write hm (r := 1) (o := 0) rfl (by native_decide) (v := .lit 0)
    fun i hi ↦ by rw [Nat.zero_add]; exact hw13 i hi
  rw [NativeRustcVm.addr_add_zero] at this
  exact this

/-- **`b11`**: `some` total stored through `out`'s spilled address, to the epilogue. -/
theorem done11 (hp : Placed code k) (h : P m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b11Offset)) (hfr : Fr m0 st.data)
    (hout : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 8) m0.regs.X0)
    (hres : resE m0 = some ⟨st.data.regs.X27, st.data.regs.X28, st.data.regs.X26⟩) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  have hwf := wf_out h hfr
  have hm₀ := match_out h hfr hout
  have hk : b11.IsInfixAt Host.prog (k + b11Offset) := b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨hk11, hall11, hw11, -⟩ := f_out
  refine exec_at hk run_b11 hwf hpc hm₀ fun st' hm hpc' ↦ ?_
  rw [← after_eq run_b11] at hm
  have hfr' := out_block h hfr hm₀ hm hwf rfl hk11 rfl le_rfl hall11
  refine exit14 hp h (hpc'.trans (by
    rw [show Labels.label label_10 = Host.addrOf (k + b14Offset) from
      hp.label (j := b14Offset) label_10_at])) hfr' ?_
  rw [hres]
  have w0 := Match.wordAt_write hm (r := 1) (o := 0) rfl (by native_decide) (v := .lit 1)
    fun i hi ↦ by rw [Nat.zero_add]; exact (hw11 i hi).1
  have w8 := Match.wordAt_write hm (r := 1) (o := 8) rfl (by native_decide) (v := .reg .X27)
    fun i hi ↦ (hw11 i hi).2.1
  have w16 := Match.wordAt_write hm (r := 1) (o := 16) rfl (by native_decide) (v := .reg .X28)
    fun i hi ↦ (hw11 i hi).2.2.1
  have w24 := Match.wordAt_write hm (r := 1) (o := 24) rfl (by native_decide) (v := .reg .X26)
    fun i hi ↦ (hw11 i hi).2.2.2
  rw [NativeRustcVm.addr_add_zero] at w0
  refine ⟨w0, NativeRustcVm.ewAt_iff.mpr ⟨w8, ?_, ?_⟩⟩ <;>
    rw [off, NativeRustcVm.addr_add_add]
  · exact w16
  · exact w24

end

end NativeRustcVmArm.Program.Evaluate
