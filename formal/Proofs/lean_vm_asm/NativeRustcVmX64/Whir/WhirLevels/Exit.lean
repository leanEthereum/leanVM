module

public import NativeRustcVmX64.Whir.WhirLevels.Steps

/-!
# `whir_levels`: return the final call's verdict, or set AL to zero on rejection
-/

namespace NativeRustcVmX64.Whir.Levels.WL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.WhirLevels

public section

theorem outs_inAny {m0 : MachineData} {q : BitVec 64} (hq : outs m0 q) :
    NativeRustcVm.InAny [⟨pA m0, whirBytes⟩, ⟨tA m0, tstateBytes⟩] q := by
  rcases hq with hq | hq
  · exact ⟨_, List.mem_cons_self, hq⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩

theorem inAny_outs {m0 : MachineData} {q : BitVec 64}
    (hq : NativeRustcVm.InAny [⟨pA m0, whirBytes⟩, ⟨tA m0, tstateBytes⟩] q) : outs m0 q := by
  obtain ⟨r, hr, hq⟩ := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl hq
  · exact Or.inr hq

/-- The frame's changes are the contract's. -/
theorem changes {m0 d : MachineData} {o : Nat} (hf : Fr m0 o d) :
    ChangesIn m0 d whirLevelsStack [⟨pA m0, whirBytes⟩, ⟨tA m0, tstateBytes⟩] :=
  NativeRustcVm.SameOutside.mono hf.same fun q hq ↦ by
    rcases hq with hq | hq
    · exact Or.inr hq
    · exact Or.inl (outs_inAny hq)

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k0 : Nat}

/-- The shared epilogue keeps AL and the result transcript. -/
theorem return_exit (hp : Placed code k0) (c : Ctx a s0 levels ba b claim m0 rate)
    {st : MachineState} (hf : Fr m0 96 st.data)
    (hpc : st.pc = Host.addrOf (k0 + b10Offset))
    (hok : OkAl st.data (runAll s0 levels b claim m0).isSome)
    (ht : NextAt st.data.dmem (tA m0) a (runAll s0 levels b claim m0)) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  have hwf := c.wf (d := st.data) (rest := []) (ret := 0) hf.frame.kept (by simp)
    (List.pairwise_singleton _ _)
  have hm : Match (frameEnv m0 st.data 144 [] (fun _ ↦ 0) 0) popS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hf.frame.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) exit_b10 hwf nofun hpc hm
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hepi, hmem, hrax⟩ := ok_b10
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf.frame hwf hm' hepi
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  have hal : reg st'.data .rax = reg st.data .rax := hm'.regs .rax _ hrax
  simp only [PcOk, Sym.eval] at hpc'
  refine .done _ ⟨hpc'.trans (hf.frame.load_ret c.stack frame_le), hrsp, ?_, ?_, ?_, hsv⟩
  · unfold OkAl boolRet at hok ⊢
    rw [hal]
    exact hok
  · rw [hd]; exact ht
  · rw [show ChangesIn m0 st'.data whirLevelsStack _ ↔ ChangesIn m0 st.data whirLevelsStack _ by
      unfold ChangesIn; rw [hd]]
    exact changes hf

/-- Rejecting branches zero AL before joining the shared epilogue. -/
theorem none_exit (hp : Placed code k0) (c : Ctx a s0 levels ba b claim m0 rate)
    {st : MachineState} (hf : Fr m0 40 st.data)
    (hpc : st.pc = Host.addrOf (k0 + b7Offset)) (hnone : runAll s0 levels b claim m0 = none) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  have hwf := c.wf (d := st.data) (rest := []) (ret := 0) hf.frame.kept (by simp)
    (List.pairwise_singleton _ _)
  have hm : Match (frameEnv m0 st.data 144 [] (fun _ ↦ 0) 0) bodyS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hf.frame.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) exit_b7 hwf nofun hpc hm
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hmid, hmem, hrax⟩ := ok_b7
  have hd := hm'.dmem_eq hwf hmem
  have hf' : Fr m0 96 st'.data :=
    ⟨Frame.of_block hf.frame hwf hm' hmid slots_le, by rw [Sm, hd]; exact hf.same⟩
  refine return_exit hp c hf' (hpc'.trans (hp.label label_7_at)) ?_ ?_
  · unfold OkAl boolRet
    rw [show reg st'.data .rax = 0 from hm'.regs .rax _ hrax, hnone]
    rfl
  · simp [hnone, NextAt]

end

end NativeRustcVmX64.Whir.Levels.WL
