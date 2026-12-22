module

public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverX64V3Clmul.Pool.Fixups.ExecPanic

/-!
# The fixups trampoline's panics (x86-64)

`panic_spec`: from a panic block (`panics`) with the frame in place, the machine reaches a stop
entry (`AtStop`): each block calls its panic entry.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (AtStop stopEntries)

public section

variable [Host] {k : Nat}

/-- A walk to a call of a stop entry reaches it. -/
theorem panic_of (hp : Placed code k) {i j : Nat} {l : Label} {S : SState}
    (hw : run code (jumpTable code) cuts i frameS = some [⟨[], S, .call l j⟩])
    (hl : l ∈ stopEntries) {m : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hrsp : rspOf st.data = stackBelow m 200)
    (hf : Mapped st.data.dmem (stackBelow m 208) 216) (hnf : NoWrap (stackBelow m 208) 216) :
    Eventually (step1 Host.exe) AtStop st := by
  let env := fenv m st.data [] [] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := fenv_wf hf hnf (by simp) (.inl (by simp))
  have hm : Match env frameS st.data :=
    match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨fenv_rsp hrsp, trivial⟩ trivial trivial trivial
  refine walk_then hp hw hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st' ⟨_, _, hpc'⟩ ↦ .done _ ⟨l, hl, hpc'.1⟩,
    trivial⟩

/-- **A panic block reaches a stop entry.** -/
theorem panic_spec (hp : Placed code k) {i : Nat} (hi : i ∈ panics) {m : MachineData}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hrsp : rspOf st.data = stackBelow m 200)
    (hf : Mapped st.data.dmem (stackBelow m 208) 216) (hnf : NoWrap (stackBelow m 208) 216) :
    Eventually (step1 Host.exe) AtStop st := by
  simp only [panics, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact panic_of hp wP298 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP303 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP306 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP309 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP312 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP315 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP320 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP325 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP330 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP335 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP340 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP345 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP349 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf

end

end ProverX64V3Clmul.Pool.Fixups
