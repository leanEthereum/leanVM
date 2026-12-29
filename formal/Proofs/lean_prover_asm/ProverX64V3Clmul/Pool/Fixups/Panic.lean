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
open ProverAsm.Runtime (AtStop stopEntries EnvIn walk_thenIn walk_casesIn)

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- A walk to a call of a stop entry reaches it. -/
theorem panic_of (hp : Placed code k) {i j : Nat} {l : Label} {S : SState}
    (hw : run code (jumpTable code) cuts i frameS = some [⟨[], S, .call l j⟩])
    (hl : l ∈ stopEntries) {m : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hrsp : rspOf st.data = stackBelow m 200)
    (hf : Mapped st.data.dmem (stackBelow m 208) 216) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m) :
    Eventually (step1Acc Rd Wr Host.exe) AtStop st := by
  let env := fenv m st.data [] [] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := fenv_wf hf hnf (by simp) (.inl (by simp))
  have hin : EnvIn Rd Wr env := fenv_in0 hfr
  have hm : Match env frameS st.data :=
    match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨fenv_rsp hrsp, trivial⟩ trivial trivial trivial
  refine walk_thenIn hp hw hwf hin ⟨rfl, trivial⟩ hpc hm ⟨fun st' ⟨_, _, hpc'⟩ ↦ .done _ ⟨l, hl, hpc'.1⟩,
    trivial⟩

/-- **A panic block reaches a stop entry.** -/
theorem panic_spec (hp : Placed code k) {i : Nat} (hi : i ∈ panics) {m : MachineData}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hrsp : rspOf st.data = stackBelow m 200)
    (hf : Mapped st.data.dmem (stackBelow m 208) 216) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m) :
    Eventually (step1Acc Rd Wr Host.exe) AtStop st := by
  simp only [panics, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact panic_of hp wP298 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP303 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP306 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP309 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP312 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP315 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP320 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP325 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP330 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP335 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP340 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP345 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr
  · exact panic_of hp wP349 (by simp [ProverAsm.Runtime.stopEntries]) hpc hrsp hf hnf hfr

/-- **A walk whose leaves are panics or good**: from a machine state the walk's start describes,
the machine reaches `R` when it does from each good leaf (a stop reaches `R`). -/
theorem walk_good (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    {good : Leaf → Bool} (hw : run code (jumpTable code) cuts i S = some lv)
    (hshape : lv.all (fun lf ↦ panicLeaf lf || (good lf && nonCall lf.stop)) = true)
    {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hwf : (fenv m st rs ro vars ret).WFRo) {pc : Int64}
    (hpc : pc = Host.addrOf (k + i)) (hm : Match (fenv m st rs ro vars ret) S st)
    (hf : Mapped st.dmem (stackBelow m 208) 216) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m) (hin : EnvIn Rd Wr (fenv m st rs ro vars ret))
    {R : MachineState → Prop} (hR : ∀ s, AtStop s → R s)
    (cont : ∀ lf ∈ lv, good lf = true → ∀ st', lf.Holds (fenv m st rs ro vars ret) k st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R ⟨st, pc⟩ := by
  have hlf : ∀ lf ∈ lv, panicLeaf lf = true ∨ (good lf = true ∧ nonCall lf.stop = true) :=
    fun lf h ↦ by
      have := List.all_eq_true.mp hshape lf h
      simpa [Bool.or_eq_true, Bool.and_eq_true] using this
  refine walk_casesIn hp hw hwf hin (fun lf h ↦ ?_) hpc hm fun lf h st' hh ↦ ?_
  · rcases hlf lf h with hpl | ⟨-, hnc⟩
    · simp only [panicLeaf, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hpl
      obtain ⟨⟨j, -, hj⟩, -⟩ := hpl
      rw [hj]
      trivial
    · cases hs : lf.stop <;> rw [hs] at hnc <;> simp_all [nonCall, Stop.RetOk]
  · rcases hlf lf h with hpl | ⟨hg, -⟩
    · simp only [panicLeaf, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hpl
      obtain ⟨⟨j, hj, hjs⟩, hrsp⟩ := hpl
      obtain ⟨hm', -, hpc'⟩ := hh
      rw [hjs] at hpc'
      exact (panic_spec hp hj hpc' (leaf_rsp hm' hrsp) (leaf_frame hm' hwf hf) hnf hfr).monoR
        fun s h ↦ hR s h
    · exact cont lf h hg st' hh

end

end ProverX64V3Clmul.Pool.Fixups
