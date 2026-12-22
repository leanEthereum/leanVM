module

public import NativeRustcVmArm.Arrays.MultilinearEvalByOfMultilinearEval.Exec

/-! Streaming invariant for the ARM cubic multilinear evaluator. The current carry is in the
sret slot; the frame holds pending entries and flags. -/

namespace NativeRustcVmArm.Arrays.MleOfMultilinearEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval
open NativeVm.Model NativeRustcVmArm.Arrays.MleFrame
open NativeRustcVm (EWAt ewOf ewsOf WordAt wordOf)
open NativeRustcVm.Mle (stream cont setP)

set_option linter.concreteInstances false

@[expose] public section

abbrev target (m : MachineData) : EW := stream (point m) (entries m) (fun _ ↦ none)
abbrev count (m : MachineData) := m.regs.X3.toNat
abbrev dim (m : MachineData) := m.regs.X5.toNat
abbrev elt (a : UInt64) (i : Nat) := loc a.toBitVec (24 * i)
abbrev Goal (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ MleOfMultilinearEvalPost m s.data

def loopRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]
def fixedRegs : List XReg := [.X19, .X20, .X22, .X23, .X24, .X26, .X27, .X28, .X29]

structure Loop (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  frame : MleFrame.Body m s
  outPtr : s.regs.X19.toBitVec = out m
  pointPtr : s.regs.X20.toBitVec = m.regs.X4.toBitVec
  eltPtr : s.regs.X21.toBitVec = elt m.regs.X2 i
  pointLen : s.regs.X22 = m.regs.X5
  inputLen : s.regs.X23 = m.regs.X3
  n : s.regs.X24 = m.regs.X3
  index : s.regs.X25.toNat = i
  p1 : s.regs.X26.toBitVec = loc (fb m) 48
  p2 : s.regs.X27.toBitVec = loc (fb m) 72
  one : s.regs.X28 = 1
  p0 : s.regs.X29.toBitVec = loc (fb m) 24
  p4 : (wordOf s.dmem (loc (fb m) 8)).toBitVec = loc (fb m) 120
  p3 : (wordOf s.dmem (loc (fb m) 16)).toBitVec = loc (fb m) 96
  flags : Flags m s

end

public section

variable {m s t : MachineData}

theorem target_eq : target m = multilinearEval (slice m m.regs.X2 m.regs.X3) (slice m m.regs.X4 m.regs.X5) :=
  NativeRustcVm.Mle.stream_eq _ _

theorem pointLength : (point m).length = dim m := NativeRustcVm.length_ewsOf ..
theorem entriesLength : (entries m).length = count m := NativeRustcVm.length_ewsOf ..

theorem target_zero (h : count m = 0) : target m = 0 := by
  have he : entries m = [] := List.eq_nil_of_length_eq_zero (entriesLength.trans h)
  rw [show target m = stream (point m) (entries m) (fun _ ↦ none) from rfl, he]
  rfl

theorem target_first (h : 0 < count m) (hp : dim m = 0) :
    target m = (entries m)[0]'(entriesLength ▸ h) := by
  have he := List.drop_eq_getElem_cons (l := entries m) (i := 0) (entriesLength ▸ h)
  rw [List.drop_zero] at he
  unfold target
  conv => lhs; arg 2; rw [he]
  rw [NativeRustcVm.Mle.stream_cons, NativeRustcVm.Mle.cont_top _ (by rw [pointLength, hp])]

theorem Loop.move {i : Nat} (h : Loop m i s) (hb : MleFrame.Body m t)
    (hr : ∀ r ∈ loopRegs, t.regs.getXReg r = s.regs.getXReg r)
    (hbytes : ∀ q, 8 ≤ q → q < 24 → t.dmem.get? (loc (fb m) q) = s.dmem.get? (loc (fb m) q))
    (hf : Flags m t) : Loop m i t := by
  refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hf⟩
  · exact (congrArg UInt64.toBitVec (hr .X19 (by simp [loopRegs]))).trans h.outPtr
  · exact (congrArg UInt64.toBitVec (hr .X20 (by simp [loopRegs]))).trans h.pointPtr
  · exact (congrArg UInt64.toBitVec (hr .X21 (by simp [loopRegs]))).trans h.eltPtr
  · exact (hr .X22 (by simp [loopRegs])).trans h.pointLen
  · exact (hr .X23 (by simp [loopRegs])).trans h.inputLen
  · exact (hr .X24 (by simp [loopRegs])).trans h.n
  · exact (congrArg UInt64.toNat (hr .X25 (by simp [loopRegs]))).trans h.index
  · exact (congrArg UInt64.toBitVec (hr .X26 (by simp [loopRegs]))).trans h.p1
  · exact (congrArg UInt64.toBitVec (hr .X27 (by simp [loopRegs]))).trans h.p2
  · exact (hr .X28 (by simp [loopRegs])).trans h.one
  · exact (congrArg UInt64.toBitVec (hr .X29 (by simp [loopRegs]))).trans h.p0
  · rw [NativeRustcVm.wordOf_congr (d := s.dmem) fun q hq ↦ by
      rw [NativeRustcVm.addr_add]; exact hbytes _ (by omega) (by omega)]
    exact h.p4
  · rw [NativeRustcVm.wordOf_congr (d := s.dmem) fun q hq ↦ by
      rw [NativeRustcVm.addr_add]; exact hbytes _ (by omega) (by omega)]
    exact h.p3

theorem frame_match [Kraken.Labels] (hS : StackOk m N) (hb : MleFrame.Body m s) :
    Match (frameEnv m s F) frameS s :=
  match_ofMachine ⟨rfl, fun _ ↦ frameAlign hS, trivial⟩ (by rw [hb.sp]; simp [Sym.eval])
    trivial trivial trivial trivial

theorem out_match [Kraken.Labels] (hS : StackOk m N) (hb : MleFrame.Body m s)
    (ho : s.regs.X19.toBitVec = out m) :
    Match (Env.ofMachine s [(fb m, F), (out m, 24)]) outS s :=
  match_ofMachine ⟨rfl, fun _ ↦ frameAlign hS, rfl, nofun, trivial⟩
    (by rw [hb.sp]; simp [Sym.eval]) ⟨by change s.regs.X19.toBitVec = out m + 0#64; simpa, trivial⟩
    trivial trivial trivial

theorem outWF (h : MleOfMultilinearEvalPre m) (hb : MleFrame.Body m s) :
    (Env.ofMachine s [(fb m, F), (out m, 24)]).WF :=
  wf2 (hb.readable (frameRead h.1)) (hb.readable h.2.2.2.2.2.1) (frameApart h.1 h.2.2.2.2.2.2.1)

theorem pend_set {j : Nat} {v : EW} (hj : j < 5)
    (hf : t.dmem.get? (loc (fb m) (flagAt j)) = some 1)
    (hv : EWAt t.dmem (loc (fb m) (pendingAt j)) v)
    (hk : ∀ i < 5, i ≠ j → t.dmem.get? (loc (fb m) (flagAt i)) = s.dmem.get? (loc (fb m) (flagAt i)) ∧
      ∀ q < 24, t.dmem.get? (loc (fb m) (pendingAt i + q)) = s.dmem.get? (loc (fb m) (pendingAt i + q))) :
    pending m t = setP (pending m s) j (some v) := by
  funext i
  by_cases h : i = j
  · subst i
    rw [setP, ite_eq_left rfl, pending, ite_eq_left ⟨hj, hf⟩, NativeRustcVm.ewOf_of_ewAt hv]
  · rw [setP, ite_eq_right h]
    by_cases hi : i < 5
    · unfold pending
      obtain ⟨hfl, hew⟩ := hk i hi h
      rw [hfl, NativeRustcVm.ewOf_congr (d := s.dmem) fun q hq ↦ by
        rw [NativeRustcVm.addr_add]; exact hew q hq]
    · simp [pending, hi]

theorem pend_clear {j : Nat}
    (hf : t.dmem.get? (loc (fb m) (flagAt j)) = some 0)
    (hk : ∀ i < 5, i ≠ j → t.dmem.get? (loc (fb m) (flagAt i)) = s.dmem.get? (loc (fb m) (flagAt i)) ∧
      ∀ q < 24, t.dmem.get? (loc (fb m) (pendingAt i + q)) = s.dmem.get? (loc (fb m) (pendingAt i + q))) :
    pending m t = setP (pending m s) j none := by
  funext i
  by_cases h : i = j
  · subst i
    rw [setP, ite_eq_left rfl, pending, hf]
    simp
  · rw [setP, ite_eq_right h]
    by_cases hi : i < 5
    · unfold pending
      obtain ⟨hfl, hew⟩ := hk i hi h
      rw [hfl, NativeRustcVm.ewOf_congr (d := s.dmem) fun q hq ↦ by
        rw [NativeRustcVm.addr_add]; exact hew q hq]
    · simp [pending, hi]

variable [Host] {k : Nat}

theorem finish (hp : Placed code k) (hS : StackOk m N) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b32Offset)) (hb : MleFrame.Body m st.data)
    (hv : EWAt st.data.dmem (out m) (target m)) : Eventually (step1 Host.exe) (Goal m) st := by
  have hwf := Arrays.wf_one (hb.readable (frameRead hS)).1 (frameRead hS).2
  refine exec_at (b32_in_code.trans hp.1 (by simp [b32])) run_b32 hwf hpc (frame_match hS hb)
    fun st' hm' hpc' ↦ ?_
  rw [← after_eq run_b32] at hm'
  obtain ⟨hsaved, h30⟩ := hb.ret (rs := []) hm' hwf (by simp [slots])
    (by decide : restores slots F (after b32 frameS) = true)
  have hd := hm'.dmem_eq hwf (by decide : (after b32 frameS).mem = [])
  refine .done _ ⟨hpc'.trans (by simp [retOf, h30]), ?_, ?_, hsaved⟩
  · rw [hd, ← target_eq]; exact hv
  · intro p hp'
    rw [hd]
    exact sameOut hb p hp'

end

end NativeRustcVmArm.Arrays.MleOfMultilinearEval
