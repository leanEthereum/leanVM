module

public import NativeRustcVmArm.Bus.Fingerprints.Dot
public import NativeRustcVmArm.Bus.GkrCommon

namespace NativeRustcVmArm.Bus.Fingerprints

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Fingerprints
open NativeVm.Model NativeRustcVmArm.Ring
open NativeRustcVmArm.Layout (infix_of)
open NativeRustcVmArm.Bus.Gkr (at_pc)
open NativeRustcVm (EWAt EWsAt WordAt ewOf wordOf)

public section

structure Regs (m0 m : MachineData) : Prop where
  x19 : m.regs.getXReg .X19 = m0.regs.X0
  x20 : m.regs.getXReg .X20 = m0.regs.X5
  x21 : m.regs.getXReg .X21 = m0.regs.X1
  x22 : m.regs.getXReg .X22 = m0.regs.X4
  x23 : m.regs.getXReg .X23 = m0.regs.X7
  x24 : m.regs.getXReg .X24 = m0.regs.X2
  x25 : m.regs.getXReg .X25 = m0.regs.X3
  x26 : m.regs.getXReg .X26 = stackArg m0 0

theorem Regs.call {m0 m m' : MachineData} (h : Regs m0 m)
    (hc : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) : Regs m0 m' :=
  ⟨(hc .X19 rfl).trans h.x19, (hc .X20 rfl).trans h.x20, (hc .X21 rfl).trans h.x21,
    (hc .X22 rfl).trans h.x22, (hc .X23 rfl).trans h.x23, (hc .X24 rfl).trans h.x24,
    (hc .X25 rfl).trans h.x25, (hc .X26 rfl).trans h.x26⟩

abbrev stateFp (m : MachineData) := dot (wt m 3) (stateTerms m).toArray
abbrev memFp (m : MachineData) := dot (wt m 6) (memTerms m).toArray
abbrev bcFp (m : MachineData) := dot (wt m 3) (bcTerms m).toArray

variable [Host] {m0 : MachineData} {k : Nat}

private theorem stackArgState (h : Pre m0) {m : MachineData} (hf : EntryFrame m0 m) :
    ∃ _hwf : (Env.ofMachine m [(fb m0, 408)]).WF,
      Match (Env.ofMachine m [(fb m0, 408)]) (init [(408, true)] (.ptr 0 0)) m ∧
      (Sym.load 0 400 8).eval (Env.ofMachine m [(fb m0, 408)]) = (stackArg m0 0).toBitVec := by
  have hN := h.stack.2.1
  have hb : fb m0 + BitVec.ofNat 64 400 = m0.regs.SP.toBitVec := base_add_eq
  have hF := Nat.le_trans frame_le hN
  have hbase := base_toNat (m0 := m0) (F := 400) hF
  refine ⟨Env.wf_of ⟨⟨fun i hi ↦ hf.kept _ ?_, ?_⟩, trivial⟩ (List.pairwise_singleton _ _), ?_, ?_⟩
  · by_cases hi' : i < 400
    · exact (Bus.frame_mapped h.stack frame_le).1 i hi'
    · have hq := h.arg.1 (i - 400) (by omega)
      rwa [← hb, NativeRustcVm.addr_add_add, show 400 + (i - 400) = i by omega] at hq
  · have hn := h.arg.2
    unfold NoWrap at hn ⊢
    rw [hbase]
    change m0.regs.SP.toNat + 8 ≤ _ at hn
    omega
  · exact match_ofMachine (sregions := [(408, true)]) (regions := [(fb m0, 408)])
      ⟨rfl, fun _ ↦ Bus.base_aligned h.stack frame_le rfl, trivial⟩
      (by rw [hf.sp]; simp [Sym.eval, Env.base_ofMachine_eq]) trivial trivial trivial trivial
  · have hn : NoWrap m0.regs.SP.toBitVec 8 := h.arg.2
    have hs : ∀ i < 8, m.dmem.get? (m0.regs.SP.toBitVec + BitVec.ofNat 64 i) =
        m0.dmem.get? (m0.regs.SP.toBitVec + BitVec.ofNat 64 i) := fun i hi ↦ by
      refine hf.same _ fun hq ↦ ?_
      rcases hq with hq | hq
      · have hb : (stackBelow m0 N).toNat = m0.regs.SP.toNat - N := base_toNat hN
        have hv : (m0.regs.SP.toBitVec + BitVec.ofNat 64 i).toNat = m0.regs.SP.toNat + i :=
          NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hn; omega)
        change InRange (stackBelow m0 N) N _ at hq
        rw [Sym.inRange_iff (Bus.stack_noWrap h.stack), hv, hb] at hq
        omega
      · exact hq
    change Env.load _ 0 400 8 = _
    rw [load_eq_wordOf]
    change (wordOf m.dmem (fb m0 + BitVec.ofNat 64 400)).toBitVec = _
    rw [hb, NativeRustcVm.wordOf_congr hs]
    simp [stackArg]

/-- The prologue and the first dot: the state separator, the boundary PC, and one. -/
theorem state (hp : Placed code k) (h : Pre m0) (hd : DotSpec)
    (cont : ∀ m, Frame m0 m → Regs m0 m → EWAt m.dmem (out m0 0) (stateFp m0) →
      Eventually (step1 Host.exe) (Goal m0) ⟨m, Host.addrOf (k + b1Offset)⟩) :
    Eventually (step1 Host.exe) (Goal m0) ⟨m0, Labels.label entryLabel⟩ := by
  have hN := h.stack.2.1
  have hb0 := splitBlock (n := 7) (infix_of b0_in_code (by native_decide) hp) (by native_decide)
  have hb1 := splitBlock (n := 5) hb0.2 (by native_decide)
  have hb2 := splitBlock (n := 1) hb1.2 (by native_decide)
  have hwf := Bus.wf_env0 h.stack frame_le
  rw [hp.label entry_at]
  refine exec_then hb0.1 run_prologue hwf (Bus.match_entry h.stack frame_le rfl) fun st0 hm0 pc0 ↦ ?_
  have f0 : EntryFrame m0 st0.data := Fr.ofPrologue hN frame_le hm0 hwf rfl
    (by native_decide) slots_le (by native_decide) (by native_decide)
  have e6 : st0.data.regs.getXReg .X6 = m0.regs.X6 := Bus.mov_reg hm0 (r := .X6) (r' := .X6) rfl
  refine at_pc pc0 ?_
  refine argBlock h f0 h.pc.1 e6 hb1.1 run_statePair rfl (by native_decide) (by native_decide) fun st1 f1 hm1 _ pc1 ↦ ?_
  have f0' : Frame m0 st0.data := Bus.Fr.mono f0 fun _ hf ↦ hf.elim
  have l0 : st1.data.regs.getXReg .X9 = (inp m0 m0.regs.X6).c0 := by
    have e := (hm1.regs .X9 (.load 1 0 8) rfl).trans (inputWord h f0' h.pc (by decide : 0 + 8 ≤ 24))
    rw [NativeRustcVm.addr_add_zero] at e
    exact UInt64.toBitVec_inj.mp e
  have l1 : st1.data.regs.getXReg .X10 = (inp m0 m0.regs.X6).c1 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X10 (.load 1 8 8) rfl).trans (inputWord h f0' h.pc (by decide : 8 + 8 ≤ 24)))
  have h6 : st1.data.regs.getXReg .X6 = m0.regs.X6 := argReg hm1 rfl
  obtain ⟨wf1, mt1, la⟩ := stackArgState h f1
  refine at_pc pc1 ?_
  refine exec_then hb2.1 run_stackArg wf1 mt1 fun st2 hm2 pc2 ↦ ?_
  have f2 := Fr.ofBlock f1 mt1 hm2 wf1 rfl rfl rfl (Bus.ofBlock_keep rfl)
  have h26 : st2.data.regs.getXReg .X26 = stackArg m0 0 :=
    UInt64.toBitVec_inj.mp ((hm2.regs .X26 (.load 0 400 8) rfl).trans la)
  have h6' := (Bus.mov_reg hm2 (r := .X6) (r' := .X6) rfl).trans h6
  have f2' : Frame m0 st2.data := Bus.Fr.mono f2 fun _ hq ↦ hq.elim
  refine at_pc pc2 ?_
  refine argBlock h f2' h.pc.1 h6' hb2.2 run_stateRest rfl (by native_decide) (by native_decide) fun st3 f3 hm3 _ pc3 ↦ ?_
  have kx (r : XReg) (h0 : (Bus.after (b0.take 7) (init [(400, true)] (.ptr 0 400))).reg r = some (.reg r))
      (h1 : (Bus.after ((b0.drop 7).take 5) (argS .X6 24)).reg r = some (.reg r))
      (h2 : (Bus.after ((b0.drop 12).take 1) (init [(408, true)] (.ptr 0 0))).reg r = some (.reg r)) :
      st2.data.regs.getXReg r = m0.regs.getXReg r := by
    rw [Bus.after_eq run_prologue] at h0
    rw [Bus.after_eq run_statePair] at h1
    rw [Bus.after_eq run_stackArg] at h2
    exact (Bus.mov_reg hm2 h2).trans ((Bus.mov_reg hm1 h1).trans (Bus.mov_reg hm0 h0))
  have h8 : st2.data.regs.getXReg .X8 = 1 :=
    (Bus.mov_reg hm2 rfl).trans (UInt64.toBitVec_inj.mp (hm1.regs .X8 (.lit 1) rfl))
  have w8 := writeLoc hm3 8 (by native_decide) (v := .reg .X8) (y := 1) (by native_decide) (by rw [Sym.eval, Env.ofMachine_regs, h8])
  have w16 := writeLoc hm3 16 (by native_decide) (v := .lit 0) (y := 0) (by native_decide) rfl
  have w24 := writeLoc hm3 24 (by native_decide) (v := .lit 0) (y := 0) (by native_decide) rfl
  have w32 := writeLoc hm3 32 (by native_decide) (v := .reg .X9) (by native_decide)
    (show (Sym.reg .X9).eval _ = (inp m0 m0.regs.X6).c0.toBitVec by
      rw [Sym.eval, Env.ofMachine_regs, Bus.mov_reg hm2 rfl, l0])
  have w40 := writeLoc hm3 40 (by native_decide) (v := .reg .X10) (by native_decide)
    (show (Sym.reg .X10).eval _ = (inp m0 m0.regs.X6).c1.toBitVec by
      rw [Sym.eval, Env.ofMachine_regs, Bus.mov_reg hm2 rfl, l1])
  have w48 := writeLoc hm3 48 (by native_decide) (v := .load 1 16 8) (by native_decide)
    (inputWord h f2' h.pc (by decide : 16 + 8 ≤ 24))
  have w56 := writeLoc hm3 56 (by native_decide) (v := .reg .X8) (y := 1) (by native_decide)
    (by rw [Sym.eval, Env.ofMachine_regs, h8])
  have w64 := writeLoc hm3 64 (by native_decide) (v := .lit 0) (y := 0) (by native_decide) rfl
  have w72 := writeLoc hm3 72 (by native_decide) (v := .lit 0) (y := 0) (by native_decide) rfl
  have hbuf : EWsAt st3.data.dmem (loc m0 8) (stateTerms m0) := by
    refine Bus.ewsAt_of_words _ fun i hi ↦ ?_
    change i < 3 at hi
    simp only [loc, NativeRustcVm.addr_add_add]
    match i, hi with
    | 0, _ => exact ⟨w8, w16, w24⟩
    | 1, _ => exact ⟨w32, w40, w48⟩
    | 2, _ => exact ⟨w56, w64, w72⟩
  have ha : DotArgs m0 8 3 st3.data := ⟨(Bus.mov_reg hm3 (r := .X1) (r' := .X1) rfl).trans (kx .X1 rfl rfl rfl),
    congrArg BitVec.toNat (hm3.regs .X2 (.lit 3) rfl), hm3.regs .X3 (.ptr 0 8) rfl,
    congrArg BitVec.toNat (hm3.regs .X4 (.lit 3) rfl)⟩
  have hr : Regs m0 st3.data := ⟨(Bus.mov_reg hm3 rfl).trans (kx .X0 rfl rfl rfl),
    (Bus.mov_reg hm3 rfl).trans (kx .X5 rfl rfl rfl), (Bus.mov_reg hm3 rfl).trans (kx .X1 rfl rfl rfl),
    (Bus.mov_reg hm3 rfl).trans ((Bus.mov_reg hm2 rfl).trans
      ((Bus.mov_reg hm1 (r := .X22) (r' := .X4) rfl).trans (Bus.mov_reg hm0 (r := .X4) (r' := .X4) rfl))),
    (Bus.mov_reg hm3 rfl).trans (kx .X7 rfl rfl rfl),
    (Bus.mov_reg hm3 rfl).trans ((Bus.mov_reg hm2 rfl).trans
      ((Bus.mov_reg hm1 (r := .X24) (r' := .X2) rfl).trans (Bus.mov_reg hm0 (r := .X2) (r' := .X2) rfl))),
    (Bus.mov_reg hm3 rfl).trans ((Bus.mov_reg hm2 rfl).trans
      ((Bus.mov_reg hm1 (r := .X25) (r' := .X3) rfl).trans (Bus.mov_reg hm0 (r := .X3) (r' := .X3) rfl))),
    (Bus.mov_reg hm3 rfl).trans h26⟩
  have e0 : st3.data.regs.X0.toBitVec = out m0 0 := by
    change (st3.data.regs.getXReg .X0).toBitVec = _
    rw [Bus.mov_reg hm3 (r := .X0) (r' := .X0) rfl, kx .X0 rfl rfl rfl, out, NativeRustcVm.addr_add_zero]
    rfl
  exact dotOut h hd f3 ha (by native_decide) (by native_decide) (by native_decide) hbuf rfl e0 (by native_decide) pc3
    (fun m f ans cs _ ↦ cont m f (hr.call cs) ans)

end
end NativeRustcVmArm.Bus.Fingerprints
