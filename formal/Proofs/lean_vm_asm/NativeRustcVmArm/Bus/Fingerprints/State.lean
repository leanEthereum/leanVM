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

@[expose] def regList (m0 : MachineData) : List (XReg × UInt64) :=
  [(.X19, m0.regs.X0), (.X20, m0.regs.X7), (.X21, m0.regs.X1), (.X22, m0.regs.X6), (.X23, m0.regs.X4),
    (.X24, m0.regs.X5), (.X25, m0.regs.X2), (.X26, m0.regs.X3), (.X27, stackArg m0 24),
    (.X28, stackArg m0 16), (.X29, stackArg m0 8)]

/-- The registers holding the arguments across the four dot products. -/
abbrev Regs (m0 m : MachineData) : Prop := ∀ q ∈ regList m0, m.regs.getXReg q.1 = q.2

theorem regList_calleeSaved (m0 : MachineData) : ∀ q ∈ regList m0, calleeSaved q.1 = true := by
  simp [regList, calleeSaved]

theorem Regs.call {m0 m m' : MachineData} (h : Regs m0 m)
    (hc : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) : Regs m0 m' :=
  fun q hq ↦ (hc _ (regList_calleeSaved m0 q hq)).trans (h q hq)

/-- A block that leaves each argument register alone or reloads it. -/
theorem Regs.block [Labels] {m0 m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (h : Regs m0 m) (hm : Match (Env.ofMachine m rs) S m')
    (hr : ∀ q ∈ regList m0, S.reg q.1 = some (.reg q.1) ∨ m'.regs.getXReg q.1 = q.2) : Regs m0 m' :=
  fun q hq ↦ (hr q hq).elim (fun e ↦ (Bus.mov_reg hm e).trans (h q hq)) id

abbrev stateFp (m : MachineData) := dot (wt m 3) (stateTerms m).toArray
abbrev inFp (m : MachineData) := dot (wt m 6) (inTerms m).toArray
abbrev memFp (m : MachineData) := dot (wt m 6) (memTerms m).toArray
abbrev bcFp (m : MachineData) := dot (wt m 3) (bcTerms m).toArray

variable [Host] {m0 : MachineData} {k : Nat}

/-- The frame with the stack arguments above it, before any output is written. -/
private theorem stackState (h : Pre m0) {m : MachineData} (hf : EntryFrame m0 m) :
    ∃ _hwf : (Env.ofMachine m [(fb m0, 592)]).WF,
      Match (Env.ofMachine m [(fb m0, 592)]) stackS m ∧
      ∀ o, o + 8 ≤ 32 →
        (Sym.load 0 (560 + o) 8).eval (Env.ofMachine m [(fb m0, 592)]) = (stackArg m0 o).toBitVec := by
  have hN := h.stack.2.1
  have hb : fb m0 + BitVec.ofNat 64 560 = m0.regs.SP.toBitVec := base_add_eq
  have hF := Nat.le_trans frame_le hN
  have hbase := base_toNat (m0 := m0) (F := 560) hF
  refine ⟨Env.wf_of ⟨⟨fun i hi ↦ hf.kept _ ?_, ?_⟩, trivial⟩ (List.pairwise_singleton _ _), ?_,
    fun o ho ↦ ?_⟩
  · by_cases hi' : i < 560
    · exact (Bus.frame_mapped h.stack frame_le).1 i hi'
    · have hq := h.arg.1 (i - 560) (by omega)
      rwa [← hb, NativeRustcVm.addr_add_add, show 560 + (i - 560) = i by omega] at hq
  · have hn := h.arg.2
    unfold NoWrap at hn ⊢
    rw [hbase]
    change m0.regs.SP.toNat + 32 ≤ _ at hn
    omega
  · exact match_ofMachine (sregions := [(592, true)]) (regions := [(fb m0, 592)])
      ⟨rfl, fun _ ↦ Bus.base_aligned h.stack frame_le rfl, trivial⟩
      (by rw [hf.sp]; simp [Sym.eval, Env.base_ofMachine_eq]) trivial trivial trivial trivial
  · have hn : NoWrap m0.regs.SP.toBitVec 32 := h.arg.2
    have hs : ∀ i < 8, m.dmem.get? (m0.regs.SP.toBitVec + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        m0.dmem.get? (m0.regs.SP.toBitVec + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [NativeRustcVm.addr_add_add]
      refine hf.same _ fun hq ↦ ?_
      rcases hq with hq | hq
      · have hb : (stackBelow m0 N).toNat = m0.regs.SP.toNat - N := base_toNat hN
        have hv : (m0.regs.SP.toBitVec + BitVec.ofNat 64 (o + i)).toNat = m0.regs.SP.toNat + (o + i) :=
          NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hn; omega)
        change InRange (stackBelow m0 N) N _ at hq
        rw [Sym.inRange_iff (Bus.stack_noWrap h.stack), hv, hb] at hq
        omega
      · exact hq
    change Env.load _ 0 (560 + o) 8 = _
    rw [load_eq_wordOf]
    change (wordOf m.dmem (fb m0 + BitVec.ofNat 64 (560 + o))).toBitVec = _
    rw [← NativeRustcVm.addr_add_add, hb, NativeRustcVm.wordOf_congr hs]
    rfl

/-- The prologue and the first dot: the state separator, the boundary PC, and one. -/
theorem state (hp : Placed code k) (h : Pre m0) (hd : DotSpec)
    (cont : ∀ m, Frame m0 m → Regs m0 m → EWAt m.dmem (out m0 0) (stateFp m0) →
      Eventually (step1 Host.exe) (Goal m0) ⟨m, Host.addrOf (k + b1Offset)⟩) :
    Eventually (step1 Host.exe) (Goal m0) ⟨m0, Labels.label entryLabel⟩ := by
  have hN := h.stack.2.1
  have hb0 := splitBlock (n := 8) (infix_of b0_in_code (by decide) hp) (by decide)
  have hb1 := splitBlock (n := 6) hb0.2 (by decide)
  have hb2 := splitBlock (n := 2) hb1.2 (by decide)
  have hb3 := splitBlock (n := 2) hb2.2 (by decide)
  have hwf := Bus.wf_env0 h.stack frame_le
  rw [hp.label entry_at]
  refine exec_then hb0.1 run_prologue hwf (Bus.match_entry h.stack frame_le rfl) fun st0 hm0 pc0 ↦ ?_
  have f0 : EntryFrame m0 st0.data := Fr.ofPrologue hN frame_le hm0 hwf rfl
    (by decide) slots_le (by decide) (by decide)
  obtain ⟨wf1, mt1, la⟩ := stackState h f0
  refine at_pc pc0 ?_
  refine exec_then hb1.1 run_stackMoves wf1 mt1 fun st1 hm1 pc1 ↦ ?_
  have f1 : EntryFrame m0 st1.data :=
    Fr.ofBlock f0 mt1 hm1 wf1 rfl rfl rfl (Bus.ofBlock_keep rfl)
  have h8 : st1.data.regs.getXReg .X8 = stackArg m0 0 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X8 (.load 0 560 8) rfl).trans (la 0 (by decide)))
  have h29 : st1.data.regs.getXReg .X29 = stackArg m0 8 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X29 (.load 0 568 8) rfl).trans (la 8 (by decide)))
  have h9 : st1.data.regs.getXReg .X9 = 1 := UInt64.toBitVec_inj.mp (hm1.regs .X9 (.lit 1) rfl)
  have mv (r r' : XReg) (h1 : (Bus.after ((b0.drop 8).take 6) stackS).reg r = some (.reg r'))
      (h0 : (Bus.after (b0.take 8) (init [(560, true)] (.ptr 0 560))).reg r' = some (.reg r')) :
      st1.data.regs.getXReg r = m0.regs.getXReg r' := by
    rw [Bus.after_eq run_stackMoves] at h1
    rw [Bus.after_eq run_prologue] at h0
    exact (Bus.mov_reg hm1 h1).trans (Bus.mov_reg hm0 h0)
  have h23 := mv .X23 .X4 rfl rfl
  have h25 := mv .X25 .X2 rfl rfl
  have h26 := mv .X26 .X3 rfl rfl
  have f1' : Frame m0 st1.data := Bus.Fr.mono f1 fun _ hq ↦ hq.elim
  refine at_pc pc1 ?_
  refine argBlock h f1 h.pc.1 h8 hb2.1 run_pcWords rfl (by decide) (by decide)
    fun st2 f2 hm2 _ pc2 ↦ ?_
  have pcw (o : Nat) (ho : o + 8 ≤ 24) (r : XReg)
      (hr : (Bus.after ((b0.drop 14).take 2) (argS .X8 24)).reg r = some (.load 1 o 8)) :
      st2.data.regs.getXReg r = wordOf m0.dmem ((stackArg m0 0).toBitVec + BitVec.ofNat 64 o) := by
    rw [Bus.after_eq run_pcWords] at hr
    exact UInt64.toBitVec_inj.mp ((hm2.regs r _ hr).trans (inputWord h f1' h.pc (by omega)))
  have l0 := pcw 0 (by decide) .X10 rfl
  have l1 := pcw 8 (by decide) .X11 rfl
  have l2 := pcw 16 (by decide) .X8 rfl
  rw [NativeRustcVm.addr_add_zero] at l0
  have k2 (r : XReg) (hr : (Bus.after ((b0.drop 14).take 2) (argS .X8 24)).reg r = some (.reg r)) :
      st2.data.regs.getXReg r = st1.data.regs.getXReg r := by
    rw [Bus.after_eq run_pcWords] at hr
    exact Bus.mov_reg hm2 hr
  obtain ⟨wf3, mt3, la'⟩ := stackState h f2
  refine at_pc pc2 ?_
  refine exec_then hb3.1 run_stackArgs wf3 mt3 fun st3 hm3 pc3 ↦ ?_
  have f3 : EntryFrame m0 st3.data :=
    Fr.ofBlock f2 mt3 hm3 wf3 rfl rfl rfl (Bus.ofBlock_keep rfl)
  have h27 : st3.data.regs.getXReg .X27 = stackArg m0 24 :=
    UInt64.toBitVec_inj.mp ((hm3.regs .X27 (.load 0 584 8) rfl).trans (la' 24 (by decide)))
  have h28 : st3.data.regs.getXReg .X28 = stackArg m0 16 :=
    UInt64.toBitVec_inj.mp ((hm3.regs .X28 (.load 0 576 8) rfl).trans (la' 16 (by decide)))
  have k3 (r : XReg) (hr : (Bus.after ((b0.drop 16).take 2) stackS).reg r = some (.reg r)) :
      st3.data.regs.getXReg r = st2.data.regs.getXReg r := by
    rw [Bus.after_eq run_stackArgs] at hr
    exact Bus.mov_reg hm3 hr
  have f3' : Frame m0 st3.data := Bus.Fr.mono f3 fun _ hq ↦ hq.elim
  have hwf4 := Bus.wf_frame h.stack frame_le f3.kept
  have hm4 := Bus.match_frame h.stack frame_le rfl f3.sp
  refine at_pc pc3 ?_
  refine exec_then hb3.2 run_stateRest hwf4 hm4 fun st4 hm4' pc4 ↦ ?_
  have f4 : Frame m0 st4.data :=
    Bus.Fr.block f3' hN frame_le hm4' hwf4 rfl (by decide) (by decide) slots_le
  have e9 : st3.data.regs.getXReg .X9 = 1 := (k3 .X9 rfl).trans ((k2 .X9 rfl).trans h9)
  have e10 : st3.data.regs.getXReg .X10 = wordOf m0.dmem (stackArg m0 0).toBitVec :=
    (k3 .X10 rfl).trans l0
  have e11 : st3.data.regs.getXReg .X11 = wordOf m0.dmem ((stackArg m0 0).toBitVec + 8#64) :=
    (k3 .X11 rfl).trans l1
  have e8 : st3.data.regs.getXReg .X8 = wordOf m0.dmem ((stackArg m0 0).toBitVec + 16#64) :=
    (k3 .X8 rfl).trans l2
  have wr (o : Nat) (ho : o + 8 ≤ 560) (y : UInt64) (v : Sym)
      (hw : ∀ i < 8, findWrite 0 (o + i) (Bus.after (b0.drop 18) (init [(560, true)] (.ptr 0 0))).mem = some (v, i))
      (e : v.eval (Env.ofMachine st3.data [(fb m0, 560)]) = y.toBitVec) :
      WordAt st4.data.dmem (loc m0 o) y := by
    rw [Bus.after_eq run_stateRest] at hw
    exact writeLoc (rs := []) hm4' o ho hw e
  have w8 := wr 8 (by decide) 1 (.reg .X9) (by rw [Bus.after_eq run_stateRest]; decide)
    (by rw [Sym.eval, Env.ofMachine_regs, e9])
  have w16 := wr 16 (by decide) 0 (.lit 0) (by rw [Bus.after_eq run_stateRest]; decide) rfl
  have w24 := wr 24 (by decide) 0 (.lit 0) (by rw [Bus.after_eq run_stateRest]; decide) rfl
  have w32 := wr 32 (by decide) _ (.reg .X10) (by rw [Bus.after_eq run_stateRest]; decide)
    (by rw [Sym.eval, Env.ofMachine_regs, e10])
  have w40 := wr 40 (by decide) _ (.reg .X11) (by rw [Bus.after_eq run_stateRest]; decide)
    (by rw [Sym.eval, Env.ofMachine_regs, e11])
  have w48 := wr 48 (by decide) _ (.reg .X8) (by rw [Bus.after_eq run_stateRest]; decide)
    (by rw [Sym.eval, Env.ofMachine_regs, e8])
  have w56 := wr 56 (by decide) 1 (.reg .X9) (by rw [Bus.after_eq run_stateRest]; decide)
    (by rw [Sym.eval, Env.ofMachine_regs, e9])
  have w64 := wr 64 (by decide) 0 (.lit 0) (by rw [Bus.after_eq run_stateRest]; decide) rfl
  have w72 := wr 72 (by decide) 0 (.lit 0) (by rw [Bus.after_eq run_stateRest]; decide) rfl
  have hbuf : EWsAt st4.data.dmem (loc m0 8) (stateTerms m0) := by
    refine Bus.ewsAt_of_words _ fun i hi ↦ ?_
    change i < 3 at hi
    simp only [loc, NativeRustcVm.addr_add_add]
    match i, hi with
    | 0, _ => exact ⟨w8, w16, w24⟩
    | 1, _ => exact ⟨w32, w40, w48⟩
    | 2, _ => exact ⟨w56, w64, w72⟩
  -- The argument registers, from the moves of the four blocks.
  have old (r : XReg) (h1 : (Bus.after (b0.drop 18) (init [(560, true)] (.ptr 0 0))).reg r = some (.reg r))
      (h3 : (Bus.after ((b0.drop 16).take 2) stackS).reg r = some (.reg r))
      (h2 : (Bus.after ((b0.drop 14).take 2) (argS .X8 24)).reg r = some (.reg r)) :
      st4.data.regs.getXReg r = st1.data.regs.getXReg r := by
    rw [Bus.after_eq run_stateRest] at h1
    exact (Bus.mov_reg hm4' h1).trans ((k3 r h3).trans (k2 r h2))
  have e4 (r r' : XReg) (h1 : (Bus.after (b0.drop 18) (init [(560, true)] (.ptr 0 0))).reg r = some (.reg r'))
      (h3 : (Bus.after ((b0.drop 16).take 2) stackS).reg r' = some (.reg r'))
      (h2 : (Bus.after ((b0.drop 14).take 2) (argS .X8 24)).reg r' = some (.reg r'))
      (h1' : (Bus.after ((b0.drop 8).take 6) stackS).reg r' = some (.reg r'))
      (h0 : (Bus.after (b0.take 8) (init [(560, true)] (.ptr 0 560))).reg r' = some (.reg r')) :
      st4.data.regs.getXReg r = m0.regs.getXReg r' := by
    rw [Bus.after_eq run_stateRest] at h1
    exact (Bus.mov_reg hm4' h1).trans ((k3 r' h3).trans ((k2 r' h2).trans (mv r' r' h1' h0)))
  have hr : Regs m0 st4.data := by
    intro q hq
    simp only [regList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e4 .X19 .X0 rfl rfl rfl rfl rfl
    · exact e4 .X20 .X7 rfl rfl rfl rfl rfl
    · exact e4 .X21 .X1 rfl rfl rfl rfl rfl
    · exact e4 .X22 .X6 rfl rfl rfl rfl rfl
    · exact (old .X23 rfl rfl rfl).trans h23
    · exact e4 .X24 .X5 rfl rfl rfl rfl rfl
    · exact (old .X25 rfl rfl rfl).trans h25
    · exact (old .X26 rfl rfl rfl).trans h26
    · exact (Bus.mov_reg hm4' (r := .X27) (r' := .X27) rfl).trans h27
    · exact (Bus.mov_reg hm4' (r := .X28) (r' := .X28) rfl).trans h28
    · exact (old .X29 rfl rfl rfl).trans h29
  have ha : DotArgs m0 8 3 st4.data := ⟨e4 .X1 .X1 rfl rfl rfl rfl rfl,
    congrArg BitVec.toNat (hm4'.regs .X2 (.lit 3) rfl), hm4'.regs .X3 (.ptr 0 8) rfl,
    congrArg BitVec.toNat (hm4'.regs .X4 (.lit 3) rfl)⟩
  have e0 : st4.data.regs.X0.toBitVec = out m0 0 := by
    change (st4.data.regs.getXReg .X0).toBitVec = _
    rw [e4 .X0 .X0 rfl rfl rfl rfl rfl, out, NativeRustcVm.addr_add_zero]
    rfl
  exact dotOut h hd f4 ha (by decide) (by decide) (by decide) hbuf rfl e0 (by decide) pc4
    (fun m f ans cs _ ↦ cont m f (hr.call cs) ans)

end
end NativeRustcVmArm.Bus.Fingerprints
