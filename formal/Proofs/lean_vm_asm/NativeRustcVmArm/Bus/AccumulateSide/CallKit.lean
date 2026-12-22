module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BlockForm.Names
public import NativeRustcVmArm.Bus.AccumulateSide.Calls

/-! The cubic field calls, with results and operands in local stack slots. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt)
open LeanVM.Protocol.Verifier (Placement)

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW}

omit [Host] in
private theorem return_frame {st m' : MachineData} {s o : Nat}
    (hoff : st.regs.X0.toBitVec = frameWord m0 o)
    (hc : Changes st m' s st.regs.X0.toBitVec 24) :
    SameOutside st.dmem m'.dmem (fun q ↦ InRange (stackBelow st s) s q ∨
      InRange (frameWord m0 o) 24 q ∨ outs m0 q) := by
  rw [hoff] at hc
  exact NativeRustcVm.SameOutside.mono hc fun _ hq ↦ hq.elim (fun h ↦ .inr (.inl h)) .inl

/-- `EW::mul` reads and writes 24-byte values. An output slot may coincide with either operand. -/
theorem St.mulLocalFrame (h : Pre L rows bl Fm SL m0)
    (hs : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    {V : Nat → UInt64} {D : List (Sym × Nat)} (hst : St m0 V D st.data)
    {o a b : Nat} (ho : o + 24 ≤ 272) (ha : a + 24 ≤ F) (hb : b + 24 ≤ F)
    (hD : D.all (fun loc ↦ callOk o 24 loc.1) = true)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel ∧ retOf st.data = next)
    (h0 : st.data.regs.X0.toBitVec = frameWord m0 o)
    (h1 : st.data.regs.X1.toBitVec = frameWord m0 a)
    (h2 : st.data.regs.X2.toBitVec = frameWord m0 b)
    {x y : EW} (hx : EWAt st.data.dmem (frameWord m0 a) x)
    (hy : EWAt st.data.dmem (frameWord m0 b) y)
    (cont : ∀ m', St m0 V D m' → EWAt m'.dmem (frameWord m0 o) (x * y) →
      Changes st.data m' ewMulStack (frameWord m0 o) 24 →
      Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hP : EWMulPre st.data := by
    have ho' : o + 24 ≤ F := Nat.le_trans ho (by decide)
    obtain ⟨hro, hao⟩ := frame_operand h hst.fr ho' (by decide) le_mul
    obtain ⟨hra, haa⟩ := frame_operand h hst.fr ha (by decide) le_mul
    obtain ⟨hrb, hab⟩ := frame_operand h hst.fr hb (by decide) le_mul
    exact ⟨hst.fr.stackOk h.stack (by decide) le_mul, h0 ▸ hro, h0 ▸ hao,
      h1 ▸ hra, h1 ▸ haa, h2 ▸ hrb, h2 ▸ hab⟩
  refine St.call h hst le_mul ho hD hs hpc hP
    (fun m' hq ↦ ⟨return_frame h0 hq.2.1, hq.2.2⟩) fun m' hm' hq _ ↦ cont m' hm' ?_ (h0 ▸ hq.2.1)
  rw [← h0]
  exact hq.1 x y (h1 ▸ hx) (h2 ▸ hy)

/-- A selector call evaluates the suffix selected by a placement and writes it into a local EW. -/
theorem St.eqLocalFrame (h : Pre L rows bl Fm SL m0)
    (hs : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    {V : Nat → UInt64} {D : List (Sym × Nat)} (hst : St m0 V D st.data)
    {o : Nat} (ho : o + 24 ≤ 272) (p : Placement)
    (hD : D.all (fun loc ↦ callOk o 24 loc.1) = true)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel ∧
      retOf st.data = next)
    (h0 : st.data.regs.X0.toBitVec = frameWord m0 o)
    (h1 : st.data.regs.X1.toNat = (stackArg m0 48).toNat - p.variableCount)
    (h2 : st.data.regs.X2.toNat = p.index >>> p.variableCount)
    (h3 : st.data.regs.X3.toBitVec = if (stackArg m0 48).toNat < p.variableCount then 8#64
      else (stackArg m0 40).toBitVec + BitVec.ofNat 64 (24 * p.variableCount))
    (h4 : st.data.regs.X4.toNat = (stackArg m0 48).toNat - p.variableCount)
    (cont : ∀ m', St m0 V D m' → EWAt m'.dmem (frameWord m0 o) (eqAbove p (ptA m0)) →
      Changes st.data m' eqEvalFnStack (frameWord m0 o) 24 →
      Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hp := (h.inputOk ((stackArg m0 40).toBitVec, 24 * (stackArg m0 48).toNat)
    (by simp [inputs])).1
  have ho' : o + 24 ≤ F := Nat.le_trans ho (by decide)
  obtain ⟨hro, hao⟩ := frame_operand h hst.fr ho' (by decide) le_ee
  have hP := eqAbove_pre (p := p) (hst.fr.stackOk h.stack (by decide) le_ee) h.pn
    ⟨Bus.Fr.readable hst.fr hp.1, Bus.Fr.offStack hst.fr h.stack hp.2 le_ee⟩
    (selector_empty_offStack h hst.fr) h1 h3 h4 (h0 ▸ hro) (h0 ▸ hao)
  refine St.call h hst le_ee ho hD hs hpc hP
    (fun m' hq ↦ ⟨return_frame h0 hq.2.1, hq.2.2⟩) fun m' hm' hq _ ↦ cont m' hm' ?_ (h0 ▸ hq.2.1)
  have he := eqAbove_ret h1 h2 h3 h4 hq
  rw [pt_eq h hst.fr, h0] at he
  exact he

theorem St.eqLocal (h : Pre L rows bl Fm SL m0)
    (hs : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    {V : Nat → UInt64} {D : List (Sym × Nat)} (hst : St m0 V D st.data)
    {o : Nat} (ho : o + 24 ≤ 272) (p : Placement)
    (hD : D.all (fun loc ↦ callOk o 24 loc.1) = true)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel ∧
      retOf st.data = next)
    (h0 : st.data.regs.X0.toBitVec = frameWord m0 o)
    (h1 : st.data.regs.X1.toNat = (stackArg m0 48).toNat - p.variableCount)
    (h2 : st.data.regs.X2.toNat = p.index >>> p.variableCount)
    (h3 : st.data.regs.X3.toBitVec = if (stackArg m0 48).toNat < p.variableCount then 8#64
      else (stackArg m0 40).toBitVec + BitVec.ofNat 64 (24 * p.variableCount))
    (h4 : st.data.regs.X4.toNat = (stackArg m0 48).toNat - p.variableCount)
    (cont : ∀ m', St m0 V D m' → EWAt m'.dmem (frameWord m0 o) (eqAbove p (ptA m0)) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st :=
  St.eqLocalFrame h hs hst ho p hD hpc h0 h1 h2 h3 h4 (fun m' hf hv _ ↦ cont m' hf hv)

theorem St.mulLocal (h : Pre L rows bl Fm SL m0)
    (hs : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    {V : Nat → UInt64} {D : List (Sym × Nat)} (hst : St m0 V D st.data)
    {o a b : Nat} (ho : o + 24 ≤ 272) (ha : a + 24 ≤ F) (hb : b + 24 ≤ F)
    (hD : D.all (fun loc ↦ callOk o 24 loc.1) = true)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel ∧ retOf st.data = next)
    (h0 : st.data.regs.X0.toBitVec = frameWord m0 o)
    (h1 : st.data.regs.X1.toBitVec = frameWord m0 a)
    (h2 : st.data.regs.X2.toBitVec = frameWord m0 b)
    {x y : EW} (hx : EWAt st.data.dmem (frameWord m0 a) x)
    (hy : EWAt st.data.dmem (frameWord m0 b) y)
    (cont : ∀ m', St m0 V D m' → EWAt m'.dmem (frameWord m0 o) (x * y) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st :=
  St.mulLocalFrame h hs hst ho ha hb hD hpc h0 h1 h2 hx hy (fun m' hf hv _ ↦ cont m' hf hv)


/-- `block_form` takes the tuple index, the retained weights and beta, and the caller's scratch. -/
theorem St.blockFormCall (h : Pre L rows bl Fm SL m0)
    (hs : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BlockForm.entryLabel) BlockFormPre BlockFormPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    {V : Nat → UInt64} {D : List (Sym × Nat)} (hst : St m0 V D st.data)
    {j : Nat} (hj : j < bl.length)
    (hD : D.all (fun loc ↦ callOk 0 0 loc.1) = true)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.BlockForm.entryLabel ∧ retOf st.data = next)
    (h0 : st.data.regs.X0.toNat = bl[j].tuple) (h1 : st.data.regs.X1 = stackArg m0 16)
    (h2 : st.data.regs.X2 = stackArg m0 24) (h3 : st.data.regs.X3 = stackArg m0 32)
    (h4 : st.data.regs.X4 = m0.regs.X2)
    (cont : ∀ m', St m0 V D m' → m'.regs.X0 = 1 →
      FormBufAt m'.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j) →
      Changes st.data m' blockFormStack m0.regs.X2.toBitVec formBufBytes →
      Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hw := h.inputOk ((stackArg m0 16).toBitVec, 24 * (stackArg m0 24).toNat)
    (by simp [inputs])
  have hb := (h.inputOk ((stackArg m0 32).toBitVec, 24) (by simp [inputs])).1
  have hscratch := h.outputOk (m0.regs.X2.toBitVec, formBufBytes) (by simp [written])
  have hP : BlockFormPre st.data := by
    change StackOk _ _ ∧ RodataAt _ _ ∧ _ ∧ SliceOk _ _ _ _ ∧
      InOk _ st.data.regs.X4.toBitVec _ _ ∧ RodataApart st.data.regs.X4.toBitVec _ ∧ _ ∧ _
    rw [h0, h1, h2, h3, h4]
    exact ⟨hst.fr.stackOk h.stack (by decide) le_bf, callee_rodata h hst.fr le_bf,
      (h.bown bl[j] (List.getElem_mem hj)).2,
      ⟨Bus.Fr.readable hst.fr hw.1.1, Bus.Fr.offStack hst.fr h.stack hw.1.2 le_bf⟩,
      ⟨Bus.Fr.readable hst.fr hscratch.1.1, Bus.Fr.offStack hst.fr h.stack hscratch.1.2 le_bf⟩,
      hscratch.2, NativeRustcVm.Apart.symm
        (hw.2 (m0.regs.X2.toBitVec, formBufBytes) (by simp [written])),
      ⟨Bus.Fr.readable hst.fr hb.1, Bus.Fr.offStack hst.fr h.stack hb.2 le_bf⟩⟩
  refine St.call h hst le_bf (lo := 0) (n := 0) (by decide) hD hs hpc hP ?_
    fun m' hm' hq _ ↦ ?_
  · intro m' hq
    have hc : Changes st.data m' blockFormStack m0.regs.X2.toBitVec formBufBytes := by
      rw [← h4]; exact hq.2.1
    exact ⟨NativeRustcVm.SameOutside.mono hc fun _ he ↦
      he.elim (fun h ↦ .inr (.inr (.inr h))) .inl, hq.2.2⟩
  · obtain ⟨hok, hform⟩ := blockForm_result h hj hst.fr h0 h1 h2 h3 h4 hq
    exact cont m' hm' hok hform (congrArg UInt64.toBitVec h4 ▸ hq.2.1)
end
end NativeRustcVmArm.Bus.AccumulateSide
