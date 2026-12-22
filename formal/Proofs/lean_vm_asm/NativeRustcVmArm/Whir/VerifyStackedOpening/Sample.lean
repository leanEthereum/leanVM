module

public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
public import NativeRustcVmArm.Whir.VerifyStackedOpening.Words

/-!
# `verify_stacked_opening`: the batching challenge

`count_run`: the counting loop to `b5`. `b5`, `b7` check the claims' count (`placed + 2`, at most
`162`: never too many); `b6` (or, with no claim, `b9`) saves the `TState`, squeezes the challenge
(`tsqueeze`); `b8` (or `b10`) saves the Keccak output and the rate: `.LVerifyStackedOpening_9`
(`AtB11`).
-/

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.VerifyStackedOpening

@[expose] public section

/-- The challenge at SP + 56 and the number of powers in X27. -/
structure AtB11 [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (cs : Array ColumnClaimW)
    (m0 st : MachineData) : Prop where
  fr : VFr m0 st
  ts : TStateAt st.dmem (tA m0) a (sq s).2
  challenge : NativeRustcVm.EWAt st.dmem (loc m0 56) (sq s).1
  x27 : st.regs.getXReg .X27 = (placedOf layout cs cs.size + 2).toUInt64
  x22 : st.regs.getXReg .X22 = m0.regs.X6
  x24 : st.regs.getXReg .X24 = m0.regs.X5
  x23 : st.regs.getXReg .X23 = m0.regs.X1
  x29 : st.regs.getXReg .X29 = m0.regs.X3
  x26 : st.regs.getXReg .X26 = m0.regs.X7
  x28 : (st.regs.getXReg .X28).toBitVec = m0.regs.X5.toBitVec + BitVec.ofNat 64 8
  x19 : st.regs.getXReg .X19 = cs.size.toUInt64
  x20 : st.regs.getXReg .X20 = m0.regs.X0
  x21 : st.regs.getXReg .X21 = m0.regs.X2
  x25 : st.regs.getXReg .X25 = m0.regs.X4

end

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- **The counting loop** to `b5`. -/
theorem count_run (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0) {R : MachineState → Prop}
    (fin : ∀ st', AtB5 layout cs m0 st' →
      Eventually (step1 Host.exe) R ⟨st', Host.addrOf (k + NativeRustcVmArm.Vm.VerifyStackedOpening.b5Offset)⟩) :
    ∀ n i st, cs.size - i = n → CntInv layout cs m0 i st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.VerifyStackedOpening.b3Offset)⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i st hn hc
    exact cnt_step hp h hc (fun st' hc' ↦
      ih (cs.size - (i + 1)) (by have := hc.hi; omega) (i + 1) st' rfl hc') fin

/-- After either squeeze call, the argument registers remain unchanged. -/
def Sampled (a : NativeRustcVm.Region) (s : TState) (m0 st st' : MachineData) : Prop :=
  VFr m0 st' ∧ TStateAt st'.dmem (tA m0) a (sq s).2 ∧
  NativeRustcVm.EWAt st'.dmem (loc m0 56) (sq s).1 ∧
  ∀ r, calleeSaved r = true → st'.regs.getXReg r = st.regs.getXReg r

private theorem sample_call
    (h : Parts a s layout target coefficients point slices cs z value m0)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {R : MachineState → Prop} {next : Int64} {st : MachineData} (hb : Base cs m0 st)
    {b : List Directive} {j : Nat} (hk : b.IsInfixAt Host.prog j)
    {S : SState} {x : Exit} (hrun : exec b frameS = some (S, x))
    (hmem : S.mem = []) (hsp : S.sp = frameS.sp)
    (he0 : S.reg .X0 = some (.ptr 0 56)) (he1 : S.reg .X1 = some (.reg .X20))
    (hsaved : ∀ r, calleeSaved r = true → S.reg r = some (.reg r))
    (hpc : ∀ st', PcOk (Env.ofMachine st [(base m0 560, 560)]) x
      (Host.addrOf (j + b.length)) st' →
      st'.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel ∧ retOf st'.data = next)
    (cont : ∀ st', Sampled a s m0 st st' → Eventually (step1 Host.exe) R ⟨st', next⟩) :
    Eventually (step1 Host.exe) R ⟨st, Host.addrOf j⟩ := by
  obtain ⟨hwf, hm⟩ := h.frame_env hb.fr
  refine exec_then hk hrun hwf hm fun st' hm' hc ↦ ?_
  have hf' : VFr m0 st'.data := Fr.ofBlock hb.fr hm hm' hwf rfl hmem hsp (by simp)
  have hx0 : st'.data.regs.X0.toBitVec = loc m0 56 := (hm'.regs .X0 _ he0).trans rfl
  have hx1 : st'.data.regs.X1.toBitVec = tA m0 :=
    congrArg UInt64.toBitVec ((rv hm' he1).trans hb.x20)
  have hts : TStateAt st'.data.dmem (tA m0) a s := by
    rw [hm'.dmem_eq hwf hmem]
    exact h.ts_frame h.ts hb.fr.kept hb.fo
  refine tsqueeze h.ctx hsq hf' (by rw [stack_eq]; decide) (fun _ h ↦ by cases h) slots_le
    (hpc _ hc) (o := 56) (by decide) (by decide) hx0 hx1 hts fun m2 hf2 ht hc' hk' ↦ ?_
  exact cont m2 ⟨hf2, ht, hc', fun r hr ↦ (hk' r hr).trans ((rv hm' (hsaved r hr)).trans rfl)⟩

private theorem atB11 {st st' : MachineData} (hb : Base cs m0 st)
    (hf : VFr m0 st') (ht : TStateAt st'.dmem (tA m0) a (sq s).2)
    (hc : NativeRustcVm.EWAt st'.dmem (loc m0 56) (sq s).1)
    (h27 : st'.regs.getXReg .X27 = (placedOf layout cs cs.size + 2).toUInt64)
    (hk : ∀ r ∈ baseRegs, st'.regs.getXReg r = st.regs.getXReg r) : AtB11 a s layout cs m0 st' :=
  ⟨hf, ht, hc, h27, (hk .X22 (by simp [baseRegs])).trans hb.x22,
    (hk .X24 (by simp [baseRegs])).trans hb.x24, (hk .X23 (by simp [baseRegs])).trans hb.x23,
    (hk .X29 (by simp [baseRegs])).trans hb.x29, (hk .X26 (by simp [baseRegs])).trans hb.x26,
    (hk .X28 (by simp [baseRegs])) ▸ hb.x28, (hk .X19 (by simp [baseRegs])).trans hb.x19,
    (hk .X20 (by simp [baseRegs])).trans hb.x20, (hk .X21 (by simp [baseRegs])).trans hb.x21,
    (hk .X25 (by simp [baseRegs])).trans hb.x25⟩

omit [Host] in
private theorem base_callee (r : XReg) (hr : r ∈ baseRegs) : calleeSaved r = true := by
  simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **From `b5`**: the checks, the squeeze, the words. -/
theorem sample_b5 (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {R : MachineState → Prop}
    (cont : ∀ st, AtB11 a s layout cs m0 st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.VerifyStackedOpening.b11Offset)⟩)
    {st : MachineData} (hb5 : AtB5 layout cs m0 st) :
    Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.VerifyStackedOpening.b5Offset)⟩ := by
  have hb := hb5.base
  have hP : placedOf layout cs cs.size ≤ 160 :=
    (placedOf_le_self _).trans h.cl.len_le
  -- `b5`
  have hk5 : b5.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.VerifyStackedOpening.b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine hb.fr.regsBlock (st := ⟨st, _⟩) hk5 run_b5 rfl rfl rfl rfl fun st1 hf1 hd1 hm1 hpc1 ↦ ?_
  have hx8 : (Env.ofMachine st []).regs .X8 = (placedOf layout cs cs.size).toUInt64.toBitVec := by
    show (st.regs.getXReg .X8).toBitVec = _; rw [hb5.x8]
  have hsum : (placedOf layout cs cs.size).toUInt64.toBitVec + BitVec.ofNat 64 2 =
      (placedOf layout cs cs.size + 2).toUInt64.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, UInt64.toNat_toBitVec, BitVec.toNat_ofNat,
      natCast_toUInt64_toNat (show placedOf layout cs cs.size < 2 ^ 64 by omega),
      natCast_toUInt64_toNat (show placedOf layout cs cs.size + 2 < 2 ^ 64 by omega)]
    omega
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  rw [hx8, hsum, toBitVec_ult_ofNat (by decide),
    natCast_toUInt64_toNat (show placedOf layout cs cs.size + 2 < 2 ^ 64 by omega)] at hpc1
  have hne : ((placedOf layout cs cs.size + 2).toUInt64.toBitVec == BitVec.ofNat 64 512) =
      false := by
    apply beq_eq_false_iff_ne.mpr
    intro he
    have := congrArg BitVec.toNat he
    rw [UInt64.toNat_toBitVec, natCast_toUInt64_toNat (by omega)] at this
    simp at this
    omega
  simp only [show decide (placedOf layout cs cs.size + 2 < 512) = true from
      decide_eq_true (by omega),
    hne, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc1
  have e1x27 : st1.data.regs.getXReg .X27 = (placedOf layout cs cs.size + 2).toUInt64 :=
    (rv hm1 (r := .X27) rfl).trans (by sym_simp; rw [hx8, hsum])
  have k1 : ∀ r ∈ baseRegs, st1.data.regs.getXReg r = st.regs.getXReg r := fun r hr ↦ by
    simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (rv hm1 rfl).trans rfl
  have hb1 : Base cs m0 st1.data := hb.keep hf1 hd1 k1
  have hk6 := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hcall := sample_call h hsq (R := R) hb1 hk6 run_b6 rfl rfl rfl rfl
    (by intro r hr; cases r <;> first | rfl | contradiction)
    (next := Host.addrOf (k + b7Offset)) (by intro st' hpc; exact hpc)
  have hpc6 : st1.pc = Host.addrOf (k + b6Offset) := hpc1
  rw [← hpc6] at hcall
  refine hcall fun m2 ⟨hf2, ht2, he2, hs2⟩ ↦ ?_
  have hk7 := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine hf2.regsBlock (st := ⟨m2, _⟩) hk7 run_b7 rfl rfl rfl rfl fun st7 hf7 hd7 hm7 hpc7 ↦ ?_
  have hc27 := (hs2 .X27 rfl).trans e1x27
  simp only [PcOk] at hpc7
  sym_simp at hpc7
  have hx27 : (Env.ofMachine m2 []).regs .X27 = (placedOf layout cs cs.size + 2).toUInt64.toBitVec :=
    congrArg UInt64.toBitVec hc27
  rw [hx27, toBitVec_ult_ofNat (by decide),
    natCast_toUInt64_toNat (show placedOf layout cs cs.size + 2 < 2 ^ 64 by omega)] at hpc7
  have hb7 : (decide (placedOf layout cs cs.size + 2 < 162) ||
      ((placedOf layout cs cs.size + 2).toUInt64.toBitVec == 162#64)) = true := by
    by_cases hl : placedOf layout cs cs.size + 2 < 162
    · simp [hl]
    · have h162 : placedOf layout cs cs.size + 2 = 162 := by omega
      rw [h162]; rfl
  simp only [hb7, ↓reduceIte] at hpc7
  rw [hp.label (j := b11Offset) label_8_at] at hpc7
  obtain ⟨d7, pc7⟩ := st7
  simp only at hpc7
  subst hpc7
  refine cont d7 (atB11 hb1 hf7 (hd7 ▸ ht2) (hd7 ▸ he2)
    ((rv hm7 (r := .X27) rfl).trans hc27) fun r hr ↦ ?_)
  exact (rv hm7 (r := r) (v := .reg r) (by cases r <;> rfl)).trans
    (hs2 r (base_callee r hr))

/-- **From `b9`** (no claim): the words, the squeeze, the count `2`. -/
theorem sample_b9 (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {R : MachineState → Prop}
    (cont : ∀ st, AtB11 a s layout cs m0 st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.VerifyStackedOpening.b11Offset)⟩)
    {st : MachineData} (hb : Base cs m0 st) (hz : cs.size = 0) :
    Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.VerifyStackedOpening.b9Offset)⟩ := by
  have hk9 := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine sample_call h hsq hb hk9 run_b9 rfl rfl rfl rfl
    (by intro r hr; cases r <;> first | rfl | contradiction)
    (next := Host.addrOf (k + b10Offset)) (by intro st' hpc; exact hpc)
    fun m2 ⟨hf2, ht2, he2, hs2⟩ ↦ ?_
  have hk10 := b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine hf2.regsBlock (st := ⟨m2, _⟩) hk10 run_b10 rfl rfl rfl rfl
    fun st10 hf10 hd10 hm10 hpc10 ↦ ?_
  simp only [PcOk] at hpc10
  obtain ⟨d10, pc10⟩ := st10
  simp only at hpc10
  subst hpc10
  have hP0 : placedOf layout cs cs.size = 0 := by unfold placedOf; rw [hz]; rfl
  refine cont d10 (atB11 hb hf10 (hd10 ▸ ht2) (hd10 ▸ he2)
    ((rv hm10 (r := .X27) rfl).trans (by rw [hP0]; rfl)) fun r hr ↦ ?_)
  have hk : (after b10 regS).reg r = some (.reg r) := by
    simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact (rv hm10 (v := .reg r) (by rw [← after_eq run_b10]; exact hk)).trans
    (hs2 r (base_callee r hr))

end

end NativeRustcVmArm.Whir.VerifyStackedOpening
