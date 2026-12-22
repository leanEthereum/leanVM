module

public import Bridge.NativeRustcVmArm.Code.Vm.BytecodeShare.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfSumcheckPlain.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import NativeRustcVmArm.Bus.BytecodeShare.Common

namespace NativeRustcVmArm.Bus.BytecodeShare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.BytecodeShare
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr
open NativeRustcVmArm.Sumcheck (Ctx At)
open LeanVM.Protocol.Verifier (busBits)

public section

/-- The registers `b0` sets that the whole body keeps. -/
structure R0 (m0 : MachineData) (st : MachineData) : Prop where
  x19 : st.regs.getXReg .X19 = m0.regs.X0
  x20 : st.regs.getXReg .X20 = m0.regs.X5
  x21 : st.regs.getXReg .X21 = m0.regs.X4
  x22 : st.regs.getXReg .X22 = m0.regs.X3
  x23 : st.regs.getXReg .X23 = m0.regs.X2
  x24 : st.regs.getXReg .X24 = m0.regs.X1

theorem R0.call {m0 m m' : MachineData} (h : R0 m0 m)
    (hcs : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) : R0 m0 m' :=
  ⟨(hcs .X19 rfl).trans h.x19, (hcs .X20 rfl).trans h.x20,
    (hcs .X21 rfl).trans h.x21, (hcs .X22 rfl).trans h.x22,
    (hcs .X23 rfl).trans h.x23, (hcs .X24 rfl).trans h.x24⟩

theorem R0.block [Kraken.Labels] {m0 m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (h : R0 m0 m) (hm : Match (Env.ofMachine m rs) S m')
    (hk : ([.X19, .X20, .X21, .X22, .X23, .X24] : List XReg).all
      (fun r ↦ S.reg r == some (.reg r)) = true) : R0 m0 m' := by
  have k := fun r (hr : r ∈ ([.X19, .X20, .X21, .X22, .X23, .X24] : List XReg)) ↦
    mov_reg hm (beq_iff_eq.mp (List.all_eq_true.mp hk r hr))
  exact ⟨(k .X19 (by simp)).trans h.x19, (k .X20 (by simp)).trans h.x20,
    (k .X21 (by simp)).trans h.x21, (k .X22 (by simp)).trans h.x22,
    (k .X23 (by simp)).trans h.x23, (k .X24 (by simp)).trans h.x24⟩

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {m0 : MachineData} {k : Nat}

/-- **A call to `read_scalar`** into the `Option<EW>` at SP + 120. -/
theorem rs_call (h : BytecodeSharePre a s0 m0)
    (hrs : ∀ s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    {s : TState} {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (hfr : Fr m0 672 bytecodeShareStack slots keep (outsT m0) st.data)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalar.entryLabel ∧ retOf st.data = next)
    (h0 : st.data.regs.X0.toBitVec = base m0 672 + BitVec.ofNat 64 120)
    (h1 : st.data.regs.X1 = m0.regs.X1) (hts : TStateAt st.data.dmem m0.regs.X1.toBitVec a s)
    (cont : ∀ m2, Fr m0 672 bytecodeShareStack slots keep (outsT m0) m2 →
      OptEWAt m2.dmem (base m0 672 + BitVec.ofNat 64 120) ((readScalar.run s).map (·.1)) →
      NextAt m2.dmem m0.regs.X1.toBitVec a (readScalar.run s) →
      (∀ r, calleeSaved r = true → m2.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m2.dmem (fun q ↦ InRange (stackBelow st.data readScalarStack)
        readScalarStack q ∨ (InRange (base m0 672 + BitVec.ofNat 64 120) 32 q ∨
          InRange m0.regs.X1.toBitVec tstateBytes q)) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, hrc, hts0, htok, -⟩ := pre_parts h
  have c : Ctx m0 m0.regs.X1.toBitVec a bytecodeShareStack 672 :=
    ctx_of hS hrc hts0 htok N_ge rfl
  have hat := Fr.at_ c hfr (fun q hq ↦ c.not_rc_tstate hq)
  refine Fr.callLocal (o := 120) (n := 32) (X := fun q ↦
      InRange (base m0 672 + BitVec.ofNat 64 120) 32 q ∨ InRange m0.regs.X1.toBitVec tstateBytes q)
    hfr hS.2.1 le_rs keep_callee (by decide) (by omega) (fun q hq ↦ tstate_not_frame c hq)
    (fun q hq ↦ hq.elim .inr .inl) (hrs s) hpc ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun q hq' ↦ ?_, hq.2.2.2⟩)
    fun m2 hfr2 hq2 hcs2 hs2 ↦ ?_
  · refine ⟨hfr.stackOk hS rfl le_rs, c.rcAt hat le_rs, ?_, ?_, ?_⟩
    · rw [h1]; exact hts
    · rw [h1]; exact c.tstateOk hat le_rs
    · rw [h1, h0]; exact c.outOk hat le_rs (o := 120) (n := 32) (by omega)
  · rw [h0, h1] at hq'
    rcases hq' with hq' | hq' | hq'
    · exact .inr (.inl hq')
    · exact .inr (.inr hq')
    · exact .inl hq'
  · obtain ⟨hopt, hnext, -, -⟩ := hq2
    rw [h0] at hopt
    rw [h1] at hnext
    exact cont m2 hfr2 hopt hnext hcs2 hs2

/-- The tag of an `Option<EW>` at SP + 120, as `tbz w8, #0` reads it. -/
theorem tag_bit {st : MachineData} {x : Option EW}
    (h : OptEWAt st.dmem (base m0 672 + BitVec.ofNat 64 120) x) :
    SBool.eval (Env.ofMachine st [(base m0 672, 672)]) (.not (.bit .W32 (.load 0 120 4) 0)) =
      x.isNone := by
  cases x with
  | none =>
    simp only [OptEWAt] at h
    have hl : (Env.ofMachine st [(base m0 672, 672)]).load 0 120 4 = BitVec.ofNat 64 0 :=
      Transcript.load4_of_tag (w := 0) (.inl rfl) h
    show (!(low .W32 ((Env.ofMachine st [(base m0 672, 672)]).load 0 120 4)).getLsbD 0) = _
    rw [hl]; rfl
  | some y =>
    simp only [OptEWAt] at h
    have hl : (Env.ofMachine st [(base m0 672, 672)]).load 0 120 4 = BitVec.ofNat 64 1 :=
      Transcript.load4_of_tag (w := 1) (.inr rfl) h.1
    show (!(low .W32 ((Env.ofMachine st [(base m0 672, 672)]).load 0 120 4)).getLsbD 0) = _
    rw [hl]; rfl

omit [Host] in
/-- The element of a `some` at SP + 120. -/
theorem opt_ew {d : DataMem} {y : EW}
    (h : OptEWAt d (base m0 672 + BitVec.ofNat 64 120) (some y)) :
    NativeRustcVm.EWAt d (base m0 672 + BitVec.ofNat 64 128) y := by
  have := h.2
  rwa [off, NativeRustcVm.addr_add_add] at this


/-- The state before the copy can only modify the transcript and its own stack. -/
public abbrev FrameT (m0 : MachineData) := Fr m0 672 bytecodeShareStack slots keep (outsT m0)

abbrev loc (m0 : MachineData) (o : Nat) := base m0 672 + BitVec.ofNat 64 o

/-- The entry loads its first share, or returns `none` on a failed read. -/
theorem enter (hp : Placed code k)
    (hrs : ∀ s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    (cont : ∀ {m0 st : MachineData} {sh : EW} {s1 : TState},
      BytecodeSharePre a s0 m0 → FrameT m0 st → R0 m0 st →
      NativeRustcVm.EWAt st.dmem (loc m0 128) sh → TStateAt st.dmem m0.regs.X1.toBitVec a s1 →
      readScalar.run s0 = some (sh, s1) →
      Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st, Host.addrOf (k + b2Offset)⟩) :
    Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BytecodeShare.entryLabel) (BytecodeSharePre a s0) (BytecodeSharePost a s0) := by
  intro m0 h
  obtain ⟨hS, hrc, hts0, htok, -⟩ := pre_parts h
  have hN : bytecodeShareStack ≤ m0.regs.SP.toNat := hS.2.1
  have c : Ctx m0 m0.regs.X1.toBitVec a bytecodeShareStack 672 :=
    ctx_of hS hrc hts0 htok N_ge rfl
  have hwf := Bus.wf_env0 hS (F := 672) N_ge
  have hm : Match (Bus.env0 m0 672) entryS m0 := Bus.match_entry hS N_ge rfl
  rw [show Kraken.Labels.label! NativeRustcVmArm.Vm.BytecodeShare.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.BytecodeShare.b0Offset) from hp.label (j := NativeRustcVmArm.Vm.BytecodeShare.entryOffset) NativeRustcVmArm.Vm.BytecodeShare.entry_at]
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun st hm1 hpc ↦ ?_
  have hfr : Fr m0 672 bytecodeShareStack slots keep (outsT m0) st.data :=
    Fr.ofPrologue hN N_ge hm1 hwf rfl (by decide) slots_le (by decide) (by decide)
  have hsame : NativeRustcVm.SameOutside m0.dmem st.data.dmem (InRange (base m0 672) 672) :=
    NativeRustcVm.SameOutside.mono (hm1.sameOutside hwf) fun q hq ↦
      Written.inRange (r := 0) rfl (Bus.frame_mapped hS N_ge).2 (by decide) hq
  have hts : TStateAt st.data.dmem m0.regs.X1.toBitVec a s0 :=
    hts0.frame (fun q hq ↦ hm1.kept hwf q hq) (fun q hq ↦ frame_not_tstate c hq) hsame
  have e0 : st.data.regs.X0.toBitVec = base m0 672 + BitVec.ofNat 64 120 := by
    rw [show st.data.regs.X0 = st.data.regs.getXReg .X0 from rfl, hm1.regs .X0 _ rfl]; rfl
  have e1 : st.data.regs.X1 = m0.regs.X1 := reg_of hm1 (r := .X1) (r' := .X1) rfl
  have hR : R0 m0 st.data := ⟨reg_of hm1 (r' := .X0) rfl, reg_of hm1 (r' := .X5) rfl,
    reg_of hm1 (r' := .X4) rfl, reg_of hm1 (r' := .X3) rfl, reg_of hm1 (r' := .X2) rfl,
    reg_of hm1 (r' := .X1) rfl⟩
  simp only [PcOk] at hpc
  refine rs_call h hrs hfr hpc e0 e1 hts fun m2 hfr2 hopt hnext hcs2 _ ↦ ?_
  have hR2 := hR.call hcs2
  refine Fr.runBlock hS N_ge rfl hfr2 (b1_in_code.trans hp.1 (by simp [b1])) run_b1 rfl rfl
    (by decide) (by decide) fun st1 hfr1 hd1 hm1' hpc1 ↦ ?_
  have hR1 := R0.block hR2 hm1' (by decide)
  cases hr1 : readScalar.run s0 with
  | none =>
    rw [hr1] at hopt
    simp only [Option.map_none, OptEWAt] at hopt
    have hc : SBool.eval (Env.ofMachine m2 [(base m0 672, 672)])
        (.cmp .eq .W64 (.load 0 120 8) (.lit 0)) = true := by
      show CmpOp.eq.apply .W64 ((Sym.load 0 120 8).eval (Env.ofMachine m2 [(base m0 672, 672)]))
        (BitVec.ofNat 64 0) = true
      rw [show (Sym.load 0 120 8).eval (Env.ofMachine m2 [(base m0 672, 672)]) = (0 : UInt64).toBitVec
        from Transcript.load_ofMachine rfl hopt]
      rfl
    simp only [PcOk, hc, ↓reduceIte] at hpc1
    exact at_pc (hpc1.trans (hp.label (j := NativeRustcVmArm.Vm.BytecodeShare.b18Offset) NativeRustcVmArm.Vm.BytecodeShare.label_10_at)) (none18 hp h
      (Bus.Fr.mono hfr1 fun q hq ↦ outsP_all q (outsT_P q hq)) hR1.x19
      (by rw [res, bytecodeShare_run, hr1]; rfl))
  | some x =>
    obtain ⟨sh, s1⟩ := x
    rw [hr1] at hopt hnext
    simp only [Option.map_some] at hopt
    have hc : SBool.eval (Env.ofMachine m2 [(base m0 672, 672)])
        (.cmp .eq .W64 (.load 0 120 8) (.lit 0)) = false := by
      show CmpOp.eq.apply .W64 ((Sym.load 0 120 8).eval (Env.ofMachine m2 [(base m0 672, 672)]))
        (BitVec.ofNat 64 0) = false
      rw [show (Sym.load 0 120 8).eval (Env.ofMachine m2 [(base m0 672, 672)]) = (1 : UInt64).toBitVec
        from Transcript.load_ofMachine rfl hopt.1]
      rfl
    simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact at_pc hpc1 (cont h hfr1 hR1
      (by rw [hd1]; exact opt_ew hopt) (by rw [hd1]; exact hnext sh s1 rfl) hr1)


end
end NativeRustcVmArm.Bus.BytecodeShare
