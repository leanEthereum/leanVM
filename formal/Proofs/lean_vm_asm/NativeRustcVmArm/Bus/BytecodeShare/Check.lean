module

public import NativeRustcVmArm.Bus.BytecodeShare.Rounds
public import NativeRustcVm.Arrays.EqKernel

namespace NativeRustcVmArm.Bus.BytecodeShare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.BytecodeShare
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVmArm.Bus.Gkr
open NativeRustcVm (EWAt EWsAt WordAt)

public section

abbrev KernelSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost
abbrev DotSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost
abbrev MulSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost

variable [Host] {a : NativeRustcVm.Region} {m0 : MachineData} {s0 : TState} {k : Nat}

abbrev weights (m : MachineData) := (NativeRustcVm.ewsOf m.dmem m.regs.X2.toBitVec 16).toArray

/-- Write a local result without changing any other caller data. -/
theorem localCall (h : BytecodeSharePre a s0 m0) {N o n : Nat} {st : MachineState} {l : Label}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {next : Int64}
    {R : MachineState → Prop} (hf : FrameT m0 st.data) (hN : 672 + N ≤ bytecodeShareStack)
    (hon : o + n ≤ 576) (spec : Spec (Kraken.Labels.label! l) P Q)
    (hpc : st.pc = Kraken.Labels.label! l ∧ retOf st.data = next) (hP : P st.data)
    (hQ : ∀ m', Q st.data m' → Changes st.data m' N (loc m0 o) n ∧ Saved st.data m')
    (cont : ∀ m', FrameT m0 m' → Q st.data m' →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data N) N q ∨
        InRange (loc m0 o) n q ∨ outsT m0 q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  refine Fr.callLocal (o := o) (n := n) (X := fun q ↦ InRange (loc m0 o) n q ∨ outsT m0 q)
    hf (pre_parts h).1.2.1 hN keep_callee ?_ (by omega)
    (fun _ hq ↦ tstate_not_frame (context h) hq) (fun _ hq ↦ hq.elim .inr .inl) spec hpc hP
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono (hQ m' hq).1 fun _ hq ↦
      hq.elim (.inr ∘ .inl) .inl, (hQ m' hq).2⟩) cont
  intro p hp
  have hl : ∀ p ∈ slots, 576 ≤ p.1 := by decide
  exact ⟨Nat.le_trans hon (hl p hp), slots_le p hp⟩

omit [Host] in
/-- A slice whose elements were established byte-for-byte. -/
theorem slice_loc {m : MachineData} {o : Nat} {xs : Array EW} (n : UInt64) (hn : n.toNat = xs.size)
    (hx : EWsAt m.dmem (loc m0 o) xs.toList) : slice m (UInt64.ofBitVec (loc m0 o)) n = xs := by
  unfold slice
  rw [hn, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hx, Array.toArray_toList]

/-- The comparison blocks each test one limb without touching memory. -/
theorem neLimb {m : MachineData} {r : XReg} {j : Nat} {x y : UInt64}
    (hr : m.regs.getXReg r = x)
    (hl : (Sym.load 0 j 8).eval (Env.ofMachine m [(base m0 672, 672)]) = y.toBitVec) :
    ((SBool.cmp .eq .W64 (.reg r) (.load 0 j 8)).not).eval
      (Env.ofMachine m [(base m0 672, 672)]) = decide (x ≠ y) := by
  simp only [SBool.eval, CmpOp.apply, Sym.low_W64, Sym.eval, Env.ofMachine_regs] at hl ⊢
  rw [hr, hl]
  by_cases h : x = y
  · simp [h]
  · simp [h, UInt64.toBitVec_inj]

abbrev Checked (a : NativeRustcVm.Region) (s0 : TState) (m0 : MachineData) (sh value : EW)
    (sp : Array EW) (s3 : TState) (st : MachineData) : Prop :=
  FrameT m0 st ∧ R0 m0 st ∧ (st.regs.getXReg .X25).toBitVec = loc m0 24 ∧
  EWAt st.dmem (loc m0 0) sh ∧ EWAt st.dmem (loc m0 552) value ∧
  EWsAt st.dmem (loc m0 24) sp.toList ∧ TStateAt st.dmem m0.regs.X1.toBitVec a s3 ∧
  sp.size = 4 ∧ res s0 m0 = some ((sh, slice m0 m0.regs.X3 m0.regs.X4 ++ sp, value), s3)

/-- Check the evaluation recovered by the slot sumcheck against all three limbs. -/
theorem compareClaim (hp : Placed code k) (h : BytecodeSharePre a s0 m0)
    {m : MachineData} {sh value cl product : EW} {sp : Array EW} {s3 : TState}
    (hf : FrameT m0 m) (hr : R0 m0 m) (h25 : (m.regs.getXReg .X25).toBitVec = loc m0 24)
    (h28 : m.regs.getXReg .X28 = cl.c0) (h27 : m.regs.getXReg .X27 = cl.c1)
    (h26 : m.regs.getXReg .X26 = cl.c2) (hsh : EWAt m.dmem (loc m0 0) sh)
    (hv : EWAt m.dmem (loc m0 552) value) (hsp : EWsAt m.dmem (loc m0 24) sp.toList)
    (hts : TStateAt m.dmem m0.regs.X1.toBitVec a s3) (hsz : sp.size = 4)
    (hprod : EWAt m.dmem (loc m0 504) product)
    (hres : res s0 m0 = if (cl == product) = true then
      some ((sh, slice m0 m0.regs.X3 m0.regs.X4 ++ sp, value), s3) else none)
    (cont : ∀ {st : MachineData}, Checked a s0 m0 sh value sp s3 st →
      Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st, Host.addrOf (k + b15Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, Host.addrOf (k + b12Offset)⟩ := by
  have hS := (pre_parts h).1
  have rejectAt : ∀ {m : MachineData}, FrameT m0 m → R0 m0 m → cl ≠ product →
      Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, Host.addrOf (k + b18Offset)⟩ := fun hf hr hne ↦
    none18 hp h (Bus.Fr.mono hf fun q hq ↦ outsP_all q (outsT_P q hq)) hr.x19
      (by rw [hres]; simp [hne])
  refine Fr.runBlock hS N_ge rfl hf (b12_in_code.trans hp.1 (by simp [b12])) run_b12 rfl rfl
    (by decide) (by decide) fun st12 f12 hd12 hm12 pc12 ↦ ?_
  have r12 := hr.block hm12 (by decide)
  simp only [PcOk, neLimb h28 (loadLoc hprod).1] at pc12
  by_cases hc0 : cl.c0 = product.c0
  · simp [hc0] at pc12
    have hprod12 : EWAt st12.data.dmem (loc m0 504) product := by rw [hd12]; exact hprod
    have c1 : st12.data.regs.getXReg .X27 = cl.c1 := (Bus.mov_reg hm12 rfl).trans h27
    refine at_pc pc12 ?_
    refine Fr.runBlock hS N_ge rfl f12 (b13_in_code.trans hp.1 (by simp [b13])) run_b13 rfl rfl
      (by decide) (by decide) fun st13 f13 hd13 hm13 pc13 ↦ ?_
    have r13 := r12.block hm13 (by decide)
    simp only [PcOk, neLimb c1 (loadLoc hprod12).2.1] at pc13
    by_cases hc1 : cl.c1 = product.c1
    · simp [hc1] at pc13
      have hprod13 : EWAt st13.data.dmem (loc m0 504) product := by rw [hd13]; exact hprod12
      have c2 : st13.data.regs.getXReg .X26 = cl.c2 :=
        (Bus.mov_reg hm13 rfl).trans ((Bus.mov_reg hm12 rfl).trans h26)
      refine at_pc pc13 ?_
      refine Fr.runBlock hS N_ge rfl f13 (b14_in_code.trans hp.1 (by simp [b14])) run_b14 rfl rfl
        (by decide) (by decide) fun st14 f14 hd14 hm14 pc14 ↦ ?_
      have r14 := r13.block hm14 (by decide)
      simp only [PcOk, neLimb c2 (loadLoc hprod13).2.2] at pc14
      by_cases hc2 : cl.c2 = product.c2
      · simp [hc2] at pc14
        have he : cl = product := by cases cl; cases product; cases hc0; cases hc1; cases hc2; rfl
        exact at_pc pc14 (cont ⟨f14, r14,
          by rw [Bus.mov_reg hm14 rfl, Bus.mov_reg hm13 rfl, Bus.mov_reg hm12 rfl, h25],
          by rw [hd14, hd13, hd12]; exact hsh, by rw [hd14, hd13, hd12]; exact hv,
          by rw [hd14, hd13, hd12]; exact hsp, by rw [hd14, hd13, hd12]; exact hts, hsz,
          by rw [hres]; simp [he]⟩)
      · simp [hc2] at pc14
        exact at_pc (pc14.trans (hp.label label_10_at)) (rejectAt f14 r14 (fun e ↦ hc2 (congrArg EW.c2 e)))
    · simp [hc1] at pc13
      exact at_pc (pc13.trans (hp.label label_10_at)) (rejectAt f13 r13 (fun e ↦ hc1 (congrArg EW.c1 e)))
  · simp [hc0] at pc12
    exact at_pc (pc12.trans (hp.label label_10_at)) (rejectAt f12 r12 (fun e ↦ hc0 (congrArg EW.c0 e)))

end

public section
variable [Host] {a : NativeRustcVm.Region} {m0 : MachineData} {s0 : TState} {k : Nat}

structure Payload (a : NativeRustcVm.Region) (m0 : MachineData) (sh value : EW)
    (sp : Array EW) (s3 : TState) (m : MachineData) : Prop where
  share : EWAt m.dmem (loc m0 0) sh
  valueAt : EWAt m.dmem (loc m0 552) value
  point : EWsAt m.dmem (loc m0 24) sp.toList
  state : TStateAt m.dmem m0.regs.X1.toBitVec a s3
  size : sp.size = 4

/-- Every local call writes inside the entry's stack, preserving its transcript. -/
theorem Payload.call {m m' : MachineData} {sh value : EW} {sp : Array EW} {s3 : TState}
    {N o n : Nat} (p : Payload a m0 sh value sp s3 m) (h : BytecodeSharePre a s0 m0)
    (hf : FrameT m0 m) (hN : 672 + N ≤ bytecodeShareStack)
    (hlo : 120 ≤ o) (hhi : o + n ≤ 552)
    (hs : Changes m m' N (loc m0 o) n) (hk : Kept m.dmem m'.dmem) :
    Payload a m0 sh value sp s3 m' := by
  have c := context h
  have hS := (pre_parts h).1
  have hF := Nat.le_trans N_ge hS.2.1
  have hn := base_noWrap (m0 := m0) (F := 672) hF
  have hs' : SameOutside m.dmem m'.dmem (fun q ↦
      InRange (stackBelow m N) N q ∨ InRange (loc m0 o) n q ∨ outsT m0 q) :=
    NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim (.inr ∘ .inl) .inl
  refine ⟨keepLocal h hf hN hs' (by omega) ?_ ?_ p.share,
    keepLocal h hf hN hs' (by omega) ?_ ?_ p.valueAt, keepLocal h hf hN hs' (by omega) ?_ ?_ p.point,
    ?_, p.size⟩
  · rw [NativeRustcVm.length_ewBytes]; decide
  · rw [NativeRustcVm.length_ewBytes]; omega
  · rw [NativeRustcVm.length_ewBytes]; decide
  · rw [NativeRustcVm.length_ewBytes]; omega
  · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, p.size]; decide
  · left
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, p.size]; omega
  · refine p.state.frame hk (R := InRange (stackBelow m0 bytecodeShareStack) bytecodeShareStack)
      (fun _ hq ↦ ⟨NativeRustcVm.Apart.not_inRange c.tok.1.symm (Bus.stack_noWrap hS) c.fp.1.2 hq,
        NativeRustcVm.Apart.not_inRange c.tok.2.1.symm (Bus.stack_noWrap hS) c.fp.2.1.2 hq⟩)
      (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ ?_)
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
      rw [NativeRustcVm.addr_add_add]
      exact c.inRange_frame (NativeRustcVm.inRange_add (by omega) (by unfold NoWrap at hn; omega))
    · rw [stackBelow_eq hf.sp (by have := hS.2.1; omega)] at hq
      exact Bus.frame_inRange hS.2.1 hN (by
        obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
        exact NativeRustcVm.inRange_add (by omega) (by have := hS.2.1; have := m0.regs.SP.toNat_lt; omega))

/-- The kernel, dot product, and cubic product use separate local windows. -/
theorem check (hp : Placed code k) (h : BytecodeSharePre a s0 m0)
    (hc : ClearSpec) (hek : KernelSpec) (hdot : DotSpec) (hmul : MulSpec)
    {m : MachineData} {sh value cl : EW} {sp : Array EW} {s3 : TState}
    (hf : FrameT m0 m) (hr : R0 m0 m) (h25 : (m.regs.getXReg .X25).toBitVec = loc m0 24)
    (h28 : m.regs.getXReg .X28 = cl.c0) (h27 : m.regs.getXReg .X27 = cl.c1)
    (h26 : m.regs.getXReg .X26 = cl.c2) (hsh : EWAt m.dmem (loc m0 0) sh)
    (hv : EWAt m.dmem (loc m0 128) value) (hsp : EWsAt m.dmem (loc m0 24) sp.toList)
    (hsz : sp.size = 4) (hts : TStateAt m.dmem m0.regs.X1.toBitVec a s3)
    (hres : res s0 m0 = if (cl == dot (eqKernel sp) (weights m0) * value) = true then
      some ((sh, slice m0 m0.regs.X3 m0.regs.X4 ++ sp, value), s3) else none)
    (cont : ∀ {st : MachineData}, Checked a s0 m0 sh value sp s3 st →
      Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st, Host.addrOf (k + b15Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, Host.addrOf (k + b7Offset)⟩ := by
  obtain ⟨hS, -, -, -, hw, -, -, -, -, -, -, hwt, -⟩ := pre_parts h
  have hN := hS.2.1
  have hn := base_noWrap (m0 := m0) (F := 672) (Nat.le_trans N_ge hN)
  let hwf := Bus.wf_frame hS N_ge hf.kept
  refine exec_then (b7_in_code.trans hp.1 (by simp [b7])) run_b7 hwf
    (Bus.match_frame hS N_ge rfl hf.sp) fun st7 hm7 pc7 ↦ ?_
  have f7 := Bus.Fr.block hf hN N_ge hm7 hwf rfl (by decide) (by decide) slots_le
  have r7 := hr.block hm7 (by decide)
  obtain ⟨l0, l1, l2⟩ := loadLoc hv
  have p7 : Payload a m0 sh value sp s3 st7.data := by
    refine ⟨?_, storeLoc hm7 (by decide) (by decide) (by decide) (by decide) l0 l1 l2, ?_, ?_, hsz⟩
    · exact keep_block hm7 hwf (sizes := [672]) rfl (r := 0) rfl (by decide : 0 + 24 ≤ 672)
        (by decide) (by simp [NativeRustcVm.length_ewBytes]) hsh
    · refine keep_block hm7 hwf (sizes := [672]) rfl (r := 0) rfl (by decide : 24 + 96 ≤ 672)
        (by decide) ?_ hsp
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsz]
    · exact hts.frame (hm7.kept hwf) (fun _ hq ↦ frame_not_tstate (context h) hq)
        (NativeRustcVm.SameOutside.mono (hm7.sameOutside hwf) fun _ hq ↦
          Written.inRange (r := 0) rfl hn (by decide) hq)
  simp only [PcOk] at pc7
  refine clearLoc h hc f7 (o := 120) (n := 384) (by decide) pc7 (hm7.regs .X0 (.ptr 0 120) rfl)
    (by rw [← UInt64.toNat_toBitVec, show st7.data.regs.X2.toBitVec = 384#64 from hm7.regs .X2 (.lit 384) rfl]; rfl)
    fun m8 f8 cs8 hk8 hs8 ↦ ?_
  have r8 := r7.call cs8
  have p8 := p7.call h f7 (N := 0) (o := 120) (n := 384) N_ge (by decide) (by decide)
    (NativeRustcVm.SameOutside.mono hs8 fun _ hq ↦ .inl hq) hk8
  let hwf8 := Bus.wf_frame hS N_ge f8.kept
  refine exec_then (b8_in_code.trans hp.1 (by simp [b8])) run_b8 hwf8
    (Bus.match_frame hS N_ge rfl f8.sp) fun st8 hm8 pc8 ↦ ?_
  have f9 := Bus.Fr.block f8 hN N_ge hm8 hwf8 rfl (by decide) (by decide) slots_le
  have hd8 := hm8.dmem_eq hwf8 rfl
  have p9 : Payload a m0 sh value sp s3 st8.data := by
    exact ⟨by rw [hd8]; exact p8.share, by rw [hd8]; exact p8.valueAt,
      by rw [hd8]; exact p8.point, by rw [hd8]; exact p8.state, hsz⟩
  have r9 := r8.block hm8 (by decide)
  have x0 : st8.data.regs.X0 = UInt64.ofBitVec (loc m0 24) :=
    UInt64.toBitVec_inj.mp (hm8.regs .X0 (.ptr 0 24) rfl)
  have x1 : st8.data.regs.X1 = 4 := UInt64.toBitVec_inj.mp (hm8.regs .X1 (.lit 4) rfl)
  have x2 : st8.data.regs.X2 = UInt64.ofBitVec (loc m0 120) :=
    UInt64.toBitVec_inj.mp (hm8.regs .X2 (.ptr 0 120) rfl)
  have x3 : st8.data.regs.X3 = 16 := UInt64.toBitVec_inj.mp (hm8.regs .X3 (.lit 16) rfl)
  have pre8 : EqKernelPre st8.data := by
    unfold EqKernelPre
    rw [x0, x1, x2, x3]
    exact ⟨f9.stackOk hS rfl le_ek, by decide,
      Bus.local_ok hS le_ek (by decide : 24 + 96 ≤ 672) f9.kept f9.sp,
      Bus.local_ok hS le_ek (by decide : 120 + 384 ≤ 672) f9.kept f9.sp,
      apartLoc h (by decide) (by decide) (by decide)⟩
  simp only [PcOk] at pc8
  refine localCall h f9 le_ek (o := 120) (n := 384) (by decide) hek pc8 pre8
    (fun m' hq ↦ by have hs := hq.2; rwa [x2, x3] at hs) fun m9 f10 hq9 cs9 _ ↦ ?_
  have hpost := hq9.1
  rw [x0, x1, x2, x3, slice_loc 4 hsz.symm p9.point] at hpost
  change m9.regs.X0 = 1 ∧ m9.regs.X1.toNat = 16 ∧ EWsAt m9.dmem (loc m0 120) (eqKernel sp).toList at hpost
  have p10 := p9.call h f9 le_ek (o := 120) (n := 384) (by decide) (by decide)
    (by have hs := hq9.2.1; rw [x2, x3] at hs; exact hs) hq9.2.2.2.2
  have r10 := r9.call cs9
  refine Fr.runBlock hS N_ge rfl f10 (b9_in_code.trans hp.1 (by simp [b9])) run_b9 rfl rfl
    (by decide) (by decide) fun st9 f11 hd9 hm9 pc9 ↦ ?_
  have hbit : SBool.eval (Env.ofMachine m9 [(base m0 672, 672)]) (.not (.bit .W32 (.reg .X0) 0)) = false := by
    show (!(low .W32 m9.regs.X0.toBitVec).getLsbD 0) = false
    rw [hpost.1]; rfl
  simp only [PcOk, hbit, Bool.false_eq_true, ↓reduceIte] at pc9
  refine at_pc pc9 ?_
  have r11 := r10.block hm9 (by decide)
  refine Fr.runBlock hS N_ge rfl f11 (b10_in_code.trans hp.1 (by simp [b10])) run_b10 rfl rfl
    (by decide) (by decide) fun st10 f12 hd10 hm10 pc10 ↦ ?_
  have r12 := r11.block hm10 (by decide)
  have d0 : st10.data.regs.X0 = UInt64.ofBitVec (loc m0 528) := UInt64.toBitVec_inj.mp (hm10.regs .X0 (.ptr 0 528) rfl)
  have d1 : st10.data.regs.X1 = UInt64.ofBitVec (loc m0 120) := UInt64.toBitVec_inj.mp (hm10.regs .X1 (.ptr 0 120) rfl)
  have d2 : st10.data.regs.X2 = 16 := UInt64.toBitVec_inj.mp (hm10.regs .X2 (.lit 16) rfl)
  have d3 : st10.data.regs.X3 = m0.regs.X2 := (Bus.mov_reg hm10 (r := .X3) (r' := .X23) rfl).trans r11.x23
  have d4 : st10.data.regs.X4 = 16 := UInt64.toBitVec_inj.mp (hm10.regs .X4 (.lit 16) rfl)
  have pre10 : DotPre st10.data := by
    unfold DotPre SliceOk
    rw [d0, d1, d2, d3, d4]
    have a1 := Bus.local_ok hS le_dot (by decide : 120 + 384 ≤ 672) f12.kept f12.sp
    have a0 := Bus.local_ok hS le_dot (by decide : 528 + 24 ≤ 672) f12.kept f12.sp
    exact ⟨f12.stackOk hS rfl le_dot, a1, ⟨Bus.Fr.readable f12 hw.1, Bus.Fr.offStack f12 hS hw.2 le_dot⟩, a0.1, a0.2, by decide⟩
  have ek10 : EWsAt st10.data.dmem (loc m0 120) (eqKernel sp).toList := by rw [hd10, hd9]; exact hpost.2.2
  have szK : (eqKernel sp).size = 16 := by rw [NativeRustcVm.size_eqKernel, hsz]; rfl
  have hW : slice st10.data m0.regs.X2 16 = weights m0 := by
    change (NativeRustcVm.ewsOf st10.data.dmem m0.regs.X2.toBitVec 16).toArray = weights m0
    unfold weights
    rw [Bus.Fr.ewsOf_eq f12 hS hw.1.2 hw.2 fun _ hi ↦
      Bus.not_inRange_of_apart hwt hw.1.2 (context h).fp.1.2 hi]
  let z := dot (eqKernel sp) (weights m0)
  simp only [PcOk] at pc10
  refine localCall h f12 le_dot (o := 528) (n := 24) (by decide) hdot pc10 pre10
    (fun m' hq ↦ by have hs := hq.2; rwa [d0] at hs) fun m10 f13 hq10 cs10 _ ↦ ?_
  have hz : EWAt m10.dmem (loc m0 528) z := by
    have e := hq10.1
    rw [d0, d1, d2, d3, d4, hW, slice_loc 16 szK.symm ek10] at e
    exact e
  have p12 : Payload a m0 sh value sp s3 st10.data :=
    ⟨by rw [hd10, hd9]; exact p10.share, by rw [hd10, hd9]; exact p10.valueAt,
      by rw [hd10, hd9]; exact p10.point, by rw [hd10, hd9]; exact p10.state, hsz⟩
  have p13 := p12.call h f12 le_dot (o := 528) (n := 24) (by decide) (by decide)
    (by simpa only [d0] using hq10.2.1) hq10.2.2.2.2
  have r13 := r12.call cs10
  refine Fr.runBlock hS N_ge rfl f13 (b11_in_code.trans hp.1 (by simp [b11])) run_b11 rfl rfl
    (by decide) (by decide) fun st11 f14 hd11 hm11 pc11 ↦ ?_
  have r14 := r13.block hm11 (by decide)
  have t0 : st11.data.regs.X0.toBitVec = loc m0 504 := hm11.regs .X0 (.ptr 0 504) rfl
  have t1 : st11.data.regs.X1.toBitVec = loc m0 528 := hm11.regs .X1 (.ptr 0 528) rfl
  have t2 : st11.data.regs.X2.toBitVec = loc m0 552 := hm11.regs .X2 (.ptr 0 552) rfl
  have pre11 : EWMulPre st11.data := by
    unfold EWMulPre
    rw [t0, t1, t2]
    obtain ⟨h0a, h0b⟩ := Bus.local_ok hS le_mul (by decide : 504 + 24 ≤ 672) f14.kept f14.sp
    obtain ⟨h1a, h1b⟩ := Bus.local_ok hS le_mul (by decide : 528 + 24 ≤ 672) f14.kept f14.sp
    obtain ⟨h2a, h2b⟩ := Bus.local_ok hS le_mul (by decide : 552 + 24 ≤ 672) f14.kept f14.sp
    exact ⟨f14.stackOk hS rfl le_mul, h0a, h0b, h1a, h1b, h2a, h2b⟩
  let live : List XReg := [.X25, .X26, .X27, .X28]
  have k7 : Bus.KeepRegs live m st7.data := Bus.KeepRegs.of_block hm7 rfl
  have k8 : Bus.KeepRegs live st7.data m8 := Bus.KeepRegs.of_call cs8 rfl
  have k9 : Bus.KeepRegs live m8 st8.data := Bus.KeepRegs.of_block hm8 rfl
  have k10 : Bus.KeepRegs live st8.data m9 := Bus.KeepRegs.of_call cs9 rfl
  have k11 : Bus.KeepRegs live m9 st9.data := Bus.KeepRegs.of_block hm9 rfl
  have k12 : Bus.KeepRegs live st9.data st10.data := Bus.KeepRegs.of_block hm10 rfl
  have k13 : Bus.KeepRegs live st10.data m10 := Bus.KeepRegs.of_call cs10 rfl
  have k14 : Bus.KeepRegs live m10 st11.data := Bus.KeepRegs.of_block hm11 rfl
  have kr := ((((((k7.trans k8).trans k9).trans k10).trans k11).trans k12).trans k13).trans k14
  simp only [PcOk] at pc11
  refine localCall h f14 le_mul (o := 504) (n := 24) (by decide) hmul pc11 pre11
    (fun m' hq ↦ by have hs := hq.2; rwa [t0] at hs) fun m11 f15 hq11 cs11 _ ↦ ?_
  have prod : EWAt m11.dmem (loc m0 504) (z * value) := by
    rw [← t0]
    exact hq11.1 z value (by rw [t1, hd11]; exact hz) (by rw [t2, hd11]; exact p13.valueAt)
  have p14 : Payload a m0 sh value sp s3 st11.data :=
    ⟨by rw [hd11]; exact p13.share, by rw [hd11]; exact p13.valueAt, by rw [hd11]; exact p13.point,
      by rw [hd11]; exact p13.state, hsz⟩
  have p15 := p14.call h f14 le_mul (o := 504) (n := 24) (by decide) (by decide)
    (by simpa only [t0] using hq11.2.1) hq11.2.2.2.2
  exact compareClaim hp h f15 (r14.call cs11)
    (by rw [cs11 .X25 rfl, kr .X25 (by simp [live]), h25])
    ((cs11 .X28 rfl).trans ((kr .X28 (by simp [live])).trans h28))
    ((cs11 .X27 rfl).trans ((kr .X27 (by simp [live])).trans h27))
    ((cs11 .X26 rfl).trans ((kr .X26 (by simp [live])).trans h26))
    p15.share p15.valueAt p15.point p15.state hsz prod hres cont

end
end NativeRustcVmArm.Bus.BytecodeShare
