module

public import NativeRustcVmX64.Field.EqKernelScaled.Loop
public import NativeRustcVmX64.Code.Vm.FieldEqKernelScaled.Names

/-!
# `eq_kernel_scaled` on x86-64

**`eqKernelScaled_spec`**: rustc's `eq_kernel_scaled(point, out, scaled)`, placed anywhere in the
program, meets `EqKernelScaledPre`/`EqKernelScaledPost` given the contracts of `eq_kernel`,
`Scaled::fill` and `Scaled::mul`. The entry (`b0`, `entry`) pushes the six callee-saved registers
and calls `eq_kernel` on the first `min |point| 8` coordinates. On `None` (`b1`, `b3`) or a short
`out` (`b2`) it returns `None`; with at most eight coordinates (`b5`) the plain kernel; else
(`b6`) each further coordinate is a level (`levels`) and it returns the size (`b17`, `b18`). The
epilogue (`b4`, `epi`) restores the registers.
-/

namespace NativeRustcVmX64.Field.EqKernelScaled

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Vm.FieldEqKernelScaled
  NativeRustcVmX64.Field NativeRustcVmX64.Arrays
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt)

public section

/-- After `eq_kernel`, at `b1`. -/
structure AInv (m0 : MachineData) (s : MachineData) : Prop where
  body : BK m0 s
  rsp : rspOf s = fb m0 + BitVec.ofInt 64 8
  w24 : WordAt s.dmem (fb m0 + BitVec.ofNat 64 24) (UInt64.ofBitVec (out m0))
  rbx : reg s .rbx = sc m0
  r12 : reg s .r12 = reg m0 .rcx
  r13 : reg s .r13 = reg m0 .rsi
  r15 : reg s .r15 = pt m0
  rbp : reg s .rbp = BitVec.ofNat 64 (plain m0)
  res : if 2 ^ plain m0 ≤ len m0 then reg s .rax = 1#64 ∧ (reg s .rdx).toNat = 2 ^ plain m0 ∧
      EWsAt s.dmem (out m0) (KS m0 (plain m0)).toList
    else reg s .rax = 0#64

theorem shiftCount_of_lt (y : BitVec 64) (h : y.toNat < 64) : shiftCount .W64 y = y.toNat := by
  unfold shiftCount shiftMask
  rw [toNat_low, show Width.W8.bits = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)

/-- `1 << y`, `y < 64`, the count through a 32-bit move. -/
theorem one_shl_trunc (y : BitVec 64) (hy : y.toNat < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply .trunc .W32 y) =
      BitVec.ofNat 64 (2 ^ y.toNat) := by
  have ht : (UnOp.apply .trunc .W32 y).toNat = y.toNat := by
    simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_of_lt _ (by rw [ht]; exact hy), ht]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : 2 ^ y.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hy
  rw [Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide), Nat.one_mul, Nat.mod_eq_of_lt this]

theorem plainS_eval [Labels] {env : Env} {m0 : MachineData} (h : env.regs .rsi = reg m0 .rsi) :
    plainS.eval env = BitVec.ofNat 64 (plain m0) := by
  simp only [plainS, Sym.eval, SBool.eval, CmpOp.apply, low_W64, h]
  have hlt : (reg m0 .rsi).ult (BitVec.ofNat 64 8) = decide ((reg m0 .rsi).toNat < 8) := by
    simp [BitVec.ult]
  rw [hlt]
  apply BitVec.eq_of_toNat_eq
  have := (reg m0 .rsi).isLt
  by_cases h8 : (reg m0 .rsi).toNat < 8
  · simp only [h8, decide_true, ↓reduceIte, BitVec.toNat_ofNat, plain, np]; omega
  · simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, plain, np]
    omega

theorem ewsOf_take (d : DataMem) (a : BitVec 64) {k n : Nat} (h : k ≤ n) :
    (ewsOf d a n).take k = ewsOf d a k := by
  unfold ewsOf
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (by simp [b3])
theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (by simp [b4])
theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + b5Offset) :=
  b5_in_code.trans hp.1 (by simp [b5])
theorem hb6 (hp : Placed code k) : b6.IsInfixAt Host.prog (k + b6Offset) :=
  b6_in_code.trans hp.1 (by simp [b6])
theorem hb17 (hp : Placed code k) : b17.IsInfixAt Host.prog (k + b17Offset) :=
  b17_in_code.trans hp.1 (by simp [b17])
theorem hb18 (hp : Placed code k) : b18.IsInfixAt Host.prog (k + b18Offset) :=
  b18_in_code.trans hp.1 (by simp [b18])

/-- What the function returns: the epilogue's state. -/
abbrev Done (m0 : MachineData) (s : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ reg st.data .rax = reg s .rax ∧
    reg st.data .rdx = reg s .rdx ∧ st.data.dmem = s.dmem ∧
    SameOutside m0.dmem st.data.dmem (Out m0) ∧ Saved m0 st.data

/-- **The epilogue** (`b4`): the entry's registers, RSP and return address. -/
theorem epi (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelScaledPre m0)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b4Offset)) (hb : BK m0 s.data)
    (hrsp : rspOf s.data = fb m0 + BitVec.ofInt 64 8) :
    Eventually (step1 Host.exe) (Done m0 s.data) s := by
  have hn := nums hpre
  have hwf := mid_wf hpre hb
  obtain ⟨-, -, -, -, xE, -⟩ := exits
  obtain ⟨hres, hmem, hax, hdx⟩ := kE_facts
  refine exec_at (hb4 hp) kE.run hwf (by rw [xE]; nofun) hpc (mid_match hrsp) fun st hm hpc' ↦ ?_
  rw [xE] at hpc'
  have hdm : st.data.dmem = s.data.dmem := hm.dmem_eq hwf hmem
  simp only [Arrays.restores, Bool.and_eq_true, beq_iff_eq] at hres
  obtain ⟨hr, hsp⟩ := hres
  refine .done _ ⟨?_, ?_, ?_, ?_, hdm, fun p hp' ↦ by rw [hdm]; exact hb.same p hp', ?_, ?_⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    refine load_ret (stack96 hpre) fun j hj ↦ hb.same _ fun h ↦ ?_
    have := hn.rsp; have := hn.top; have := hn.os; have := hn.cs; have := hn.ow; have := hn.cw
    have e := toNat_add_ofNat (rspOf m0) j (by omega)
    rcases h with h | h | h
    · rw [Sym.inRange_iff (by omega), e] at h; omega
    · rw [NativeRustcVm.Field.scaledBytes_val, Sym.inRange_iff (by omega), e] at h; omega
    · rw [eqKernelScaledStack_eq, Sym.inRange_iff (by rw [stackBelow_toNat (by omega)]; omega),
        stackBelow_toNat (by omega), e] at h
      omega
  · show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hsp]
    exact frame_rsp 96 8
  · exact hm.regs .rax _ hax
  · exact hm.regs .rdx _ hdx
  · intro r hc
    simp only [restoredRegs, List.all_eq_true, beq_iff_eq] at hr
    have h := hm.regs r _ (hr r (mem_calleeRegs hc))
    cases hf : EqKernelScaled.slots.find? (·.2 == r) with
    | some p =>
      obtain ⟨hp', rfl⟩ := find?_mem hf
      rw [hf] at h
      rw [h]
      exact slot_load (r := 0) hb.frame hp'
    | none =>
      have hall : ∀ r ∈ calleeRegs, (EqKernelScaled.slots.find? (·.2 == r)).isSome = true := by
        decide
      have := hall r (mem_calleeRegs hc)
      rw [hf] at this
      cases this
  · intro p h; rw [hdm]; exact hb.kept p h


/-- **The entry** (`b0`, `eq_kernel`): the plain kernel of the first `min |point| 8`
coordinates. -/
theorem entry (hp : Placed code k)
    (hek : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b1Offset) ∧ AInv m0 s.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hn := nums hpre
  have eL : len m0 = (NativeRustcX64.reg m0 .rcx).toNat := rfl
  have eN : np m0 = (NativeRustcX64.reg m0 .rsi).toNat := rfl
  have hfb := hn.fbv; have hrsp0 := hn.rsp; have htop := hn.top; have hpw := hn.pw
  have hps := hn.ps; have how := hn.ow; have hos := hn.os; have hpo := hn.po
  have hfb' : (stackBelow m0 96).toNat = (rspOf m0).toNat - 96 := hn.fbv
  have hpn : plain m0 ≤ np m0 := Nat.min_le_left _ _
  have hwf : (frameEnv m0 m0 96 (fun _ ↦ 0) (Host.addrOf (k + b1Offset)).toBitVec).WF :=
    frame_wf (stack96 hpre) fun _ h ↦ h
  have hm : Match (frameEnv m0 m0 96 (fun _ ↦ 0) (Host.addrOf (k + b1Offset)).toBitVec) (frameS 96)
    m0 := match_frame
  obtain ⟨x0, -⟩ := exits
  refine exec_then (hb0 hp) k0.run hwf (fun _ _ ↦ rfl) hm fun s1 hm1 hpc1 ↦ ?_
  rw [x0] at hpc1
  obtain ⟨hsl, hw0, w24, hsp0, hdi0, hsi0, hdx0, hcx0⟩ := k0_facts
  obtain ⟨hbx0, h120, h130, h150, hbp0⟩ := k0_regs
  have hrsp1 : rspOf s1.data = fb m0 := by
    show s1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hsp0]; show fb m0 + BitVec.ofInt 64 0 = _; simp
  have hk1 : Kept m0.dmem s1.data.dmem := hm1.kept hwf
  have hs1 := frame_low hm1 hwf hw0
  have hb1 : BK m0 s1.data := ⟨fun p hp' i hi ↦ hm1.bytesAt_write rfl
      (by have := (hsl p hp').1; omega) (hsl p hp').2 i hi,
    fun p hp' ↦ hs1 p fun h ↦ hp' (out_stack hn (by omega) (by omega)), hk1⟩
  have hplain : plain m0 ≤ 8 := Nat.min_le_right _ _
  have hpl : (BitVec.ofNat 64 (plain m0)).toNat = plain m0 := toNat_ofNat_lt (by omega)
  have hdi : reg s1.data .rdi = pt m0 := hm1.regs .rdi _ hdi0
  have hsi : reg s1.data .rsi = BitVec.ofNat 64 (plain m0) :=
    (hm1.regs .rsi _ hsi0).trans (plainS_eval rfl)
  have hdx : reg s1.data .rdx = out m0 := hm1.regs .rdx _ hdx0
  have hcx : reg s1.data .rcx = reg m0 .rcx := hm1.regs .rcx _ hcx0
  have hsb : (stackBelow s1.data eqKernelStack).toNat = (rspOf m0).toNat - 352 := by
    show (stackBelow s1.data 256).toNat = _
    rw [stackBelow_toNat (by rw [hrsp1]; omega), hrsp1]; omega
  have hpre1 : EqKernelPre s1.data := by
    unfold EqKernelPre SliceOk Readable OffStack
    rw [hdi, hsi, hdx, hcx, hpl]
    refine ⟨stackOk_call hn hpre.1 hk1 hrsp1 (by decide), by omega,
      ⟨⟨fun x hx ↦ hk1 _ (hpre.2.2.1.1.1 x (by omega)), by unfold NoWrap; omega⟩, ?_⟩,
      ⟨⟨fun x hx ↦ hk1 _ (hpre.2.2.2.1.1.1 x hx), hpre.2.2.2.1.1.2⟩, ?_⟩, ?_⟩
    · unfold Apart; rw [hsb]; simp only [eqKernelStack, ewMulStack]; omega
    · unfold Apart; rw [hsb]; simp only [eqKernelStack, ewMulStack]; omega
    · unfold Apart; omega
  refine call_then hpc1 hek hpre1 fun s2 hpc2 hrsp2 hq ↦ ?_
  obtain ⟨hres, hch, hsv⟩ := hq
  rw [hdi, hsi, hdx, hcx, hpl] at hres
  obtain ⟨hb2, hfr2⟩ := BK.call hn hb1 hrsp1 (Sc := eqKernelStack) (by decide)
    (R := InRange (out m0) (16 * len m0)) (fun p h ↦ Or.inl h) (by rw [hdx, hcx] at hch; exact hch)
    hsv.2
  have hslice : NativeRustcVmX64.slice s1.data (pt m0) (BitVec.ofNat 64 (plain m0)) =
      ((pts m0).take (plain m0)).toArray := by
    unfold NativeRustcVmX64.slice
    rw [hpl, ewsOf_take _ _ (Nat.min_le_left _ _),
      NativeRustcVm.ewsOf_congr (d := m0.dmem) (d' := s1.data.dmem) fun x hx ↦
        hb1.pt_same hn (by omega)]
  refine .done _ ⟨hpc2, hb2, by rw [hrsp2, hrsp1]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have a := wordAt_of_write hm1 (r := 0) (b := fb m0) rfl (by omega) w24
    have e : (Sym.reg .rdx).eval (frameEnv m0 m0 96 (fun _ ↦ 0)
        (Host.addrOf (k + b1Offset)).toBitVec) = out m0 := rfl
    rw [e] at a
    refine wordAt_congr a fun x hx ↦ ?_
    rw [addr_add]; exact hfr2 _ (by omega)
  · exact (hsv.1 .rbx rfl).trans (hm1.regs .rbx _ hbx0)
  · exact (hsv.1 .r12 rfl).trans (hm1.regs .r12 _ h120)
  · exact (hsv.1 .r13 rfl).trans (hm1.regs .r13 _ h130)
  · exact (hsv.1 .r15 rfl).trans (hm1.regs .r15 _ h150)
  · exact (hsv.1 .rbp rfl).trans ((hm1.regs .rbp _ hbp0).trans (plainS_eval rfl))
  · rw [KS_plain, ← hslice]
    exact hres

/-- What `eq_kernel_scaled` returns, reached. -/
abbrev Post (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ EqKernelScaledPost m0 st.data

omit [Host] in
theorem post_of_done {m0 s : MachineData} {st : MachineState} (h : Done m0 s st)
    (hv : if 2 ^ np m0 ≤ len m0 then reg s .rax = 1#64 ∧ (reg s .rdx).toNat = 2 ^ np m0 ∧
      EWsAt s.dmem (out m0) (KS m0 (np m0)).toList else reg s .rax = 0#64) : Post m0 st := by
  obtain ⟨hpc, hrsp, hax, hdx, hdm, hso, hsv⟩ := h
  refine ⟨hpc, hrsp, ?_, hso, hsv⟩
  rw [hax, hdx, hdm, ← KS_np]
  exact hv

/-- **`None`** (`b3`, the epilogue): when `out` is short. -/
theorem none_ret (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelScaledPre m0)
    (hshort : ¬2 ^ np m0 ≤ len m0) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b3Offset))
    (hb : BK m0 s.data) (hrsp : rspOf s.data = fb m0 + BitVec.ofInt 64 8) :
    Eventually (step1 Host.exe) (Post m0) s := by
  have hwf := mid_wf hpre hb
  obtain ⟨-, -, -, x3, -⟩ := exits
  obtain ⟨hm3, hsp3, hax3⟩ := k3_facts
  refine exec_at (hb3 hp) k3.run hwf (by rw [x3]; nofun) hpc (mid_match hrsp) fun s1 hm1 hpc1 ↦ ?_
  rw [x3] at hpc1
  simp only [PcOk] at hpc1
  have hdm := hm1.dmem_eq hwf hm3
  have hrsp1 : rspOf s1.data = fb m0 + BitVec.ofInt 64 8 := by
    show s1.data.regs.get64 .rsp = _; rw [hm1.regs .rsp _ hsp3]; rfl
  refine Eventually.mono (epi hp hpre (by rw [hpc1, Nat.add_assoc, b3_next]) (hb.of_mem hdm) hrsp1)
    fun st h ↦ post_of_done h ?_
  simp only [hshort, ↓reduceIte]
  exact hm1.regs .rax _ hax3


omit [Host] in
theorem shl4_eq (x : BitVec 64) (_h : x.toNat < 2 ^ 60) : x <<< 4 = BitVec.ofNat 64 (16 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **After `eq_kernel`** (`b1`, `b2`, `b5`, `b6`, the levels, `b17`, `b18`, the epilogue). -/
theorem after_call (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b1Offset)) (hA : AInv m0 s.data) :
    Eventually (step1 Host.exe) (Post m0) s := by
  have hn := nums hpre
  have eN : np m0 = (NativeRustcX64.reg m0 .rsi).toNat := rfl
  have eL : len m0 = (NativeRustcX64.reg m0 .rcx).toNat := rfl
  have h64 := hn.np64; have hpw := hn.pw
  have hpn : plain m0 ≤ np m0 := Nat.min_le_left _ _
  have hp8 : plain m0 ≤ 8 := Nat.min_le_right _ _
  have hwf := mid_wf hpre hA.body
  obtain ⟨-, x1, x2, -, -, x5, x6, -, -, -, -, -, -, -, -, -, x17, x18⟩ := exits
  obtain ⟨-, -, -, -, -, hm16, hsp16, hax17, hm18, hsp18, hax18, hdx18, hm1m, hm5m, -, hk1, hk5⟩ :=
    kret_facts
  refine exec_at (hb1 hp) k1.run hwf (by rw [x1]; nofun) hpc (mid_match hA.rsp) fun s1 hm1 hpc1 ↦ ?_
  have hdm1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf hm1m
  have e1 := regs_eq_of (mid_match hA.rsp) hm1 hk1
  have hrsp1 : rspOf s1.data = fb m0 + BitVec.ofInt 64 8 := (e1 .rsp (mem_allRegs _)).trans hA.rsp
  rw [x1] at hpc1
  simp only [PcOk] at hpc1
  rw [eval_not, eval_cmp_eq, eval_reg] at hpc1
  have hres := hA.res
  by_cases hax : reg s.data .rax = 1#64
  swap
  · -- `None` from `eq_kernel`
    rw [show ((frameEnv m0 s.data 96).regs .rax == (Sym.lit 1).eval (frameEnv m0 s.data 96)) = false
      from beq_false_of_ne hax] at hpc1
    simp only [Bool.not_false, ↓reduceIte] at hpc1
    refine none_ret hp hpre (fun h ↦ hax ?_) (hpc1.trans (hp.label label_1_at))
      (hA.body.of_mem hdm1) hrsp1
    have : 2 ^ plain m0 ≤ len m0 := le_trans (Nat.pow_le_pow_right (by decide) hpn) h
    simp only [this, ↓reduceIte] at hres
    exact hres.1
  have hle0 : 2 ^ plain m0 ≤ len m0 := by
    by_contra h
    simp only [h, ↓reduceIte] at hres
    rw [hres] at hax
    exact absurd hax (by decide)
  simp only [hle0, ↓reduceIte] at hres
  obtain ⟨-, hdx, hker⟩ := hres
  rw [show ((frameEnv m0 s.data 96).regs .rax == (Sym.lit 1).eval (frameEnv m0 s.data 96)) = true
    from beq_iff_eq.mpr hax] at hpc1
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
  refine exec_at (hb2 hp) k2.run hwf (by rw [x2]; nofun) (by rw [hpc1, Nat.add_assoc, b1_next]) hm1
    fun s2 hm2 hpc2 ↦ ?_
  obtain ⟨hm2m, hsp2, hr142, hax2, hdx2, hk2⟩ := k12_facts
  have hdm2 : s2.data.dmem = s.data.dmem := hm2.dmem_eq hwf hm2m
  have e2 := regs_eq_of (mid_match hA.rsp) hm2 hk2
  have hrsp2 : rspOf s2.data = fb m0 + BitVec.ofInt 64 8 := by
    show s2.data.regs.get64 .rsp = _; rw [hm2.regs .rsp _ hsp2]; rfl
  have hshl : (Sym.bin .shl .W64 (.lit 1) (.un .trunc .W32 (.reg .r13))).eval
      (frameEnv m0 s.data 96) = BitVec.ofNat 64 (2 ^ np m0) := by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply .trunc .W32 (reg s.data .r13)) = _
    rw [hA.r13]
    exact one_shl_trunc _ h64
  have hpow : 2 ^ np m0 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h64
  rw [x2] at hpc2
  simp only [PcOk] at hpc2
  rw [eval_not, eval_cmp_ult (b := .bin .shl .W64 (.lit 1) (.un .trunc .W32 (.reg .r13))),
    hshl, eval_reg, toNat_ofNat_lt hpow] at hpc2
  have hb2 : BK m0 s2.data := hA.body.of_mem hdm2
  by_cases hlen : 2 ^ np m0 ≤ len m0
  swap
  · rw [show decide (((frameEnv m0 s.data 96).regs .r12).toNat < 2 ^ np m0) = true from
      decide_eq_true (by show (reg s.data .r12).toNat < _; rw [hA.r12]; omega)] at hpc2
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
    exact none_ret hp hpre hlen (by rw [hpc2, Nat.add_assoc, b2_next]) hb2 hrsp2
  rw [show decide (((frameEnv m0 s.data 96).regs .r12).toNat < 2 ^ np m0) = false from
    decide_eq_false (by show ¬(reg s.data .r12).toNat < _; rw [hA.r12]; omega)] at hpc2
  simp only [Bool.not_false, ↓reduceIte] at hpc2
  have hwf2 := mid_wf hpre hb2
  refine exec_at (hb5 hp) k5.run hwf2 (by rw [x5]; nofun) (hpc2.trans (hp.label label_3_at))
    (mid_match hrsp2) fun s3 hm3 hpc3 ↦ ?_
  have hdm3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq hwf2 hm5m
  have e3 := regs_eq_of (mid_match hrsp2) hm3 hk5
  have hr13 : reg s2.data .r13 = reg m0 .rsi := (e2 .r13 (by simp)).trans hA.r13
  rw [x5] at hpc3
  simp only [PcOk] at hpc3
  rw [eval_cmp_ult, eval_reg, eval_lit, toNat_ofNat_lt (by decide)] at hpc3
  have hrax2 : reg s2.data .rax = 1#64 := hm2.regs .rax _ hax2
  have hrdx2 : reg s2.data .rdx = BitVec.ofNat 64 (2 ^ np m0) := (hm2.regs .rdx _ hdx2).trans hshl
  by_cases h9 : np m0 < 9
  · rw [show decide (((frameEnv m0 s2.data 96).regs .r13).toNat < 9) = true from
      decide_eq_true (by show (reg s2.data .r13).toNat < 9; rw [hr13]; omega)] at hpc3
    simp only [↓reduceIte] at hpc3
    have hrsp3 : rspOf s3.data = fb m0 + BitVec.ofInt 64 8 := (e3 .rsp (mem_allRegs _)).trans hrsp2
    refine Eventually.mono (epi hp hpre (hpc3.trans (hp.label label_13_at)) (hb2.of_mem hdm3) hrsp3)
      fun st h ↦ post_of_done h ?_
    simp only [hlen, ↓reduceIte]
    rw [e3 .rax (mem_allRegs _), e3 .rdx (mem_allRegs _), hrax2, hrdx2,
      toNat_ofNat_lt hpow, hdm3, hdm2, show np m0 = plain m0 by simp only [plain]; omega]
    exact ⟨rfl, rfl, hker⟩
  rw [show decide (((frameEnv m0 s2.data 96).regs .r13).toNat < 9) = false from
    decide_eq_false (by show ¬(reg s2.data .r13).toNat < 9; rw [hr13]; omega)] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  refine exec_at (hb6 hp) k6.run hwf2 (by rw [x6]; nofun) (by rw [hpc3, Nat.add_assoc, b5_next]) hm3
    fun s4 hm4 hpc4 ↦ ?_
  rw [x6] at hpc4
  simp only [PcOk] at hpc4
  have hpl8 : plain m0 = 8 := by simp only [plain]; omega
  have h256 : 2 ^ 8 ≤ 2 ^ np m0 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hw6, hsp6, hbp6, h136, w16, w24, w32, w40, hk6⟩ := k6_facts
  have e6 := regs_eq_of (mid_match hrsp2) hm4 hk6
  have hb4 : BK m0 s4.data := BK.of_frame hn hb2 hm4 hwf2 hw6
  have hfr : ∀ p : BitVec 64, ¬((fb m0).toNat + 16 ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 48) →
      s4.data.dmem.get? p = s2.data.dmem.get? p := fun p h ↦ frame_block hm4 hwf2 hw6 h
  have hfb := hn.fbv; have hrsp0 := hn.rsp; have htop := hn.top
  have hos := hn.os; have how := hn.ow
  have hr15 : reg s2.data .r15 = pt m0 := (e2 .r15 (by simp)).trans hA.r15
  have hfw : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 104 →
      (∀ i < 8, findWrite 0 (o + i) k6.out.mem = some (v, i)) →
      WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 o)
        (UInt64.ofBitVec (v.eval (frameEnv m0 s2.data 96))) :=
    fun ho hw ↦ wordAt_of_write hm4 (r := 0) (b := fb m0) rfl ho hw
  have hb0 : (frameEnv m0 s2.data 96).base 0 = fb m0 := rfl
  have hme : (frameEnv m0 s2.data 96).mem0 = s2.data.dmem := rfl
  have hloc : LocK m0 s4.data.dmem := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have a := hfw (by omega) w16
      have e : (Sym.reg .rdx).eval (frameEnv m0 s2.data 96) = BitVec.ofNat 64 (2 ^ np m0) := hrdx2
      rw [e] at a; exact a
    · have a := hfw (by omega) w24
      have e : (Sym.bin .add .W64 (.lit 8) (.load 0 24 8)).eval (frameEnv m0 s2.data 96) =
          out m0 + BitVec.ofNat 64 8 := by
        rw [eval_add, eval_lit, eval_load,
          load_word (r := 0) (o := 24) (by rw [hb0, hme, hdm2]; exact hA.w24),
          UInt64.toBitVec_ofBitVec, BitVec.add_comm]
      rw [e] at a; exact a
    · have a := hfw (by omega) w32
      have e : (Sym.bin .add .W64 (.reg .r15) (.bin .shl .W64 (.reg .r13) (.lit 4))).eval
          (frameEnv m0 s2.data 96) = pt m0 + BitVec.ofNat 64 (16 * np m0) := by
        rw [eval_add, eval_shl_lit _ (by decide), eval_reg, eval_reg]
        show reg s2.data .r15 + reg s2.data .r13 <<< 4 = _
        rw [hr15, hr13, shl4_eq _ (by omega)]
      rw [e] at a; exact a
    · have a := hfw (by omega) w40
      have e : (Sym.reg .r12).eval (frameEnv m0 s2.data 96) = NativeRustcX64.reg m0 .rcx :=
        (e2 .r12 (by simp)).trans hA.r12
      rw [e] at a; exact a
  have hrsp4 : rspOf s4.data = fb m0 + BitVec.ofInt 64 8 := by
    show s4.data.regs.get64 .rsp = _; rw [hm4.regs .rsp _ hsp6]; rfl
  have hI : OInv m0 8 s4.data := by
    refine ⟨hb4, hrsp4, hloc, le_rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e6 .rbx (by simp), e2 .rbx (by simp)]; exact hA.rbx
    · show s4.data.regs.get64 .rbp = _
      rw [hm4.regs .rbp _ hbp6, eval_add, eval_shl_lit _ (by decide), eval_reg, eval_reg,
        show (frameEnv m0 s2.data 96).regs .r15 = reg s2.data .r15 from rfl,
        show (frameEnv m0 s2.data 96).regs .rbp = reg s2.data .rbp from rfl, hr15,
        e2 .rbp (by simp), hA.rbp, hpl8]
      rfl
    · rw [e6 .r14 (by simp)]
      show s2.data.regs.get64 .r14 = _
      rw [hm2.regs .r14 _ hr142, eval_reg]
      show reg s.data .rdx = _
      apply BitVec.eq_of_toNat_eq
      rw [hdx, hpl8, toNat_ofNat_lt (by decide)]
    · rw [e6 .r12 (by simp), e2 .r12 (by simp)]; exact hA.r12
    · rw [← hpl8]
      refine ewsAt_congr (by rw [hdm2]; exact hker) fun x hx ↦ hfr _ ?_
      rw [Array.length_toList, size_KS m0 le_rfl hpn, hpl8] at hx
      have := toNat_add_ofNat (out m0) x (by omega)
      rw [this]
      omega
  refine Eventually.bind (levels hp hfill hmul hpre hlen (hpc4.trans (hp.label label_5_at)) hI)
    fun s5 ⟨hpc5, hD⟩ ↦ ?_
  have hwf5 := mid_wf hpre hD.body
  refine exec_at (hb17 hp) k17.run hwf5 (by rw [x17]; nofun) hpc5 (mid_match hD.rsp)
    fun s6 hm6 hpc6 ↦ ?_
  rw [x17] at hpc6
  simp only [PcOk] at hpc6
  have hdm6 : s6.data.dmem = s5.data.dmem := hm6.dmem_eq hwf5 hm16
  have hrsp6 : rspOf s6.data = fb m0 + BitVec.ofInt 64 8 := by
    show s6.data.regs.get64 .rsp = _; rw [hm6.regs .rsp _ hsp16]; rfl
  have hb6 : BK m0 s6.data := hD.body.of_mem hdm6
  have hwf6 := mid_wf hpre hb6
  refine exec_at (hb18 hp) k18.run hwf6 (by rw [x18]; nofun) (by rw [hpc6, Nat.add_assoc, b17_next])
    (mid_match hrsp6) fun s7 hm7 hpc7 ↦ ?_
  rw [x18] at hpc7
  simp only [PcOk] at hpc7
  have hdm7 : s7.data.dmem = s6.data.dmem := hm7.dmem_eq hwf6 hm18
  have hrsp7 : rspOf s7.data = fb m0 + BitVec.ofInt 64 8 := by
    show s7.data.regs.get64 .rsp = _; rw [hm7.regs .rsp _ hsp18]; rfl
  refine Eventually.mono (epi hp hpre (hpc7.trans (hp.label label_13_at)) (hb6.of_mem hdm7) hrsp7)
    fun st h ↦ post_of_done h ?_
  simp only [hlen, ↓reduceIte]
  refine ⟨?_, ?_, by rw [hdm7, hdm6]; exact hD.ker⟩
  · show s7.data.regs.get64 .rax = _
    rw [hm7.regs .rax _ hax18, eval_reg]
    show s6.data.regs.get64 .rax = _
    rw [hm6.regs .rax _ hax17]; rfl
  · show (s7.data.regs.get64 .rdx).toNat = _
    rw [hm7.regs .rdx _ hdx18, eval_load,
      load_word (r := 0) (o := 16) (by rw [show (frameEnv m0 s6.data 96).mem0 = s5.data.dmem from hdm6]; exact hD.loc.size),
      UInt64.toBitVec_ofBitVec, toNat_ofNat_lt hpow]

/-- **`eq_kernel_scaled` meets its contract.** -/
theorem eqKernelScaled_spec (hp : Placed code k)
    (hek : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.FieldEqKernelScaled.entryLabel) EqKernelScaledPre
      EqKernelScaledPost := by
  intro m0 hpre
  rw [show Labels.label NativeRustcVmX64.Vm.FieldEqKernelScaled.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label entry_at]
  exact Eventually.bind (entry hp hek hpre) fun s ⟨hpc, hA⟩ ↦ after_call hp hfill hmul hpre hpc hA

end

end NativeRustcVmX64.Field.EqKernelScaled
