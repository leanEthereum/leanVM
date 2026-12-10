module

public import NativeRustcVmArm.Field.EqKernelScaled.Levels
public import NativeRustcVmArm.Code.Vm.FieldEqKernelScaled.Names
public import NativeRustcVmArm.Code.Vm.EqKernel.Names

/-!
# `eq_kernel_scaled` on AArch64

**`eqKernelScaled_spec`**: rustc's `eq_kernel_scaled(point, out, scaled)`, placed anywhere in the
program, given the contracts of `eq_kernel`, `Scaled::fill` and `Scaled::mul`, meets
`EqKernelScaledPre`/`EqKernelScaledPost`. The entry (`b0`) saves the twelve registers it uses and
calls `eq_kernel` on the first `min |point| 8` coordinates; `b1`, `b2` return `0` unless it
succeeded and `2^|point| ≤ |out|`; `b5` returns `1` at `|point| ≤ 8`; else level `8` (`level0`:
`b7`-`b14`) and the unrolled levels `9`..`13` (`Levels`), each `Scaled::fill` of its coordinate and
its pairs, up to `|point|`. The epilogue (`b4`, `epi`) restores the registers, X1 the size
`2^|point|` (X19).
-/

namespace NativeRustcVmArm.Field.EqKernelScaled

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
  NativeRustcVmArm.Vm.FieldEqKernelScaled
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt)

@[expose] public section

/-- **At level 0's first block** (`b7`): `eq_kernel`'s kernel of the first 8 coordinates in
`out`. -/
structure L0 (m0 : MachineData) (s : MachineData) : Prop where
  body : BK m0 s
  lt : 8 < np m0
  x1 : s.regs.X1.toBitVec = BitVec.ofNat 64 256
  x19 : s.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m0)
  x20 : s.regs.X20.toBitVec = sc m0
  x21 : s.regs.X21.toBitVec = out m0
  x22 : s.regs.X22 = m0.regs.X3
  x23 : s.regs.X23 = m0.regs.X1
  x24 : s.regs.X24.toBitVec = pt m0
  x25 : s.regs.X25.toBitVec = BitVec.ofNat 64 8
  ker : EWsAt s.dmem (out m0) (KS m0 8).toList

end

public section

/-! ## Facts -/

theorem e_exits :
    exec b0 entS = some (after b0 entS, .call NativeRustcVmArm.Vm.EqKernel.entryLabel) ∧
    exec b1 midS = some (after b1 midS, .cond (.not (.cmp .eq .W64 (.reg .X0) (.lit 1))) label_2) ∧
    exec b2 midS = some (after b2 midS, .cond (.not (.cmp .ult .W64 (.reg .X22)
      (.bin .lslv .W64 (.lit 1) (.reg .X23)))) label_4) ∧
    exec b3 midS = some (after b3 midS, .fall) ∧
    exec b4 midS = some (after b4 midS, .ret) ∧
    exec b5 midS = some (after b5 midS, .cond (.not (.cmp .ult .W64 (.reg .X23) (.lit 9))) label_6) ∧
    exec b6 midS = some (after b6 midS, .jump label_3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [after_eq run_b0, run_b0]
  · rw [after_eq run_b1, run_b1]
  · rw [after_eq run_b2, run_b2]
  · rw [after_eq run_b3, run_b3]
  · rw [after_eq run_b4, run_b4]
  · rw [after_eq run_b5, run_b5]
  · rw [after_eq run_b6, run_b6]

theorem e_facts :
    (∀ p ∈ EqKernelScaled.slots, p.1 + 8 ≤ 112 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entS).mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 112) ∧
    (after b0 entS).sp = .ptr 0 0 ∧
    (after b0 entS).reg .X1 = some (.ite (.cmp .ult .W64 (.reg .X1) (.lit 8)) (.reg .X1) (.lit 8)) ∧
    (after b0 entS).reg .X0 = some (.reg .X0) ∧ (after b0 entS).reg .X2 = some (.reg .X2) ∧
    (after b0 entS).reg .X3 = some (.reg .X3) ∧ (after b0 entS).reg .X4 = some (.reg .X4) ∧
    (after b0 entS).reg .X20 = some (.reg .X4) ∧ (after b0 entS).reg .X21 = some (.reg .X2) ∧
    (after b0 entS).reg .X22 = some (.reg .X3) ∧ (after b0 entS).reg .X23 = some (.reg .X1) ∧
    (after b0 entS).reg .X24 = some (.reg .X0) ∧
    (after b0 entS).reg .X25 = some (.ite (.cmp .ult .W64 (.reg .X1) (.lit 8)) (.reg .X1) (.lit 8)) ∧
    (after b1 midS).mem = [] ∧ (after b1 midS).sp = .ptr 0 0 ∧
    (∀ r ∈ allXRegs, (after b1 midS).reg r = some (.reg r)) ∧
    (after b2 midS).mem = [] ∧ (after b2 midS).sp = .ptr 0 0 ∧
    (after b2 midS).reg .X19 = some (.bin .lslv .W64 (.lit 1) (.reg .X23)) ∧
    (after b2 midS).reg .X1 = some (.reg .X1) ∧
    (∀ r ∈ calleeRegs, r ≠ .X19 → (after b2 midS).reg r = some (.reg r)) ∧
    (after b3 midS).mem = [] ∧ (after b3 midS).sp = .ptr 0 0 ∧
    (after b3 midS).reg .X0 = some (.lit 0) ∧ (after b3 midS).reg .X19 = some (.reg .X19) ∧
    restores EqKernelScaled.slots 112 (after b4 midS) = true ∧ (after b4 midS).mem = [] ∧
    (after b4 midS).reg .X0 = some (.reg .X0) ∧ (after b4 midS).reg .X1 = some (.reg .X19) ∧
    (after b5 midS).mem = [] ∧ (after b5 midS).sp = .ptr 0 0 ∧
    (∀ r ∈ allXRegs, (after b5 midS).reg r = some (.reg r)) ∧
    (after b6 midS).mem = [] ∧ (after b6 midS).sp = .ptr 0 0 ∧
    (after b6 midS).reg .X0 = some (.lit 1) ∧ (after b6 midS).reg .X19 = some (.reg .X19) := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem l0_exits :
    exec b7 f0S = some (after b7 f0S, .call NativeRustcVmArm.Vm.ScaledFill.entryLabel) ∧
    exec b8 midS = some (after b8 midS, .cond (.not (.cmp .ult .W64 (.reg .X22) (.reg .X24))) label_8) ∧
    exec b10 midS = some (after b10 midS, .cond (.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X9)
      (.reg .X24)) (.reg .X9) (.reg .X24)) (.lit 0)) label_11) ∧
    exec b11 midS = some (after b11 midS, .fall) ∧
    exec b12 (hdS .X29) = some (after b12 (hdS .X29), .call NativeRustcVmArm.Vm.ScaledMul.entryLabel) ∧
    exec b13 (tlS .X29 .X27) = some (after b13 (tlS .X29 .X27),
      .cond (.not (.cmp .eq .W64 (.reg .X28) (.lit 1))) label_10) ∧
    exec b14 midS = some (after b14 midS, .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 16))
      (.reg .X23)) label_5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [after_eq run_b7, run_b7]
  · rw [after_eq run_b8, run_b8]
  · rw [after_eq run_b10, run_b10]
  · rw [after_eq run_b11, run_b11]
  · rw [after_eq run_b12, run_b12]
  · rw [after_eq run_b13, run_b13]
  · rw [after_eq run_b14, run_b14]

theorem l0_facts :
    (after b7 f0S).reg .X0 = some (.reg .X20) ∧ (after b7 f0S).reg .X1 = some (.load 1 0 8) ∧
    (after b7 f0S).reg .X2 = some (.load 1 8 8) ∧ (after b7 f0S).mem = [] ∧
    (after b7 f0S).sp = .ptr 0 0 ∧
    (after b7 f0S).reg .X24 = some (.reg .X1) ∧ (after b7 f0S).reg .X25 = some (.ptr 1 0) ∧
    (after b7 f0S).reg .X26 = some (.lit 128) ∧
    (∀ r ∈ calleeRegs, r ≠ .X24 → r ≠ .X25 → r ≠ .X26 → (after b7 f0S).reg r = some (.reg r)) := by
  decide +kernel

theorem l0_facts' :
    (after b8 midS).mem = [] ∧ (after b8 midS).sp = .ptr 0 0 ∧
    (after b8 midS).reg .X9 = some (.bin .sub .W64 (.reg .X22) (.reg .X24)) ∧
    (∀ r ∈ calleeRegs, (after b8 midS).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b10 midS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 16) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b10 midS).mem =
      some (.un (.ubfm 60 59) .W64 (.reg .X24), i)) ∧
    (after b10 midS).sp = .ptr 0 0 ∧
    (after b10 midS).reg .X28 = some (.ite (.cmp .ult .W64 (.reg .X9) (.reg .X24)) (.reg .X9)
      (.reg .X24)) ∧
    (after b10 midS).reg .X23 = some (.un (.ubfm 60 59) .W64 (.reg .X23)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X28 → r ≠ .X23 → (after b10 midS).reg r = some (.reg r)) ∧
    (after b11 midS).mem = [] ∧ (after b11 midS).sp = .ptr 0 0 ∧
    (after b11 midS).reg .X29 = some (.bin .add .W64 (.reg .X21) (.lit 8)) ∧
    (after b11 midS).reg .X27 = some (.bin .add .W64 (.bin .add .W64 (.reg .X21) (.lit 8))
      (.load 0 8 8)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X29 → r ≠ .X27 → (after b11 midS).reg r = some (.reg r)) ∧
    (after b14 midS).mem = [] ∧ (after b14 midS).sp = .ptr 0 0 ∧
    (∀ r ∈ calleeRegs, (after b14 midS).reg r = some (.reg r)) := by
  decide +kernel


theorem ewsOf_take_eq {d : DataMem} {a : BitVec 64} {k n : Nat} (h : k ≤ n) :
    ewsOf d a k = (ewsOf d a n).take k := by
  unfold ewsOf
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem lslv_one (x : BitVec 64) (hx : x.toNat < 64) :
    BinOp.apply .lslv .W64 (BitVec.ofNat 64 1) x = BitVec.ofNat 64 (2 ^ x.toNat) := by
  have hp : 2 ^ x.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hx
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  rw [show RegWidth.W64.bits = 64 from rfl, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hp]
  simpa using hp

theorem min8_eval [Labels] {m0 : MachineData} (E : Env) (h : E.regs .X1 = m0.regs.X1.toBitVec) :
    (Sym.ite (.cmp .ult .W64 (.reg .X1) (.lit 8)) (.reg .X1) (.lit 8)).eval E =
      BitVec.ofNat 64 (plain m0) := by
  have hx : m0.regs.X1.toBitVec.toNat = np m0 := rfl
  have hu : CmpOp.apply .ult .W64 m0.regs.X1.toBitVec (BitVec.ofNat 64 8) = decide (np m0 < 8) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult_eq_decide, hx]
    rfl
  show (if CmpOp.apply .ult .W64 (E.regs .X1) (BitVec.ofNat 64 8) = true then E.regs .X1
    else BitVec.ofNat 64 8) = _
  rw [h, hu]
  by_cases h8 : np m0 < 8
  · rw [decide_eq_true h8]
    simp only [↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [hx, BitVec.toNat_ofNat, show plain m0 = np m0 from Nat.min_eq_left (by omega),
      Nat.mod_eq_of_lt (by have := m0.regs.X1.toNat_lt; simp only [np]; omega)]
  · rw [decide_eq_false h8]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show plain m0 = 8 from Nat.min_eq_right (by omega)]

theorem slice_take {m0 st : MachineData} (hn : Nums m0) (hb : BK m0 st) {a n : UInt64}
    (ha : a.toBitVec = pt m0) (hle : n.toNat ≤ np m0) :
    slice st a n = ((pts m0).take n.toNat).toArray := by
  unfold slice
  rw [ha, NativeRustcVm.ewsOf_congr (d := m0.dmem) (d' := st.dmem) (a := pt m0) (n := n.toNat)
    (fun i hi ↦ hb.same _ (pt_not_out hn (by omega))), ewsOf_take_eq hle]

theorem slotted : ∀ r ∈ savedRegs, (EqKernelScaled.slots.find? (·.2 == r)).isSome = true := by
  decide

section
variable [Host] {k : Nat}

/-- **The epilogue** (`b4`): the registers restored, X1 the size (X19), memory as in the body. -/
theorem epi (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelScaledPre m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b4Offset)) (hb : BK m0 s.data) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ st.data.regs.X0 = s.data.regs.X0 ∧
      st.data.regs.X1 = s.data.regs.X19 ∧ SameOutside m0.dmem st.data.dmem (Out m0) ∧
      Saved m0 st.data ∧ st.data.dmem = s.data.dmem) s := by
  have hS : StackOk m0 816 := hpre.1
  have hwf := fE_wf hS hb.kept
  have hm := fE_match hS hb
  obtain ⟨-, -, -, -, x4, -, -⟩ := e_exits
  have hres : NativeRustcVmArm.Arrays.restores EqKernelScaled.slots 112 (after b4 midS) =
      true := by decide +kernel
  have hmem : (after b4 midS).mem = [] := by decide +kernel
  have h0 : (after b4 midS).reg .X0 = some (.reg .X0) := by decide +kernel
  have h1 : (after b4 midS).reg .X1 = some (.reg .X19) := by decide +kernel
  refine exec_at (hbi hp b4_in_code (by rw [b4]; exact List.cons_ne_nil _ _)) x4 hwf hpc hm
    fun st hm' hpc' ↦ ?_
  simp only [NativeRustcVmArm.Arrays.restores, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hres
  obtain ⟨hr, hsp⟩ := hres
  have hdm : st.data.dmem = s.data.dmem := hm'.dmem_eq hwf hmem
  have hreg : ∀ r ∈ savedRegs, st.data.regs.getXReg r = m0.regs.getXReg r := by
    intro r hrs
    have h := hm'.regs r _ (hr r hrs)
    have hs := slotted r hrs
    cases hf : EqKernelScaled.slots.find? (·.2 == r) with
    | none => rw [hf] at hs; cases hs
    | some p =>
      obtain ⟨hp', rfl⟩ := find?_mem hf
      rw [hf] at h
      apply UInt64.toBitVec_inj.mp
      rw [h]
      exact slot_load (r := 0) (env := fE m0 s.data) hb.frame hp'
  have h30 : st.data.regs.X30 = m0.regs.X30 := hreg .X30 (by simp [savedRegs])
  refine .done _ ⟨?_, keep_reg hm' h0, UInt64.toBitVec_inj.mp (hm'.regs .X1 _ h1),
    fun p hp ↦ by rw [hdm]; exact hb.same p hp,
    ⟨fun r hc ↦ hreg r (mem_savedRegs hc), ?_, fun p h ↦ by rw [hdm]; exact hb.kept p h⟩, hdm⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    simp only [retOf, h30]
  · apply UInt64.toBitVec_inj.mp
    rw [hm'.sp, hsp]
    show fb m0 + BitVec.ofInt 64 ((112 : Nat) : Int) = _
    rw [ofInt_eq_ofNat]
    exact BitVec.sub_add_cancel _ _

/-- **Level 0** (`ℓ = 8`, `b7`-`b14`). -/
theorem level0 (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hle : 2 ^ np m0 ≤ len m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b7Offset)) (hI : L0 m0 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + b6Offset) ∧ Fin m0 s'.data) ∨
      (s'.pc = Host.addrOf (k + b15Offset) ∧ Lv m0 1 s'.data)) s := by
  have hn := nums hpre
  have hS : StackOk m0 816 := hpre.1
  have hlt := hI.lt
  have h14 := hn.np14
  have h2 := pow_le_len hle (show 8 < np m0 by omega)
  have hlen64 : len m0 < 2 ^ 64 := m0.regs.X3.toNat_lt
  obtain ⟨x15, x16, x17, x18, x19, x20, x21⟩ := l0_exits
  obtain ⟨f0, f1, f2, fmem, fsp, f24, f25, f26, fk⟩ := l0_facts
  obtain ⟨c1m, c1sp, c1x9, c1k, c2w, c2w8, c2sp, c2c, c223, c2k, sm, ssp, sP, sQ, sk, em, esp, ek⟩ :=
    l0_facts'
  obtain ⟨hd19, ht20, -, -, -, -, -, -, -, -, -, -⟩ := loops_ok
  refine fill_step hpre hn hfill (hbi hp b7_in_code (by rw [b7]; exact List.cons_ne_nil _ _)) x15
    rfl f0 f1 f2 fmem fsp (l := 8) (by omega) hpc hI.body hI.x20 ⟨?_, ?_, trivial⟩
    fun s2 hpc2 hb2 hscl2 hreg2 hkeep2 ↦ ?_
  · show s.data.regs.X24.toBitVec = pt m0 + BitVec.ofNat 64 (16 * 8) + BitVec.ofInt 64 (-128)
    rw [hI.x24, ofInt_negc _ _ 128 (-128) rfl (by decide) (by omega)]
    simp
  · exact hI.x25
  have r2 : ∀ r ∈ calleeRegs, r ≠ .X24 → r ≠ .X25 → r ≠ .X26 →
      s2.data.regs.getXReg r = s.data.regs.getXReg r :=
    fun r hr h1 h2 h3 ↦ UInt64.toBitVec_inj.mp (hreg2 r _ (callee_of_mem hr) (fk r hr h1 h2 h3))
  have r2_24 : s2.data.regs.X24.toBitVec = BitVec.ofNat 64 256 := by
    rw [show s2.data.regs.X24 = s2.data.regs.getXReg .X24 from rfl, hreg2 .X24 _ rfl f24]
    exact hI.x1
  have r2_25 : s2.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 128 := by
    rw [show s2.data.regs.X25 = s2.data.regs.getXReg .X25 from rfl, hreg2 .X25 _ rfl f25]
    show pt m0 + BitVec.ofNat 64 (16 * 8) + BitVec.ofInt 64 0 = _
    simp
  have r2_26 : s2.data.regs.X26.toBitVec = BitVec.ofNat 64 128 := by
    rw [show s2.data.regs.X26 = s2.data.regs.getXReg .X26 from rfl, hreg2 .X26 _ rfl f26]
    rfl
  have hpc2' : s2.pc = Host.addrOf (k + b8Offset) := by rw [hpc2, Nat.add_assoc, b7_next]
  -- `b8`: `|out| ≥ 2^8`?
  refine mid_step hn hS (hbi hp b8_in_code (by rw [b8]; exact List.cons_ne_nil _ _)) x16 c1sp
    (fun w hw ↦ by rw [c1m] at hw; cases hw) hpc2' hb2 fun s3 hm3 hpc3 hb3 hk3 ↦ ?_
  have r3 : ∀ r ∈ calleeRegs, s3.data.regs.getXReg r = s2.data.regs.getXReg r :=
    fun r hr ↦ keep_reg hm3 (c1k r hr)
  have e22 : (s2.data.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 (len m0) := by
    rw [r2 .X22 (by simp [calleeRegs]) (by simp) (by simp) (by simp),
      show s.data.regs.getXReg .X22 = s.data.regs.X22 from rfl, hI.x22]
    apply BitVec.eq_of_toNat_eq; simp
  have hc3 : (SBool.not (.cmp .ult .W64 (.reg .X22) (.reg .X24))).eval (fE m0 s2.data) = true := by
    show (!CmpOp.apply .ult .W64 (s2.data.regs.getXReg .X22).toBitVec s2.data.regs.X24.toBitVec) = true
    rw [r2_24, e22, ult_false (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)]
    rfl
  simp only [PcOk] at hpc3
  rw [hc3] at hpc3
  simp only [↓reduceIte] at hpc3
  have x9v : (s3.data.regs.getXReg .X9).toBitVec = BitVec.ofNat 64 (len m0) - BitVec.ofNat 64 256 := by
    rw [hm3.regs .X9 _ c1x9]
    show BinOp.apply .sub .W64 (s2.data.regs.getXReg .X22).toBitVec s2.data.regs.X24.toBitVec = _
    rw [sub_apply, e22, r2_24]
  -- `b10`: the count, `[sp, #8] = 2^8 · 16`, X23 `16 |point|`
  refine mid_step hn hS (hbi hp b10_in_code (by rw [b10]; exact List.cons_ne_nil _ _)) x17 c2sp
    (fun w hw ↦ by have := c2w w hw; omega) (hpc3.trans (hp.label label_8_at)) hb3
    fun s4 hm4 hpc4 hb4 hk4 ↦ ?_
  have r4 : ∀ r ∈ calleeRegs, r ≠ .X28 → r ≠ .X23 → s4.data.regs.getXReg r = s3.data.regs.getXReg r :=
    fun r hr h h' ↦ keep_reg hm4 (c2k r hr h h')
  have e24_3 : s3.data.regs.X24.toBitVec = BitVec.ofNat 64 256 := by
    rw [show s3.data.regs.X24 = s3.data.regs.getXReg .X24 from rfl, r3 .X24 (by simp [calleeRegs])]
    exact r2_24
  have hite : (Sym.ite (.cmp .ult .W64 (.reg .X9) (.reg .X24)) (.reg .X9) (.reg .X24)).eval
      (fE m0 s3.data) = BitVec.ofNat 64 256 := by
    rw [ite_apply]
    show (if CmpOp.apply .ult .W64 (s3.data.regs.getXReg .X9).toBitVec s3.data.regs.X24.toBitVec = true
      then (s3.data.regs.getXReg .X9).toBitVec else s3.data.regs.X24.toBitVec) = _
    rw [x9v, e24_3]
    exact count_eval (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)
  have hc4 : (SBool.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X9) (.reg .X24)) (.reg .X9) (.reg .X24))
      (.lit 0)).eval (fE m0 s3.data) = false := by
    show CmpOp.apply .eq .W64 ((Sym.ite (.cmp .ult .W64 (.reg .X9) (.reg .X24)) (.reg .X9)
      (.reg .X24)).eval (fE m0 s3.data)) (BitVec.ofNat 64 0) = false
    rw [hite]
    exact eq_false_of_ne (ofNat_ne (by decide) (by decide) (by decide))
  simp only [PcOk] at hpc4
  rw [hc4] at hpc4
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
  have x28v : (s4.data.regs.getXReg .X28).toBitVec = BitVec.ofNat 64 (2 ^ 8) := by
    rw [hm4.regs .X28 _ c2c, hite]
    rfl
  have x23v : (s4.data.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 (16 * np m0) := by
    rw [hm4.regs .X23 _ c223]
    show UnOp.apply (.ubfm 60 59) .W64 (s3.data.regs.getXReg .X23).toBitVec = _
    rw [ubfm_shl _ (by decide) (by decide), r3 .X23 (by simp [calleeRegs]),
      r2 .X23 (by simp [calleeRegs]) (by simp) (by simp) (by simp),
      show s.data.regs.getXReg .X23 = s.data.regs.X23 from rfl, hI.x23]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    show m0.regs.X1.toNat * 2 ^ 4 % 2 ^ 64 = 16 * np m0 % 2 ^ 64
    rw [Nat.mul_comm]
  have w8v : WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 := by
    have a := word_write hm4 (by decide) c2w8
    have e : (Sym.un (.ubfm 60 59) .W64 (.reg .X24)).eval (fE m0 s3.data) = BitVec.ofNat 64 4096 := by
      show UnOp.apply (.ubfm 60 59) .W64 (s3.data.regs.getXReg .X24).toBitVec = _
      rw [ubfm_shl _ (by decide) (by decide), show (s3.data.regs.getXReg .X24) = s3.data.regs.X24
        from rfl, e24_3, shl256 4 (by decide)]
      rfl
    rw [e] at a
    exact a
  have hk4' : ∀ p, ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 16) →
      s4.data.dmem.get? p = s2.data.dmem.get? p := fun p h ↦ (hk4 p h).trans (hk3 p h)
  have hker4 : EWsAt s4.data.dmem (out m0) (KS m0 8).toList :=
    out_keep hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hk4'
      (ker_fill hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hkeep2 hI.ker)
  have hscl4 := scl_keep hn hk4' hscl2
  have e20 : s4.data.regs.X20.toBitVec = sc m0 := by
    rw [show s4.data.regs.X20 = s4.data.regs.getXReg .X20 from rfl,
      r4 .X20 (by simp [calleeRegs]) (by decide) (by decide),
      r3 .X20 (by simp [calleeRegs]), r2 .X20 (by simp [calleeRegs]) (by decide) (by decide) (by decide)]
    exact hI.x20
  have e21 : s4.data.regs.X21.toBitVec = out m0 := by
    rw [show s4.data.regs.X21 = s4.data.regs.getXReg .X21 from rfl,
      r4 .X21 (by simp [calleeRegs]) (by decide) (by decide),
      r3 .X21 (by simp [calleeRegs]), r2 .X21 (by simp [calleeRegs]) (by decide) (by decide) (by decide)]
    exact hI.x21
  -- `b11`, the pairs
  have hpc4' : s4.pc = Host.addrOf (k + b11Offset) := by rw [hpc4, Nat.add_assoc, b10_next]
  have e18 : k + b11Offset + b11.length = k + b12Offset := by rw [Nat.add_assoc, b11_next]
  have e19 : k + b12Offset + b12.length = k + b13Offset := by rw [Nat.add_assoc, b12_next]
  have e20' : k + b13Offset + b13.length = k + b14Offset := by rw [Nat.add_assoc, b13_next]
  refine Eventually.bind (su_loop hpre hn hle hmul (P := .X29) (Q := .X27) (C := .X28)
    (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)
    (hbi hp b11_in_code (by rw [b11]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hbi hp b12_in_code (by rw [b12]; exact List.cons_ne_nil _ _))
    (by rw [e18, e19]; exact hbi hp b13_in_code (by rw [b13]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hp.label label_10_at)
    x18 sm ssp sP sQ sk x19 hd19 x20 ht20 (l := 8) (by decide) (by omega) hpc4' hb4 hker4 e20 e21
    x28v (load_frame w8v) hscl4) fun s5 ⟨hpc5, hb5, hker5, hreg5, hmem5⟩ ↦ ?_
  have hpc5' : s5.pc = Host.addrOf (k + b14Offset) := by
    rw [hpc5, e18, e19, e20']
  -- `b14`: the last level?
  refine mid_step hn hS (hbi hp b14_in_code (by rw [b14]; exact List.cons_ne_nil _ _)) x21 esp
    (fun w hw ↦ by rw [em] at hw; cases hw) hpc5' hb5 fun s6 hm6 hpc6 hb6 hk6 ↦ ?_
  have r6 : ∀ r ∈ calleeRegs, r ≠ .X24 → r ≠ .X25 → r ≠ .X26 → r ≠ .X27 → r ≠ .X28 → r ≠ .X29 →
      r ≠ .X23 → s6.data.regs.getXReg r = s.data.regs.getXReg r :=
    fun r hr h24 h25 h26 h27 h28 h29 h23 ↦ by
      rw [keep_reg hm6 (ek r hr), hreg5 r (callee_of_mem hr) h29 h27 h28, r4 r hr h28 h23, r3 r hr,
        r2 r hr h24 h25 h26]
  have k6 : ∀ r ∈ calleeRegs, r ≠ .X27 → r ≠ .X28 → r ≠ .X29 →
      s6.data.regs.getXReg r = s4.data.regs.getXReg r := fun r hr h27 h28 h29 ↦ by
    rw [keep_reg hm6 (ek r hr), hreg5 r (callee_of_mem hr) h29 h27 h28]
  have e23 : (s5.data.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 (16 * np m0) := by
    rw [hreg5 .X23 rfl (by decide) (by decide) (by decide)]
    exact x23v
  have e26 : (s5.data.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 128 := by
    rw [hreg5 .X26 rfl (by decide) (by decide) (by decide), r4 .X26 (by simp [calleeRegs])
      (by decide) (by decide), r3 .X26 (by simp [calleeRegs])]
    exact r2_26
  have hc6 : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 16)) (.reg .X23)).eval
      (fE m0 s5.data) = decide (9 + 0 = np m0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (s5.data.regs.getXReg .X26).toBitVec
      (BitVec.ofNat 64 16)) (s5.data.regs.getXReg .X23).toBitVec = _
    rw [add_apply, e26, e23, eq_apply]
    exact en_cond (t := 0) h14 (by omega)
  simp only [PcOk] at hpc6
  rw [hc6] at hpc6
  have hd6 : s6.data.dmem = s5.data.dmem := hm6.dmem_eq (fE_wf hS hb5.kept) em
  have hw6 : WordAt s6.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 := by
    rw [hd6]; exact word_out hn (by decide) hmem5 w8v
  have hker6 : EWsAt s6.data.dmem (out m0) (KS m0 9).toList := by
    rw [hd6]; exact hker5
  have g19 : s6.data.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m0) := by
    rw [show s6.data.regs.X19 = s6.data.regs.getXReg .X19 from rfl,
      r6 .X19 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)]
    exact hI.x19
  by_cases hlast : 9 + 0 = np m0
  · rw [decide_eq_true hlast] at hpc6
    simp only [↓reduceIte] at hpc6
    exact .done _ (Or.inl ⟨hpc6.trans (hp.label label_5_at), hb6, g19, by rw [← hlast]; exact hker6⟩)
  · rw [decide_eq_false hlast] at hpc6
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc6
    refine .done _ (Or.inr ⟨by rw [hpc6, Nat.add_assoc, b14_next], hb6, by omega, g19, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, hw6, fun h ↦ absurd h (by decide), hker6⟩)
    · rw [show s6.data.regs.X20 = s6.data.regs.getXReg .X20 from rfl,
        k6 .X20 (by simp [calleeRegs]) (by simp) (by simp) (by simp)]
      exact e20
    · rw [show s6.data.regs.X21 = s6.data.regs.getXReg .X21 from rfl,
        k6 .X21 (by simp [calleeRegs]) (by simp) (by simp) (by simp)]
      exact e21
    · rw [show s6.data.regs.X22 = s6.data.regs.getXReg .X22 from rfl,
        r6 .X22 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp)]
      exact hI.x22
    · rw [show s6.data.regs.X23 = s6.data.regs.getXReg .X23 from rfl,
        k6 .X23 (by simp [calleeRegs]) (by simp) (by simp) (by simp)]
      exact x23v
    · rw [show s6.data.regs.X24 = s6.data.regs.getXReg .X24 from rfl,
        k6 .X24 (by simp [calleeRegs]) (by simp) (by simp) (by simp),
        r4 .X24 (by simp [calleeRegs]) (by simp) (by simp)]
      exact e24_3
    · rw [show s6.data.regs.X25 = s6.data.regs.getXReg .X25 from rfl,
        k6 .X25 (by simp [calleeRegs]) (by simp) (by simp) (by simp),
        r4 .X25 (by simp [calleeRegs]) (by simp) (by simp), r3 .X25 (by simp [calleeRegs])]
      exact r2_25
    · rw [show s6.data.regs.X26 = s6.data.regs.getXReg .X26 from rfl,
        k6 .X26 (by simp [calleeRegs]) (by simp) (by simp) (by simp),
        r4 .X26 (by simp [calleeRegs]) (by simp) (by simp), r3 .X26 (by simp [calleeRegs])]
      exact r2_26

/-- Level 0 to the last level. -/
theorem to_fin (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hle : 2 ^ np m0 ≤ len m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b7Offset)) (hI : L0 m0 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b6Offset) ∧ Fin m0 s'.data) s := by
  refine Eventually.bind (level0 hp hfill hmul hpre hle hpc hI) fun s1 h1 ↦ ?_
  rcases h1 with h | ⟨hpc1, hI1⟩
  · exact .done _ h
  refine Eventually.bind (level1 hp hfill hmul hpre hle hpc1 hI1) fun s2 h2 ↦ ?_
  rcases h2 with h | ⟨hpc2, hI2⟩
  · exact .done _ h
  refine Eventually.bind (level2 hp hfill hmul hpre hle hpc2 hI2) fun s3 h3 ↦ ?_
  rcases h3 with h | ⟨hpc3, hI3⟩
  · exact .done _ h
  refine Eventually.bind (level3 hp hfill hmul hpre hle hpc3 hI3) fun s4 h4 ↦ ?_
  rcases h4 with h | ⟨hpc4, hI4⟩
  · exact .done _ h
  refine Eventually.bind (level4 hp hfill hmul hpre hle hpc4 hI4) fun s5 h5 ↦ ?_
  rcases h5 with h | ⟨hpc5, hI5⟩
  · exact .done _ h
  exact level5 hp hfill hmul hpre hle hpc5 hI5

/-- The returns. -/
def Ret (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ EqKernelScaledPost m0 st.data

/-- **The last level done** (`b6`, the epilogue): `1`, the size, the kernel. -/
theorem finish (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelScaledPre m0)
    (hle : 2 ^ np m0 ≤ len m0) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b6Offset))
    (hF : Fin m0 s.data) : Eventually (step1 Host.exe) (Ret m0) s := by
  have hn := nums hpre
  have hS : StackOk m0 816 := hpre.1
  obtain ⟨-, -, -, -, -, -, x6⟩ := e_exits
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, m6, sp6, h06, h196⟩ := e_facts
  refine mid_step hn hS (hbi hp b6_in_code (by rw [b6]; exact List.cons_ne_nil _ _)) x6 sp6
    (fun w hw ↦ by rw [m6] at hw; cases hw) hpc hF.body fun s1 hm1 hpc1 hb1 _ ↦ ?_
  simp only [PcOk] at hpc1
  have hd1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq (fE_wf hS hF.body.kept) m6
  refine Eventually.mono (epi hp hpre (hpc1.trans (hp.label label_3_at)) hb1)
    fun st ⟨hret, h0, h1, hso, hsv, hdm⟩ ↦ ⟨hret, ?_, hso, hsv⟩
  have hpow : 2 ^ np m0 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hn.np14; omega)
  simp only [hle, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; exact UInt64.toBitVec_inj.mp (hm1.regs .X0 _ h06)
  · rw [h1, show s1.data.regs.X19 = s.data.regs.X19 from keep_reg hm1 h196, ← UInt64.toNat_toBitVec,
      hF.x19, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]
  · rw [hdm, hd1, ← KS_np]; exact hF.ker

/-- **A failure** (`b3`, the epilogue): `0`. -/
theorem fail (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelScaledPre m0)
    (hlt : ¬2 ^ np m0 ≤ len m0) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b3Offset))
    (hb : BK m0 s.data) : Eventually (step1 Host.exe) (Ret m0) s := by
  have hn := nums hpre
  have hS : StackOk m0 816 := hpre.1
  obtain ⟨-, -, -, x3, -, -, -⟩ := e_exits
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, m3, sp3, h03, -, -, -, -,
    -, -, -, -, -, -, -, -⟩ := e_facts
  refine mid_step hn hS (hbi hp b3_in_code (by rw [b3]; exact List.cons_ne_nil _ _)) x3 sp3
    (fun w hw ↦ by rw [m3] at hw; cases hw) hpc hb fun s1 hm1 hpc1 hb1 _ ↦ ?_
  simp only [PcOk] at hpc1
  refine Eventually.mono (epi hp hpre (by rw [hpc1, Nat.add_assoc, b3_next]) hb1)
    fun st ⟨hret, h0, _, hso, hsv, _⟩ ↦ ⟨hret, ?_, hso, hsv⟩
  simp only [hlt, ↓reduceIte]
  rw [h0]; exact UInt64.toBitVec_inj.mp (hm1.regs .X0 _ h03)


/-- **`eq_kernel_scaled` returns the model's kernel.** -/
theorem eqKernelScaled_spec (hp : Placed code k)
    (hek : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.FieldEqKernelScaled.entryLabel) EqKernelScaledPre
      EqKernelScaledPost := by
  intro m0 hpre
  have hn := nums hpre
  have hS : StackOk m0 816 := hpre.1
  have h14 := hn.np14
  have hpl : plain m0 ≤ np m0 := Nat.min_le_left _ _
  have hp8 : plain m0 ≤ 8 := Nat.min_le_right _ _
  have := m0.regs.SP.toNat_lt
  rw [show Labels.label NativeRustcVmArm.Vm.FieldEqKernelScaled.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label entry_at]
  obtain ⟨x0, x1, x2, -, -, x5, -⟩ := e_exits
  obtain ⟨wsl, wmem, sp0, r01, r00, r02, r03, _, r020, r021, r022, r023, r024, r025,
    m1, sp1, k1, m2, sp2, r219, r21, k2, -, -, -, -, -, -, -, -, m5, sp5, k5, -, -, -, -⟩ := e_facts
  obtain ⟨hwf, hm⟩ := entry_match (S := 816) (F := 112) hS (by decide) (by decide)
  refine exec_then (hbi hp b0_in_code (by rw [b0]; exact List.cons_ne_nil _ _)) x0 hwf hm
    fun s1 hm1 hpc1 ↦ ?_
  -- the body after the prologue
  have hb1 : BK m0 s1.data := by
    refine ⟨?_, slotsAt_of_writes hm1 wsl, fun p hp' ↦ ?_, hm1.kept hwf⟩
    · rw [hm1.sp, sp0]; show fb m0 + BitVec.ofInt 64 0 = _; simp
    · refine frame_keep (m0 := m0) (st := m0) hm1 hwf (lo := 16) (hi := 112) wmem fun h ↦ hp' ?_
      exact frame_out hn ⟨by omega, h.2⟩
  have g1 : ∀ r v, (after b0 entS).reg r = some v →
      (s1.data.regs.getXReg r).toBitVec = v.eval (fE m0 m0) := fun r v h ↦ hm1.regs r v h
  have e1 : s1.data.regs.X1.toBitVec = BitVec.ofNat 64 (plain m0) :=
    (g1 .X1 _ r01).trans (min8_eval _ rfl)
  have e1n : s1.data.regs.X1.toNat = plain m0 := by
    rw [← UInt64.toNat_toBitVec, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e0 : s1.data.regs.X0 = m0.regs.X0 := keep_reg hm1 r00
  have e2 : s1.data.regs.X2 = m0.regs.X2 := keep_reg hm1 r02
  have e3 : s1.data.regs.X3 = m0.regs.X3 := keep_reg hm1 r03
  have eN : np m0 = m0.regs.X1.toNat := rfl
  have eL : len m0 = m0.regs.X3.toNat := rfl
  have eP : (pt m0).toNat = m0.regs.X0.toBitVec.toNat := rfl
  have eO : (out m0).toNat = m0.regs.X2.toBitVec.toNat := rfl
  have eK : eqKernelStack = 704 := rfl
  have hsp816 := hn.sp
  have hpre1 : EqKernelPre s1.data := by
    have hst : (stackBelow s1.data eqKernelStack).toNat = m0.regs.SP.toNat - 816 := by
      unfold stackBelow
      rw [hb1.sp, show eqKernelStack = 704 from rfl, toNat_sub_ofNat (by have := hn.fbv; omega),
        hn.fbv]
      omega
    obtain ⟨-, -, ⟨⟨hPm, hPw⟩, -⟩, ⟨⟨hOm, hOw⟩, -⟩, -⟩ := hpre
    have hpw := hn.pw; have hps := hn.ps; have hos := hn.os; have hpo := hn.po
    refine ⟨stackOk_fb hS hb1 (by decide), by rw [e1n]; omega, ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [e0, e1n]; exact fun i hi ↦ hb1.kept _ (hPm i (by omega))
    · rw [e0, e1n]; unfold NoWrap; show (pt m0).toNat + 16 * plain m0 ≤ _; omega
    · unfold OffStack Apart; rw [e0, e1n, hst]; show _ ∨ _; omega
    · rw [e2, e3]; exact fun i hi ↦ hb1.kept _ (hOm i hi)
    · rw [e2, e3]; exact hOw
    · unfold OffStack Apart; rw [e2, e3, hst]; show _ ∨ _; omega
    · unfold Apart; rw [e0, e1n, e2, e3]; show _ ∨ _; omega
  refine call_then hpc1 hek hpre1 fun s2 hpc2 hq ↦ ?_
  obtain ⟨hres, hch, hsv⟩ := hq
  -- the body after `eq_kernel`
  have hst1 : (stackBelow s1.data eqKernelStack).toNat = m0.regs.SP.toNat - 816 := by
    unfold stackBelow
    rw [hb1.sp, show eqKernelStack = 704 from rfl, toNat_sub_ofNat (by have := hn.fbv; omega),
      hn.fbv]
    omega
  have hk2 : ∀ p, ¬InRange (out m0) (16 * len m0) p →
      ¬(m0.regs.SP.toNat - 816 ≤ p.toNat ∧ p.toNat < (fb m0).toNat) →
      s2.data.dmem.get? p = s1.data.dmem.get? p := fun p h1 h2 ↦ hch p fun h ↦ by
    rcases h with h | h
    · rw [e2, e3] at h; exact h1 h
    · have hsw : (stackBelow s1.data eqKernelStack).toNat + eqKernelStack ≤ 2 ^ 64 := by
        rw [hst1, show eqKernelStack = 704 from rfl]; have := hn.sp; omega
      rw [Sym.inRange_iff hsw, hst1, show eqKernelStack = 704 from rfl] at h
      exact h2 ⟨h.1, by have := hn.fbv; omega⟩
  have hb2 : BK m0 s2.data :=
    hb1.step (hsv.2.1) (fun j hj1 hj2 ↦ hk2 _ (frame_not hn (by omega)).1
      (by rw [fb_toNat_add hn (by omega)]; omega))
      (fun p hp' ↦ hk2 p (fun h ↦ hp' (Or.inl h)) fun h ↦ hp' (out_stack hn h.1 (by
        have := hn.fbv; have := hn.sp; omega))) hsv.2.2
  have k2r : ∀ r, calleeSaved r = true → s2.data.regs.getXReg r = s1.data.regs.getXReg r :=
    fun r hr ↦ hsv.1 r hr
  have hpc2' : s2.pc = Host.addrOf (k + b1Offset) := by rw [hpc2, Nat.add_assoc, b0_next]
  have hslice : slice s1.data s1.data.regs.X0 s1.data.regs.X1 = ((pts m0).take (plain m0)).toArray := by
    rw [slice_take hn hb1 (by rw [e0]) (by rw [e1n]; exact hpl), e1n]
  -- `b1`: `eq_kernel` failed?
  refine mid_step hn hS (hbi hp b1_in_code (by rw [b1]; exact List.cons_ne_nil _ _)) x1 sp1
    (fun w hw ↦ by rw [m1] at hw; cases hw) hpc2' hb2 fun s3 hm3 hpc3 hb3 _ ↦ ?_
  have k3 : ∀ r ∈ allXRegs, s3.data.regs.getXReg r = s2.data.regs.getXReg r :=
    fun r hr ↦ keep_reg hm3 (k1 r hr)
  have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq (fE_wf hS hb2.kept) m1
  simp only [PcOk] at hpc3
  rw [e3] at hres
  by_cases hax : s2.data.regs.X0 = 1
  swap
  · have hc : (SBool.not (.cmp .eq .W64 (.reg .X0) (.lit 1))).eval (fE m0 s2.data) = true := by
      show (!CmpOp.apply .eq .W64 (s2.data.regs.getXReg .X0).toBitVec (BitVec.ofNat 64 1)) = true
      rw [eq_apply]
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
      exact fun h ↦ hax (UInt64.toBitVec_inj.mp h)
    rw [hc] at hpc3
    simp only [↓reduceIte] at hpc3
    refine fail hp hpre (fun h ↦ hax ?_) (hpc3.trans (hp.label label_2_at)) hb3
    have : 2 ^ plain m0 ≤ len m0 := le_trans (Nat.pow_le_pow_right (by decide) hpl) h
    rw [e1n] at hres
    simp only [this, ↓reduceIte] at hres
    exact hres.1
  have hle0 : 2 ^ plain m0 ≤ len m0 := by
    by_contra h
    rw [e1n] at hres
    simp only [h, ↓reduceIte] at hres
    rw [hres] at hax
    exact absurd hax (by decide)
  rw [e1n] at hres
  simp only [hle0, ↓reduceIte] at hres
  obtain ⟨-, hx1, hker⟩ := hres
  rw [hslice] at hker
  have hc3 : (SBool.not (.cmp .eq .W64 (.reg .X0) (.lit 1))).eval (fE m0 s2.data) = false := by
    show (!CmpOp.apply .eq .W64 (s2.data.regs.getXReg .X0).toBitVec (BitVec.ofNat 64 1)) = false
    rw [eq_apply, show s2.data.regs.getXReg .X0 = s2.data.regs.X0 from rfl, hax]
    rfl
  rw [hc3] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  -- `b2`: `|out| < 2^|point|`?
  have e23 : (s3.data.regs.getXReg .X23).toBitVec = m0.regs.X1.toBitVec := by
    rw [k3 .X23 (by simp [allXRegs]), k2r .X23 rfl]
    exact (g1 .X23 _ r023)
  have e22 : (s3.data.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 (len m0) := by
    rw [k3 .X22 (by simp [allXRegs]), k2r .X22 rfl, g1 .X22 _ r022]
    apply BitVec.eq_of_toNat_eq; simp; rfl
  have hpow : 2 ^ np m0 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hlsl : (Sym.bin .lslv .W64 (.lit 1) (.reg .X23)).eval (fE m0 s3.data) =
      BitVec.ofNat 64 (2 ^ np m0) := by
    show BinOp.apply .lslv .W64 (BitVec.ofNat 64 1) (s3.data.regs.getXReg .X23).toBitVec = _
    rw [e23, lslv_one _ (by show np m0 < 64; omega)]
    rfl
  refine mid_step hn hS (hbi hp b2_in_code (by rw [b2]; exact List.cons_ne_nil _ _)) x2 sp2
    (fun w hw ↦ by rw [m2] at hw; cases hw) (by rw [hpc3, Nat.add_assoc, b1_next]) hb3
    fun s4 hm4 hpc4 hb4 _ ↦ ?_
  have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq (fE_wf hS hb3.kept) m2
  simp only [PcOk] at hpc4
  have hc4 : (SBool.not (.cmp .ult .W64 (.reg .X22) (.bin .lslv .W64 (.lit 1) (.reg .X23)))).eval
      (fE m0 s3.data) = decide (2 ^ np m0 ≤ len m0) := by
    show (!CmpOp.apply .ult .W64 (s3.data.regs.getXReg .X22).toBitVec
      ((Sym.bin .lslv .W64 (.lit 1) (.reg .X23)).eval (fE m0 s3.data))) = _
    rw [hlsl, e22]
    simp only [CmpOp.apply, low_W64, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt (show len m0 < 2 ^ 64 from m0.regs.X3.toNat_lt)]
    by_cases h : 2 ^ np m0 ≤ len m0
    · rw [decide_eq_false (by omega), decide_eq_true h]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false h]; rfl
  rw [hc4] at hpc4
  by_cases hle : 2 ^ np m0 ≤ len m0
  swap
  · rw [decide_eq_false hle] at hpc4
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
    exact fail hp hpre hle (by rw [hpc4, Nat.add_assoc, b2_next]) hb4
  rw [decide_eq_true hle] at hpc4
  simp only [↓reduceIte] at hpc4
  have e19 : s4.data.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m0) := by
    rw [show s4.data.regs.X19 = s4.data.regs.getXReg .X19 from rfl, hm4.regs .X19 _ r219, hlsl]
  have k4 : ∀ r ∈ calleeRegs, r ≠ .X19 → s4.data.regs.getXReg r = s2.data.regs.getXReg r :=
    fun r hr h ↦ (keep_reg hm4 (k2 r hr h)).trans (k3 r (by revert hr; cases r <;> simp [calleeRegs,
      allXRegs]))
  -- `b5`: `|point| ≤ 8`?
  refine mid_step hn hS (hbi hp b5_in_code (by rw [b5]; exact List.cons_ne_nil _ _)) x5 sp5
    (fun w hw ↦ by rw [m5] at hw; cases hw) (hpc4.trans (hp.label label_4_at)) hb4
    fun s5 hm5 hpc5 hb5 _ ↦ ?_
  have hd5 : s5.data.dmem = s4.data.dmem := hm5.dmem_eq (fE_wf hS hb4.kept) m5
  have k5' : ∀ r ∈ allXRegs, s5.data.regs.getXReg r = s4.data.regs.getXReg r :=
    fun r hr ↦ keep_reg hm5 (k5 r hr)
  have hker5 : EWsAt s5.data.dmem (out m0) (KS m0 (plain m0)).toList := by
    rw [hd5, hd4, hd3, KS_plain]
    rw [e2] at hker
    exact hker
  simp only [PcOk] at hpc5
  have hc5 : (SBool.not (.cmp .ult .W64 (.reg .X23) (.lit 9))).eval (fE m0 s4.data) =
      decide (9 ≤ np m0) := by
    show (!CmpOp.apply .ult .W64 (s4.data.regs.getXReg .X23).toBitVec (BitVec.ofNat 64 9)) = _
    rw [k4 .X23 (by simp [calleeRegs]) (by simp), k2r .X23 rfl, g1 .X23 _ r023]
    simp only [CmpOp.apply, low_W64, BitVec.ult_eq_decide]
    show (!decide (np m0 < 9 % 2 ^ 64)) = _
    by_cases h : 9 ≤ np m0
    · rw [decide_eq_false (by omega), decide_eq_true h]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false h]; rfl
  rw [hc5] at hpc5
  have r5 : ∀ r ∈ calleeRegs, r ≠ .X19 → s5.data.regs.getXReg r = s1.data.regs.getXReg r :=
    fun r hr h ↦ by
      rw [k5' r (by revert hr; cases r <;> simp [calleeRegs, allXRegs]), k4 r hr h,
        k2r r (callee_of_mem hr)]
  have e519 : s5.data.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m0) := by
    rw [show s5.data.regs.X19 = s5.data.regs.getXReg .X19 from rfl, k5' .X19 (by simp [allXRegs])]
    exact e19
  by_cases h9 : 9 ≤ np m0
  · rw [decide_eq_true h9] at hpc5
    simp only [↓reduceIte] at hpc5
    have hp8' : plain m0 = 8 := Nat.min_eq_right (by omega)
    refine Eventually.bind (to_fin hp hfill hmul hpre hle (hpc5.trans (hp.label label_6_at)) ⟨hb5,
      by omega, ?_, e519, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hp8']; exact hker5⟩)
      fun st ⟨hpc', hF⟩ ↦ finish hp hpre hle hpc' hF
    · rw [show s5.data.regs.X1 = s5.data.regs.getXReg .X1 from rfl, k5' .X1 (by simp [allXRegs]),
        keep_reg hm4 r21, k3 .X1 (by simp [allXRegs])]
      apply BitVec.eq_of_toNat_eq
      rw [show (s2.data.regs.getXReg .X1).toBitVec.toNat = s2.data.regs.X1.toNat from rfl, hx1, hp8']
      rfl
    · rw [show s5.data.regs.X20 = s5.data.regs.getXReg .X20 from rfl,
        r5 .X20 (by simp [calleeRegs]) (by simp), g1 .X20 _ r020]
      rfl
    · rw [show s5.data.regs.X21 = s5.data.regs.getXReg .X21 from rfl,
        r5 .X21 (by simp [calleeRegs]) (by simp), g1 .X21 _ r021]
      rfl
    · rw [show s5.data.regs.X22 = s5.data.regs.getXReg .X22 from rfl,
        r5 .X22 (by simp [calleeRegs]) (by simp)]
      exact UInt64.toBitVec_inj.mp (hm1.regs .X22 _ r022)
    · rw [show s5.data.regs.X23 = s5.data.regs.getXReg .X23 from rfl,
        r5 .X23 (by simp [calleeRegs]) (by simp)]
      exact UInt64.toBitVec_inj.mp (hm1.regs .X23 _ r023)
    · rw [show s5.data.regs.X24 = s5.data.regs.getXReg .X24 from rfl,
        r5 .X24 (by simp [calleeRegs]) (by simp), g1 .X24 _ r024]
      rfl
    · rw [show s5.data.regs.X25 = s5.data.regs.getXReg .X25 from rfl,
        r5 .X25 (by simp [calleeRegs]) (by simp), g1 .X25 _ r025, min8_eval _ rfl, hp8']
  · rw [decide_eq_false h9] at hpc5
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc5
    have hpn : plain m0 = np m0 := Nat.min_eq_left (by omega)
    exact finish hp hpre hle (by rw [hpc5, Nat.add_assoc, b5_next])
      ⟨hb5, e519, by rw [← hpn]; exact hker5⟩

end

end

end NativeRustcVmArm.Field.EqKernelScaled
