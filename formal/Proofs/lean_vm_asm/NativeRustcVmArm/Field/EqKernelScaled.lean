module

public import NativeRustcVmArm.Field.EqKernelScaled.Levels
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public meta import NativeRustcVmArm.Field.EqKernelScaled.Levels

/-! The exact callable ARM `eq_kernel_scaled` specification for the 8192-entry specialization. -/

namespace NativeRustcVmArm.Field.EqKernelScaled

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.FieldEqKernelScaled
open NativeRustcVm (EWsAt ewsOf)

public section

variable [Host] {k : Nat}

private abbrev Goal (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ EqKernelScaledPost m s.data

private theorem atBlock (hp : Placed code k) {d : List Directive} {i : Nat}
    (hin : d.IsInfixAt code i) (hne : d ≠ []) : d.IsInfixAt Host.prog (k + i) :=
  hin.trans hp.1 hne

omit [Host] in
private theorem pointLen (m : MachineData) : m.regs.X1.toBitVec = BitVec.ofNat 64 (np m) := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt m.regs.X1.toNat_lt]

private theorem min8_eval (m : MachineData) :
    (Sym.ite (.cmp .ult .W64 (.reg .X1) (.lit 8)) (.reg .X1) (.lit 8)).eval (fE m m) =
      BitVec.ofNat 64 (plain m) := by
  show (if CmpOp.apply .ult .W64 m.regs.X1.toBitVec 8#64 then m.regs.X1.toBitVec else 8#64) = _
  rw [pointLen]
  have h := m.regs.X1.toNat_lt
  simp only [CmpOp.apply, low_W64, BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  change (if decide (np m < 8) = true then BitVec.ofNat 64 (np m) else 8#64) = _
  by_cases hn : np m < 8
  · simp only [decide_eq_true hn, ↓reduceIte, show plain m = np m from Nat.min_eq_left (by omega)]
  · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte,
      show plain m = 8 from Nat.min_eq_right (by omega)]

omit [Host] in
private theorem ewsOf_take_eq {d : DataMem} {a : BitVec 64} {t n : Nat} (h : t ≤ n) :
    ewsOf d a t = (ewsOf d a n).take t := by
  unfold ewsOf
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

omit [Host] in
private theorem slice_take {m st : MachineData} (hn : Nums m) (hb : BK m st) {a n : UInt64}
    (ha : a.toBitVec = pt m) (hle : n.toNat ≤ np m) :
    slice st a n = ((pts m).take n.toNat).toArray := by
  unfold slice
  rw [ha, NativeRustcVm.ewsOf_congr (d := m.dmem) (d' := st.dmem) (a := pt m) (n := n.toNat)
    (fun i hi ↦ hb.same _ (pt_not_out hn (by omega))), ewsOf_take_eq hle]

private theorem sizeSym_eval (m st : MachineData) (h : np m ≤ 13)
    (h0 : st.regs.X0 = 1) (h23 : st.regs.X23.toBitVec = m.regs.X1.toBitVec) :
    (Sym.bin .lslv .W64 (.reg .X0) (.reg .X23)).eval (fE m st) = BitVec.ofNat 64 (2 ^ np m) := by
  show BinOp.apply .lslv .W64 st.regs.X0.toBitVec st.regs.X23.toBitVec = _
  rw [h0, h23, pointLen]
  have tab : ∀ i : Fin 14, BinOp.apply .lslv .W64 1#64 (BitVec.ofNat 64 i.val) =
      BitVec.ofNat 64 (2 ^ i.val) := by native_decide
  exact tab ⟨np m, by omega⟩

omit [Host] in
private theorem slotted : ∀ r ∈ savedRegs, (slots.find? (·.2 == r)).isSome = true := by native_decide

/-- The epilogue, shared by the direct eight-coordinate path and the scaled paths. -/
private theorem epi (hp : Placed code k) {m : MachineData} (hpre : EqKernelScaledPre m)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b40Offset)) (hb : BK m s.data)
    (h0 : s.data.regs.X0 = 1) (hs : s.data.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m))
    (hker : EWsAt s.data.dmem (out m) (KS m (np m)).toList) :
    Eventually (step1 Host.exe) (Goal m) s := by
  have hS : StackOk m 848 := hpre.1
  have hwf := fE_wf hS hb.kept
  have hm := fE_match hS hb
  have hex : exec b40 midS = some (after b40 midS, .ret) := by native_decide
  have hres : restores slots 128 (after b40 midS) = true := by native_decide
  have hmem : (after b40 midS).mem = [] := by native_decide
  have hr0 : (after b40 midS).reg .X0 = some (.reg .X0) := by native_decide
  have hr1 : (after b40 midS).reg .X1 = some (.reg .X19) := by native_decide
  refine exec_at (atBlock hp b40_in_code (by native_decide)) hex hwf hpc hm fun st hm' hpc' ↦ ?_
  simp only [restores, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hres
  obtain ⟨hr, hsp⟩ := hres
  have hd := hm'.dmem_eq hwf hmem
  have hreg : ∀ r ∈ savedRegs, st.data.regs.getXReg r = m.regs.getXReg r := by
    intro r hrs
    have h := hm'.regs r _ (hr r hrs)
    have he := slotted r hrs
    cases hf : slots.find? (·.2 == r) with
    | none => rw [hf] at he; cases he
    | some p =>
      obtain ⟨hp', rfl⟩ := find?_mem hf
      rw [hf] at h
      apply UInt64.toBitVec_inj.mp
      rw [h]
      exact slot_load (r := 0) (env := fE m s.data) hb.frame hp'
  have h30 : st.data.regs.X30 = m.regs.X30 := hreg .X30 (by simp [savedRegs])
  have hpow : 2 ^ np m < 2 ^ 64 := Nat.pow_lt_pow_right (by native_decide) (by have := (nums hpre).np13; omega)
  refine .done _ ⟨?_, ⟨?_, ?_, ?_⟩, fun p hp' ↦ by rw [hd]; exact hb.same p hp',
    ⟨fun r hc ↦ hreg r (mem_savedRegs hc), ?_, fun p h ↦ by rw [hd]; exact hb.kept p h⟩⟩
  · simp only [PcOk] at hpc'
    rw [hpc']; simp only [retOf, h30]
  · exact (UInt64.toBitVec_inj.mp (hm'.regs .X0 _ hr0)).trans h0
  · rw [← UInt64.toNat_toBitVec, show st.data.regs.X1 = st.data.regs.getXReg .X1 from rfl,
      hm'.regs .X1 _ hr1]
    change s.data.regs.X19.toBitVec.toNat = _
    rw [hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]
  · rw [hd, ← KS_np]; exact hker
  · apply UInt64.toBitVec_inj.mp
    rw [hm'.sp, hsp]
    show fb m + BitVec.ofInt 64 ((128 : Nat) : Int) = _
    rw [ofInt_eq_ofNat]
    exact BitVec.sub_add_cancel _ _

private theorem success (hp : Placed code k) {m : MachineData} (hpre : EqKernelScaledPre m)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b10Offset)) (hb : BK m s.data)
    (hs : s.data.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m))
    (hker : EWsAt s.data.dmem (out m) (KS m (np m)).toList) :
    Eventually (step1 Host.exe) (Goal m) s := by
  have hc : Block midS (.jump label_28) (fun S ↦ Straight S [(.X0, .lit 1)] [])
      (Host.addrOf (k + b10Offset)) (Host.addrOf (k + b11Offset)) :=
    placedBlock hp b10_in_code (by native_decide) rfl rfl (by native_decide)
  exact hc.straight hpre.1 hpc hb trivial fun st hpc' hb' hd hx hk ↦
    epi hp hpre (hpc'.trans (hp.label label_28_at)) hb' (UInt64.toBitVec_inj.mp (hx .X0 (.lit 1) (by simp)))
      ((congrArg UInt64.toBitVec (hk .X19 (by simp [calleeRegs]) (by simp))).trans hs) (by rwa [hd])

private theorem code8 (hp : Placed code k) : LevelCode true false 8
    (Host.addrOf (k + b4Offset)) (Host.addrOf (k + b9Offset)) := by
  refine ⟨⟨Host.addrOf (k + b5Offset), Host.addrOf (k + b6Offset), Host.addrOf (k + b7Offset), label_6,
    placedBlock hp b4_in_code (by native_decide) rfl rfl (by native_decide),
    placedBlock hp b5_in_code (by native_decide) rfl rfl (by native_decide),
    placedBlock hp b6_in_code (by native_decide) rfl rfl (by native_decide), ?_⟩⟩
  refine ⟨b7, b8, k + b7Offset, label_5, after b7 (hdS (lowReg false)),
    after b8 (tlS (lowReg false) (highReg false)), atBlock hp b7_in_code (by native_decide), ?_, rfl,
    hp.label label_5_at, ?_, by native_decide, by native_decide, by native_decide, by native_decide⟩
  · rw [Nat.add_assoc, b7_next]; exact atBlock hp b8_in_code (by native_decide)
  · rfl

private theorem code9 (hp : Placed code k) : LevelCode false false 9
    (Host.addrOf (k + b12Offset)) (Host.addrOf (k + b17Offset)) := by
  refine ⟨⟨Host.addrOf (k + b13Offset), Host.addrOf (k + b14Offset), Host.addrOf (k + b15Offset), label_12,
    placedBlock hp b12_in_code (by native_decide) rfl rfl (by native_decide),
    placedBlock hp b13_in_code (by native_decide) rfl rfl (by native_decide),
    placedBlock hp b14_in_code (by native_decide) rfl rfl (by native_decide), ?_⟩⟩
  refine ⟨b15, b16, k + b15Offset, label_11, after b15 (hdS (lowReg false)),
    after b16 (tlS (lowReg false) (highReg false)), atBlock hp b15_in_code (by native_decide), ?_, rfl,
    hp.label label_11_at, ?_, by native_decide, by native_decide, by native_decide, by native_decide⟩
  · rw [Nat.add_assoc, b15_next]; exact atBlock hp b16_in_code (by native_decide)
  · rfl

private theorem code10 (hp : Placed code k) : LevelCode false false 10
    (Host.addrOf (k + b19Offset)) (Host.addrOf (k + b24Offset)) := by
  refine ⟨⟨Host.addrOf (k + b20Offset), Host.addrOf (k + b21Offset), Host.addrOf (k + b22Offset), label_17,
    placedBlock hp b19_in_code (by native_decide) rfl rfl (by native_decide),
    placedBlock hp b20_in_code (by native_decide) rfl rfl (by native_decide),
    placedBlock hp b21_in_code (by native_decide) rfl rfl (by native_decide), ?_⟩⟩
  refine ⟨b22, b23, k + b22Offset, label_16, after b22 (hdS (lowReg false)),
    after b23 (tlS (lowReg false) (highReg false)), atBlock hp b22_in_code (by native_decide), ?_, rfl,
    hp.label label_16_at, ?_, by native_decide, by native_decide, by native_decide, by native_decide⟩
  · rw [Nat.add_assoc, b22_next]; exact atBlock hp b23_in_code (by native_decide)
  · rfl

private theorem code11 (hp : Placed code k) : LevelCode false false 11
    (Host.addrOf (k + b26Offset)) (Host.addrOf (k + b31Offset)) := by
  refine ⟨⟨Host.addrOf (k + b27Offset), Host.addrOf (k + b28Offset), Host.addrOf (k + b29Offset), label_22,
    placedBlock hp b26_in_code (by native_decide) rfl rfl (by native_decide),
    placedBlock hp b27_in_code (by native_decide) rfl rfl (by native_decide),
    placedBlock hp b28_in_code (by native_decide) rfl rfl (by native_decide), ?_⟩⟩
  refine ⟨b29, b30, k + b29Offset, label_21, after b29 (hdS (lowReg false)),
    after b30 (tlS (lowReg false) (highReg false)), atBlock hp b29_in_code (by native_decide), ?_, rfl,
    hp.label label_21_at, ?_, by native_decide, by native_decide, by native_decide, by native_decide⟩
  · rw [Nat.add_assoc, b29_next]; exact atBlock hp b30_in_code (by native_decide)
  · rfl

private theorem code12 (hp : Placed code k) : LevelCode false true 12
    (Host.addrOf (k + b33Offset)) (Host.addrOf (k + b38Offset)) := by
  refine ⟨⟨Host.addrOf (k + b34Offset), Host.addrOf (k + b35Offset), Host.addrOf (k + b36Offset), label_7,
    placedBlock hp b33_in_code (by native_decide) rfl rfl (by native_decide),
    placedBlock hp b34_in_code (by native_decide) rfl rfl (by native_decide),
    placedBlock hp b35_in_code (by native_decide) rfl rfl (by native_decide), ?_⟩⟩
  refine ⟨b36, b37, k + b36Offset, label_26, after b36 (hdS (lowReg true)),
    after b37 (tlS (lowReg true) (highReg true)), atBlock hp b36_in_code (by native_decide), ?_, rfl,
    hp.label label_26_at, ?_, by native_decide, by native_decide, by native_decide, by native_decide⟩
  · rw [Nat.add_assoc, b36_next]; exact atBlock hp b37_in_code (by native_decide)
  · rfl

/-- The five unrolled levels stop at the exact end of the point. -/
private theorem allLevels (hp : Placed code k) {m : MachineData} (hpre : EqKernelScaledPre m)
    (hfill : FillSpec) (hmul : MulSpec) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b3Offset))
    (hl : 8 < np m) (hF : First m s.data) (hker : EWsAt s.data.dmem (out m) (KS m 8).toList) :
    Eventually (step1 Host.exe) (Goal m) s := by
  have hn := (nums hpre).np13
  have hfill8 : FirstFill (Host.addrOf (k + b3Offset)) (Host.addrOf (k + b4Offset)) :=
    placedBlock hp b3_in_code (by native_decide) rfl rfl (by native_decide)
  have hcheck9 : NextCode true 9 label_8 (Host.addrOf (k + b9Offset)) (Host.addrOf (k + b10Offset)) :=
    placedBlock hp b9_in_code (by native_decide) rfl rfl (by native_decide)
  have hnext (l : Nat) (h : l = np m) (st : MachineState)
      (pc : st.pc = Host.addrOf (k + b10Offset)) (hb : BK m st.data)
      (hs : st.data.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m))
      (hk : EWsAt st.data.dmem (out m) (KS m l).toList) : Eventually (step1 Host.exe) (Goal m) st := by
    exact success hp hpre pc hb hs (by rwa [h] at hk)
  refine first_level hfill8 (code8 hp) hpre hfill hmul hl hpc hF hker fun st p b hk ↦ ?_
  refine next_level hcheck9 hpre (by native_decide) (by omega) p b hk fun st p b hk ↦ ?_
  by_cases h : 9 = np m
  · exact hnext 9 h st (by simpa [h] using p) b.body b.size hk
  · have p9 : st.pc = Host.addrOf (k + b11Offset) := (by simpa [h] using p : st.pc = Labels.label label_8).trans
      (hp.label label_8_at)
    have f9 : LaterFill 9 (Host.addrOf (k + b11Offset)) (Host.addrOf (k + b12Offset)) :=
      placedBlock hp b11_in_code (by native_decide) rfl rfl (by native_decide)
    refine later_level f9 (code9 hp) hpre hfill hmul (by native_decide) (by omega) p9 b hk fun st p _ _ b hk ↦ ?_
    have c10 : NextCode false 10 label_7 (Host.addrOf (k + b17Offset)) (Host.addrOf (k + b18Offset)) :=
      placedBlock hp b17_in_code (by native_decide) rfl rfl (by native_decide)
    refine next_level c10 hpre (by native_decide) (by omega) p (b rfl) hk fun st p b hk ↦ ?_
    by_cases h : 10 = np m
    · exact hnext 10 h st ((by simpa [h] using p : st.pc = Labels.label label_7).trans
        (hp.label label_7_at)) b.body b.size hk
    · have p10 : st.pc = Host.addrOf (k + b18Offset) := by simpa [h] using p
      have f10 : LaterFill 10 (Host.addrOf (k + b18Offset)) (Host.addrOf (k + b19Offset)) :=
        placedBlock hp b18_in_code (by native_decide) rfl rfl (by native_decide)
      refine later_level f10 (code10 hp) hpre hfill hmul (by native_decide) (by omega) p10 b hk fun st p _ _ b hk ↦ ?_
      have c11 : NextCode false 11 label_7 (Host.addrOf (k + b24Offset)) (Host.addrOf (k + b25Offset)) :=
        placedBlock hp b24_in_code (by native_decide) rfl rfl (by native_decide)
      refine next_level c11 hpre (by native_decide) (by omega) p (b rfl) hk fun st p b hk ↦ ?_
      by_cases h : 11 = np m
      · exact hnext 11 h st ((by simpa [h] using p : st.pc = Labels.label label_7).trans
          (hp.label label_7_at)) b.body b.size hk
      · have p11 : st.pc = Host.addrOf (k + b25Offset) := by simpa [h] using p
        have f11 : LaterFill 11 (Host.addrOf (k + b25Offset)) (Host.addrOf (k + b26Offset)) :=
          placedBlock hp b25_in_code (by native_decide) rfl rfl (by native_decide)
        refine later_level f11 (code11 hp) hpre hfill hmul (by native_decide) (by omega) p11 b hk fun st p _ _ b hk ↦ ?_
        have c12 : NextCode false 12 label_7 (Host.addrOf (k + b31Offset)) (Host.addrOf (k + b32Offset)) :=
          placedBlock hp b31_in_code (by native_decide) rfl rfl (by native_decide)
        refine next_level c12 hpre (by native_decide) (by omega) p (b rfl) hk fun st p b hk ↦ ?_
        by_cases h : 12 = np m
        · exact hnext 12 h st ((by simpa [h] using p : st.pc = Labels.label label_7).trans
            (hp.label label_7_at)) b.body b.size hk
        · have p12 : st.pc = Host.addrOf (k + b32Offset) := by simpa [h] using p
          have f12 : LaterFill 12 (Host.addrOf (k + b32Offset)) (Host.addrOf (k + b33Offset)) :=
            placedBlock hp b32_in_code (by native_decide) rfl rfl (by native_decide)
          refine later_level f12 (code12 hp) hpre hfill hmul (by native_decide) (by omega) p12 b hk fun st p b hs _ hk ↦ ?_
          have j : Block midS (.jump label_7) (fun S ↦ Straight S [] [])
              (Host.addrOf (k + b38Offset)) (Host.addrOf (k + b39Offset)) :=
            placedBlock hp b38_in_code (by native_decide) rfl rfl (by native_decide)
          exact j.straight hpre.1 p b trivial fun st p b hd _ hr ↦
            hnext 13 (by omega) st (p.trans (hp.label label_7_at)) b
              ((congrArg UInt64.toBitVec (hr .X19 (by simp [calleeRegs]) (by simp))).trans hs) (by rwa [hd])

private abbrev entryRegs : List (XReg × Sym) :=
  [(.X0, .reg .X0), (.X1, .ite (.cmp .ult .W64 (.reg .X1) (.lit 8)) (.reg .X1) (.lit 8)),
    (.X2, .reg .X2), (.X3, .lit 8192), (.X20, .reg .X3), (.X21, .reg .X2), (.X22, .reg .X0),
    (.X23, .reg .X1), (.X24, .ite (.cmp .ult .W64 (.reg .X1) (.lit 8)) (.reg .X1) (.lit 8))]

omit [Host] in
private theorem entryFacts :
    (∀ p ∈ slots, p.1 + 8 ≤ 128 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entS).mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 128) ∧
    (after b0 entS).sp = .ptr 0 0 ∧ RegsAre (after b0 entS) entryRegs := by native_decide

/-- The placed ARM leaf returns exactly the model's scaled equality kernel. -/
theorem eqKernelScaled_spec (hp : Placed code k)
    (hek : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hfill : FillSpec) (hmul : MulSpec) :
    Spec (Labels.label entryLabel) EqKernelScaledPre EqKernelScaledPost := by
  intro m hpre
  have hn := nums hpre
  have hS : StackOk m 848 := hpre.1
  have hp8 : plain m ≤ 8 := Nat.min_le_right _ _
  have hpl : plain m ≤ np m := Nat.min_le_left _ _
  have hpow : 2 ^ plain m ≤ len m := (Nat.pow_le_pow_right (by native_decide) hp8).trans (by change 256 ≤ 8192; native_decide)
  have hnp := hn.np13
  have hfb := hn.fbv; have hsp := hn.sp
  have := m.regs.SP.toNat_lt
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  obtain ⟨wsl, wmem, sp0, r0⟩ := entryFacts
  have hex : exec b0 entS = some (after b0 entS, .call NativeRustcVmArm.Vm.EqKernel.entryLabel) := by native_decide
  obtain ⟨hwf, hm⟩ := entry_match (S := 848) (F := 128) hS (by native_decide) (by native_decide)
  refine exec_then (atBlock hp b0_in_code (by native_decide)) hex hwf hm fun s1 hm1 hpc1 ↦ ?_
  have hb1 : BK m s1.data := by
    refine ⟨?_, slotsAt_of_writes hm1 wsl, fun p hp' ↦ ?_, hm1.kept hwf⟩
    · rw [hm1.sp, sp0]; show fb m + BitVec.ofInt 64 0 = _; simp
    · refine frame_keep (m0 := m) (st := m) hm1 hwf wmem fun h ↦ hp' (frame_out hn ⟨by omega, h.2⟩)
  have g1 (r : XReg) (v : Sym) (h : (r,v) ∈ entryRegs) :
      (s1.data.regs.getXReg r).toBitVec = v.eval (fE m m) := hm1.regs r v (r0 _ h)
  have e0 : s1.data.regs.X0 = m.regs.X0 := UInt64.toBitVec_inj.mp (g1 .X0 (.reg .X0) (by simp [entryRegs]))
  have e1 : s1.data.regs.X1.toNat = plain m := by
    rw [← UInt64.toNat_toBitVec, show s1.data.regs.X1 = s1.data.regs.getXReg .X1 from rfl,
      g1 .X1 (.ite (.cmp .ult .W64 (.reg .X1) (.lit 8)) (.reg .X1) (.lit 8)) (by simp [entryRegs]), min8_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : s1.data.regs.X2 = m.regs.X2 := UInt64.toBitVec_inj.mp (g1 .X2 (.reg .X2) (by simp [entryRegs]))
  have e3 : s1.data.regs.X3.toNat = len m := by
    rw [← UInt64.toNat_toBitVec, show s1.data.regs.X3 = s1.data.regs.getXReg .X3 from rfl,
      g1 .X3 (.lit 8192) (by simp [entryRegs])]; rfl
  have hst1 : (stackBelow s1.data eqKernelStack).toNat = m.regs.SP.toNat - 848 := by
    unfold stackBelow
    rw [hb1.sp, show eqKernelStack = 720 from rfl, toNat_sub_ofNat (by omega), hfb]
    omega
  have hpre1 : EqKernelPre s1.data := by
    obtain ⟨-, -, ⟨⟨hPm, hPw⟩, -⟩, ⟨⟨hOm, hOw⟩, -⟩, -⟩ := hpre
    have hpw := hn.pw; have hps := hn.ps; have hos := hn.os; have hpo := hn.po
    refine ⟨stackOk_fb hS hb1 (by native_decide), by rw [e1]; omega, ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [e0, e1]; exact fun i hi ↦ hb1.kept _ (hPm i (by change i < 24 * np m; omega))
    · rw [e0, e1]; show (pt m).toNat + 24 * plain m ≤ _; omega
    · unfold OffStack Apart; rw [e0, e1, hst1]
      show (pt m).toNat + 24 * plain m ≤ m.regs.SP.toNat - 848 ∨
        m.regs.SP.toNat - 848 + 720 ≤ (pt m).toNat
      omega
    · rw [e2, e3]; exact fun i hi ↦ hb1.kept _ (hOm i hi)
    · rw [e2, e3]; exact hOw
    · unfold OffStack Apart; rw [e2, e3, hst1]
      show (out m).toNat + 24 * len m ≤ m.regs.SP.toNat - 848 ∨
        m.regs.SP.toNat - 848 + 720 ≤ (out m).toNat
      omega
    · unfold Apart; rw [e0, e1, e2, e3]
      show (pt m).toNat + 24 * plain m ≤ (out m).toNat ∨
        (out m).toNat + 24 * len m ≤ (pt m).toNat
      omega
  refine call_then hpc1 hek hpre1 fun s2 hpc2 ⟨hres, hch, hsv⟩ ↦ ?_
  rw [e1, e3, ite_eq_left hpow] at hres
  obtain ⟨h02, h12, hk2⟩ := hres
  rw [e2, slice_take hn hb1 (by rw [e0]) (by rw [e1]; exact hpl), e1, ← KS_plain] at hk2
  have same2 : ∀ p, ¬InRange (out m) (24 * len m) p →
      ¬(m.regs.SP.toNat - 848 ≤ p.toNat ∧ p.toNat < (fb m).toNat) →
      s2.data.dmem.get? p = s1.data.dmem.get? p := fun p h1 h2 ↦ hch p fun h ↦ by
    rcases h with h | h
    · rw [e2, e3] at h; exact h1 h
    · have hsw : (stackBelow s1.data eqKernelStack).toNat + eqKernelStack ≤ 2 ^ 64 := by
        rw [hst1, show eqKernelStack = 720 from rfl]; omega
      rw [Sym.inRange_iff hsw, hst1, show eqKernelStack = 720 from rfl] at h
      exact h2 ⟨h.1, by omega⟩
  have hb2 := hb1.step hsv.2.1 (fun j hj1 hj2 ↦ same2 _ (frame_not hn hj2).1
    (by rw [fb_toNat_add hn (by omega)]; omega))
    (fun p hp' ↦ same2 p (fun h ↦ hp' (Or.inl h)) fun h ↦ hp' (out_stack hn h.1 (by omega))) hsv.2.2
  have r2 (r : XReg) (hr : r ∈ calleeRegs) (v : Sym) (hv : (r,v) ∈ entryRegs) :=
    (congrArg UInt64.toBitVec (hsv.1 r (callee_of_mem hr))).trans (g1 r v hv)
  have hb1c : Block midS (.cond (.not (.cmp .eq .W64 (.reg .X0) (.lit 1))) label_27)
      (fun S ↦ Straight S [(.X0,.reg .X0), (.X1,.reg .X1)] [])
      (Host.addrOf (k + b1Offset)) (Host.addrOf (k + b2Offset)) :=
    placedBlock hp b1_in_code (by native_decide) rfl rfl (by native_decide)
  refine hb1c.straight hS (by rw [hpc2, Nat.add_assoc, b0_next]) hb2 trivial fun s3 p3 hb3 hd3 hx3 hr3 ↦ ?_
  have h0b : (SBool.not (.cmp .eq .W64 (.reg .X0) (.lit 1))).eval (fE m s2.data) = false := by
    show (!CmpOp.apply .eq .W64 s2.data.regs.X0.toBitVec 1#64) = false
    rw [h02]; rfl
  simp only [PcOk, h0b, Bool.false_eq_true, ↓reduceIte] at p3
  have h03 : s3.data.regs.X0 = 1 := (UInt64.toBitVec_inj.mp (hx3 .X0 (.reg .X0) (by simp))).trans h02
  have r3 (r : XReg) (hr : r ∈ calleeRegs) (v : Sym) (hv : (r,v) ∈ entryRegs) :=
    (congrArg UInt64.toBitVec (hr3 r hr (by simp))).trans (r2 r hr v hv)
  let size := Sym.bin .lslv .W64 (.reg .X0) (.reg .X23)
  have hb2c : Block midS (.cond (.cmp .ult .W64 (.reg .X23) (.lit 9)) label_28)
      (fun S ↦ Straight S [(.X19, size), (.X0, .reg .X0), (.X1, .reg .X1)] [.X19])
      (Host.addrOf (k + b2Offset)) (Host.addrOf (k + b3Offset)) :=
    placedBlock hp b2_in_code (by native_decide) rfl rfl (by native_decide)
  have h23 : s3.data.regs.X23.toBitVec = m.regs.X1.toBitVec :=
    r3 .X23 (by simp [calleeRegs]) (.reg .X1) (by simp [entryRegs])
  have hcond : (SBool.cmp .ult .W64 (.reg .X23) (.lit 9)).eval (fE m s3.data) = decide (np m < 9) := by
    show CmpOp.apply .ult .W64 s3.data.regs.X23.toBitVec 9#64 = _
    rw [h23]
    simp only [CmpOp.apply, low_W64, BitVec.ult_eq_decide]
    rfl
  refine hb2c.straight hS p3 hb3 trivial fun s4 p4 hb4 hd4 hx4 hr4 ↦ ?_
  have hs : s4.data.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m) :=
    (hx4 .X19 size (by simp)).trans (sizeSym_eval m s3.data hnp h03 h23)
  have h04 : s4.data.regs.X0 = 1 := (UInt64.toBitVec_inj.mp (hx4 .X0 (.reg .X0) (by simp))).trans h03
  simp only [PcOk, hcond, decide_eq_true_eq] at p4
  by_cases hl : np m < 9
  · have hpn : plain m = np m := Nat.min_eq_left (by omega)
    exact epi hp hpre ((by simpa only [hl, ite_true] using p4 : s4.pc = Labels.label label_28).trans
      (hp.label label_28_at)) hb4 h04 hs (by rw [← hpn, hd4, hd3]; exact hk2)
  · have hpn : plain m = 8 := Nat.min_eq_right (by omega)
    have r4 (r : XReg) (hr : r ∈ calleeRegs) (hne : r ≠ .X19) (v : Sym) (hv : (r,v) ∈ entryRegs) :=
      (congrArg UInt64.toBitVec (hr4 r hr (by simpa using hne))).trans (r3 r hr v hv)
    refine allLevels hp hpre hfill hmul (by simpa only [hl, ite_false] using p4) (by omega) ?_
      (by rw [← hpn, hd4, hd3]; exact hk2)
    refine ⟨⟨hb4, hs, r4 .X20 (by simp [calleeRegs]) (by native_decide) (.reg .X3) (by simp [entryRegs]),
      r4 .X21 (by simp [calleeRegs]) (by native_decide) (.reg .X2) (by simp [entryRegs])⟩,
      r4 .X22 (by simp [calleeRegs]) (by native_decide) (.reg .X0) (by simp [entryRegs]),
      r4 .X23 (by simp [calleeRegs]) (by native_decide) (.reg .X1) (by simp [entryRegs]), ?_, ?_⟩
    · change (s4.data.regs.getXReg .X24).toBitVec = _
      rw [r4 .X24 (by simp [calleeRegs]) (by native_decide)
        (.ite (.cmp .ult .W64 (.reg .X1) (.lit 8)) (.reg .X1) (.lit 8)) (by simp [entryRegs]), min8_eval, hpn]
    · rw [show s4.data.regs.X1 = s4.data.regs.getXReg .X1 from rfl, hx4 .X1 (.reg .X1) (by simp)]
      change s3.data.regs.X1.toBitVec = _
      rw [show s3.data.regs.X1 = s3.data.regs.getXReg .X1 from rfl, hx3 .X1 (.reg .X1) (by simp)]
      apply BitVec.eq_of_toNat_eq
      rw [show ((Sym.reg .X1).eval (fE m s2.data)).toNat = s2.data.regs.X1.toNat from rfl, h12, hpn]
      rfl

end

end NativeRustcVmArm.Field.EqKernelScaled
