module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Arrays.Dot.Exec
public import NativeRustcVm.Arrays.Folds
public meta import NativeRustcVmArm.Arrays.Dot.Exec

/-! `dot` accumulates the three XOR lanes in X22–X24, the remaining count in X25. `EW::mul` writes each product
at `[sp, #8]`; only the epilogue writes the caller's result at X19. -/

namespace NativeRustcVmArm.Arrays.Dot

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Dot NativeVm.Model
open NativeRustcVm (ewsOf EWAt)

public section

abbrev lft (m : MachineData) : List EW := ewsOf m.dmem m.regs.X1.toBitVec m.regs.X2.toNat
abbrev rgt (m : MachineData) : List EW := ewsOf m.dmem m.regs.X3.toBitVec m.regs.X4.toNat
abbrev cnt (m : MachineData) : Nat := min m.regs.X2.toNat m.regs.X4.toNat

def acc (m : MachineData) (i : Nat) : EW :=
  (List.zipWith (· * ·) ((lft m).take i) ((rgt m).take i)).foldl (· + ·) 0

set_option linter.concreteInstances false
theorem dot_eq_acc (m : MachineData) :
    dot (slice m m.regs.X1 m.regs.X2) (slice m m.regs.X3 m.regs.X4) = acc m (cnt m) := by
  unfold slice acc
  rw [NativeRustcVm.dot_eq, NativeRustcVm.zipWith_take_min]
  simp

theorem acc_succ (m : MachineData) {i : Nat} (h : i < cnt m) :
    acc m (i + 1) = acc m i + (lft m)[i]'(by simp; exact Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)) *
      (rgt m)[i]'(by simp; exact Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)) :=
  NativeRustcVm.zipFold_take_succ _ _ _ _ _ _ _

abbrev B (m : MachineData) := Body m 96 dotStack slots 0 0
abbrev aReg (s : MachineData) : EW := ⟨s.regs.X22, s.regs.X23, s.regs.X24⟩

structure Inv (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  body : B m s
  lt : i < cnt m
  out : s.regs.X19 = m.regs.X0
  left : s.regs.X21.toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 (24 * i)
  right : s.regs.X20.toBitVec = m.regs.X3.toBitVec + BitVec.ofNat 64 (24 * i)
  rem : s.regs.X25.toNat = cnt m - i
  sum : aReg s = acc m i

variable [Host] {k : Nat}

private theorem placedBlock (hp : Placed code k) {b : List Directive} {j : Nat}
    (h : b.IsInfixAt code j) (hn : b ≠ [] := by native_decide) :
    b.IsInfixAt Host.prog (k + j) := h.trans hp.1 (by simpa using hn)

abbrev Post (m : MachineData) (s : MachineState) := s.pc = retOf m ∧ DotPost m s.data

private theorem finish (hp : Placed code k) {m : MachineData} (hpre : DotPre m)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b3Offset))
    (hb : B m s.data) (ho : s.data.regs.X19 = m.regs.X0)
    (ha : aReg s.data = acc m (cnt m)) : Eventually (step1 Host.exe) (Post m) s := by
  have g : Field.Geo m 96 dotStack := ⟨hpre.1, by native_decide, by decide⟩
  obtain ⟨hf, hs⟩ := hb.for_return (fun p h ↦ (scratch_before_slots p h).2)
  obtain ⟨hr, hn, -⟩ := hpre.2.2.2
  obtain ⟨s, pc⟩ := s
  dsimp only at hpc ho ha hb
  subst pc
  obtain ⟨hrest, hw, h0, h1, h2⟩ := exit_facts
  have hr' : Readable s m.regs.X0.toBitVec 24 := Field.Readable.keep hr hb.kept
  have ha' : Apart (stackBelow m 96) 96 m.regs.X0.toBitVec 24 := Field.frameApart g hn
  have hsret := Field.epilogue_data (r := .X19) g hf hs hr' ha'
    (congrArg UInt64.toBitVec ho) (placedBlock hp b3_in_code)
    run_b3 rfl (after_eq run_b3 ▸ hrest) (after_eq run_b3 ▸ hw)
  refine Eventually.mono hsret fun s' ⟨hp', hchg, hsv, hm⟩ ↦ ⟨hp', ?_, hchg, hsv⟩
  have res := writeEW (r := 1) (o := 0) (n := 24) hm
    (show (Field.dataEnv m s 96 m.regs.X0.toBitVec 24).regions[1]? =
      some (m.regs.X0.toBitVec, 24) from rfl) (by native_decide)
    (fun j hj ↦ by rw [Nat.zero_add]; exact (after_eq run_b3 ▸ h0) j hj)
    (after_eq run_b3 ▸ h1) (after_eq run_b3 ▸ h2)
  show EWAt s'.data.dmem m.regs.X0.toBitVec _
  rw [dot_eq_acc, ← ha]
  change EWAt s'.data.dmem m.regs.X0.toBitVec
    ⟨s.regs.getXReg .X22, s.regs.getXReg .X23, s.regs.getXReg .X24⟩
  simpa only [add_ofNat_zero, Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec] using res

private theorem turn (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hpre : DotPre m) {i : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b1Offset)) (h : Inv m i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m s' ∨
      (s'.pc = Host.addrOf (k + b1Offset) ∧ Inv m (i + 1) s'.data)) s := by
  have hpre' := hpre
  obtain ⟨hs, hl, hr, -, -, -⟩ := hpre
  have g : Field.Geo m 96 dotStack := ⟨hs, by native_decide, by decide⟩
  have hi := h.lt
  obtain ⟨wf, hm⟩ := h.body.exit_match hs (by native_decide) rfl
  refine exec_at (placedBlock hp b1_in_code) run_b1 wf hpc hm fun s1 hm1 hpc1 ↦ ?_
  have hb1 := h.body.of_block hm hm1 wf rfl (by native_decide)
  have eo : s1.data.regs.X0.toBitVec = s1.data.regs.SP.toBitVec + BitVec.ofNat 64 8 := by
    have e := hm1.regs .X0 _ rfl
    exact e.trans (by simp only [Sym.eval, base0, hb1.sp]; rfl)
  have el : s1.data.regs.X1.toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 (24 * i) :=
    (hm1.regs .X1 _ rfl).trans h.left
  have er : s1.data.regs.X2.toBitVec = m.regs.X3.toBitVec + BitVec.ofNat 64 (24 * i) :=
    (hm1.regs .X2 _ rfl).trans h.right
  obtain ⟨hml, hol, hvl⟩ := hb1.inputEW g hl (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))
  obtain ⟨hmr, hor, hvr⟩ := hb1.inputEW g hr (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))
  have hcall : EWMulPre s1.data := by
    refine ⟨hb1.stackOk hs rfl (by native_decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eo]; exact (hb1.localEW g (C := ewMulStack) (o := 8) (by native_decide) (by native_decide)).1
    · rw [eo]; exact (hb1.localEW g (C := ewMulStack) (o := 8) (by native_decide) (by native_decide)).2
    · rwa [el]
    · rw [el]; exact hb1.offCallee g (by native_decide) hol
    · rwa [er]
    · rw [er]; exact hb1.offCallee g (by native_decide) hor
  refine call_then hpc1 hmul hcall fun s2 hpc2 hpost ↦ ?_
  have hb2 := hb1.mulLocal g (by native_decide) (by native_decide) scratch_before_slots eo hpost
  have hprod := hpost.1 _ _ (el.symm ▸ hvl) (er.symm ▸ hvr)
  rw [eo, hb1.sp] at hprod
  obtain ⟨wf2, hm2⟩ := hb2.exit_match hs (by native_decide) rfl
  simp only [b1_length, b1Length] at hpc2
  refine exec_at (placedBlock hp b2_in_code) run_b2 wf2 hpc2 hm2 fun s3 hm3 hpc3 ↦ ?_
  have hb3 := hb2.of_block hm2 hm3 wf2 rfl (by native_decide)
  have kept (r : XReg) (hc : calleeSaved r = true)
      (hr : (after b1 loopS).reg r = some (.reg r)) :
      s2.data.regs.getXReg r = s.data.regs.getXReg r := by
    exact (hpost.2.2.1 r hc).trans (Match.reg_eq hm hm1 (by cases r <;> rfl) (after_eq run_b1 ▸ hr))
  have k19 := kept .X19 rfl rfl
  have k20 := kept .X20 rfl rfl
  have k21 := kept .X21 rfl rfl
  have k22 := kept .X22 rfl rfl
  have k23 := kept .X23 rfl rfl
  have k24 := kept .X24 rfl rfl
  have k25 := kept .X25 rfl rfl
  have hlprod := loadEW (env := frameEnv m s2.data 96) (r := 0) (o := 8) hprod
  have e22 := hm3.regs .X22 _ rfl
  have e23 := hm3.regs .X23 _ rfl
  have e24 := hm3.regs .X24 _ rfl
  sym_simp at e22 e23 e24
  simp only [Env.ofMachine_regs, hlprod.1, hlprod.2.1, hlprod.2.2, k22, k23, k24] at e22 e23 e24
  have hacc : aReg s3.data = acc m (i + 1) := by
    rw [acc_succ m hi, ← h.sum]
    show (⟨s3.data.regs.getXReg .X22, s3.data.regs.getXReg .X23, s3.data.regs.getXReg .X24⟩ : EW) = _
    rw [UInt64.toBitVec_inj.mp (e22.trans (by rw [← UInt64.toBitVec_xor])),
      UInt64.toBitVec_inj.mp (e23.trans (by rw [← UInt64.toBitVec_xor])),
      UInt64.toBitVec_inj.mp (e24.trans (by rw [← UInt64.toBitVec_xor]))]
    simp only [UInt64.xor_comm]
    rfl
  have out3 : s3.data.regs.X19 = m.regs.X0 :=
    (Match.reg_eq (r := .X19) hm2 hm3 rfl rfl).trans (k19.trans h.out)
  have hcnt : s2.data.regs.X25.toNat = cnt m - i := (congrArg UInt64.toNat k25).trans h.rem
  have test : (s2.data.regs.getXReg .X25).toBitVec = 1#64 ↔ i + 1 = cnt m := by
    rw [← BitVec.toNat_inj]
    change s2.data.regs.X25.toNat = 1 ↔ _
    rw [hcnt]; omega
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  have branch := pc_ne hpc3
  by_cases last : i + 1 = cnt m
  · have hpc4 := branch.2 (test.mpr last)
    simp only [b2_length, b2Length] at hpc4
    refine Eventually.mono (finish hp hpre' hpc4 hb3 out3 ?_) fun _ q ↦ Or.inl q
    rw [← last, ← hacc]
  · refine .done _ (Or.inr ⟨(branch.1 fun e ↦ last (test.mp e)).trans (hp.label label_1_at),
      hb3, by omega, out3, ?_, ?_, ?_, hacc⟩)
    · have e := hm3.regs .X21 _ rfl
      sym_simp at e
      simp only [Env.ofMachine_regs] at e
      change (s3.data.regs.getXReg .X21).toBitVec = _
      rw [e, k21, show s.data.regs.getXReg .X21 = s.data.regs.X21 from rfl, h.left, NativeRustcVm.addr_add]
      congr 2
    · have e := hm3.regs .X20 _ rfl
      sym_simp at e
      simp only [Env.ofMachine_regs] at e
      change (s3.data.regs.getXReg .X20).toBitVec = _
      rw [e, k20, show s.data.regs.getXReg .X20 = s.data.regs.X20 from rfl, h.right, NativeRustcVm.addr_add]
      congr 2
    · have e := hm3.regs .X25 _ rfl
      sym_simp at e
      change (s3.data.regs.getXReg .X25).toBitVec.toNat = _
      rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ s2.data.regs.X25.toNat; omega)]
      change s2.data.regs.X25.toNat - 1 = _
      omega

/-- `dot` meets its exact indirect-result contract. -/
theorem dot_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost := by
  intro m hpre
  rw [hp.label entry_at]
  obtain ⟨wf, hm⟩ := entry_match hpre.1 (show 96 ≤ dotStack by native_decide) rfl
  refine exec_then (placedBlock hp b0_in_code) run_b0 wf hm fun s0 hm0 pc0 ↦ ?_
  have hcnt := min_toNat m.regs.X2.toBitVec m.regs.X4.toBitVec
  have hI : Inv m 0 s0.data := by
    refine ⟨Body.of_entry hpre.1 (by native_decide) hm0 rfl (by native_decide) (by native_decide)
        (by native_decide), hpre.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Field.reg_word hm0 (r := .X19) rfl).trans (UInt64.ofBitVec_toBitVec _)
    · rw [Nat.mul_zero, add_ofNat_zero]; exact hm0.regs .X21 _ rfl
    · rw [Nat.mul_zero, add_ofNat_zero]; exact hm0.regs .X20 _ rfl
    · change (s0.data.regs.getXReg .X25).toBitVec.toNat = _
      rw [hm0.regs .X25 _ rfl]
      sym_simp
      exact hcnt
    · change (⟨s0.data.regs.getXReg .X22, s0.data.regs.getXReg .X23, s0.data.regs.getXReg .X24⟩ : EW) = _
      rw [Field.reg_word hm0 (r := .X22) rfl, Field.reg_word hm0 (r := .X23) rfl,
        Field.reg_word hm0 (r := .X24) rfl]
      rfl
  simp only [PcOk, b0_length, b0Length] at pc0
  refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + b1Offset) ∧ ∃ i, cnt m - i = n ∧ Inv m i s.data)
    (fun n s ⟨pc, i, hn, hi⟩ ↦ ?_) ⟨pc0, 0, rfl, hI⟩
  refine Eventually.mono (turn hp hmul hpre pc hi) fun s' h ↦ ?_
  rcases h with h | ⟨pc', hi'⟩
  · exact Or.inl h
  · exact Or.inr ⟨cnt m - (i + 1), by have := hi'.lt; omega, pc', i + 1, rfl, hi'⟩

end
end NativeRustcVmArm.Arrays.Dot
