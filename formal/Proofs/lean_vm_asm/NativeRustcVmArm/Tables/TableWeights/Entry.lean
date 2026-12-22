module

public import NativeRustcVmArm.Tables.TableWeights.Steps

/-! The prologue installs six copies of one, then branches on the point length. Only the
nonempty branch loads the six heights and sets up the point and equality cursors. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.TableWeights NativeVm.Model

public section

variable [Host] {m0 : MachineData} {k : Nat}

private theorem setupNonempty (hp : Placed code k) (hst : StackOk m0 tableWeightsStack)
    (hr : Readable m0 (heights m0) 48) (ha : OffStack m0 (heights m0) 48 tableWeightsStack)
    {st : MachineState} (pc : st.pc = Host.addrOf (k + b1Offset))
    (f : Live m0 st.data) (w : Weights m0 0 0 st.data) (hn : 0 < n m0)
    (x1 : rg st.data .X1 = heights m0) (x2 : rg st.data .X2 = ep m0)
    (x4 : rg st.data .X4 = pt m0) (x5 : rg st.data .X5 = rg m0 .X5)
    {R : MachineState → Prop}
    (cont : ∀ u, u.pc = Host.addrOf (k + b10Offset) → Head m0 0 u.data → Eventually (step1 Host.exe) R u) :
    Eventually (step1 Host.exe) R st := by
  let env := EnvAt m0 st.data [(heights m0, 48)]
  obtain ⟨hr', bootMem⟩ := pointIn hst f hr ha
  have hwf : env.WF := wfRead hst f.frame.kept hr' ha
  have heightsLoad (j : Fin 6) : env.load 1 (8 * j.val) 8 = hword m0 j := by
    rw [load8]
    change (NativeRustcVm.wordOf st.data.dmem (off (heights m0) (8 * j.val))).toBitVec = _
    apply congrArg UInt64.toBitVec
    refine NativeRustcVm.wordOf_congr fun i hi ↦ ?_
    rw [off_add]
    exact bootMem _ (by have := j.isLt; omega)
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf pc (matchSetup hst f x1)
    fun u hu pcu ↦ ?_
  have hf := f.keepBlock hst hu hwf (by native_decide)
  have hw := w.keepBlock hf hst hu hwf (by native_decide)
  have hend : fw m0 u.data 64 = endPt m0 := by
    rw [wordAfter hu hwf (by decide : 64 + 8 ≤ F)]
    change BinOp.apply .add .W64 (BinOp.apply .mul .W64 (rg st.data .X5) 24#64) (rg st.data .X4) = _
    simp only [x4, x5, BinOp.apply, low_W64, ext_W64]
    have h5 : rg m0 .X5 = BitVec.ofNat 64 (n m0) := by
      change m0.regs.X5.toBitVec = BitVec.ofNat 64 m0.regs.X5.toNat
      rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]
      simp
    rw [h5, BitVec.mul_comm, BitVec.add_comm]
    change pt m0 + BitVec.ofNat 64 24 * BitVec.ofNat 64 (n m0) = pt m0 + BitVec.ofNat 64 (24 * n m0)
    rw [BitVec.ofNat_mul]
  have hcfg : Cfg m0 u.data := by
    refine ⟨?_, hu.regs .X19 (.ptr 0 80) rfl, (hu.regs .X29 (.load 1 40 8) rfl).trans (heightsLoad 5)⟩
    intro p hp'
    simp only [setup, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (wordAfter hu hwf (o := 24) (by native_decide)).trans (heightsLoad 4)
    · exact (wordAfter hu hwf (o := 32) (by native_decide)).trans (heightsLoad 3)
    · exact (wordAfter hu hwf (o := 40) (by native_decide)).trans (heightsLoad 2)
    · exact (wordAfter hu hwf (o := 48) (by native_decide)).trans (heightsLoad 1)
    · exact (wordAfter hu hwf (o := 56) (by native_decide)).trans (heightsLoad 0)
    · exact hend
  have hcur : Cursor m0 0 0 u.data := by
    refine ⟨?_, ?_, hu.regs .X22 (.lit 0) rfl⟩
    · exact (hu.regs .X20 (.reg .X4) rfl).trans (x4.trans (off_zero _).symm)
    · have h21 := hu.regs .X21 _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h21
      exact h21.trans (congrArg (· + 16#64) x2)
  simp only [PcOk] at pcu
  exact cont u (pcu.trans (hp.label (j := b10Offset) label_4_at)) ⟨hn, hf, hcfg, hcur, hw⟩

/-- The prologue establishes the weights and hands control to the loop or directly to the exit. -/
theorem entry (hp : Placed code k) (hpre : TableWeightsPre m0) {R : MachineState → Prop}
    (again : ∀ u, u.pc = Host.addrOf (k + b10Offset) → Head m0 0 u.data → Eventually (step1 Host.exe) R u)
    (finish : ∀ u, u.pc = Host.addrOf (k + b12Offset) → Finished m0 u.data → Eventually (step1 Host.exe) R u) :
    Eventually (step1 Host.exe) R ⟨m0, Labels.label entryLabel⟩ := by
  have hs := hpre.1
  have hh := hpre.2.2.2.1
  have hwf : (EnvAt m0 m0 [(heights m0, 48)]).WF := wfRead hs (fun _ x ↦ x) hh.1 hh.2.1
  have hm : Match (EnvAt m0 m0 [(heights m0, 48)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs frame_le (by native_decide), rfl, nofun, trivial⟩
      frameBase_add.symm ⟨known_ptr rfl rfl, trivial⟩ trivial trivial trivial
  rw [hp.label (j := b0Offset) entry_at]
  refine exec_at (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf rfl hm fun st' hm' hc ↦ ?_
  have f : Live m0 st'.data := by
    refine ⟨Frame.of_prologue hwf hm' (by native_decide) slots_le,
      blockSame hs hm' hwf (by native_decide), ?_⟩
    intro p hp'
    simp only [fixed, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact wordAfter hm' hwf (o := 16) (by native_decide)
    · exact wordAfter hm' hwf (o := 72) (by native_decide)
  have w : Weights m0 0 0 st'.data := by
    refine weightsBlock (fmap hs f.frame.kept) fun i l ↦ ?_
    have hb : weightOff i + 8 * l.val + 8 ≤ F := by
      change 80 + 24 * i.val + 8 * l.val + 8 ≤ 368
      have := i.isLt
      have := l.isLt
      omega
    have hw : ∀ i : Fin 6, ∀ l : Fin 3,
        wload (after b0 entryS) (weightOff i + 8 * l.val) = .lit (if l.val = 0 then 1 else 0) := by native_decide
    rw [wordAfter hm' hwf hb, ← after_eq run_b0, hw i l]
    simp only [Nat.not_lt_zero, ↓reduceIte, W_zero]
    fin_cases l <;> rfl
  have isZero : (SBool.cmp .eq .W64 (.reg .X5) (.lit 0)).eval (EnvAt m0 m0 [(heights m0, 48)]) =
      decide (n m0 = 0) := cmp_eq_lit _ _ (by native_decide)
  simp only [PcOk, isZero] at hc
  by_cases hn : n m0 = 0
  · have pc' : st'.pc = Host.addrOf (k + b12Offset) := by
      simpa only [hn, decide_true, ↓reduceIte, hp.label (j := b12Offset) label_6_at] using hc
    exact finish st' pc' ⟨f, hn.symm ▸ w⟩
  · have pc' : st'.pc = Host.addrOf (k + b1Offset) := by
      simpa only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] using hc
    have x1 := (hm'.regs .X1 (.ptr 1 0) rfl).trans (eval_ptr (i := 1) rfl)
    exact setupNonempty hp hs hh.1 hh.2.1 pc' f w (Nat.pos_of_ne_zero hn) x1
      (hm'.regs .X2 _ rfl) (hm'.regs .X4 _ rfl) (hm'.regs .X5 _ rfl) again

end
end NativeRustcVmArm.Tables.TableWeights
