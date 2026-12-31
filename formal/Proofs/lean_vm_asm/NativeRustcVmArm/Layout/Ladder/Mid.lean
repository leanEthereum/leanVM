module

public import NativeRustcVmArm.Layout.Ladder.Tail
public import NativeRustcVmArm.Transcript.FrameRun

/-!
# `ladder`'s query counts and store (`b11` to `b21`)

At `b11` the registers hold the count, `μ - 16`, `r - 1` and the words of the levels past the
third (`R11`). From there, one environment (`envB`: region 0 the result, region 1 the row `r - 1`
of `QUERY_TABLE`, region 2 the 16 bytes below SP): `b11` saves X20 and X19 and loads the first
three counts of the entry `μ - 16`, `b14`, `b16`, `b20`, `b21` the others the count asks for,
`b12`, `b15`, `b17`, `b18` zero the rest, and `b19` stores the result, restores X20 and X19 and
returns (`mid`, `finish`).
-/

namespace NativeRustcVmArm.Layout.Ladder

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Ladder
open LeanVM.Parameters NativeRustcVm.Layout
open NativeRustcVm (WordAt WordsAt addr_add_add addr_add_zero)

public section

theorem fin3 : FinOk 3 (after b19 u3) := by decide +kernel
theorem fin4 : FinOk 4 (after b19 u4) := by decide +kernel
theorem fin5 : FinOk 5 (after b19 u5) := by decide +kernel
theorem fin6 : FinOk 6 (after b19 u6) := by decide +kernel
theorem fin7 : FinOk 7 (after b19 u7) := by decide +kernel

/-- The row of `QUERY_TABLE` the executor's alias names. -/
theorem qtRow_eval [Labels] {m st : MachineData} (hx : st.regs.X18.toNat = m.regs.X2.toNat - 1) :
    qtRow.eval (envB m st) = (envB m st).base 1 + BitVec.ofInt 64 0 := by
  rw [Layout.ofInt_zero]
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 st.regs.X18.toBitVec (BitVec.ofNat 64 952))
    (rodataAddr .queryTable) = qtBase m + 0#64
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64, qtBase]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, MemWidth.bits]
  rw [show st.regs.X18.toBitVec.toNat = st.regs.X18.toNat from rfl, hx]
  omega

variable [Host] {k : Nat}

/-- **`b11` to `b21`**: from `b11` to the return, the result stored. -/
theorem mid (hp : Placed code k) {m : MachineData} (hpre : LadderPre m)
    (hadm : Whir.Admissible m.regs.X1.toNat m.regs.X2.toNat) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.Ladder.b11Offset)) (h11 : R11 m st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ LadderPost m st'.data) st := by
  obtain ⟨hst, hR, hO, hOS, hA⟩ := hpre
  have hb := admissible_iff.mp hadm
  have hn := nOf_le m.regs.X1.toNat
  set o := m.regs.X0.toBitVec with ho
  have hT := hR.bytesAt .queryTable
  have hTn := hR.noWrap .queryTable
  rw [length_table_bytes] at hTn
  have hTm := hT.mapped
  rw [length_table_bytes] at hTm
  have hsub : 952 * (m.regs.X2.toNat - 1) + 952 ≤ 3808 := by omega
  have hqt : (qtBase m).toNat = (rodataAddr .queryTable).toNat + 952 * (m.regs.X2.toNat - 1) :=
    NativeRustcVm.toNat_add_ofNat (by unfold NativeRustcVm.NoWrap at hTn; omega)
  have hap01 : NativeRustcVm.Apart o 184 (qtBase m) 952 := by
    have h := hA .queryTable
    rw [length_table_bytes] at h
    exact NativeRustcVm.Apart.mono_right h (by omega) (by omega)
  have hap12 : NativeRustcVm.Apart (qtBase m) 952 (stackBelow m 16) 16 := by
    have h := hR.apart .queryTable
    rw [length_table_bytes] at h
    exact (NativeRustcVm.Apart.mono_right h.symm (by omega) (by omega)).symm
  have hwf : (envB m st.data).WF := Env.wf_of
    ⟨⟨show Mapped st.data.dmem o 184 by rw [h11.dmem]; exact hO.1, hO.2⟩,
      ⟨show Mapped st.data.dmem (qtBase m) 952 by
        rw [h11.dmem]; exact NativeRustcVm.Mapped.sub hTm hsub,
        NativeRustcVm.NoWrap.sub hTn hsub⟩,
      ⟨show Mapped st.data.dmem (stackBelow m 16) 16 by rw [h11.dmem]; exact stack_mapped hst,
        stack_noWrap hst⟩, trivial⟩
    (NativeRustcVmArm.Transcript.pairwise3 hap01 hOS hap12)
  have hm11 : Match (envB m st.data) midS st.data :=
    match_ofMachine ⟨rfl, nofun, rfl, nofun, rfl, fun _ ↦ stack_aligned hst (by decide), trivial⟩
      (by
        rw [show st.data.regs.SP = m.regs.SP from h11.saved.2.1]
        exact (sp_eq_stackBelow (n := 16)).trans rfl)
      ⟨show _ = (Sym.ptr 0 0).eval (envB m st.data) by
        rw [ptr_zero_eval]; exact congrArg UInt64.toBitVec h11.x0, trivial⟩ trivial
      ⟨show st.data.regs.X17.toNat < 17 by rw [h11.x17]; omega, trivial⟩
      ⟨qtRow_eval h11.x18, trivial⟩
  have hx15 : ((envB m st.data).regs .X15).toNat = nOf m.regs.X1.toNat := h11.x15
  have fin : ∀ {P : SState} {st' : MachineState}, Match (envB m st.data) P st'.data →
      st'.pc = retOf st'.data → FinOk (nOf m.regs.X1.toNat) P →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ LadderPost m st'.data) st' :=
    fun hm' hpc' hok ↦ .done _ (finish ⟨hst, hR, hO, hOS, hA⟩ hadm h11 hwf hm11 hm' hpc' hok)
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 hwf hpc hm11 fun s1 hm1 hpc1 ↦ ?_
  have c11 := pc_cond hpc1 (x15_not_eval hx15 (by omega) (by omega) 2 (by decide))
  by_cases n3 : nOf m.regs.X1.toNat = 3
  · simp only [n3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at c11
    rw [NativeRustcVmArm.Vm.Ladder.b11_length, NativeRustcVmArm.Vm.Ladder.b11Length] at c11
    refine exec_at (infix_of b12_in_code (by simp [b12]) hp) (exec_after run_b11 run_b12) hwf c11 hm1
      fun s2 hm2 hpc2 ↦ ?_
    simp only [PcOk] at hpc2
    rw [hp.label (j := NativeRustcVmArm.Vm.Ladder.b17Offset) NativeRustcVmArm.Vm.Ladder.label_17_at] at hpc2
    refine exec_at (infix_of b17_in_code (by simp [b17]) hp) (exec_after run_b12 run_b17a) hwf hpc2
      hm2 fun s3 hm3 hpc3 ↦ ?_
    simp only [PcOk] at hpc3
    rw [NativeRustcVmArm.Vm.Ladder.b17_length, NativeRustcVmArm.Vm.Ladder.b17Length] at hpc3
    refine exec_at (infix_of b18_in_code (by simp [b18]) hp) (exec_after run_b17a run_b18a) hwf hpc3
      hm3 fun s4 hm4 hpc4 ↦ ?_
    simp only [PcOk] at hpc4
    rw [NativeRustcVmArm.Vm.Ladder.b18_length, NativeRustcVmArm.Vm.Ladder.b18Length] at hpc4
    refine exec_at (infix_of b19_in_code (by simp [b19]) hp) (exec_after run_b18a run_b19a) hwf hpc4
      hm4 fun s5 hm5 hpc5 ↦ ?_
    simp only [PcOk] at hpc5
    exact fin hm5 hpc5 (by rw [n3]; exact fin3)
  · simp only [n3, decide_false, Bool.not_false, ↓reduceIte] at c11
    rw [hp.label (j := NativeRustcVmArm.Vm.Ladder.b14Offset) NativeRustcVmArm.Vm.Ladder.label_14_at] at c11
    refine exec_at (infix_of b14_in_code (by simp [b14]) hp) (exec_after run_b11 run_b14) hwf c11 hm1
      fun s2 hm2 hpc2 ↦ ?_
    have c14 := pc_cond hpc2 (x15_not_eval hx15 (by omega) (by omega) 3 (by decide))
    by_cases n4 : nOf m.regs.X1.toNat = 4
    · simp only [n4, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at c14
      rw [NativeRustcVmArm.Vm.Ladder.b14_length, NativeRustcVmArm.Vm.Ladder.b14Length] at c14
      refine exec_at (infix_of b15_in_code (by simp [b15]) hp) (exec_after run_b14 run_b15) hwf c14
        hm2 fun s3 hm3 hpc3 ↦ ?_
      simp only [PcOk] at hpc3
      rw [hp.label (j := NativeRustcVmArm.Vm.Ladder.b17Offset) NativeRustcVmArm.Vm.Ladder.label_17_at] at hpc3
      refine exec_at (infix_of b17_in_code (by simp [b17]) hp) (exec_after run_b15 run_b17b) hwf hpc3
        hm3 fun s4 hm4 hpc4 ↦ ?_
      simp only [PcOk] at hpc4
      rw [NativeRustcVmArm.Vm.Ladder.b17_length, NativeRustcVmArm.Vm.Ladder.b17Length] at hpc4
      refine exec_at (infix_of b18_in_code (by simp [b18]) hp) (exec_after run_b17b run_b18b) hwf
        hpc4 hm4 fun s5 hm5 hpc5 ↦ ?_
      simp only [PcOk] at hpc5
      rw [NativeRustcVmArm.Vm.Ladder.b18_length, NativeRustcVmArm.Vm.Ladder.b18Length] at hpc5
      refine exec_at (infix_of b19_in_code (by simp [b19]) hp) (exec_after run_b18b run_b19b) hwf
        hpc5 hm5 fun s6 hm6 hpc6 ↦ ?_
      simp only [PcOk] at hpc6
      exact fin hm6 hpc6 (by rw [n4]; exact fin4)
    · simp only [show (nOf m.regs.X1.toNat = 3 + 1) = False from propext ⟨fun h ↦ n4 h, False.elim⟩,
        decide_false, Bool.not_false, ↓reduceIte] at c14
      rw [hp.label (j := NativeRustcVmArm.Vm.Ladder.b16Offset) NativeRustcVmArm.Vm.Ladder.label_16_at] at c14
      refine exec_at (infix_of b16_in_code (by simp [b16]) hp) (exec_after run_b14 run_b16) hwf c14
        hm2 fun s3 hm3 hpc3 ↦ ?_
      have c16 := pc_cond hpc3 (x15_not_eval hx15 (by omega) (by omega) 4 (by decide))
      by_cases n5 : nOf m.regs.X1.toNat = 5
      · simp only [n5, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at c16
        rw [NativeRustcVmArm.Vm.Ladder.b16_length, NativeRustcVmArm.Vm.Ladder.b16Length] at c16
        refine exec_at (infix_of b17_in_code (by simp [b17]) hp) (exec_after run_b16 run_b17c) hwf
          c16 hm3 fun s4 hm4 hpc4 ↦ ?_
        simp only [PcOk] at hpc4
        rw [NativeRustcVmArm.Vm.Ladder.b17_length, NativeRustcVmArm.Vm.Ladder.b17Length] at hpc4
        refine exec_at (infix_of b18_in_code (by simp [b18]) hp) (exec_after run_b17c run_b18c) hwf
          hpc4 hm4 fun s5 hm5 hpc5 ↦ ?_
        simp only [PcOk] at hpc5
        rw [NativeRustcVmArm.Vm.Ladder.b18_length, NativeRustcVmArm.Vm.Ladder.b18Length] at hpc5
        refine exec_at (infix_of b19_in_code (by simp [b19]) hp) (exec_after run_b18c run_b19c) hwf
          hpc5 hm5 fun s6 hm6 hpc6 ↦ ?_
        simp only [PcOk] at hpc6
        exact fin hm6 hpc6 (by rw [n5]; exact fin5)
      · simp only [show (nOf m.regs.X1.toNat = 4 + 1) = False from
          propext ⟨fun h ↦ n5 h, False.elim⟩, decide_false, Bool.not_false, ↓reduceIte] at c16
        rw [hp.label (j := NativeRustcVmArm.Vm.Ladder.b20Offset) NativeRustcVmArm.Vm.Ladder.label_20_at] at c16
        refine exec_at (infix_of b20_in_code (by simp [b20]) hp) (exec_after run_b16 run_b20) hwf
          c16 hm3 fun s4 hm4 hpc4 ↦ ?_
        have c20 := pc_cond hpc4 (x15_eval hx15 (by omega) (by omega) 5 (by decide))
        by_cases n6 : nOf m.regs.X1.toNat = 6
        · simp only [n6, decide_true, ↓reduceIte] at c20
          rw [hp.label (j := NativeRustcVmArm.Vm.Ladder.b18Offset) NativeRustcVmArm.Vm.Ladder.label_18_at] at c20
          refine exec_at (infix_of b18_in_code (by simp [b18]) hp) (exec_after run_b20 run_b18d) hwf
            c20 hm4 fun s5 hm5 hpc5 ↦ ?_
          simp only [PcOk] at hpc5
          rw [NativeRustcVmArm.Vm.Ladder.b18_length, NativeRustcVmArm.Vm.Ladder.b18Length] at hpc5
          refine exec_at (infix_of b19_in_code (by simp [b19]) hp) (exec_after run_b18d run_b19d) hwf
            hpc5 hm5 fun s6 hm6 hpc6 ↦ ?_
          simp only [PcOk] at hpc6
          exact fin hm6 hpc6 (by rw [n6]; exact fin6)
        · have n7 : nOf m.regs.X1.toNat = 7 := by omega
          simp only [show (nOf m.regs.X1.toNat = 5 + 1) = False from
            propext ⟨fun h ↦ n6 h, False.elim⟩, decide_false, Bool.false_eq_true, ↓reduceIte] at c20
          rw [NativeRustcVmArm.Vm.Ladder.b20_length, NativeRustcVmArm.Vm.Ladder.b20Length] at c20
          refine exec_at (infix_of b21_in_code (by simp [b21]) hp) (exec_after run_b20 run_b21) hwf
            c20 hm4 fun s5 hm5 hpc5 ↦ ?_
          simp only [PcOk] at hpc5
          rw [hp.label (j := NativeRustcVmArm.Vm.Ladder.b19Offset) NativeRustcVmArm.Vm.Ladder.label_19_at] at hpc5
          refine exec_at (infix_of b19_in_code (by simp [b19]) hp) (exec_after run_b21 run_b19e) hwf
            hpc5 hm5 fun s6 hm6 hpc6 ↦ ?_
          simp only [PcOk] at hpc6
          exact fin hm6 hpc6 (by rw [n7]; exact fin7)

end

end NativeRustcVmArm.Layout.Ladder
