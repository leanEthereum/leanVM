module

public import NativeRustcVmArm.Whir.LanesOf.Ret

/-! The later-level loop copies one complete cubic lane. -/

namespace NativeRustcVmArm.Whir.LanesOf

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmArm.Vm.LanesOf

public section

variable [Host] {k : Nat}

theorem cp_step (hp : Placed code k) {m0 : MachineData} (hpre : LanesOfPre m0) {i : Nat}
    {st : MachineData} (hL : CpLoop m0 i st) :
    Eventually (step1 Host.exe)
      (fun s ↦ (Done m0 (tripleL m0) (nOf m0) s.data ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.LanesOf.b4Offset)) ∨
        (CpLoop m0 (i + 1) s.data ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.LanesOf.b3Offset)))
      ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.LanesOf.b3Offset)⟩ := by
  have hb := hL.body
  have hi := hL.hi
  have hn := pre_len hpre
  have hcount : nOf m0 = lenOf m0 / 3 := rfl
  have hnw : NativeRustcVm.NoWrap (outOf m0) 1536 := (pre_parts hpre).2.1.1.2
  have hi' : 3 * i + 2 < lenOf m0 := by omega
  have hwf : (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * (3 * i)), 24),
      (outOf m0 + BitVec.ofNat 64 (24 * i), 24)]).WF :=
    wf_two hpre hb.fr (by omega) (by omega) (by omega) (by omega)
  have hm : Match (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * (3 * i)), 24),
      (outOf m0 + BitVec.ofNat 64 (24 * i), 24)]) tripleS st :=
    match_ofMachine
      ⟨rfl, fun h ↦ absurd h (by native_decide), rfl, fun h ↦ absurd h (by native_decide), trivial⟩ rfl
      ⟨by
        show st.regs.X9.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * (3 * i)) + BitVec.ofNat 64 16
        rw [hL.x9, addr_add, show 8 * (3 * i) + 16 = 24 * i + 16 by omega],
       by
        show st.regs.X10.toBitVec = outOf m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16
        rw [hL.x10, addr_add], trivial⟩
      trivial trivial trivial
  refine exec_then (inf hp b3_in_code (by simp [b3])) run_b3 hwf hm fun s hm' hpc ↦ ?_
  have hk := after_eq run_b3 ▸ b3_keeps
  have hfr := hb.fr.of_lanes hpre hm hm' hwf rfl hk.1 (c := i) rfl le_rfl hk.2 (by omega)
  have hsame := same_region hm' hwf (r := 1) rfl hk.2
  have w0 := Match.ewAt_write hm' (r := 1) (o := 0) rfl (by native_decide) (v0 := .load 0 0 8)
    (v1 := .load 0 8 8) (v2 := .load 0 16 8) (by native_decide) (by native_decide) (by native_decide)
  rw [load_eval hpre hb.fr (t := 0) rfl (by omega), load_eval hpre hb.fr (t := 1) rfl (by omega),
    load_eval hpre hb.fr (t := 2) rfl (by omega), NativeRustcVm.addr_add_zero, show 3 * i + 0 = 3 * i by omega,
    show 24 * i = 24 * (i + 0) by omega] at w0
  have hl : Lanes m0 (tripleL m0) (i + 1) s.data :=
    hb.lanes.extend (w := 1) hnw (by omega) hsame fun t ht ↦
      match t, ht with
      | 0, _ => w0
  have hb' : Body m0 (tripleL m0) (i + 1) s.data :=
    ⟨hfr, hl, (reg_kept hm' (r := .X1) rfl).trans hb.x1, (reg_kept hm' (r := .X3) rfl).trans hb.x3,
      (reg_kept hm' (r := .X30) rfl).trans hb.x30⟩
  have h8 : (st.regs.getXReg .X8).toBitVec.toNat = nOf m0 - i := hL.x8
  have x2 : s.data.regs.X2 = st.regs.X2 := reg_kept hm' (r := .X2) rfl
  have hc : ((SBool.cmp .eq .W64 (.reg .X8) (.lit 1)).not.eval
      (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * (3 * i)), 24),
        (outOf m0 + BitVec.ofNat 64 (24 * i), 24)])) = decide (i + 1 ≠ nOf m0) := by
    sym_simp
    rw [Env.ofMachine_regs, bv_beq_toNat, h8, toNat_ofNat_lt (by native_decide)]
    by_cases h : i + 1 = nOf m0 <;> simp [h] <;> omega
  by_cases hlast : i + 1 = nOf m0
  · have hpc' := pc_fall hpc (by rw [hc]; simp [hlast])
    refine .done _ (.inl ⟨⟨by rw [← hlast]; exact hb', by rw [x2]; exact hL.x2⟩, ?_⟩)
    rw [hpc', Nat.add_assoc, NativeRustcVmArm.Vm.LanesOf.b3_next]
  · have hpc' := pc_taken hpc (by rw [hc]; simp [hlast])
    rw [hp.label (j := NativeRustcVmArm.Vm.LanesOf.b3Offset) NativeRustcVmArm.Vm.LanesOf.label_3_at] at hpc'
    refine .done _ (.inr ⟨⟨hb', by rw [x2]; exact hL.x2, ?_, ?_, ?_, by omega⟩, hpc'⟩)
    · have h := hm'.regs .X8 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs] at h
      refine toNat_of_eq h ?_
      rw [toNat_sub_ofNat (by rw [h8]; omega), h8]
      omega
    · have h : (s.data.regs.getXReg .X9).toBitVec =
          rowOf m0 + BitVec.ofNat 64 (8 * (3 * i)) + BitVec.ofInt 64 40 := hm'.regs .X9 _ rfl
      rw [show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, addr_add,
        show 8 * (3 * i) + 40 = 24 * (i + 1) + 16 by omega] at h
      exact h
    · have h : (s.data.regs.getXReg .X10).toBitVec =
          outOf m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 40 := hm'.regs .X10 _ rfl
      rw [show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, addr_add,
        show 24 * i + 40 = 24 * (i + 1) + 16 by omega] at h
      exact h

end

end NativeRustcVmArm.Whir.LanesOf
