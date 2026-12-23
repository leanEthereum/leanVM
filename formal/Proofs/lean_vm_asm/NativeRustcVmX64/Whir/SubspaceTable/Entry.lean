module

public import NativeRustcVmX64.Whir.SubspaceTable.Layer
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names

/-!
# `subspace_table`: from the entry to the turns (x86-64)

`entry` handles the zero dimension, then initializes the layer eight words at a time
and completes the remainder one word at a time.
-/

namespace NativeRustcVmX64.Whir.SubspaceTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SubspaceTable NativeVm.Model
open NativeRustcVm.Whir NativeRustcVmX64.Whir.Leaf
open NativeRustcVm (Region WordAt WordsAt wordOf)
open NativeRustcVmX64.Field (midS frameS frameEnv frame_wf match_frame)
open NativeRustcVmX64.Arrays (stackOk_mono load8_eq load_word wordAt_of_write eval_reg eval_lit
  eval_load eval_add eval_cmp_eq eval_not eval_test apart_symm not_inRange_of_apart
  written_region0)

public section

variable [Host] {k : Nat}

/-- From `b7` (`b8` next) with the first `μ - μ % 8` words set: `Init μ` at `b9`. -/
theorem tail (hp : Placed code k) {m0 : MachineData} (hpre : SubspaceTablePre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b7Offset))
    (hI : Init m0 (muOf m0 / 8 * 8) st.data)
    (hr15 : reg st.data .r15 = fbOf m0 + BitVec.ofNat 64 (552 + 8 * (muOf m0 / 8 * 8)))
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 (muOf m0 / 8 * 8))
    (hrax : reg st.data .rax = BitVec.ofNat 64 (muOf m0 % 8)) (h8 : 0 < muOf m0 % 8) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b9Offset) ∧ Init m0 (muOf m0) s.data)
      st := by
  refine exec_at (hb7 hp) run_b7 (Env.wf_nil _) (by intro l h; cases h) hpc (match_nil _)
    fun st1 hm1 hpc1 ↦ ?_
  have hfr1 := hI.fr.of_block (match_nil _) hm1 (Env.wf_nil _) rfl (after_eq run_b7 ▸ b7_keeps)
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hT0 : TInv m0 0 st1.data := by
    refine ⟨⟨hfr1, ?_, ?_, (Match.reg_eq (r := .rbx) (match_nil _) hm1 rfl rfl).trans hI.rbx,
      hI.hmu⟩, h8, (Match.reg_eq (r := .r15) (match_nil _) hm1 rfl rfl).trans hr15,
      (Match.reg_eq (r := .rdx) (match_nil _) hm1 rfl rfl).trans hrdx,
      (hm1.regs .rsi _ rfl).trans rfl,
      (Match.reg_eq (r := .rax) (match_nil _) hm1 rfl rfl).trans hrax⟩
    · unfold OutAt; rw [hd1]; exact hI.out
    · rw [hd1, Nat.add_zero]; exact hI.layer
  have hpc1' : st1.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b8Offset) := hpc1
  refine Sym.loop (fun n s ↦ ∃ j, n = muOf m0 % 8 - j ∧ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b8Offset) ∧
    TInv m0 j s.data) (fun n s ⟨j, hn, hpc, hT⟩ ↦ ?_) ⟨0, rfl, hpc1', hT0⟩
  have hs := hT.hs
  refine (tturn hp hpre hpc hT).mono fun s' h ↦ ?_
  rcases h with ⟨hpc', hT'⟩ | h
  · exact .inr ⟨_, by have := hT'.hs; omega, j + 1, rfl, hpc', hT'⟩
  · exact .inl h

/-- Initialize the layer for a dimension admitted by the callers. -/
theorem entry (hp : Placed code k) (hmemset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {m0 : MachineData} (hpre : SubspaceTablePre m0) (hmu : muOf m0 ≤ 30) :
    Eventually (step1 Host.exe) (fun s ↦
      s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b9Offset) ∧ Init m0 (muOf m0) s.data)
      ⟨m0, Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b0Offset)⟩ := by
  have hS := hpre.1
  have hF := stack_le.1
  have hmu32 : muOf m0 < 32 := by omega
  have hmu64 : muOf m0 < 2 ^ 64 := (reg m0 .rsi).isLt
  have hmuv : reg m0 .rsi = BitVec.ofNat 64 (muOf m0) := reg_ofNat _
  refine (start hp hmemset hpre).bind fun st ⟨hpc, hfr, hlay, hout, hrbx, hr15⟩ ↦ ?_
  refine exec_at (hb1 hp) run_b1 (Env.wf_nil _) (by intro l h; cases h) hpc (match_nil _)
    fun st2 hm2 hpc2 ↦ ?_
  have hfr2 := hfr.of_block (match_nil _) hm2 (Env.wf_nil _) rfl (after_eq run_b1 ▸ b1_keeps)
  have hd2 : st2.data.dmem = st.data.dmem := hm2.dmem_eq (Env.wf_nil _) rfl
  have e2 : ∀ R ∈ [Reg64.rbx, .r15], reg st2.data R = reg st.data R := by
    intro R hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl <;> exact Match.reg_eq (match_nil _) hm2 rfl rfl
  have hout2 : OutAt m0 st2.data := by unfold OutAt; rw [hd2]; exact hout
  have hlay2 : WordsAt st2.data.dmem (fbOf m0 + 552#64) (initL 0) := by rw [hd2]; exact hlay
  simp only [PcOk] at hpc2
  rw [eval_test, eval_reg, Env.ofMachine_regs, show st.data.regs.get64 .rbx = _ from hrbx,
    hmuv, ofNat_beq hmu64 (by native_decide)] at hpc2
  obtain ⟨hT2, hF2⟩ := Arrays.pc_cond hpc2
  have hinit0 : Init m0 0 st2.data :=
    ⟨hfr2, hout2, hlay2, (e2 .rbx (by simp)).trans hrbx, hmu⟩
  by_cases h0 : muOf m0 = 0
  · exact .done _ ⟨(hT2 (by rw [decide_eq_true_eq]; exact h0)).trans (hp.label NativeRustcVmX64.Vm.SubspaceTable.label_8_at),
      h0 ▸ hinit0⟩
  have hpc2' : st2.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b2Offset) := hF2 (by rw [decide_eq_true_eq]; exact h0)
  -- Split the count into a multiple of eight and the remaining words.
  obtain ⟨hv1, hv2, hv3, hv4⟩ := b3_vals (muOf m0) hmu32 (by omega)
  refine exec_at (hb2 hp) run_b2 (Env.wf_nil _) (by intro l h; cases h) hpc2' (match_nil _)
    fun st3 hm3 hpc3 ↦ ?_
  have hfr3 := hfr2.of_block (match_nil _) hm3 (Env.wf_nil _) rfl (after_eq run_b2 ▸ b2_keeps)
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq (Env.wf_nil _) rfl
  have hrbxv : (Env.ofMachine st2.data []).regs .rbx = BitVec.ofNat 64 (muOf m0) :=
    (e2 .rbx (by simp)).trans (hrbx.trans hmuv)
  have hrcx : (Sym.bin .and .W64 (.lit 2305843009213693951)
      (.bin .add .W64 (.reg .rbx) (.lit 18446744073709551615))).eval (Env.ofMachine st2.data []) =
      BitVec.ofNat 64 (muOf m0 - 1) := by
    simp only [Sym.eval, hrbxv]; exact hv1
  have hrsi3 : reg st3.data .rsi = BitVec.ofNat 64 (muOf m0) := by
    refine (hm3.regs .rsi _ rfl).trans ?_
    show BinOp.apply .add .W64 (Sym.eval _ _) (BitVec.ofNat 64 1) = _
    rw [hrcx, hv2]
  have hrax3 : reg st3.data .rax = BitVec.ofNat 64 (muOf m0 % 8) := by
    refine (hm3.regs .rax _ rfl).trans ?_
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (Sym.eval _ _)
      (BitVec.ofNat 64 1))) (BitVec.ofNat 64 7) = _
    rw [hrcx, hv2, hv3]
  have e3 : ∀ R ∈ [Reg64.rbx, .r15], reg st3.data R = reg st.data R := by
    intro R hR
    rw [← e2 R hR]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl <;> exact Match.reg_eq (match_nil _) hm3 rfl rfl
  have hinit3 : Init m0 0 st3.data :=
    ⟨hfr3, by unfold OutAt; rw [hd3]; exact hout2, by rw [hd3]; exact hlay2,
      (e3 .rbx (by simp)).trans hrbx, hmu⟩
  simp only [PcOk] at hpc3
  rw [eval_not, show (SBool.cmp .ult .W64 (.bin .and .W64 (.lit 2305843009213693951)
      (.bin .add .W64 (.reg .rbx) (.lit 18446744073709551615))) (.lit 7)).eval
        (Env.ofMachine st2.data []) = (BitVec.ofNat 64 (muOf m0 - 1)).ult (BitVec.ofNat 64 7) from
      by rw [← hrcx]; rfl, ult_ofNat (by native_decide), toNat_ofNat_lt (by omega)] at hpc3
  obtain ⟨hT3, hF3⟩ := Arrays.pc_cond hpc3
  by_cases hge : 8 ≤ muOf m0
  · -- `b4`, `b5`: eight words at a time
    have hpc3' : st3.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b4Offset) :=
      (hT3 (by rw [Bool.not_eq_true', decide_eq_false_iff_not]; omega)).trans
        (hp.label NativeRustcVmX64.Vm.SubspaceTable.label_3_at)
    have hwf6 := hfr3.wf (vars := fun _ ↦ 0) (ret := 0) hS hF
    refine exec_at (hb4 hp) run_b4 hwf6 (by intro l h; cases h) hpc3' hfr3.mid_match
      fun st4 hm4 hpc4 ↦ ?_
    have hfr4 := hfr3.of_block hfr3.mid_match hm4 hwf6 rfl (after_eq run_b4 ▸ b4_keeps)
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf6 rfl
    have hV0 : VInv m0 0 st4.data := by
      refine ⟨⟨hfr4, by unfold OutAt; rw [hd4]; exact hinit3.out, by rw [hd4]; exact hinit3.layer,
        (Match.reg_eq (r := .rbx) hfr3.mid_match hm4 rfl rfl).trans hinit3.rbx, hmu⟩, rfl,
        by omega, ?_, (hm4.regs .rdx _ rfl).trans rfl, ?_, ?_⟩
      · refine (hm4.regs .r15 _ rfl).trans ?_
        exact ptr0_eval (o := 552)
      · refine (hm4.regs .rsi _ rfl).trans ?_
        show BinOp.apply .and .W64 (reg st3.data .rsi) (BitVec.ofNat 64 18446744073709551608) = _
        rw [hrsi3, hv4]
      · exact (Match.reg_eq (r := .rax) hfr3.mid_match hm4 rfl rfl).trans hrax3
    have hpc4' : st4.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b5Offset) := hpc4
    have hloop := Sym.loop (tr := step1 Host.exe)
      (Q := fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b6Offset) ∧ Init m0 (muOf m0 / 8 * 8) s.data ∧
        reg s.data .r15 = fbOf m0 + BitVec.ofNat 64 (552 + 8 * (muOf m0 / 8 * 8)) ∧
        reg s.data .rdx = BitVec.ofNat 64 (muOf m0 / 8 * 8) ∧
        reg s.data .rax = BitVec.ofNat 64 (muOf m0 % 8))
      (fun n s ↦ ∃ d, n = muOf m0 - d ∧ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b5Offset) ∧ VInv m0 d s.data)
      (fun n s ⟨d, hn, hpc, hV⟩ ↦ by
        have := hV.hlt
        refine (vturn hp hpre hpc hV).mono fun s' h ↦ ?_
        rcases h with ⟨hpc', hV'⟩ | h
        · exact .inr ⟨_, by omega, d + 8, rfl, hpc', hV'⟩
        · exact .inl h) (n := muOf m0 - 0) ⟨0, rfl, hpc4', hV0⟩
    refine hloop.bind fun s ⟨hpc5, hI5, hr155, hrdx5, hrax5⟩ ↦ ?_
    -- `b6`: the rest
    refine exec_at (hb6 hp) run_b6 (Env.wf_nil _) (by intro l h; cases h) hpc5 (match_nil _)
      fun st6 hm6 hpc6 ↦ ?_
    have hfr6 := hI5.fr.of_block (match_nil _) hm6 (Env.wf_nil _) rfl (after_eq run_b6 ▸ b6_keeps)
    have hd6 : st6.data.dmem = s.data.dmem := hm6.dmem_eq (Env.wf_nil _) rfl
    have hI6 : Init m0 (muOf m0 / 8 * 8) st6.data :=
      ⟨hfr6, by unfold OutAt; rw [hd6]; exact hI5.out, by rw [hd6]; exact hI5.layer,
        (Match.reg_eq (r := .rbx) (match_nil _) hm6 rfl rfl).trans hI5.rbx, hmu⟩
    simp only [PcOk] at hpc6
    rw [eval_test, eval_reg, Env.ofMachine_regs, show s.data.regs.get64 .rax = _ from hrax5,
      ofNat_beq (by omega) (by native_decide)] at hpc6
    obtain ⟨hT6, hF6⟩ := Arrays.pc_cond hpc6
    by_cases hz : muOf m0 % 8 = 0
    · exact .done _ ⟨(hT6 (by rw [decide_eq_true_eq]; exact hz)).trans
        (hp.label NativeRustcVmX64.Vm.SubspaceTable.label_8_at), (show muOf m0 / 8 * 8 = muOf m0 by omega) ▸ hI6⟩
    · exact (tail hp hpre (hF6 (by rw [decide_eq_true_eq]; exact hz)) hI6
        ((Match.reg_eq (r := .r15) (match_nil _) hm6 rfl rfl).trans hr155)
        ((Match.reg_eq (r := .rdx) (match_nil _) hm6 rfl rfl).trans hrdx5)
        ((Match.reg_eq (r := .rax) (match_nil _) hm6 rfl rfl).trans hrax5) (by omega))
  · -- `b3`: one word at a time from the first
    have hpc3' : st3.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b3Offset) :=
      hF3 (by rw [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; omega)
    refine exec_at (hb3 hp) run_b3 (Env.wf_nil _) (by intro l h; cases h) hpc3' (match_nil _)
      fun st4 hm4 hpc4 ↦ ?_
    have hfr4 := hfr3.of_block (match_nil _) hm4 (Env.wf_nil _) rfl (after_eq run_b3 ▸ b3_keeps)
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq (Env.wf_nil _) rfl
    have hq : muOf m0 / 8 * 8 = 0 := by omega
    simp only [PcOk] at hpc4
    refine (tail hp hpre (hpc4.trans (hp.label NativeRustcVmX64.Vm.SubspaceTable.label_6_at)) ?_ ?_ ?_ ?_ (by omega))
    · rw [hq]
      exact ⟨hfr4, by unfold OutAt; rw [hd4]; exact hinit3.out, by rw [hd4]; exact hinit3.layer,
        (Match.reg_eq (r := .rbx) (match_nil _) hm4 rfl rfl).trans hinit3.rbx, hmu⟩
    · rw [hq, Nat.mul_zero, Nat.add_zero]
      exact (Match.reg_eq (r := .r15) (match_nil _) hm4 rfl rfl).trans ((e3 .r15 (by simp)).trans hr15)
    · rw [hq]; exact (hm4.regs .rdx _ rfl).trans rfl
    · exact (Match.reg_eq (r := .rax) (match_nil _) hm4 rfl rfl).trans hrax3

end

end NativeRustcVmX64.Whir.SubspaceTable
