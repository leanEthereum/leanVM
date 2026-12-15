module

public import NativeRustcX64.XmssVerify.Parse.Prologue

/-!
# The parse, part 2: the chain values' copy loop (`b1`, x86-64)

Turn `j` copies the signature's 80 bytes at `20 + 80 j` (`20 + R13 + RCX`) to the frame's
`2736 + 80 j` (`2736 + RSP + RCX`), RAX takes RCX and RCX steps by 80; after 20 turns (RCX `1600`)
the 1600 bytes of the chain values are at `2736` and RAX is the last turn's RCX, `1520`. Result:
`LS2` at `b2` (`copy_loop`).
-/

namespace NativeRustcX64.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **After the copy loop** (`b2`): the chain values at `2736`, RAX `1520`, the registers
`Regs`. -/
def LS2 (r : Run) (m : MachineData) : Prop :=
  r.Frame m ∧ Keep r m.dmem ∧ BytesAt m.dmem (r.off 2736) (slice r.sigB 20 1600) ∧
    Run.RegIs m .rax (BitVec.ofNat 64 1520) ∧ Regs r m

end

public section

theorem slice_add (b : List UInt8) (o n k : Nat) :
    slice b o (n + k) = slice b o n ++ slice b (o + n) k := by
  simp only [slice]
  rw [List.take_add, List.drop_drop]

variable (r : Run) [Host]

/-- **Turn `j` of the copy loop**: the next 80 bytes copied; back to `b1`, or after the last
turn on to `b2`. -/
theorem copy_turn (hp : Placed code r.k) (hpre : r.Pre) {j : Nat} (hj : j < 20)
    {m : MachineData} (h : LS r j m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = r.pc b2Offset ∧ LS2 r st.data) ∨
      (j + 1 < 20 ∧ st.pc = r.pc b1Offset ∧ LS r (j + 1) st.data)) ⟨m, r.pc b1Offset⟩ := by
  obtain ⟨hF, h160, hdst, hcx, h13, h12, hbx, hbp, h15⟩ := h
  have hk : b1.IsInfixAt Host.prog (r.k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hm := match_turn r hpre hF h13 hcx
  have hwf := wfTurn r hpre hF hj
  refine exec_then hk run_b1 hwf (fun _ h ↦ nomatch h) hm fun st hm' hpc ↦ ?_
  have hreg := keepsRegs_regs (rs := [.rsp, .r13, .r12, .rbx, .rbp, .r15]) hm hm' (by decide)
  obtain ⟨hF', hout⟩ := frame_of_hull r hpre hF (ri := 1) (d := 2736 + 80 * j) (lo := 0)
    (hi := 80) rfl le_rfl (Nat.zero_le _) (by omega) hm' hwf (by decide)
    (by rw [rspOf, hreg .rsp (by simp)]; exact hF.1)
  rw [Nat.add_zero, Nat.sub_zero] at hout
  have hl : ∀ {o n : Nat}, o + n ≤ 2260 → (slice r.sigB o n).length = n :=
    fun h ↦ length_slice (by rw [r.hsig]; exact h)
  have h160' := fact_keep r hpre h160 hout (by rw [r.hpk]; omega) (by rw [r.hpk]; omega) (by omega)
  have hnew : BytesAt st.data.dmem (r.off (2736 + 80 * j)) (slice r.sigB (20 + 80 * j) 80) := by
    have := bytesAt_copiesLoads hm' (r := 1) (o := 0) (r' := 0) (o' := 0) (n := 80) rfl (by decide) (by decide)
      (hl (by omega)) (bytesAt_add_zero (bytesAt_slice (r.sig_at hpre hF.2.2.1) (20 + 80 * j) 80
        (by rw [r.hsig]; omega)))
    rwa [Run.off_add, Nat.add_zero] at this
  have hdst' : BytesAt st.data.dmem (r.off 2736) (slice r.sigB 20 (80 * (j + 1))) := by
    rw [show 80 * (j + 1) = 80 * j + 80 by omega, slice_add]
    refine BytesAt.append (fact_keep r hpre hdst hout (by rw [hl (by omega)]; omega)
      (by rw [hl (by omega)]; omega) (by omega)) ?_
    rw [hl (by omega), Run.off_add]
    exact hnew
  have hregs : Regs r st.data :=
    ⟨(hreg .r13 (by simp)).trans h13, (hreg .r12 (by simp)).trans h12,
      (hreg .rbx (by simp)).trans hbx, (hreg .rbp (by simp)).trans hbp,
      (hreg .r15 (by simp)).trans h15⟩
  have hrax : Run.RegIs st.data .rax (BitVec.ofNat 64 (80 * j)) :=
    (hm'.regs .rax _ rfl).trans (by sym_simp; exact hcx)
  have hv : Sym.eval (envTurn r m j) (.bin .add .W64 (.reg .rcx) (.lit 80)) =
      BitVec.ofNat 64 (80 * (j + 1)) := by
    sym_simp
    simp only [Env.ofMachine_regs]
    show reg m .rcx + BitVec.ofNat 64 80 = _
    rw [show reg m .rcx = _ from hcx]
    bv_lin
  obtain ⟨hne, heq⟩ := loop_exit hpc hv (by omega) (by decide)
  by_cases hj1 : j + 1 < 20
  · refine .done _ (Or.inr ⟨hj1, ?_, hF', h160', hdst', (hm'.regs .rcx _ rfl).trans hv, hregs⟩)
    rw [hne (by omega), labelAt r hp b1_in_code rfl]
  · obtain rfl : j = 19 := by omega
    exact .done _ (Or.inl ⟨pc_next r (heq rfl) rfl, hF', h160', hdst', hrax, hregs⟩)

/-- **The copy loop** (`b1`): from `LS r 0`, the 20 turns, `LS2` at `b2`. -/
theorem copy_loop (hp : Placed code r.k) (hpre : r.Pre) {m : MachineData} (h : LS r 0 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b2Offset ∧ LS2 r st.data)
      ⟨m, r.pc b1Offset⟩ :=
  count_loop (σ := MachineState) (P := fun j st ↦ st.pc = r.pc b1Offset ∧ LS r j st.data) 20
    (fun j st hj ⟨hpc, h⟩ ↦ by
      obtain ⟨m, pc⟩ := st
      simp only at hpc
      subst hpc
      exact copy_turn r hp hpre hj h)
    (j := 0) (s := ⟨m, r.pc b1Offset⟩) (by decide) ⟨rfl, h⟩

end

end NativeRustcX64.XmssVerifyProof.Parse
