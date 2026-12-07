module

public import NativeRustcX64.XmssVerify.Parse.Prologue

/-!
# The parse, part 2: the chain values' copy loop (`b1`, x86-64)

Turn `j` copies the signature's 64 bytes at `20 + 64 j` (RSI) to the frame's `1776 + 64 j`
(`1708 + RSP + RCX`), RSI and RCX step by 64; after 16 turns (RCX `1092`) the 1024 bytes of the
chain values are at `1776`, RSI at the path (`sigPtr + 1044`), RAX at the last turn's
(`sigPtr + 980`). Result: `LS2` at `b2` (`copy_loop`).
-/

namespace NativeRustcX64.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **After the copy loop** (`b2`): the chain values at `1776`, RSI the path, RAX the
signature's `980`, RDX the signature, R13 the leaf index, RBP `96`. -/
def LS2 (r : Run) (m : MachineData) : Prop :=
  r.Frame m ∧ Keep r m.dmem ∧ BytesAt m.dmem (r.off 1776) (slice r.sigB 20 1024) ∧
    Run.RegIs m .rsi (r.sigPtr + BitVec.ofNat 64 1044) ∧
    Run.RegIs m .rax (r.sigPtr + BitVec.ofNat 64 980) ∧ Run.RegIs m .rdx r.sigPtr ∧
    Run.RegIs m .r13 r.eReg ∧ Run.RegIs m .rbp (r.off 96)

end

public section

theorem slice_add (b : List UInt8) (o n k : Nat) :
    slice b o (n + k) = slice b o n ++ slice b (o + n) k := by
  simp only [slice]
  rw [List.take_add, List.drop_drop]

variable (r : Run) [Host]

/-- **Turn `j` of the copy loop**: the next 64 bytes copied; back to `b1`, or after the last
turn on to `b2`. -/
theorem copy_turn (hp : Placed code r.k) (hpre : r.Pre) {j : Nat} (hj : j < 16)
    {m : MachineData} (h : LS r j m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = r.pc b2Offset ∧ LS2 r st.data) ∨
      (j + 1 < 16 ∧ st.pc = r.pc b1Offset ∧ LS r (j + 1) st.data)) ⟨m, r.pc b1Offset⟩ := by
  obtain ⟨hF, ⟨h8, h80⟩, hdst, hsi, hcx, hdx, h13, hbp⟩ := h
  have hk : b1.IsInfixAt Host.prog (r.k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hm := match_turn r hpre hF hsi hcx
  have hwf := wfTurn r hpre hF hj
  refine exec_then hk run_b1 hwf (fun _ h ↦ nomatch h) hm fun st hm' hpc ↦ ?_
  have hreg := keepsRegs_regs (rs := [.rsp, .rdx, .r13, .rbp]) hm hm' (by decide)
  obtain ⟨hF', hout⟩ := frame_of_hull r hpre hF (ri := 1) (d := 1776 + 64 * j) (lo := 0)
    (hi := 64) rfl le_rfl (Nat.zero_le _) (by omega) hm' hwf (by decide)
    (by rw [rspOf, hreg .rsp (by simp)]; exact hF.1)
  rw [Nat.add_zero, Nat.sub_zero] at hout
  have hl : ∀ {o n : Nat}, o + n ≤ 1556 → (slice r.sigB o n).length = n :=
    fun h ↦ length_slice (by rw [r.hsig]; exact h)
  have h8' := fact_keep r hpre h8 hout (by rw [length_wordBytes]; omega)
    (by rw [length_wordBytes]; omega) (by omega)
  have h80' := fact_keep r hpre h80 hout (by rw [r.hpk]; omega) (by rw [r.hpk]; omega) (by omega)
  have hnew : BytesAt st.data.dmem (r.off (1776 + 64 * j)) (slice r.sigB (20 + 64 * j) 64) := by
    have := copy hm' (r := 1) (o := 0) (r' := 0) (o' := 0) (n := 64) rfl (by decide) (by decide)
      (hl (by omega)) (bytesAt_add_zero (bytesAt_slice (r.sig_at hpre hF.2.2.1) (20 + 64 * j) 64
        (by rw [r.hsig]; omega)))
    rwa [Run.off_add, Nat.add_zero] at this
  have hdst' : BytesAt st.data.dmem (r.off 1776) (slice r.sigB 20 (64 * (j + 1))) := by
    rw [show 64 * (j + 1) = 64 * j + 64 by omega, slice_add]
    refine BytesAt.append (fact_keep r hpre hdst hout (by rw [hl (by omega)]; omega)
      (by rw [hl (by omega)]; omega) (by omega)) ?_
    rw [hl (by omega), Run.off_add]
    exact hnew
  have hrdx : Run.RegIs st.data .rdx r.sigPtr := (hreg .rdx (by simp)).trans hdx
  have hr13 : Run.RegIs st.data .r13 r.eReg := (hreg .r13 (by simp)).trans h13
  have hrbp : Run.RegIs st.data .rbp (r.off 96) := (hreg .rbp (by simp)).trans hbp
  have hrsi : Run.RegIs st.data .rsi (r.sigPtr + BitVec.ofNat 64 (20 + 64 * (j + 1))) :=
    (hm'.regs .rsi _ rfl).trans (by
      rw [eval_ptr rfl, show BitVec.ofInt 64 64 = BitVec.ofNat 64 64 from rfl]
      bv_lin)
  have hrax : Run.RegIs st.data .rax (r.sigPtr + BitVec.ofNat 64 (20 + 64 * j)) :=
    (hm'.regs .rax _ rfl).trans (by rw [eval_ptr rfl]; simp)
  have hv : Sym.eval (envTurn r m j) (.bin .add .W64 (.lit 64) (.reg .rcx)) =
      BitVec.ofNat 64 (68 + 64 * (j + 1)) := by
    sym_simp
    simp only [Env.ofMachine_regs]
    show BitVec.ofNat 64 64 + reg m .rcx = _
    rw [show reg m .rcx = _ from hcx]
    bv_lin
  obtain ⟨hne, heq⟩ := loop_exit hpc hv (by omega) (by decide)
  by_cases hj1 : j + 1 < 16
  · refine .done _ (Or.inr ⟨hj1, ?_, hF', ⟨h8', h80'⟩, hdst', hrsi,
      (hm'.regs .rcx _ rfl).trans hv, hrdx, hr13, hrbp⟩)
    rw [hne (by omega), labelAt r hp b1_in_code rfl]
  · obtain rfl : j = 15 := by omega
    exact .done _ (Or.inl ⟨pc_next r (heq rfl) rfl, hF', ⟨h8', h80'⟩, hdst', hrsi, hrax, hrdx,
      hr13, hrbp⟩)

/-- **The copy loop** (`b1`): from `LS r 0`, the 16 turns, `LS2` at `b2`. -/
theorem copy_loop (hp : Placed code r.k) (hpre : r.Pre) {m : MachineData} (h : LS r 0 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b2Offset ∧ LS2 r st.data)
      ⟨m, r.pc b1Offset⟩ :=
  count_loop (σ := MachineState) (P := fun j st ↦ st.pc = r.pc b1Offset ∧ LS r j st.data) 16
    (fun j st hj ⟨hpc, h⟩ ↦ by
      obtain ⟨m, pc⟩ := st
      simp only at hpc
      subst hpc
      exact copy_turn r hp hpre hj h)
    (j := 0) (s := ⟨m, r.pc b1Offset⟩) (by decide) ⟨rfl, h⟩

end

end NativeRustcX64.XmssVerifyProof.Parse
