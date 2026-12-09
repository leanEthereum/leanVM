module

public import NativeRustcX64.SphincsVerify.Layers.Eval
public import NativeRustcX64.SphincsVerify.Layers.Exec

/-!
# The tag byte's test (x86-64)

After `wots_leaf` the byte at `3272` is `1` when a codeword was found, else `0`: `tag_block` runs a
block `cmpb $1, 3272(%rsp); jne fail` from a state of the frame: it keeps the memory and the
registers, and goes to the failure label unless the byte is `1`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.SphincsVerifyProof.Parse
  NativeRustcX64.Sphincs.SphincsVerify

public section

/-- The test's value: the jump is taken unless the byte is `1`. -/
theorem tag_eval [Labels] (env : Env) {t : UInt8} (h : env.load 0 3272 1 = BitVec.ofNat 64 t.toNat) :
    (SBool.cmp .eq .W8 (.load 0 3272 1) (.lit 1)).not.eval env = decide (t ≠ 1) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, h, low, Width.bits]
  have ht := t.toNat_lt
  by_cases h1 : t = 1
  · subst h1
    decide
  · have : t.toNat ≠ 1 := fun e ↦ h1 (UInt8.toNat_inj.mp e)
    simp only [h1, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_false_eq_true]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

variable (r : Run) [Host]

/-- **The tag byte's test**: from a state of the frame whose byte at `3272` is `t`, the memory and
the registers are kept; the pc is `jn` when `t = 1`, else `jf`. -/
theorem tag_block (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive} {jd jn jf : Nat}
    {lab : Label} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    (hlab : Labels.label lab = r.pc jf) {S' : SState}
    (hx : exec ds (fS []) = some (S', .cond (SBool.cmp .eq .W8 (.load 0 3272 1) (.lit 1)).not lab))
    (hkeep : keepsRegs [.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp] (fS []) S' = true)
    (hmem : S'.mem = []) {m : MachineData} (hF : r.Frame m) {t : UInt8}
    {rest : List UInt8} (hbyte : BytesAt m.dmem (r.off 3272) (t :: rest)) :
    Eventually (step1 Host.exe) (fun st ↦ st.data.dmem = m.dmem ∧
      (∀ x ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp], st.data.regs.get64 x = m.regs.get64 x) ∧
      (t = 1 → st.pc = r.pc jn) ∧ (t ≠ 1 → st.pc = r.pc jf)) ⟨m, r.pc jd⟩ := by
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hk' : ds.IsInfixAt (Host.prog) (r.k + jd) := hb.trans hp.1 (by rintro rfl; cases hx)
  have hm₀ := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  refine exec_then hk' hx hwf (fun _ h ↦ nomatch h) hm₀ fun st hm' hpc ↦ ?_
  have hb1 : BytesAt m.dmem (r.off 3272) [t] := fun i hi ↦ by
    have : i = 0 := by simpa using hi
    subst this
    exact hbyte 0 (by simp)
  have hload : (r.env m (fun _ ↦ 0) 0).load 0 3272 1 = BitVec.ofNat 64 t.toNat := by
    rw [Sym.Env.load_of_bytesAt (n := 1) rfl (by rw [Run.env_base0]; exact hb1), ofBytes_eq_leNat]
    simp [leNat]
  have hc := tag_eval (r.env m (fun _ ↦ 0) 0) hload
  simp only [PcOk] at hpc
  rw [hc] at hpc
  refine .done _ ⟨hm'.dmem_eq hwf hmem, keepsRegs_regs hm₀ hm' hkeep, ?_, ?_⟩
  · intro h1
    subst h1
    exact pc_next r (by simpa using hpc) hjn
  · intro h1
    rw [hpc]
    simpa [h1] using hlab

end

end NativeRustcX64.SphincsVerifyProof.Layers
