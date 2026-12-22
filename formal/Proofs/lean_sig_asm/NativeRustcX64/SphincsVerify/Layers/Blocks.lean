module

public import NativeRustcX64.SphincsVerify.Layers.Held
public import NativeRustcX64.SphincsVerify.Layers.Exec
public import NativeRustcX64.SphincsVerify.Epilogue

/-!
# Blocks that only test (x86-64)

`tag_block`: `cmpb $1, 9944(%rsp); jne fail` after `wots_leaf` (the output's tag byte). `cmp_block`: a
block of the frame ending in a `cmpb` and a jump to the failure label with no store. Each keeps the
memory and the registers and goes to the failure label unless its test passes.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

public section

theorem pc_next (r : Run) [Host] {st : MachineState} {a b : Nat} {ds : List Directive}
    (h : st.pc = Host.addrOf (r.k + a + ds.length)) (hb : a + ds.length = b) : st.pc = r.pc b := by
  rw [h, Nat.add_assoc, hb]
  rfl

theorem Frame_of_same (r : Run) [Kraken.Labels] {m m' : MachineData} (hF : r.Frame m)
    (hd : m'.dmem = m.dmem) (hsp : m'.regs.get64 .rsp = m.regs.get64 .rsp) : r.Frame m' :=
  ⟨hsp.trans hF.1, hd ▸ hF.2.1, hd ▸ hF.2.2.1, hd ▸ hF.2.2.2⟩

/-- The test's value: the jump is taken unless the byte is `1`. -/
theorem tag_eval [Kraken.Labels] (env : Env) {t : UInt8} (h : env.load 0 9944 1 = BitVec.ofNat 64 t.toNat) :
    (SBool.cmp .eq .W8 (.load 0 9944 1) (.lit 1)).not.eval env = decide (t ≠ 1) := by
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

/-- The lowest byte of a loaded value is the first loaded byte. -/
theorem low8_load [Kraken.Labels] (env : Env) {r o n : Nat} {a : UInt8} {rest : List UInt8}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) (a :: rest))
    (hn : (a :: rest).length = n) :
    low .W8 (env.load r o n) = BitVec.ofNat 8 a.toNat := by
  rw [Sym.Env.load_of_bytesAt hn h, ofBytes_eq_leNat]
  apply BitVec.eq_of_toNat_eq
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat, leNat, List.foldr_cons]
  have := a.toNat_lt
  omega

theorem low8_zext8 (x : BitVec 64) : low .W8 (UnOp.apply (.zext .W8) .W32 x) = low .W8 x := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, ext, low, Width.bits]

theorem cmp_not_eval [Kraken.Labels] (env : Env) {X Y : Sym} {a b : UInt8}
    (hX : low .W8 (X.eval env) = BitVec.ofNat 8 a.toNat)
    (hY : low .W8 (Y.eval env) = BitVec.ofNat 8 b.toNat) :
    (SBool.cmp .eq .W8 X Y).not.eval env = decide (a ≠ b) := by
  simp only [SBool.eval, CmpOp.apply, hX, hY]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  by_cases h : a = b
  · subst h
    simp
  · have : a.toNat ≠ b.toNat := fun e ↦ h (UInt8.toNat_inj.mp e)
    have h2 : BitVec.ofNat 8 a.toNat ≠ BitVec.ofNat 8 b.toNat := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega
    simp only [h, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_false_eq_true]
    exact h2

theorem bytesAt_get {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (k : Nat)
    (hk : k < bs.length) : BytesAt d (a + BitVec.ofNat 64 k) [bs[k]] := fun i hi ↦ by
  have : i = 0 := by simpa using hi
  subst this
  simpa using h k hk

variable (r : Run) [Host]

/-- **The tag byte's test**: from a state of the frame whose byte at `9944` is `t`, the memory and
the registers are kept; the pc is `jn` when `t = 1`, else `jf`. -/
theorem tag_block (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive} {jd jn jf : Nat}
    {lab : Label} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    (hlab : Kraken.Labels.label! lab = r.pc jf) {S' : SState}
    (hx : exec ds (fS []) = some (S', .cond (SBool.cmp .eq .W8 (.load 0 9944 1) (.lit 1)).not lab))
    (hkeep : keepsRegs [.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp] (fS []) S' = true)
    (hmem : S'.mem = []) {m : MachineData} (hF : r.Frame m) {t : UInt8}
    {rest : List UInt8} (hbyte : BytesAt m.dmem (r.off 9944) (t :: rest)) :
    Eventually (step1 Host.exe) (fun st ↦ st.data.dmem = m.dmem ∧
      (∀ x ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp], st.data.regs.get64 x = m.regs.get64 x) ∧
      (t = 1 → st.pc = r.pc jn) ∧ (t ≠ 1 → st.pc = r.pc jf)) ⟨m, r.pc jd⟩ := by
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hk' : ds.IsInfixAt (Host.prog) (r.k + jd) := hb.trans hp.1 (by rintro rfl; cases hx)
  have hm₀ := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  refine exec_then hk' hx hwf (fun _ h ↦ nomatch h) hm₀ fun st hm' hpc ↦ ?_
  have hb1 : BytesAt m.dmem (r.off 9944) [t] := fun i hi ↦ by
    have : i = 0 := by simpa using hi
    subst this
    exact hbyte 0 (by simp)
  have hload : (r.env m (fun _ ↦ 0) 0).load 0 9944 1 = BitVec.ofNat 64 t.toNat := by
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

/-- **A comparison block**: from a state of the frame, memory and registers are kept; the pc is
`jn` when the two bytes `a`, `b` are equal, else `jf`. -/
theorem cmp_block (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive} {jd jn jf : Nat}
    {lab : Label} {X Y : Sym} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    (hlab : Kraken.Labels.label! lab = r.pc jf) {S' : SState}
    (hx : exec ds (fS []) = some (S', .cond (SBool.cmp .eq .W8 X Y).not lab))
    (hkeep : keepsRegs [.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp] (fS []) S' = true)
    (hmem : S'.mem = []) {m : MachineData} (hF : r.Frame m) {a b : UInt8}
    (hX : low .W8 (X.eval (r.env m (fun _ ↦ 0) 0)) = BitVec.ofNat 8 a.toNat)
    (hY : low .W8 (Y.eval (r.env m (fun _ ↦ 0) 0)) = BitVec.ofNat 8 b.toNat) :
    Eventually (step1 Host.exe) (fun st ↦ st.data.dmem = m.dmem ∧
      (∀ x ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp], st.data.regs.get64 x = m.regs.get64 x) ∧
      (a = b → st.pc = r.pc jn) ∧ (a ≠ b → st.pc = r.pc jf)) ⟨m, r.pc jd⟩ := by
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hk' : ds.IsInfixAt (Host.prog) (r.k + jd) := hb.trans hp.1 (by rintro rfl; cases hx)
  have hm₀ := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  refine exec_then hk' hx hwf (fun _ h ↦ nomatch h) hm₀ fun st hm' hpc ↦ ?_
  have hc := cmp_not_eval (r.env m (fun _ ↦ 0) 0) hX hY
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
