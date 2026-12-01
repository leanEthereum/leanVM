module

public import X86.Cfg.PoolSegW8

/-!
# The workers' segments: the batch after the division

`wPost64` (from `divq`'s successor, directive 68) and `wPost32` (from `divl`'s, 89) to the claim's `xadd`:
the batch `batch rem f`, in `rax` and `rsi`.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

/-- The `cmova`'s result: `r15` if `rbp > rcx`, else `a`. -/
def cmovaE (a : Sym) : Sym :=
  .ite ((SBool.cmp .ult .W64 (.reg .rbp) (.reg .rcx)).not.and (SBool.cmp .eq .W64 (.reg .rbp) (.reg .rcx)).not)
    (.reg .r15) a

theorem wW68_ok0 : (keepsR wW68.S0 [.rsp, .rbx, .r15, .r12, .r13, .r14, .rbp, .rcx] && wW68.S0.mem == [] &&
    wW68.S0.reg .rax == some (cmovaE (.reg .rax)) && wW68.S0.reg .rsi == some (cmovaE (.reg .rax))) = true := by
  decide +kernel

theorem wW68_ok1 : (keepsR wW68.S1 [.rsp, .rbx, .r15, .r12, .r13, .r14, .rbp, .rcx] && wW68.S1.mem == [] &&
    wW68.S1.reg .rax == some (cmovaE (.lit 4096)) && wW68.S1.reg .rsi == some (cmovaE (.lit 4096))) = true := by
  decide +kernel

variable [Host]

/-- The value of `cmova`'s result. -/
theorem cmovaE_val {f rem : Nat} (hf : f < 2 ^ 64) (hr : rem < 2 ^ 64) (a : Sym) (v : BitVec 64) (env : Sym.Env)
    (hbp : env.regs .rbp = BitVec.ofNat 64 f) (hcx : env.regs .rcx = BitVec.ofNat 64 rem)
    (h15 : env.regs .r15 = 1#64) (ha : a.eval env = v) :
    (cmovaE a).eval env = if f > rem then 1#64 else v := by
  have hne : (BitVec.ofNat 64 f == BitVec.ofNat 64 rem) = decide (f = rem) := by
    by_cases e : f = rem
    · simp [e]
    · have : BitVec.ofNat 64 f ≠ BitVec.ofNat 64 rem := fun h ↦ e (by
        have := congrArg BitVec.toNat h
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hr] using this)
      simp [this, e]
  have hc : ((SBool.cmp .ult .W64 (.reg .rbp) (.reg .rcx)).not.and
      (SBool.cmp .eq .W64 (.reg .rbp) (.reg .rcx)).not).eval env = decide (f > rem) := by
    simp only [SBool.eval, Sym.eval, X86.Auto.cmp_ult, X86.Auto.cmp_eq, hbp, hcx,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hr, hne]
    by_cases h : rem < f
    · simp [h, show f ≠ rem by omega, show ¬ f < rem by omega]
    · by_cases e : f = rem
      · simp [e]
      · simp [h, e, show f < rem by omega]
  simp only [cmovaE, Sym.eval, hc, h15, ha]
  by_cases h : f > rem <;> simp [h]

end

end X86.Conc.Rel
