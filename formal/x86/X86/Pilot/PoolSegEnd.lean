module

public import X86.Cfg.PoolSegAll
public import X86.Pilot.PoolEndEnv

/-!
# The pool's segments at the end statement's environment

`poolSegs_end`: `PoolSegs c` for every context over `endEnv` (`dispatchSpecMT_end`'s `hseg`), from the ingested
program, the statics at their addresses in the binary, `ConcEnv` (`IN_TASK` in the TLS block) and the program's labels
below `2^32` (`X86.End.Args.labelsLow`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.EndMT X86.Conc.Pool X86.Pilot.PoolEnd

@[expose] public section

variable [Host]

/-- **The pool's segments at the end statement's environment.** -/
theorem poolSegs_end (h : Host.prog = X86.Code.prog) (hst : X86.Code.statics.AtBinary) {stk : Nat}
    {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} (hce : ConcEnv stk img errno)
    (hlow : ∀ (l : Label) (k : Nat), Host.prog[k]? = some (.label l) → (Labels.label l).toBitVec.toNat < 2 ^ 32)
    (stack : Nat) : ∀ c : Ctx, c.toEnv = endEnv stk img errno stack → CtxOk c → PoolSegs c := by
  intro c he hc
  have e : ∀ f : Env → Nat, f c.toEnv = f (endEnv stk img errno stack) := fun f ↦ by rw [he]
  have himg : c.img = img := by
    have := congrArg Env.img he
    exact this
  refine poolSegs_bin h hc (e Env.kd) (e Env.kw) (e Env.ks) (fun fs ↦ ?_) hst hlow
  rw [himg]
  exact inTask_tls hce.inTask.1 hce.inTask.2 fs

end

end X86.Conc.Rel
