module

public import X86.Cfg.PoolSegW14

/-!
# The workers' segments: the counter

`seg_wCtr` (after a load of `counter`, to the claim or `fin`).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

variable [Host]

theorem seg_wCtr {c : Ctx} (hc : CtxOk c) (hT0 : 0 < c.T) (hp : Placed code c.kw) (d : WkD) (pub : Nat) (w : Wk)
    (q ctr : Nat) (hq : q = 43 ∨ q = 55) (hctr : ctr < 2 ^ 64) (s : MachineState) (_ : wFr c.toEnv d s)
    (hpc : s.pc = wA c.toEnv (q + 1)) (hW : WBase d (seenOf pub w) 0 s) (hD : wDrain c (q = 55) s)
    (hax : rq s .rax = BitVec.ofNat 64 ctr) :
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w)
      (if c.F.n ≤ ctr then .fin else .claim (batch (c.F.n - ctr) (4 * c.T)))
      (if c.F.n ≤ ctr then 94 else 76), wW c.toEnv d, wFr c.toEnv d⟩ := by
  letI : XHost := xhOf ‹_›
  refine ev_lstep ?_
  rcases hq with rfl | rfl
  · exact wCtr43 hc hp hT0 hctr hpc hW hD hax
  · exact wCtr55 hc hp hT0 hctr hpc hW hD hax

end

end X86.Conc.Rel
