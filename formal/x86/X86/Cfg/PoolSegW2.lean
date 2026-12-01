module

public import X86.Cfg.PoolSegW1

/-!
# The workers' segments: the sleep and the check

`seg_wDec` (after `sleeping`'s decrement, to the check load), `seg_wCheck` (after `published`'s check load, to the
sleep or the pickup), `seg_wWake` (from the wake's return to the spin load).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

theorem wW34_ok : (keepsR wW34.S0 [.rsp, .rbx, .r15] && wW34.S0.mem == []) = true := by decide +kernel

theorem wW102_ok : (keepsR wW102.S0 [.rsp, .rbx, .r15] && wW102.S0.mem == [] &&
    wW102.S0.reg .rax == some (.lit 4096)) = true := by decide +kernel

theorem wW36_ok : (keepsR wW36.S0 [.rsp, .rbx, .r15] && wW36.S0.mem == []) = true := by decide +kernel

variable [Host]

theorem seg_wDec {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) (d : WkD) (pub : Nat) (w : Wk)
    (s : MachineState) (_ : wFr c.toEnv d s) (hpc : s.pc = wA c.toEnv 34) (hW : WBase d (seenOf pub w) 0 s) :
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w) .check 35, wW c.toEnv d, wFr c.toEnv d⟩ := by
  letI : XHost := xhOf ‹_›
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  ok_split wW34_ok with hk hm0
  refine ev_lstep (wsegP (reg := false) hs hp hpc nofun nofun hW.rsp hW.fs (L := []) (by simp) 0 wW34
    ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩)
  exact ⟨hpc', WBase.leaf0 hW hm hfs (by simp [keepsR] at hk ⊢; simp_all) hm0⟩

theorem seg_wCheck {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) (d : WkD) (pub : Nat) (w : Wk)
    (s : MachineState) (_ : wFr c.toEnv d s) (hpc : s.pc = wA c.toEnv 36) (hW : WBase d (seenOf pub w) 0 s)
    (hax : rq s .rax = BitVec.ofNat 64 (pub % 2 ^ 32)) :
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w) (if w.cur then .inc else .pickup)
      (if w.cur then 25 else 38), wW c.toEnv d, wFr c.toEnv d⟩ := by
  letI : XHost := xhOf ‹_›
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  have hsl := seen_lt pub w
  ok_split wW36_ok with hk hm0
  have hx := hW.rbx
  simp only [rq] at hx hax
  refine ev_lstep (wsegP (reg := false) hs hp hpc nofun nofun hW.rsp hW.fs (L := []) (by simp) 0 wW36
    ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩)
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp32_eq, wEnv, Env.ofMachine] at hcs
    rw [hx, hax] at hcs
    simp only [BitVec.toNat_ofNat, decide_eq_true_eq] at hcs
    have hcur : w.cur = true := (seen_eq_iff pub w).mp (by omega)
    simp only [hcur, ite_true]
    exact ⟨hpc', WBase.leaf0 hW hm hfs (by simp [keepsR] at hk ⊢; simp_all) hm0⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp32_eq, wEnv, Env.ofMachine] at hcs
    rw [hx, hax] at hcs
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not] at hcs
    have hcur : w.cur = false := by
      cases e : w.cur
      · rfl
      · exact absurd (by have := (seen_eq_iff pub w).mpr e; omega) hcs
    simp only [hcur, Bool.false_eq_true, ite_false]
    exact ⟨hpc', WBase.leaf0 hW hm hfs (by simp [keepsR] at hk ⊢; simp_all) hm0⟩

theorem seg_wWake {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) (d : WkD) (pub : Nat) (w : Wk)
    (s : MachineState) (_ : wFr c.toEnv d s) (hpc : s.pc = wA c.toEnv 102) (hW : WBase d (seenOf pub w) 0 s) :
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w) (.spin spinLimit) 16, wW c.toEnv d,
      wFr c.toEnv d⟩ := by
  letI : XHost := xhOf ‹_›
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  ok_split wW102_ok with hk hm0 hax
  refine ev_lstep (wsegP (reg := false) hs hp hpc nofun nofun hW.rsp hW.fs (L := []) (by simp) 0 wW102
    ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩)
  exact ⟨hpc', WBase.leaf0 hW hm hfs (by simp [keepsR] at hk ⊢; simp_all) hm0, rqw_lit hm hax, le_refl _⟩

end

end X86.Conc.Rel
