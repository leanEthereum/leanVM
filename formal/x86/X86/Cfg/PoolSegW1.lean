module

public import X86.Cfg.PoolSegWWalks
public import X86.Cfg.PoolSteps

/-!
# The workers' segments: the spin

`seg_wSpin`: after `published`'s spin load (17), the compare with `seen`, `pause`, the count, to the next spin load
or the check load.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

theorem wW17_ok : (keepsR wW17.S0 [.rsp, .rax, .rbx, .r15] && wW17.S0.mem == []) = true := by decide +kernel

theorem wW20_ok : (keepsR wW20.S0 [.rsp, .rbx, .r15] && wW20.S0.mem == [] &&
    wW20.S0.reg .rax == some (.bin .sub .W32 (.reg .rax) (.lit 1))) = true := by decide +kernel

theorem wcode19 : code.drop 19 = .instr (.regular .W64 .W64 .pause) :: code.drop 20 := by rfl

theorem seen_lt (pub : Nat) (w : Wk) : seenOf pub w < 2 ^ 32 := by
  unfold seenOf behind
  split <;> omega

/-- `seen` is `published` exactly when the worker is current. -/
theorem seen_eq_iff (pub : Nat) (w : Wk) : seenOf pub w = pub % 2 ^ 32 ↔ w.cur = true := by
  unfold seenOf behind
  split
  · simp_all
  · rename_i h
    simp only [h, Bool.false_eq_true, iff_false]
    omega

variable [Host]

theorem seg_wSpin {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) (d : WkD) (pub : Nat) (w : Wk) (b : Nat)
    (hb : 1 ≤ b) (s : MachineState) (_ : wFr c.toEnv d s) (hpc : s.pc = wA c.toEnv 17)
    (hW : WBase d (seenOf pub w) 0 s) (hax : rq s .rax = BitVec.ofNat 64 b) (hbl : b ≤ spinLimit)
    (hcx : rq s .rcx = BitVec.ofNat 64 (pub % 2 ^ 32)) :
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w)
      (if w.cur = false ∨ b ≤ 1 then .check else .spin (b - 1)) (if w.cur = false ∨ b ≤ 1 then 35 else 16),
      wW c.toEnv d, wFr c.toEnv d⟩ := by
  letI : XHost := xhOf ‹_›
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  have hsl := seen_lt pub w
  have hsp : spinLimit = 4096 := rfl
  ok_split wW17_ok with hk17 hm17
  refine ev_lstep (wsegP (reg := false) hs hp hpc nofun nofun hW.rsp hW.fs (L := []) (by simp) 0 wW17
    ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, trivial⟩)
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp32_eq, wEnv, Env.ofMachine] at hcs
    have hcur : w.cur = false := by
      cases e : w.cur
      · rfl
      · exfalso
        have h1 := (seen_eq_iff pub w).mpr e
        have hx : rq s .rcx = rq s .rbx := by rw [hcx, hW.rbx, h1]
        simp only [rq] at hx
        simp [hx] at hcs
    simp only [hcur, true_or, ite_true]
    exact ⟨hpc', WBase.leaf0 hW hm hfs (by simp [keepsR] at hk17 ⊢; simp_all) hm17⟩
  · have hW1 := WBase.leaf0 hW hm hfs (by simp [keepsR] at hk17 ⊢; simp_all) hm17
    have hax1 : rq st' .rax = BitVec.ofNat 64 b := (rqw_keep hm hk17 (by simp)).trans hax
    simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp32_eq, wEnv, Env.ofMachine] at hcs
    have hcur : w.cur = true := by
      refine (seen_eq_iff pub w).mp ?_
      have hx := hW.rbx
      simp only [rq] at hx hcx
      rw [hx, hcx] at hcs
      simp only [BitVec.toNat_ofNat, Bool.not_eq_false', decide_eq_true_eq] at hcs
      omega
    obtain ⟨m1, pc1⟩ := st'
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have hdp := infix_at hp wcode19
    have hfr20 : wFr c.toEnv d ⟨m1, wA c.toEnv 20⟩ := wFr_at (by rw [hfs]; exact hW.fs) (by omega) (by omega) hW1.rsp
    refine .step _ (fun st ↦ st = ⟨m1, wA c.toEnv 20⟩)
      (lstepP_step1 hdp (.inr (.inl ⟨19, by omega, rfl⟩)) rfl (step_pause hdp ⟨fun _ _ ↦ rfl, hfr20, rfl⟩)) ?_
    rintro _ rfl
    ok_split wW20_ok with hk20 hm20 hax20
    refine wsegP (reg := false) (s := ⟨m1, wA c.toEnv 20⟩) hs hp rfl nofun nofun hW1.rsp hW1.fs (L := [])
      (by simp) 0 wW20
      ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm', hcs', hpc''⟩ hfs' ↦ .done _ ?_,
        fun st' ⟨hm', hcs', hpc''⟩ hfs' ↦ .done _ ?_, trivial⟩
    · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp32_eq, wEnv, Env.ofMachine] at hcs'
      have hr : m1.regs.get64 .rax = BitVec.ofNat 64 b := hax1
      rw [hr, sub32_one _ (by simp; omega) (by simp; omega)] at hcs'
      simp only [BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not] at hcs'
      have hb1 : ¬ b ≤ 1 := by omega
      simp only [hcur, hb1, Bool.true_eq_false, or_self, ite_false]
      refine ⟨hpc'', WBase.leaf0 hW1 hm' hfs' hk20 hm20, ?_, by omega⟩
      refine (hm'.regs .rax _ hax20).trans ?_
      show BinOp.apply .sub .W32 (m1.regs.get64 .rax) (BitVec.ofNat 64 1) = _
      rw [hr, sub32_one _ (by simp; omega) (by simp; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp32_eq, wEnv, Env.ofMachine] at hcs'
      have hr : m1.regs.get64 .rax = BitVec.ofNat 64 b := hax1
      rw [hr, sub32_one _ (by simp; omega) (by simp; omega)] at hcs'
      simp only [BitVec.toNat_ofNat, Bool.not_eq_false', decide_eq_true_eq] at hcs'
      have hb1 : b ≤ 1 := by omega
      simp only [hb1, or_true, ite_true]
      exact ⟨hpc'', WBase.leaf0 hW1 hm' hfs' hk20 hm20⟩

end

end X86.Conc.Rel
