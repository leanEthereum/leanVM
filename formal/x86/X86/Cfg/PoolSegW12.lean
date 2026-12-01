module

public import X86.Cfg.PoolSegW11
public import X86.Cfg.PoolSegHand

/-!
# The workers' segments: the division

`wDiv64` (`divq %rbp`, directive 67) and `wDiv32` (`divl %ebp`, 88) to the claim's `xadd`: the batch `batch rem f`.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

theorem wcode67 : code.drop 67 = divD .W64 .rbp :: code.drop 68 := by rfl

theorem wcode88 : code.drop 88 = divD .W32 .rbp :: code.drop 89 := by rfl

theorem wdiv64_ok : (match divState .W64 .rbp (init []) with
    | some S' => keepsR S' [.rsp, .rbx, .r15, .r12, .r13, .r14, .rbp, .rcx] && S'.mem == [] &&
        S'.reg .rax == some (.bin .udiv .W64 (.reg .rax) (.reg .rbp))
    | none => false) = true := by decide +kernel

theorem wdiv32_ok : (match divState .W32 .rbp (init []) with
    | some S' => keepsR S' [.rsp, .rbx, .r15, .r12, .r13, .r14, .rbp, .rcx] && S'.mem == [] &&
        S'.reg .rax == some (.bin .udiv .W32 (.reg .rax) (.reg .rbp))
    | none => false) = true := by decide +kernel

variable [XHost]

theorem wDiv64 {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) {d : WkD} {seen rem : Nat} {s : MachineState}
    (hpc : s.pc = wA c.toEnv 67) (hB : WBase d seen 0 s) (hD : wDrain c true s) (hf : 0 < 4 * c.T)
    (hr : rem < 2 ^ 64) (hcx : rq s .rcx = BitVec.ofNat 64 rem)
    (hax : rq s .rax = BitVec.ofNat 64 rem)
    (hdx : rq s .rdx = 0#64) :
    Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d))
      (wGoal c d seen (.claim (batch rem (4 * c.T))) 76) s := by
  have hT : 4 * c.T < 2 ^ 64 := by have := hc.T32; omega
  obtain ⟨S', hS'⟩ : ∃ S', divState .W64 .rbp (init []) = some S' := by
    have h := wdiv64_ok
    revert h
    cases divState .W64 .rbp (init []) with
    | none => simp
    | some S' => exact fun _ ↦ ⟨S', rfl⟩
  have hok := wdiv64_ok
  rw [hS'] at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hk, hm0⟩, hrax⟩ := hok
  obtain ⟨m, pc⟩ := s
  simp only at hpc
  subst hpc
  have hD' := hD
  simp only [wDrain, ite_true] at hD'
  have hdp := infix_at hp wcode67
  have hdx' : (m.regs.get (.low .rdx .W64)).toNat = 0 := by
    rw [X86.Sym.get_low64]; exact congrArg BitVec.toNat hdx
  have hb' : (m.regs.get (.low .rbp .W64)).toNat ≠ 0 := by
    rw [X86.Sym.get_low64]
    have h : m.regs.get64 .rbp = BitVec.ofNat 64 (4 * c.T) := hD'.2.2.2
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT]
    omega
  have hwf : (wEnv d false ⟨m, wA c.toEnv 67⟩ 0).WF :=
    wEnv_wf (reg := false) (s := ⟨m, wA c.toEnv 67⟩) (fun h ↦ nomatch h) (fun h ↦ nomatch h) 0
  refine .step _ (fun st ↦ Match (wEnv d false ⟨m, wA c.toEnv 67⟩ 0) S' st.data ∧ st.pc = wA c.toEnv 68 ∧
      st.data.regs.fsBase = m.regs.fsBase)
    (lstepP_step1 hdp (.inr (.inl ⟨67, by omega, rfl⟩)) rfl
      (step1_imp (step1_fs _ (step_divI (by decide) hdp hdx' hb' hS'))
        fun st ⟨⟨hm', hpc'⟩, hfs'⟩ ↦ ?_)) ?_
  · have hm1 : Match (wEnv d false ⟨m, wA c.toEnv 67⟩ 0) S' st.data := hm'
    have hd : st.data.dmem = m.dmem := Match.dmem_eq hm1 hwf hm0
    have hrs : rq st .rsp = d.sp - BitVec.ofNat 64 72 :=
      (rqw_keep hm1 hk (by simp)).trans hB.rsp
    obtain ⟨m1, pc1⟩ := st
    simp only at hpc'
    subst hpc'
    refine ⟨fun p _ ↦ by rw [hd], (wFr_at (c := c) (j := 68) ?_ (by omega) (by omega) hrs :
      wFr c.toEnv d ⟨m1, wA c.toEnv 68⟩), hm1, rfl, hfs'⟩
    rw [hfs']
    exact hB.fs
  · rintro st ⟨hm1, hpc1, hfs1⟩
    have hB1 := WBase.leaf0 hB hm1 hfs1 (by simp [keepsR] at hk ⊢; simp_all) hm0
    have hq := hm1.regs .rax _ hrax
    simp only [Sym.eval, wEnv, Env.ofMachine, X86.Auto.ap_udiv] at hq
    refine wPost64 hc hp hpc1 hB1 ⟨(rqw_keep hm1 hk (by simp)).trans hD'.1, (rqw_keep hm1 hk (by simp)).trans hD'.2.1,
      (rqw_keep hm1 hk (by simp)).trans hD'.2.2.1, (rqw_keep hm1 hk (by simp)).trans hD'.2.2.2⟩ hf hr
      ((rqw_keep hm1 hk (by simp)).trans hcx) ?_
    simp only [rq] at hq hcx hax hD' ⊢
    rw [hq, hax, hD'.2.2.2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hT]
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hr)]

theorem wDiv32 {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) {d : WkD} {seen rem : Nat} {s : MachineState}
    (hpc : s.pc = wA c.toEnv 88) (hB : WBase d seen 0 s) (hD : wDrain c true s) (hf : 0 < 4 * c.T)
    (hr : rem < 2 ^ 32) (hT : 4 * c.T < 2 ^ 32) (hcx : rq s .rcx = BitVec.ofNat 64 rem)
    (hax : rq s .rax = BitVec.ofNat 64 rem)
    (hdx : rq s .rdx = 0#64) :
    Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d))
      (wGoal c d seen (.claim (batch rem (4 * c.T))) 76) s := by
  obtain ⟨S', hS'⟩ : ∃ S', divState .W32 .rbp (init []) = some S' := by
    have h := wdiv32_ok
    revert h
    cases divState .W32 .rbp (init []) with
    | none => simp
    | some S' => exact fun _ ↦ ⟨S', rfl⟩
  have hok := wdiv32_ok
  rw [hS'] at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hk, hm0⟩, hrax⟩ := hok
  obtain ⟨m, pc⟩ := s
  simp only at hpc
  subst hpc
  have hD' := hD
  simp only [wDrain, ite_true] at hD'
  have hdp := infix_at hp wcode88
  have hdx' : (m.regs.get (.low .rdx .W32)).toNat = 0 := by
    rw [X86.Sym.get_low, toNat_low]
    have h : m.regs.get64 .rdx = 0#64 := hdx
    simp [h]
  have hb' : (m.regs.get (.low .rbp .W32)).toNat ≠ 0 := by
    rw [X86.Sym.get_low, toNat_low]
    have h : m.regs.get64 .rbp = BitVec.ofNat 64 (4 * c.T) := hD'.2.2.2
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * c.T < 2 ^ 64)]
    simp only [Width.bits]
    omega
  have hwf : (wEnv d false ⟨m, wA c.toEnv 88⟩ 0).WF :=
    wEnv_wf (reg := false) (s := ⟨m, wA c.toEnv 88⟩) (fun h ↦ nomatch h) (fun h ↦ nomatch h) 0
  refine .step _ (fun st ↦ Match (wEnv d false ⟨m, wA c.toEnv 88⟩ 0) S' st.data ∧ st.pc = wA c.toEnv 89 ∧
      st.data.regs.fsBase = m.regs.fsBase)
    (lstepP_step1 hdp (.inr (.inl ⟨88, by omega, rfl⟩)) rfl
      (step1_imp (step1_fs _ (step_divI (by decide) hdp hdx' hb' hS'))
        fun st ⟨⟨hm', hpc'⟩, hfs'⟩ ↦ ?_)) ?_
  · have hm1 : Match (wEnv d false ⟨m, wA c.toEnv 88⟩ 0) S' st.data := hm'
    have hd : st.data.dmem = m.dmem := Match.dmem_eq hm1 hwf hm0
    have hrs : rq st .rsp = d.sp - BitVec.ofNat 64 72 :=
      (rqw_keep hm1 hk (by simp)).trans hB.rsp
    obtain ⟨m1, pc1⟩ := st
    simp only at hpc'
    subst hpc'
    refine ⟨fun p _ ↦ by rw [hd], (wFr_at (c := c) (j := 89) ?_ (by omega) (by omega) hrs :
      wFr c.toEnv d ⟨m1, wA c.toEnv 89⟩), hm1, rfl, hfs'⟩
    rw [hfs']
    exact hB.fs
  · rintro st ⟨hm1, hpc1, hfs1⟩
    have hB1 := WBase.leaf0 hB hm1 hfs1 (by simp [keepsR] at hk ⊢; simp_all) hm0
    have hq := hm1.regs .rax _ hrax
    simp only [Sym.eval, wEnv, Env.ofMachine, BinOp.apply] at hq
    refine wPost32 hc hp hpc1 hB1 ⟨(rqw_keep hm1 hk (by simp)).trans hD'.1, (rqw_keep hm1 hk (by simp)).trans hD'.2.1,
      (rqw_keep hm1 hk (by simp)).trans hD'.2.2.1, (rqw_keep hm1 hk (by simp)).trans hD'.2.2.2⟩ hf (by omega)
      ((rqw_keep hm1 hk (by simp)).trans hcx) ?_
    simp only [rq] at hq hcx hax hD' ⊢
    rw [hq, hax, hD'.2.2.2]
    apply BitVec.eq_of_toNat_eq
    simp [low, ext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hT]

end

end X86.Conc.Rel
