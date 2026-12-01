module

public import X86.Cfg.PoolSegD4
public import X86.Cfg.PoolSteps

/-!
# The dispatcher's segments: the claim and the spin

`seg_dClaim` (after the claim's `xadd`, 143, to the task's call or the wait for the workers), `seg_dSpin` (after
`running`'s spin load, 163, `pause`, to the next spin or the check).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

/-- `cmpq %r14, %rsi; jae`'s condition. -/
theorem ult_rr_eval [Labels] {env : Sym.Env} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) {r r' : Reg64}
    (h1 : env.regs r = BitVec.ofNat 64 a) (h2 : env.regs r' = BitVec.ofNat 64 b) :
    (SBool.cmp .ult .W64 (.reg r) (.reg r')).eval env = decide (a < b) := by
  simp only [SBool.eval, Sym.eval, h1, h2, X86.Auto.cmp_ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

/-- `addq %rsi, %rax; cmpq %r14, %rax; jb`'s condition. -/
theorem ult_add_eval [Labels] {env : Sym.Env} {a b n : Nat} (hab : a + b < 2 ^ 64) (hn : n < 2 ^ 64)
    (h1 : env.regs .rsi = BitVec.ofNat 64 a) (h2 : env.regs .rax = BitVec.ofNat 64 b)
    (h3 : env.regs .r14 = BitVec.ofNat 64 n) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rsi) (.reg .rax)) (.reg .r14)).eval env = decide (a + b < n) := by
  simp only [SBool.eval, Sym.eval, h1, h2, h3, X86.Auto.cmp_ult, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt hab,
    Nat.mod_eq_of_lt hn]

variable [Host]

section
variable {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd)
include hc hp

/-- **The task's call** at 120 from a leaf there: the task's site. -/
theorem task120 {s st' : MachineState} {S' : SState} (hB : DBase c 0 1 s)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152)
    (hm : letI : XHost := xhOf ‹_›; Match (dEnv c s 0) S' st'.data)
    (hpc' : st'.pc = Host.addrOf (c.kd + 120)) (hfs : st'.data.regs.fsBase = s.data.regs.fsBase)
    (hw : writesWithin S' (limD []) = true) (hrsp : S'.reg .rsp = some (.ptr 0 8)) {a e : Nat}
    (hj : dJob c true st') (h12 : rq st' .r12 = 1#64) (hdi : rq st' .rdi = c.F.data)
    (hsi : rq st' .rsi = BitVec.ofNat 64 a) (hdx : rq st' .rdx = BitVec.ofNat 64 e) :
    letI : XHost := xhOf ‹_›
    Eventually (lstepP c.toEnv (dW c) fun _ ↦ True) (dGoal c (.task a e) 120) st' := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hwf := dEnv_wf h hmap 0
  have hf := dframe h hm hwf (by decide) hw
  have hB' := DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp
  obtain ⟨m1, pc1⟩ := st'
  dsimp only at hpc'
  subst hpc'
  refine .step _ _ (dcallR hc hp dcode120 (by omega) hB' fun i hi ↦ hm.kept hwf _ (hmap i hi)) ?_
  rintro _ rfl
  have hr : ∀ r, r ≠ .rsp → (pushedR (c.kd + 120) m1).regs.get64 r = m1.regs.get64 r := fun r hr ↦
    pushedR_reg _ _ hr
  obtain ⟨j1, j2, j3, j4⟩ := hj
  refine .done _ ⟨?_, pushedR_ret _ _, DBase.push h hc.winIT hB' (c.kd + 120), ⟨(hr _ (by decide)).trans j1,
    (hr _ (by decide)).trans j2, (hr _ (by decide)).trans j3, (hr _ (by decide)).trans j4⟩,
    (hr _ (by decide)).trans h12, (hr _ (by decide)).trans hdi, (hr _ (by decide)).trans hsi,
    (hr _ (by decide)).trans hdx⟩
  show Int64.ofBitVec (m1.regs.get64 .rbx) = _
  rw [show m1.regs.get64 .rbx = c.F.fn.toBitVec from j1]
  exact Int64.ofBitVec_toBitVec _

theorem seg_dClaim (ctr b : Nat) (s : MachineState) (hpc : s.pc = dA c.toEnv 143) (hB : DBase c 0 1 s)
    (hj : dJob c true s) (h12 : rq s .r12 = 1#64) (hsi : rq s .rsi = BitVec.ofNat 64 ctr)
    (hax : rq s .rax = BitVec.ofNat 64 b) (hb : 1 ≤ b) (hcb : ctr + b < 2 ^ 64)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c
      (if c.F.n ≤ ctr then .spinR spinLimit else .task ctr (min (ctr + b) c.F.n))
      (if c.F.n ≤ ctr then 162 else 120), dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hnT := hc.nT
  have hn : c.F.n < 2 ^ 64 := by omega
  have h14 : rq s .r14 = BitVec.ofNat 64 c.F.n := hj.2.2.1
  ok_split wD143_ok with hw0 hrsp0 hax0 hw1 hrsp1 hk1 h121 hdi1 hdx1 hw2 hrsp2 hk2 h122 hdi2 hdx2
  have hwf := dEnv_wf h hmap 0
  have hL : ∀ p ∈ [((.r12 : Reg64), 1)], rq s p.1 = BitVec.ofNat 64 p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact h12
  refine ev_lstep (dsegP h hp hpc hmap hB.rsp0 hL 0 wD143 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_,
      fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, trivial⟩)
  · simp only [CondsOk, AllOf, and_true, X86.Auto.sev_not,
      ult_rr_eval (env := dEnv c s 0) (r := .rsi) (r' := .r14) (by omega) hn hsi h14,
      Bool.not_eq_true', decide_eq_false_iff_not] at hcs
    have hc' : c.F.n ≤ ctr := by omega
    simp only [hc', ite_true]
    have hf := dframe h hm hwf (by decide) hw0
    exact ⟨hpc', DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp0, rq_lit hm hax0, le_refl _⟩
  · simp only [CondsOk, AllOf, and_true, X86.Auto.sev_not,
      ult_rr_eval (env := dEnv c s 0) (r := .rsi) (r' := .r14) (by omega) hn hsi h14,
      ult_add_eval (env := dEnv c s 0) hcb hn hsi hax h14, Bool.not_eq_false', decide_eq_true_eq] at hcs
    obtain ⟨h1, h2⟩ := hcs
    have hc' : ¬ c.F.n ≤ ctr := by omega
    simp only [hc', ite_false]
    refine task120 hc hp hB hmap hm hpc' hfs hw1 hrsp1 (dJob.leaf hj hm hk1) (rq_lit hm h121)
      ((rq_reg hm hdi1).trans hj.2.1) ((rq_keep hm hk1 (by simp)).trans hsi) ?_
    refine (hm.regs .rdx _ hdx1).trans ?_
    show BinOp.apply .add .W64 (rq s .rsi) (rq s .rax) = _
    rw [hsi, hax, Nat.min_eq_left (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  · simp only [CondsOk, AllOf, and_true, X86.Auto.sev_not,
      ult_rr_eval (env := dEnv c s 0) (r := .rsi) (r' := .r14) (by omega) hn hsi h14,
      ult_add_eval (env := dEnv c s 0) hcb hn hsi hax h14, Bool.not_eq_false', decide_eq_true_eq,
      decide_eq_false_iff_not] at hcs
    obtain ⟨h1, h2⟩ := hcs
    have hc' : ¬ c.F.n ≤ ctr := by omega
    simp only [hc', ite_false]
    refine task120 hc hp hB hmap hm hpc' hfs hw2 hrsp2 (dJob.leaf hj hm hk2) (rq_lit hm h122)
      ((rq_reg hm hdi2).trans hj.2.1) ((rq_keep hm hk2 (by simp)).trans hsi) ?_
    rw [rq_reg hm hdx2, h14, Nat.min_eq_right (by omega)]

theorem seg_dSpin (b rn : Nat) (hb : 1 ≤ b) (hrn : rn < 2 ^ 32) (s : MachineState) (hpc : s.pc = dA c.toEnv 163)
    (hB : DBase c 0 1 s) (hax : rq s .rax = BitVec.ofNat 64 b) (hbl : b ≤ spinLimit)
    (hcx : rq s .rcx = BitVec.ofNat 64 rn) (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if rn = 0 ∨ b ≤ 1 then .checkR else .spinR (b - 1))
      (if rn = 0 ∨ b ≤ 1 then 178 else 162), dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hsp : spinLimit = 4096 := rfl
  ok_split wD163_ok with hw0 hrsp0 hk0
  have hwf := dEnv_wf h hmap 0
  have hcx' : (s.data.regs.get64 .rcx).toNat = rn := by
    rw [show s.data.regs.get64 .rcx = BitVec.ofNat 64 rn from hcx, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  refine ev_lstep (dsegP h hp hpc hmap hB.rsp0 (L := []) (by simp) 0 wD163 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, trivial⟩)
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp_and32_zero, dEnv, Env.ofMachine] at hcs
    rw [hcx'] at hcs
    have hs0 : rn = 0 := by simpa [Nat.mod_eq_of_lt hrn] using hcs
    simp only [hs0, true_or, ite_true]
    have hf := dframe h hm hwf (by decide) hw0
    exact ⟨hpc', DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp0⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp_and32_zero, dEnv, Env.ofMachine] at hcs
    rw [hcx'] at hcs
    have hs0 : rn ≠ 0 := by simpa [Nat.mod_eq_of_lt hrn] using hcs
    have hf := dframe h hm hwf (by decide) hw0
    have hB1 := DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp0
    have hax1 : rq st' .rax = BitVec.ofNat 64 b := (rq_keep hm hk0 (by simp)).trans hax
    have hmap1 : Mapped st'.data.dmem (dFrame c - 8#64) 152 := fun i hi ↦ hm.kept hwf _ (hmap i hi)
    obtain ⟨m1, pc1⟩ := st'
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have hdp := infix_at hp dcode165
    refine .step _ (fun st ↦ st = ⟨m1, dA c.toEnv 166⟩)
      (lstepP_step1 hdp (.inl ⟨165, by decide, rfl⟩) rfl (step_pause hdp ⟨fun _ _ ↦ rfl, trivial, rfl⟩)) ?_
    rintro _ rfl
    ok_split wD166_ok with hw6 hrsp6 hax6
    have hwf6 := dEnv_wf (s := ⟨m1, dA c.toEnv 166⟩) h hmap1 0
    refine dsegP (s := ⟨m1, dA c.toEnv 166⟩) h hp rfl hmap1 hB1.rsp0 (L := []) (by simp) 0 wD166
      ⟨trivial, trivial, trivial⟩ ⟨fun st2 ⟨hm2, hcs2, hpc2⟩ hfs2 ↦ .done _ ?_,
        fun st2 ⟨hm2, hcs2, hpc2⟩ hfs2 ↦ .done _ ?_, trivial⟩
    · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp32_eq, dEnv, Env.ofMachine] at hcs2
      have hr : m1.regs.get64 .rax = BitVec.ofNat 64 b := hax1
      rw [hr, sub32_one _ (by simp; omega) (by simp; omega)] at hcs2
      simp only [BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not] at hcs2
      have hb1 : ¬ (rn = 0 ∨ b ≤ 1) := by omega
      simp only [hb1, ite_false]
      have hf2 := dframe h hm2 hwf6 (by decide) hw6
      refine ⟨hpc2, DBase.leaf h hc.winIT hB1 hm2 hf2 (by decide) hfs2 (.inl rfl) hrsp6, ?_, by omega⟩
      refine (hm2.regs .rax _ hax6).trans ?_
      show BinOp.apply .sub .W32 (m1.regs.get64 .rax) (BitVec.ofNat 64 1) = _
      rw [hr, sub32_one _ (by simp; omega) (by simp; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp32_eq, dEnv, Env.ofMachine] at hcs2
      have hr : m1.regs.get64 .rax = BitVec.ofNat 64 b := hax1
      rw [hr, sub32_one _ (by simp; omega) (by simp; omega)] at hcs2
      simp only [BitVec.toNat_ofNat, Bool.not_eq_false', decide_eq_true_eq] at hcs2
      have hb1 : rn = 0 ∨ b ≤ 1 := by omega
      simp only [hb1, ite_true]
      have hf2 := dframe h hm2 hwf6 (by decide) hw6
      exact ⟨hpc2, DBase.leaf h hc.winIT hB1 hm2 hf2 (by decide) hfs2 (.inl rfl) hrsp6⟩

end

end

end X86.Conc.Rel
