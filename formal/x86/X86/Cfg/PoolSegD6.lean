module

public import X86.Cfg.PoolSegD5

/-!
# The dispatcher's segments: the spawn loop

`seg_from44` (the loop's head, 44: `decq`, to `started`'s store or the next `pthread_attr_init`), `seg_dStarted`
(after `started`'s load, 35, to the publication or the loop), `seg_dSpawn0` (the loop's last `decq`, its first step),
`seg_dAttr` (after an attr call, 53, 58, 68, to the next call or the loop's head).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Conc.SitesW X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem wD35a_ok : (writesWithin wD35a.S0 (limD []) && wD35a.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD35a.S0 [.rbx, .r13, .r14, .r15]) = true := by decide +kernel

theorem wD35b_ok : (writesWithin wD35b.S0 (limD [(16, 32)]) && wD35b.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD35b.S0 [.r14, .r15] && wD35b.S0.reg .rbx == some (.reg .r15) &&
    wD35b.S0.reg .r12 == some (.ptr 0 40) && wD35b.S0.reg .r13 == some (.ptr 0 32) &&
    wD35b.S0.regions == [152] && loadSym wD35b.S0.mem 0 16 8 == .reg .r13 &&
    loadSym wD35b.S0.mem 0 24 8 == .reg .rbx) = true := by decide +kernel

theorem wD44_ok : (writesWithin wD44.S0 (limD []) && wD44.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD44.S0 [.r12, .r13, .r14, .r15] && wD44.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    writesWithin wD44.S1 (limD [(0, 8), (32, 96)]) && wD44.S1.reg .rsp == some (.ptr 0 0) &&
    keepsR wD44.S1 [.r12, .r13, .r14, .r15] && wD44.S1.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    wD44.S1.reg .rdi == some (.reg .r12)) = true := by decide +kernel

theorem wD53_ok : (writesWithin wD53.S0 (limD [(0, 8)]) && wD53.S0.reg .rsp == some (.ptr 0 0) &&
    keepsR wD53.S0 [.rbx, .r12, .r13, .r14, .r15] && wD53.S0.reg .rdi == some (.reg .r12) &&
    wD53.S0.reg .rsi == some (.lit 2097152)) = true := by decide +kernel

theorem wD58_ok : (writesWithin wD58.S0 (limD [(0, 8)]) && wD58.S0.reg .rsp == some (.ptr 0 0) &&
    keepsR wD58.S0 [.rbx, .r12, .r13, .r14, .r15] && wD58.S0.reg .rdi == some (.reg .r13) &&
    wD58.S0.reg .rsi == some (.reg .r12) && wD58.S0.reg .rdx == some (.un .trunc .W32 (.label startL)) &&
    wD58.S0.reg .rcx == some (.lit 0)) = true := by decide +kernel

theorem wD68_ok : (writesWithin wD68.S0 (limD []) && wD68.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD68.S0 [.rbx, .r12, .r13, .r14, .r15]) = true := by decide +kernel

/-- `decq %rbx` of `k + 1`. -/
theorem dec64 (k : Nat) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (k + 1)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 k := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  omega

/-- `decq %rbx; je`'s condition at `k + 1`. -/
theorem dec64_eval [Labels] {env : Sym.Env} {k : Nat} (hk : k + 1 < 2 ^ 64)
    (h : env.regs .rbx = BitVec.ofNat 64 (k + 1)) :
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit 0)).eval env = decide (k = 0) := by
  simp only [SBool.eval, Sym.eval, h, dec64 k, X86.Auto.cmp_eq]
  by_cases h0 : k = 0
  · subst h0; rfl
  · simp only [h0, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact h0 (by simpa using this)

variable [Host]

section
variable {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd)
include hc hp

/-- **The spawn loop's head** (44) with `k + 1` workers left: `started`'s store when none is left after this one,
else the next `pthread_attr_init`. -/
theorem seg_from44 (k : Nat) (s : MachineState) (hpc : s.pc = dA c.toEnv 44) (hB : DBase c 0 1 s)
    (hsp : dSpawn c (k + 1) s) (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) (hk : k + 1 < 2 ^ 64) :
    letI : XHost := xhOf ‹_›
    Eventually (lstepP c.toEnv (dW c) fun _ ↦ True)
      (if k = 0 then dGoal c .setStarted 86 else dGoal c (.spawn k) 52) s := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  ok_split wD44_ok with hw0 hrsp0 hk0 hbx0 hw1 hrsp1 hk1 hbx1 hdi1
  have hwf := dEnv_wf h hmap (dA c.toEnv 53).toBitVec
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hsp
  refine dsegP h hp hpc hmap hB.rsp0 (L := []) (by simp) (dA c.toEnv 53).toBitVec wD44 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc', hret⟩ hfs ↦ .done _ ?_, trivial⟩
  · simp only [CondsOk, AllOf, and_true, dec64_eval (env := dEnv c s _) hk s1, decide_eq_true_eq] at hcs
    subst hcs
    have hf := dframe h hm hwf (by decide) hw0
    refine ⟨hpc', DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp0, ?_⟩
    refine ⟨(hm.regs .rbx _ hbx0).trans ?_, (rq_keep hm hk0 (by simp)).trans s2,
      (rq_keep hm hk0 (by simp)).trans s3, ?_, ?_, (rq_keep hm hk0 (by simp)).trans s6,
      (rq_keep hm hk0 (by simp)).trans s7⟩
    · show BinOp.apply .sub .W64 (rq s .rbx) (BitVec.ofNat 64 1) = _
      rw [s1, dec64]
    · unfold mq at s4 ⊢; rw [dB_fr h (by omega)] at s4 ⊢
      rw [DOut.loadInt h hf (by omega) (by decide)]; exact s4
    · unfold mq at s5 ⊢; rw [dB_fr h (by omega)] at s5 ⊢
      rw [DOut.loadInt h hf (by omega) (by decide)]; exact s5
  · simp only [CondsOk, AllOf, and_true, dec64_eval (env := dEnv c s _) hk s1, decide_eq_false_iff_not] at hcs
    simp only [hcs, ite_false]
    have hf := dframe h hm hwf (by decide) hw1
    refine .inr (.inr (.inr (.inl ⟨by omega, rfl, ⟨hpc', hret⟩,
      DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inr rfl) hrsp1, ?_, (rq_reg hm hdi1).trans s2⟩)))
    refine ⟨(hm.regs .rbx _ hbx1).trans ?_, (rq_keep hm hk1 (by simp)).trans s2,
      (rq_keep hm hk1 (by simp)).trans s3, ?_, ?_, (rq_keep hm hk1 (by simp)).trans s6,
      (rq_keep hm hk1 (by simp)).trans s7⟩
    · show BinOp.apply .sub .W64 (rq s .rbx) (BitVec.ofNat 64 1) = _
      rw [s1, dec64]
    · unfold mq at s4 ⊢; rw [dB_fr h (by omega)] at s4 ⊢
      rw [DOut.loadInt h hf (by omega) (by decide)]; exact s4
    · unfold mq at s5 ⊢; rw [dB_fr h (by omega)] at s5 ⊢
      rw [DOut.loadInt h hf (by omega) (by decide)]; exact s5

theorem seg_dStarted (hT : 0 < c.T) (d : DPh) (st : Bool)
    (hd : (∃ k, d = .spawn k) ∧ st = false ∨ d = .publish ∧ st = true) (s : MachineState)
    (hpc : s.pc = dA c.toEnv 35) (hB : DBase c 0 1 s) (hj : dJob c false s) (hk : ∀ k, d = .spawn k → k + 1 = c.T)
    (hax : rq s .rax = BitVec.ofNat 64 (if st then 1 else 0)) (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c d (if st then 90 else if d = .spawn 0 then 44 else 52), dW c,
      fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hT32 := hc.T32
  have hwf := dEnv_wf h hmap 0
  rcases hd with ⟨⟨k, rfl⟩, rfl⟩ | ⟨rfl, rfl⟩
  · have hkT := hk k rfl
    ok_split wD35b_ok with hw hrsp hk0 hbx h12 h13 hrg h16 h24
    have hL : ∀ p ∈ [((.rax : Reg64), 0)], rq s p.1 = BitVec.ofNat 64 p.2 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simpa using hax
    refine ev_lstep (dsegP h hp hpc hmap hB.rsp0 hL 0 wD35b ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc'⟩ hfs ↦ ?_, trivial⟩)
    have hf := dframe h hm hwf (by decide) hw
    have hB' := DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp
    have hr0 : (wD35b.S0.regions)[0]? = some 152 := by rw [hrg]; rfl
    have hsp : dSpawn c (k + 1) st' := by
      refine ⟨(rq_reg hm hbx).trans (hj.2.2.2.trans (by simp only [Bool.false_eq_true, ite_false]; rw [hkT])),
        (rq_ptr hm h12).trans ?_,
        (rq_ptr hm h13).trans ?_, ?_, ?_, (rq_keep hm hk0 (by simp)).trans hj.2.2.1,
        (rq_keep hm hk0 (by simp)).trans (hj.2.2.2.trans (by simp only [Bool.false_eq_true, ite_false]))⟩
      · exact (dB_fr h (o := 32) (by omega)).symm
      · exact (dB_fr h (o := 24) (by omega)).symm
      · unfold mq
        rw [dB_fr h (o := 8) (by omega), show dB c = (dEnv c s 0).base 0 from (Env.base_eq (dEnv_r0 c s 0)).symm,
          hm.read hwf hr0 (by omega) (by omega), h16]
        show some (((s.data.regs.get64 .r13).toNat : Nat) : Int) = _
        rw [show s.data.regs.get64 .r13 = c.F.data from hj.2.1]
      · unfold mq
        rw [dB_fr h (o := 16) (by omega), show dB c = (dEnv c s 0).base 0 from (Env.base_eq (dEnv_r0 c s 0)).symm,
          hm.read hwf hr0 (by omega) (by omega), h24]
        show some (((s.data.regs.get64 .rbx).toNat : Nat) : Int) = _
        rw [show s.data.regs.get64 .rbx = c.F.fn.toBitVec from hj.1]
    simp only [Bool.false_eq_true, ite_false]
    by_cases hk0' : k = 0
    · subst hk0'
      simp only [ite_true]
      exact .done _ (.inr (.inr (.inl ⟨rfl, rfl, hpc', hB', hsp⟩)))
    · simp only [show DPh.spawn k ≠ .spawn 0 from fun e ↦ hk0' (DPh.spawn.inj e), ite_false]
      have hmap' : Mapped st'.data.dmem (dFrame c - 8#64) 152 := fun i hi ↦ hm.kept hwf _ (hmap i hi)
      have := seg_from44 hc hp k st' hpc' hB' hsp hmap' (by omega)
      simpa only [hk0', ite_false] using this
  · ok_split wD35a_ok with hw hrsp hk0
    have hL : ∀ p ∈ [((.rax : Reg64), 1)], rq s p.1 = BitVec.ofNat 64 p.2 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simpa using hax
    refine ev_lstep (dsegP h hp hpc hmap hB.rsp0 hL 0 wD35a ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩)
    have hf := dframe h hm hwf (by decide) hw
    exact ⟨DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp, dJob.leaf hj hm hk0,
      .inr (.inl ⟨by decide, hpc'⟩)⟩

theorem seg_dSpawn0 (s : MachineState) (hg : dGoal c (.spawn 0) 44 s)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    lstep c.toEnv ⟨s, dGoal c .setStarted 86, dW c, fun _ ↦ True⟩ (Eventually (lstep c.toEnv) Run.at) := by
  letI : XHost := xhOf ‹_›
  obtain ⟨-, -, hpc, hB, hsp⟩ : 0 = 0 ∧ 44 = 44 ∧ s.pc = dA c.toEnv 44 ∧ DBase c 0 1 s ∧ dSpawn c 1 s := by
    rcases hg with ⟨e, -⟩ | ⟨e, -⟩ | h3 | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    all_goals first | exact absurd e (by decide) | exact h3
  have he := ev_lstep (seg_from44 hc hp 0 s hpc hB hsp hmap (by omega))
  simp only [ite_true] at he
  cases he with
  | done _ hat =>
    exfalso
    have e := hat.2.2.1.symm.trans hsp.1
    have := congrArg BitVec.toNat e
    simp at this
  | step _ mid hst hk =>
    exact ⟨hst.1, hst.2.1, step1_imp hst.2.2 fun s' ⟨a, b, m⟩ ↦ ⟨a, b, hk _ m⟩⟩

theorem seg_dAttr (hi : SegImg) (k q : Nat) (hkT : k < c.T) (hq : q = 52 ∧ 0 < k ∨ q = 57 ∧ 0 < k ∨ q = 67)
    (s : MachineState)
    (hpc : s.pc = dA c.toEnv (q + 1)) (hB : DBase c 0 1 s) (hsp : dSpawn c (if q = 67 then k + 1 else k) s)
    (hbp : q = 67 → rq s .rbp = 0#64) (hax : q ≠ 67 → rq s .rax = 0#64)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (.spawn k)
      (if q = 52 then 57 else if q = 57 then 64 else if k = 0 then 44 else 52), dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hwf := dEnv_wf h hmap
  have hT32 := hc.T32
  have hL0 : ∀ r, rq s r = 0#64 → ∀ p ∈ [(r, 0)], rq s p.1 = BitVec.ofNat 64 p.2 := by
    intro r hr p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact hr
  rcases hq with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | rfl
  · simp only [show (52 : Nat) ≠ 67 by decide, ite_false, ite_true] at hsp ⊢
    ok_split wD53_ok with hw hrsp hk0 hdi hsi
    refine ev_lstep (dsegP h hp hpc hmap hB.rsp0 (hL0 .rax (hax (by decide))) (dA c.toEnv 58).toBitVec wD53
      ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc', hret⟩ hfs ↦ .done _ ?_, trivial⟩)
    have hf := dframe h hm (hwf _) (by decide) hw
    exact .inr (.inr (.inr (.inr (.inl ⟨hk, rfl, ⟨hpc', hret⟩,
      DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inr rfl) hrsp, dSpawn.leaf h hsp hm hk0 hf (by decide),
      (rq_reg hm hdi).trans hsp.2.1, rq_lit hm hsi⟩))))
  · simp only [show (57 : Nat) ≠ 67 by decide, show (57 : Nat) ≠ 52 by decide, ite_false, ite_true] at hsp ⊢
    ok_split wD58_ok with hw hrsp hk0 hdi hsi hdx hcx
    refine ev_lstep (dsegP h hp hpc hmap hB.rsp0 (hL0 .rax (hax (by decide))) (dA c.toEnv 65).toBitVec wD58
      ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc', hret⟩ hfs ↦ .done _ ?_, trivial⟩)
    have hf := dframe h hm (hwf _) (by decide) hw
    exact .inr (.inr (.inr (.inr (.inr ⟨hk, rfl, ⟨hpc', hret⟩,
      DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inr rfl) hrsp, dSpawn.leaf h hsp hm hk0 hf (by decide),
      (rq_reg hm hdi).trans hsp.2.2.1, (rq_reg hm hsi).trans hsp.2.1,
      (hm.regs .rdx _ hdx).trans (start_imm hi _ _ rfl), rq_lit hm hcx⟩))))
  · simp only [ite_true, show (67 : Nat) ≠ 52 by decide, show (67 : Nat) ≠ 57 by decide, ite_false] at hsp ⊢
    ok_split wD68_ok with hw hrsp hk0
    refine ev_lstep (dsegP h hp hpc hmap hB.rsp0 (hL0 .rbp (hbp rfl)) 0 wD68 ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc'⟩ hfs ↦ ?_, trivial⟩)
    have hf := dframe h hm (hwf _) (by decide) hw
    have hB' := DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp
    have hsp' := dSpawn.leaf h hsp hm hk0 hf (by decide)
    by_cases hk0' : k = 0
    · subst hk0'
      simp only [ite_true]
      exact .done _ (.inr (.inr (.inl ⟨rfl, rfl, hpc', hB', hsp'⟩)))
    · simp only [hk0', ite_false]
      have hmap' : Mapped st'.data.dmem (dFrame c - 8#64) 152 := fun i hi ↦ hm.kept (hwf _) _ (hmap i hi)
      have hk1 : k + 1 < 2 ^ 64 := by omega
      have := seg_from44 hc hp k st' hpc' hB' hsp' hmap' hk1
      simpa only [hk0', ite_false] using this

end

end

end X86.Conc.Rel
