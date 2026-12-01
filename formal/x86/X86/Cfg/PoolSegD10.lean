module

public import X86.Cfg.PoolSegD9

/-!
# The dispatcher's segments: after `counter`'s load

`seg_dCtr`: after a load of `counter` (109, 122): the wait for the workers when `n ≤ ctr`, else `r = n - ctr`, `4T`
(`shlq $2, %r15` at 109's path), the division (`divC`) and the claim with `batch r (4T)`.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

/-- `n - ctr` (`movq %r14, %rcx; subq %rax, %rcx`). -/
abbrev subS : Sym := .bin .sub .W64 (.reg .r14) (.reg .rax)

/-- `4T` (`shlq $2, %r15`). -/
abbrev shlS : Sym := .bin .shl .W64 (.reg .r15) (.lit 2)

theorem wD109_ok : (writesWithin wD109.S0 (limD []) && wD109.S0.reg .rsp == some (.ptr 0 8) &&
    wD109.S0.reg .rax == some (.lit 4096) &&
    writesWithin wD109.S2 (limD []) && wD109.S2.reg .rsp == some (.ptr 0 8) &&
    keepsR wD109.S2 [.rbx, .r13, .r14] && wD109.S2.reg .rax == some (.un .trunc .W32 subS) &&
    wD109.S2.reg .rcx == some subS && wD109.S2.reg .rdx == some (.lit 0) && wD109.S2.reg .r12 == some (.lit 1) &&
    wD109.S2.reg .r15 == some shlS &&
    writesWithin wD109.S3 (limD []) && wD109.S3.reg .rsp == some (.ptr 0 8) &&
    keepsR wD109.S3 [.rbx, .r13, .r14] && wD109.S3.reg .rax == some subS &&
    wD109.S3.reg .rcx == some subS && wD109.S3.reg .rdx == some (.lit 0) && wD109.S3.reg .r12 == some (.lit 1) &&
    wD109.S3.reg .r15 == some shlS) = true := by decide +kernel

theorem wD122_ok : (writesWithin wD122.S0 (limD []) && wD122.S0.reg .rsp == some (.ptr 0 8) &&
    wD122.S0.reg .rax == some (.lit 4096) &&
    writesWithin wD122.S1 (limD []) && wD122.S1.reg .rsp == some (.ptr 0 8) &&
    keepsR wD122.S1 [.rbx, .r13, .r14, .r15] && wD122.S1.reg .rax == some (.un .trunc .W32 subS) &&
    wD122.S1.reg .rcx == some subS && wD122.S1.reg .rdx == some (.lit 0) && wD122.S1.reg .r12 == some (.lit 1) &&
    writesWithin wD122.S2 (limD []) && wD122.S2.reg .rsp == some (.ptr 0 8) &&
    keepsR wD122.S2 [.rbx, .r13, .r14, .r15] && wD122.S2.reg .rax == some subS &&
    wD122.S2.reg .rcx == some subS && wD122.S2.reg .rdx == some (.lit 0) &&
    wD122.S2.reg .r12 == some (.lit 1)) = true := by decide +kernel

theorem sub_eval [Labels] {env : Sym.Env} {n ctr : Nat} (h : ctr < n) (hn : n < 2 ^ 64)
    (h14 : env.regs .r14 = BitVec.ofNat 64 n) (hax : env.regs .rax = BitVec.ofNat 64 ctr) :
    subS.eval env = BitVec.ofNat 64 (n - ctr) := by
  simp only [Sym.eval, h14, hax, BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  omega

theorem shl_eval [Labels] {env : Sym.Env} {T : Nat} (_h : 4 * T < 2 ^ 64) (h15 : env.regs .r15 = BitVec.ofNat 64 T) :
    shlS.eval env = BitVec.ofNat 64 (4 * T) := by
  simp only [Sym.eval, h15, BinOp.apply, low_W64, ext_W64]
  have hs : shiftCount .W64 (BitVec.ofNat 64 2) = 2 := by decide
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

theorem trunc_eval [Labels] {env : Sym.Env} {r : Nat} (_h : r < 2 ^ 32) {A : Sym}
    (hA : A.eval env = BitVec.ofNat 64 r) :
    (Sym.un .trunc .W32 A).eval env = BitVec.ofNat 64 r := by
  simp only [Sym.eval, hA, trunc32, BitVec.toNat_ofNat]
  congr 1
  omega

theorem shror_eval [Labels] {env : Sym.Env} {A B : Sym} {r f : Nat} (hr : r < 2 ^ 64) (hf : f < 2 ^ 64)
    (hA : A.eval env = BitVec.ofNat 64 r) (hB : B.eval env = BitVec.ofNat 64 f) :
    (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 A B) (.lit 32)) (.lit 0)).eval env =
      decide (r ||| f < 2 ^ 32) := by
  simp only [SBool.eval, Sym.eval, hA, hB, X86.Auto.cmp_eq, BinOp.apply, low_W64, ext_W64]
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  rw [hs]
  have e : ((BitVec.ofNat 64 r ||| BitVec.ofNat 64 f) >>> 32).toNat = (r ||| f) / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt hf, Nat.shiftRight_eq_div_pow]
  show ((BitVec.ofNat 64 r ||| BitVec.ofNat 64 f) >>> 32 == BitVec.ofNat 64 0) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro e'
    have := congrArg BitVec.toNat e'
    rw [e, BitVec.toNat_ofNat] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [e, BitVec.toNat_ofNat]
    omega

theorem and4T_eval [Labels] {env : Sym.Env} {T : Nat} (hT : 0 < T) (h : 4 * T < 2 ^ 64)
    (h15 : env.regs .r15 = BitVec.ofNat 64 T) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.reg .r15) (.lit 2)) (.bin .shl .W64 (.reg .r15) (.lit 2)))
      (.lit 0)).eval env = false := by
  have e := shl_eval h h15
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (shlS.eval env) (shlS.eval env)) (BitVec.ofNat 64 0) = false
  rw [e, X86.Auto.and_self64, X86.Auto.cmp_eq]
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro e'
  have := congrArg BitVec.toNat e'
  simp only [BitVec.toNat_ofNat] at this
  omega

variable [Host]

section
variable {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd)
include hc hp

theorem seg_dCtr (hT : 0 < c.T) (q ctr : Nat) (hq : q = 108 ∨ q = 121) (hctr : ctr < 2 ^ 64) (s : MachineState)
    (hpc : s.pc = dA c.toEnv (q + 1)) (hB : DBase c 0 1 s) (hj : dJob c (q = 121) s)
    (h12 : q = 121 → rq s .r12 = 1#64) (hax : rq s .rax = BitVec.ofNat 64 ctr)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c
      (if c.F.n ≤ ctr then .spinR spinLimit else .claim (batch (c.F.n - ctr) (4 * c.T)))
      (if c.F.n ≤ ctr then 162 else 142), dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hnT := hc.nT
  have hn : c.F.n < 2 ^ 64 := by omega
  have hf : 4 * c.T < 2 ^ 64 := by omega
  have hwf := dEnv_wf h hmap 0
  have h14 : rq s .r14 = BitVec.ofNat 64 c.F.n := hj.2.2.1
  have hsp : spinLimit = 4096 := rfl
  -- the wait for the workers
  have spin : ∀ {S' : SState} (st' : MachineState), Match (dEnv c s 0) S' st'.data →
      st'.pc = Host.addrOf (c.kd + 162) → st'.data.regs.fsBase = s.data.regs.fsBase →
      writesWithin S' (limD []) = true → S'.reg .rsp = some (.ptr 0 8) → S'.reg .rax = some (.lit 4096) →
      c.F.n ≤ ctr → Eventually (lstepP c.toEnv (dW c) fun _ ↦ True) (dGoal c
        (if c.F.n ≤ ctr then .spinR spinLimit else .claim (batch (c.F.n - ctr) (4 * c.T)))
        (if c.F.n ≤ ctr then 162 else 142)) st' := fun st' hm hpc' hfs hw hrsp hax0 hle ↦ by
    simp only [hle, ite_true]
    have hf' := dframe h hm hwf (by decide) hw
    exact .done _ ⟨hpc', DBase.leaf h hc.winIT hB hm hf' (by decide) hfs (.inl rfl) hrsp, rq_lit hm hax0, le_refl _⟩
  -- the division
  have dv : ∀ {S' : SState} (st' : MachineState) (w : Width) (j : Nat), Match (dEnv c s 0) S' st'.data →
      st'.pc = Host.addrOf (c.kd + j) → st'.data.regs.fsBase = s.data.regs.fsBase →
      writesWithin S' (limD []) = true → S'.reg .rsp = some (.ptr 0 8) → ctr < c.F.n →
      ((w = .W64 ∧ j = 133) ∨ (w = .W32 ∧ j = 154 ∧ c.F.n - ctr < 2 ^ 32 ∧ 4 * c.T < 2 ^ 32)) →
      dJob c true st' → rq st' .r12 = 1#64 → rq st' .rax = BitVec.ofNat 64 (c.F.n - ctr) →
      rq st' .rcx = BitVec.ofNat 64 (c.F.n - ctr) → rq st' .rdx = BitVec.ofNat 64 0 →
      Eventually (lstepP c.toEnv (dW c) fun _ ↦ True) (dGoal c
        (if c.F.n ≤ ctr then .spinR spinLimit else .claim (batch (c.F.n - ctr) (4 * c.T)))
        (if c.F.n ≤ ctr then 162 else 142)) st' :=
    fun st' w j hm hpc' hfs hw hrsp hlt hwj hj' h12' hax' hcx' hdx' ↦ by
      have hle : ¬ c.F.n ≤ ctr := by omega
      simp only [hle, ite_false]
      have hf' := dframe h hm hwf (by decide) hw
      have hB' := DBase.leaf h hc.winIT hB hm hf' (by decide) hfs (.inl rfl) hrsp
      obtain ⟨m1, pc1⟩ := st'
      dsimp only at hpc'
      subst hpc'
      exact divC hc hp hT (by omega) hwj m1 hB' hj' h12' hax' hcx' hdx' fun i hi ↦ hm.kept hwf _ (hmap i hi)
  rcases hq with rfl | rfl
  · have hj0 : dJob c false s := by simpa using hj
    have h15 : rq s .r15 = BitVec.ofNat 64 c.T := hj0.2.2.2
    ok_split wD109_ok with hw0 hrsp0 hax0 hw2 hrsp2 hk2 hax2 hcx2 hdx2 h122 h152 hw3 hrsp3 hk3 hax3 hcx3 hdx3 h123
      h153
    refine ev_lstep (dsegP h hp hpc hmap hB.rsp0 (L := []) (by simp) 0 wD109
      ⟨trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_,
        fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, trivial⟩)
    · simp only [CondsOk, AllOf, and_true, X86.Auto.sev_not,
        ult_rr_eval (env := dEnv c s 0) (r := .rax) (r' := .r14) hctr hn hax h14, Bool.not_eq_true',
        decide_eq_false_iff_not] at hcs
      exact spin st' hm hpc' hfs hw0 hrsp0 hax0 (by omega)
    · simp only [CondsOk, AllOf, and4T_eval (env := dEnv c s 0) hT hf h15] at hcs
      exact absurd hcs.1 Bool.false_ne_true
    · simp only [CondsOk, AllOf, and_true, and4T_eval (env := dEnv c s 0) hT hf h15, X86.Auto.sev_not,
        ult_rr_eval (env := dEnv c s 0) (r := .rax) (r' := .r14) hctr hn hax h14, Bool.not_eq_false',
        decide_eq_true_eq] at hcs
      obtain ⟨hor, -, hlt⟩ := hcs
      have hsub := sub_eval (env := dEnv c s 0) hlt hn h14 hax
      rw [shror_eval (by omega) hf hsub (shl_eval hf h15)] at hor
      have hor' : c.F.n - ctr ||| 4 * c.T < 2 ^ 32 := of_decide_eq_true hor
      have h1 : c.F.n - ctr < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.left_le_or hor'
      have h2 : 4 * c.T < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.or_comm _ _ ▸ Nat.left_le_or) hor'
      refine dv st' .W32 154 hm hpc' hfs hw2 hrsp2 hlt (.inr ⟨rfl, rfl, h1, h2⟩)
        ⟨(rq_keep hm hk2 (by simp)).trans hj0.1, (rq_keep hm hk2 (by simp)).trans hj0.2.1,
          (rq_keep hm hk2 (by simp)).trans h14, (hm.regs .r15 _ h152).trans (shl_eval hf h15)⟩
        (rq_lit hm h122) ((hm.regs .rax _ hax2).trans (trunc_eval h1 hsub)) ((hm.regs .rcx _ hcx2).trans hsub)
        (rq_lit hm hdx2)
    · simp only [CondsOk, AllOf, and_true, and4T_eval (env := dEnv c s 0) hT hf h15, X86.Auto.sev_not,
        ult_rr_eval (env := dEnv c s 0) (r := .rax) (r' := .r14) hctr hn hax h14, Bool.not_eq_false',
        decide_eq_true_eq] at hcs
      obtain ⟨-, -, hlt⟩ := hcs
      have hsub := sub_eval (env := dEnv c s 0) hlt hn h14 hax
      exact dv st' .W64 133 hm hpc' hfs hw3 hrsp3 hlt (.inl ⟨rfl, rfl⟩)
        ⟨(rq_keep hm hk3 (by simp)).trans hj0.1, (rq_keep hm hk3 (by simp)).trans hj0.2.1,
          (rq_keep hm hk3 (by simp)).trans h14, (hm.regs .r15 _ h153).trans (shl_eval hf h15)⟩
        (rq_lit hm h123) ((hm.regs .rax _ hax3).trans hsub) ((hm.regs .rcx _ hcx3).trans hsub) (rq_lit hm hdx3)
  · have hj1 : dJob c true s := by simpa using hj
    have h15 : rq s .r15 = BitVec.ofNat 64 (4 * c.T) := hj1.2.2.2
    have hL : ∀ p ∈ [((.r12 : Reg64), 1)], rq s p.1 = BitVec.ofNat 64 p.2 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact h12 rfl
    ok_split wD122_ok with hw0 hrsp0 hax0 hw2 hrsp2 hk2 hax2 hcx2 hdx2 h122 hw3 hrsp3 hk3 hax3 hcx3 hdx3 h123
    refine ev_lstep (dsegP h hp hpc hmap hB.rsp0 hL 0 wD122 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_,
        fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, trivial⟩)
    · simp only [CondsOk, AllOf, and_true, X86.Auto.sev_not,
        ult_rr_eval (env := dEnv c s 0) (r := .rax) (r' := .r14) hctr hn hax h14, Bool.not_eq_true',
        decide_eq_false_iff_not] at hcs
      exact spin st' hm hpc' hfs hw0 hrsp0 hax0 (by omega)
    · simp only [CondsOk, AllOf, and_true, X86.Auto.sev_not,
        ult_rr_eval (env := dEnv c s 0) (r := .rax) (r' := .r14) hctr hn hax h14, Bool.not_eq_false',
        decide_eq_true_eq] at hcs
      obtain ⟨hor, hlt⟩ := hcs
      have hsub := sub_eval (env := dEnv c s 0) hlt hn h14 hax
      rw [shror_eval (B := .reg .r15) (by omega) hf hsub h15] at hor
      have hor' : c.F.n - ctr ||| 4 * c.T < 2 ^ 32 := of_decide_eq_true hor
      have h1 : c.F.n - ctr < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.left_le_or hor'
      have h2 : 4 * c.T < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.or_comm _ _ ▸ Nat.left_le_or) hor'
      exact dv st' .W32 154 hm hpc' hfs hw2 hrsp2 hlt (.inr ⟨rfl, rfl, h1, h2⟩) (dJob.leaf hj1 hm hk2)
        (rq_lit hm h122) ((hm.regs .rax _ hax2).trans (trunc_eval h1 hsub)) ((hm.regs .rcx _ hcx2).trans hsub)
        (rq_lit hm hdx2)
    · simp only [CondsOk, AllOf, and_true, X86.Auto.sev_not,
        ult_rr_eval (env := dEnv c s 0) (r := .rax) (r' := .r14) hctr hn hax h14, Bool.not_eq_false',
        decide_eq_true_eq] at hcs
      obtain ⟨-, hlt⟩ := hcs
      have hsub := sub_eval (env := dEnv c s 0) hlt hn h14 hax
      exact dv st' .W64 133 hm hpc' hfs hw3 hrsp3 hlt (.inl ⟨rfl, rfl⟩) (dJob.leaf hj1 hm hk3)
        (rq_lit hm h123) ((hm.regs .rax _ hax3).trans hsub) ((hm.regs .rcx _ hcx3).trans hsub) (rq_lit hm hdx3)

end

end

end X86.Conc.Rel
