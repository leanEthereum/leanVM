module

public import X86.Cfg.PoolSegD8

/-!
# The dispatcher's segments: the divisions and the walks to the claim

`div133` (`divq %r15`, then `wD134`), `div154` (`divl %r15d`, then `wD155`): from a state before the division with
`r = n - ctr` in RAX and RCX, `4T` in R15, RDX clear, to the claim's site with `batch r (4T)`.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

/-- The environment with no region is well formed. -/
theorem wf_nil [Labels] (m : MachineData) : (Env.ofMachine m []).WF :=
  ⟨fun _ _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h, fun _ _ _ _ _ _ _ h ↦ by simp at h⟩

variable [Host]

section
variable {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd)
include hc hp

/-- The walk from 134 (or 155) to the claim, RAX the quotient `q`. -/
theorem tail142 {r q : Nat} (hq : q = r / (4 * c.T)) (hr : r < 2 ^ 64) {j : Nat}
    (hjj : j = 134 ∨ j = 155) (m : MachineData) (hB : DBase c 0 1 ⟨m, dA c.toEnv j⟩)
    (hj : dJob c true ⟨m, dA c.toEnv j⟩) (h12 : m.regs.get64 .r12 = 1#64)
    (hax : m.regs.get64 .rax = BitVec.ofNat 64 q) (hcx : m.regs.get64 .rcx = BitVec.ofNat 64 r)
    (hmap : Mapped m.dmem (dFrame c - 8#64) 152) :
    letI : XHost := xhOf ‹_›
    Eventually (lstepP c.toEnv (dW c) fun _ ↦ True) (dGoal c (.claim (batch r (4 * c.T))) 142)
      ⟨m, dA c.toEnv j⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hnT := hc.nT
  have hf : 4 * c.T < 2 ^ 64 := by omega
  have hq' : q < 2 ^ 64 := by rw [hq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hr
  have h15 : m.regs.get64 .r15 = BitVec.ofNat 64 (4 * c.T) := hj.2.2.2
  have hL : ∀ p ∈ [((.r12 : Reg64), 1)], rq ⟨m, dA c.toEnv j⟩ p.1 = BitVec.ofNat 64 p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact h12
  have hval : ∀ (st' : MachineState) {S' : SState} {X : Sym},
      (letI : XHost := xhOf ‹_›; Match (dEnv c ⟨m, dA c.toEnv j⟩ 0) S' st'.data) →
      S'.reg .rax = some (.ite gtC (.lit 1) X) → S'.reg .rsi = some (.ite gtC (.lit 1) X) →
      X.eval (dEnv c ⟨m, dA c.toEnv j⟩ 0) = BitVec.ofNat 64 (min q 4096) →
      rq st' .rax = BitVec.ofNat 64 (batch r (4 * c.T)) ∧ rq st' .rsi = BitVec.ofNat 64 (batch r (4 * c.T)) := by
    intro st' S' X hm ha hs hX
    have e := gt_eval (env := dEnv c ⟨m, dA c.toEnv j⟩ 0) hr hf h15 hcx X
    rw [batch_of hq hX] at e
    exact ⟨(hm.regs .rax _ ha).trans e, (hm.regs .rsi _ hs).trans e⟩
  rcases hjj with rfl | rfl
  · ok_split wD134_ok with hw0 hrsp0 hk0 h120 hax0 hsi0 hw1 hrsp1 hk1 h121 hax1 hsi1
    refine dsegP h hp rfl hmap hB.rsp0 hL 0 wD134 ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
    · simp only [CondsOk, AllOf, and_true, ultlit_eval (env := dEnv c ⟨m, dA c.toEnv 134⟩ 0) hq' hax,
        decide_eq_true_eq] at hcs
      obtain ⟨e1, e2⟩ := hval st' hm hax0 hsi0 (by rw [Nat.min_eq_left (by omega)]; exact hax)
      exact leaf142 hc hB hj hmap hm hpc' hfs hw0 hrsp0 hk0 h120 e1 e2
    · simp only [CondsOk, AllOf, and_true, ultlit_eval (env := dEnv c ⟨m, dA c.toEnv 134⟩ 0) hq' hax,
        decide_eq_false_iff_not] at hcs
      obtain ⟨e1, e2⟩ := hval st' hm hax1 hsi1 (by rw [Nat.min_eq_right (by omega)]; rfl)
      exact leaf142 hc hB hj hmap hm hpc' hfs hw1 hrsp1 hk1 h121 e1 e2
  · ok_split wD155_ok with hw0 hrsp0 hk0 h120 hax0 hsi0 hw1 hrsp1 hk1 h121 hax1 hsi1
    refine dsegP h hp rfl hmap hB.rsp0 hL 0 wD155 ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
    · simp only [CondsOk, AllOf, and_true, X86.Auto.sev_not,
        ultlit_eval (env := dEnv c ⟨m, dA c.toEnv 155⟩ 0) hq' hax, Bool.not_eq_true',
        decide_eq_false_iff_not] at hcs
      obtain ⟨e1, e2⟩ := hval st' hm hax0 hsi0 (by rw [Nat.min_eq_right (by omega)]; rfl)
      exact leaf142 hc hB hj hmap hm hpc' hfs hw0 hrsp0 hk0 h120 e1 e2
    · simp only [CondsOk, AllOf, and_true, X86.Auto.sev_not,
        ultlit_eval (env := dEnv c ⟨m, dA c.toEnv 155⟩ 0) hq' hax, Bool.not_eq_false',
        decide_eq_true_eq] at hcs
      obtain ⟨e1, e2⟩ := hval st' hm hax1 hsi1 (by rw [Nat.min_eq_left (by omega)]; exact hax)
      exact leaf142 hc hB hj hmap hm hpc' hfs hw1 hrsp1 hk1 h121 e1 e2

/-- **The division** at 133 (`w = .W64`) or 154 (`w = .W32`, both operands below `2^32`), then on to the claim. -/
theorem divC (hT : 0 < c.T) {r : Nat} (hr : r < 2 ^ 64) {w : Width} {j : Nat}
    (hwj : (w = .W64 ∧ j = 133) ∨ (w = .W32 ∧ j = 154 ∧ r < 2 ^ 32 ∧ 4 * c.T < 2 ^ 32)) (m : MachineData)
    (hB : DBase c 0 1 ⟨m, dA c.toEnv j⟩) (hj : dJob c true ⟨m, dA c.toEnv j⟩) (h12 : m.regs.get64 .r12 = 1#64)
    (hax : m.regs.get64 .rax = BitVec.ofNat 64 r) (hcx : m.regs.get64 .rcx = BitVec.ofNat 64 r)
    (hdx : m.regs.get64 .rdx = BitVec.ofNat 64 0) (hmap : Mapped m.dmem (dFrame c - 8#64) 152) :
    letI : XHost := xhOf ‹_›
    Eventually (lstepP c.toEnv (dW c) fun _ ↦ True) (dGoal c (.claim (batch r (4 * c.T))) 142)
      ⟨m, dA c.toEnv j⟩ := by
  letI : XHost := xhOf ‹_›
  have hnT := hc.nT
  have hf : 4 * c.T < 2 ^ 64 := by omega
  have h15 : m.regs.get64 .r15 = BitVec.ofNat 64 (4 * c.T) := hj.2.2.2
  have hwW8 : (w == .W8) = false := by rcases hwj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hdx' : (m.regs.get (.low .rdx w)).toNat = 0 := by
    rw [get_low, hdx]
    rcases hwj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hb : (m.regs.get (.low .r15 w)).toNat ≠ 0 := by
    rw [get_low, h15]
    rcases hwj with ⟨rfl, -⟩ | ⟨rfl, -, -, h32⟩
    · simp only [low_W64, BitVec.toNat_ofNat, Width.bits]
      omega
    · simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
  obtain ⟨S', hS⟩ : ∃ S', divState w .r15 (init []) = some S' := by
    rcases hwj with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hd : S'.reg .rax = some (.bin .udiv w (.reg .rax) (.reg .r15)) ∧
      keepsR S' [.rsp, .rbx, .rcx, .r12, .r13, .r14, .r15] = true ∧ S'.mem = [] := by
    rcases hwj with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have := div64_ok
      rw [hS] at this
      ok_split this with a1 a2 a3
      exact ⟨a1, a2, a3⟩
    · have := div32_ok
      rw [hS] at this
      ok_split this with a1 a2 a3
      exact ⟨a1, a2, a3⟩
  obtain ⟨hrax, hk, hmem⟩ := hd
  have hdp : (divD w .r15 :: code.drop (j + 1)).IsInfixAt Host.prog (c.kd + j) := by
    rcases hwj with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩
    · exact infix_at hp dcode133
    · exact infix_at hp dcode154
  have hpool : poolPc c.toEnv (Host.addrOf (c.kd + j)) := .inl ⟨j, by omega, rfl⟩
  refine .step _ (fun st ↦ (Match (Env.ofMachine m []) S' st.data ∧ st.pc = Host.addrOf (c.kd + j + 1)) ∧
      st.data.regs.fsBase = m.regs.fsBase)
    (lstepP_step1 hdp hpool (by rcases hwj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)
      (step1_imp (step1_fs _ (step_divI hwW8 hdp hdx' hb hS)) fun st hst ↦ ⟨fun p _ ↦ ?_, trivial, hst⟩)) ?_
  · rw [Match.dmem_eq hst.1.1 (wf_nil m) hmem]
    rfl
  rintro ⟨m1, pc1⟩ ⟨⟨hm1, hpc1⟩, hfs1⟩
  dsimp only at hpc1 hfs1
  subst hpc1
  have hrk : ∀ q ∈ [Reg64.rsp, .rbx, .rcx, .r12, .r13, .r14, .r15], m1.regs.get64 q = m.regs.get64 q :=
    fun q hq ↦ hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq))
  have hd1 : m1.dmem = m.dmem := Match.dmem_eq hm1 (wf_nil m) hmem
  have hax1 : m1.regs.get64 .rax = BitVec.ofNat 64 (r / (4 * c.T)) := by
    refine (hm1.regs .rax _ hrax).trans ?_
    show BinOp.apply .udiv w (m.regs.get64 .rax) (m.regs.get64 .r15) = _
    rw [hax, h15]
    rcases hwj with ⟨rfl, -⟩ | ⟨rfl, -, h1, h2⟩
    · exact udiv64v hr hf
    · exact udiv32v h1 h2
  have hB1 : DBase c 0 1 ⟨m1, Host.addrOf (c.kd + j + 1)⟩ :=
    DBase.congr hB (hrk .rsp (by simp)) hd1 hfs1 (hm1.df.trans rfl)
  have hj1 : dJob c true ⟨m1, Host.addrOf (c.kd + j + 1)⟩ :=
    ⟨(hrk .rbx (by simp)).trans hj.1, (hrk .r13 (by simp)).trans hj.2.1, (hrk .r14 (by simp)).trans hj.2.2.1,
      (hrk .r15 (by simp)).trans hj.2.2.2⟩
  rcases hwj with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩
  · exact tail142 hc hp rfl hr (.inl rfl) m1 hB1 hj1 ((hrk .r12 (by simp)).trans h12) hax1
      ((hrk .rcx (by simp)).trans hcx) (hd1 ▸ hmap)
  · exact tail142 hc hp rfl hr (.inr rfl) m1 hB1 hj1 ((hrk .r12 (by simp)).trans h12) hax1
      ((hrk .rcx (by simp)).trans hcx) (hd1 ▸ hmap)

end

end

end X86.Conc.Rel
