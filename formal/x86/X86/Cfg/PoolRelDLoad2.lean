module

public import X86.Cfg.PoolRelDLoad

/-!
# The dispatcher's loads of `running` and `counter`

`site_dSpin` (162) and `site_dCheck` (178): the loads of `running` past the drain; `site_dCtr` (108, after `publish`,
`r15 = T`; 121, in the drain, `r15 = 4T`): the load of `counter`, to the spin on `running` past `n`, else to the claim
of the batch.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Conc.SitesD X86.Code.F.Stable_parallel_dispatch_b14088d6
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

theorem dcode108 : code.drop 108 =
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (ripAdd poolL 32))))) ::
      code.drop 109 := by rfl

theorem dcode121 : code.drop 121 =
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (ripAdd poolL 32))))) ::
      code.drop 122 := by rfl

variable [Host]

/-- `running` fits 32 bits past `publish`. -/
theorem running_lt {c : Ctx} (hc : CtxOk c) {ps : PS} (hinv : Inv c.F.n c.T ps) (hpo : ps.d.post = true) :
    ps.running < 2 ^ 32 := by
  have := List.countP_le_length (p := Wk.owes) (l := ps.ws)
  have h1 := hinv.started (hinv.stPost (.inr hpo))
  have := hc.T32
  unfold PS.running
  omega

omit [Host] in
/-- The claimers with the dispatcher's control point changed, by whether it claims. -/
theorem claimers_d (ps : PS) (d' : DPh) (h : dClaim d' = dClaim ps.d) : claimers { ps with d := d' } = claimers ps := by
  unfold claimers
  rw [show dClaim ({ ps with d := d' } : PS).d = dClaim ps.d from h]

/-- **`spinR b`** (directive 162, `movl running, %ecx`): to `checkR` (178) when no worker owes the job or the spin is
spent, else to `spinR (b - 1)` (162). -/
theorem site_dSpin {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    {b : Nat} (hph : ps.d = .spinR b) {r : Run} (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 163 → DBase c 0 1 s → rq s .rax = BitVec.ofNat 64 b → b ≤ spinLimit →
      rq s .rcx = BitVec.ofNat 64 ps.running →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if ps.running = 0 ∨ b ≤ 1 then .checkR else .spinR (b - 1))
        (if ps.running = 0 ∨ b ≤ 1 then 178 else 162), dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB, hax, hbl⟩ := hg
  have hpo : ps.d.post = true := by rw [hph]; rfl
  have hrl := running_lt hc hinv hpo
  have hnp : ps.d ≠ .publish := by rw [hph]; exact fun e ↦ by cases e
  have hrw : wordIs x.1.1.mem 60 4 ps.running := by
    have := h.words.running
    simp only [hnp, false_and, ite_false] at this
    exact this
  refine dsite_load he hc hinv h ht hbj (q := 162) (by decide) hpc hnp dcode162 (by decide) hrw ?_
  refine I_act hinv (i := .disp) (ps' := { ps with d := if ps.running = 0 ∨ b ≤ 1 then .checkR else .spinR (b - 1) })
    (by show dNext _ _ _ _; unfold dNext; rw [hph])
    (h.dquiet hc hinv ht hbj (q' := if ps.running = 0 ∨ b ≤ 1 then 178 else 162) (by rw [hph]; split <;> rfl)
      (by rw [hph]; split <;> rfl) hnp (by split <;> exact fun e ↦ by cases e) (by rw [hph]; rfl) (by split <;> rfl)
      (fun b hb ↦ by split at hb <;> cases hb)
      ?_ (by rw [hst, dStatus_run (fun e ↦ by cases e), dStatus_run (by split <;> exact fun e ↦ by cases e)]) rfl ?_)
  · intro _
    rw [claimers_d _ _ (by rw [hph]; split <;> rfl)]
    exact h.ctr hpo
  · refine hseg _ (h.dMapE hc rfl _) rfl
      ⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.saved, hB.ret, hB.fs, hB.df, hB.inTask⟩
      ((get64_set64_ne _ _ (by decide)).trans hax) hbl ?_
    exact (get64_set64_self _ .rcx _).trans (zext_ofInt hrl)

/-- **`checkR`** (directive 178, `movl running, %ecx`): to `release` (182) when no worker owes the job, else to the
wait on `running` (the futex call at 176). -/
theorem site_dCheck {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    (hph : ps.d = .checkR) {r : Run} (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 179 → DBase c 0 1 s → rq s .rcx = BitVec.ofNat 64 ps.running →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if ps.running = 0 then .release else .waitR ps.running)
        (if ps.running = 0 then 182 else 176), dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB⟩ := hg
  have hpo : ps.d.post = true := by rw [hph]; rfl
  have hrl := running_lt hc hinv hpo
  have hnp : ps.d ≠ .publish := by rw [hph]; exact fun e ↦ by cases e
  have hrw : wordIs x.1.1.mem 60 4 ps.running := by
    have := h.words.running
    simp only [hnp, false_and, ite_false] at this
    exact this
  refine dsite_load he hc hinv h ht hbj (q := 178) (by decide) hpc hnp dcode178 (by decide) hrw ?_
  refine I_act hinv (i := .disp) (ps' := { ps with d := if ps.running = 0 then .release else .waitR ps.running })
    (by show dNext _ _ _ _; unfold dNext; rw [hph])
    (h.dquiet hc hinv ht hbj (q' := if ps.running = 0 then 182 else 176) (by rw [hph]; split <;> rfl)
      (by rw [hph]; split <;> rfl) hnp (by split <;> exact fun e ↦ by cases e) (by rw [hph]; rfl) (by split <;> rfl)
      (fun b hb ↦ by split at hb <;> cases hb)
      ?_ (by rw [hst, dStatus_run (fun e ↦ by cases e), dStatus_run (by split <;> exact fun e ↦ by cases e)]) rfl ?_)
  · intro _
    rw [claimers_d _ _ (by rw [hph]; split <;> rfl)]
    exact h.ctr hpo
  · refine hseg _ (h.dMapE hc rfl _) rfl
      ⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.saved, hB.ret, hB.fs, hB.df, hB.inTask⟩ ?_
    exact (get64_set64_self _ .rcx _).trans (zext_ofInt hrl)

/-- **The dispatcher's load of `counter`** (directive 108 after `publish`, `r15 = T`; 121 in the drain, `r15 = 4T`,
`r12 = 1`): to `spinR` (162) when `n <= counter`, else to the claim of the batch (142). -/
theorem site_dCtr {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    (hph : ps.d = .observe) {q : Nat} (hq : a.qd = q) {r : Run} (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv (q + 1) → DBase c 0 1 s → dJob c (q = 121) s →
      (q = 121 → rq s .r12 = 1#64) →
      rq s .rax = BitVec.ofNat 64 ps.counter →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c
        (if c.F.n ≤ ps.counter then .spinR spinLimit else .claim (batch (c.F.n - ps.counter) (4 * c.T)))
        (if c.F.n ≤ ps.counter then 162 else 142), dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  rw [hph, hq] at hg
  rw [hph] at hst
  obtain ⟨hB, hg⟩ := hg
  have hq' : q = 108 ∨ q = 121 := by rcases hg with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]
  obtain ⟨hpc, hJ, h12⟩ : t.pc = Host.addrOf (c.kd + q) ∧ dJob c (q = 121) (locOf x.1.1 x.1.2 c.i0 t) ∧
      (q = 121 → rq (locOf x.1.1 x.1.2 c.i0 t) .r12 = 1#64) := by
    rcases hg with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2, h3⟩
    · exact ⟨h1, by simpa using h2, fun e ↦ absurd e (by decide)⟩
    · exact ⟨h1, by simpa using h2, fun _ ↦ h3⟩
  have hpo : ps.d.post = true := by rw [hph]; rfl
  have hnp : ps.d ≠ .publish := by rw [hph]; exact fun e ↦ by cases e
  have hcw : wordIs x.1.1.mem 32 8 ps.counter := by
    have := h.words.counter
    simp only [hnp, false_and, ite_false] at this
    exact this
  have hcode : code.drop q =
      .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (ripAdd poolL 32))))) ::
        code.drop (q + 1) := by
    rcases hq' with rfl | rfl
    · exact dcode108
    · exact dcode121
  have hstarted := hinv.started (hinv.stPost (.inr hpo))
  have hclT : claimers ps ≤ c.T := by have := claimers_le ps; omega
  have hcl0 : dClaim ps.d = false := by rw [hph]; rfl
  refine dsite_load he hc hinv h ht hbj (q := q) (by rcases hq' with rfl | rfl <;> decide) hpc hnp hcode (by decide)
      hcw ?_
  have hev : ∀ (d' : DPh) (q' : Nat), (∀ s, dMap c s → s.pc = dA c.toEnv (q + 1) → DBase c 0 1 s → dJob c (q = 121) s →
      (q = 121 → rq s .r12 = 1#64) → rq s .rax = BitVec.ofNat 64 ps.counter →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c d' q', dW c, fun _ ↦ True⟩) →
      Eventually (lstep c.toEnv) Run.at ⟨locOf (x.1.1.after c.i0 t ⟨({ t.cpu with dmem := x.1.1.mem } :
        MachineData).setReg (.low .rax .W64) (BitVec.ofInt _ (ps.counter : Int)), Host.addrOf (c.kd + q + 1)⟩)
        x.1.2 c.i0 { t with
          cpu := ({ t.cpu with dmem := x.1.1.mem } : MachineData).setReg (.low .rax .W64)
            (BitVec.ofInt _ (ps.counter : Int))
          pc := Host.addrOf (c.kd + q + 1) }, dGoal c d' q', dW c, fun _ ↦ True⟩ := fun d' q' hs ↦
    hs _ (h.dMapE hc rfl _) rfl
      ⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.saved, hB.ret, hB.fs, hB.df, hB.inTask⟩
      ⟨(get64_set64_ne _ _ (by decide)).trans hJ.1, (get64_set64_ne _ _ (by decide)).trans hJ.2.1,
        (get64_set64_ne _ _ (by decide)).trans hJ.2.2.1, (get64_set64_ne _ _ (by decide)).trans hJ.2.2.2⟩
      (fun e ↦ (get64_set64_ne _ _ (by decide)).trans (h12 e))
      ((get64_set64_self _ .rax _).trans (by rw [BitVec.ofInt_natCast]))
  by_cases hle : c.F.n ≤ ps.counter
  · refine I_act hinv (i := .disp) (ps' := { ps with d := .spinR spinLimit })
      (by show dNext _ _ _ _; unfold dNext; rw [hph]; exact .inl ⟨hle, rfl⟩)
      (h.dquiet hc hinv ht hbj (q' := 162) (by rw [hph]; rfl) (by rw [hph]; rfl) hnp (by decide) (by rw [hph]; rfl) rfl
        (fun b hb ↦ by cases hb) ?_ (by rw [hst, dStatus_run (fun e ↦ by cases e), dStatus_run (fun e ↦ by cases e)])
        rfl (hev _ _ fun s h0 h1 h2 h3 h4 h5 ↦ by simpa only [hle, ite_true] using hseg s h0 h1 h2 h3 h4 h5))
    intro _
    rw [claimers_d _ _ (by rw [hph]; rfl)]
    exact h.ctr hpo
  · have hlt : ps.counter < c.F.n := by omega
    refine I_act hinv (i := .disp) (ps' := { ps with d := .claim (batch (c.F.n - ps.counter) (4 * c.T)) })
      (by show dNext _ _ _ _; unfold dNext; rw [hph]; exact .inr ⟨hlt, _, batch_pos (by omega), rfl⟩)
      (h.dquiet hc hinv ht hbj (q' := 142) (by rw [hph]; rfl) (by rw [hph]; rfl) hnp (fun e ↦ by cases e)
          (by rw [hph]; rfl) rfl
        (fun b hb ↦ by cases hb; exact batch_le _ _) ?_
        (by rw [hst, dStatus_run (fun e ↦ by cases e), dStatus_run (fun e ↦ by cases e)])
        rfl (hev _ _ fun s h0 h1 h2 h3 h4 h5 ↦ by simpa only [hle, ite_false] using hseg s h0 h1 h2 h3 h4 h5))
    intro _
    have hcnt := List.countP_le_length (p := fun w : Wk ↦ wClaim w.ph) (l := ps.ws)
    have hc1 : claimers { ps with d := .claim (batch (c.F.n - ps.counter) (4 * c.T)) } = claimers ps + 1 := by
      unfold claimers
      rw [hcl0]
      simp only [dClaim, ite_true, Bool.false_eq_true, ite_false]
      omega
    have : claimers ps + 1 ≤ c.T := by
      unfold claimers
      rw [hcl0]
      simp only [Bool.false_eq_true, ite_false]
      omega
    rw [hc1]
    omega

end

end X86.Conc.Rel
