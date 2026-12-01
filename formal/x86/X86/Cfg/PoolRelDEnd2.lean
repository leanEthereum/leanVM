module

public import X86.Cfg.PoolRelDEnd

/-!
# The dispatcher's task end, the site lemmas

`site_dEnd`: the busy dispatcher's task over `s..e` ends (`TileEndR`): the range done, the dispatcher at the task's
return address `ret` with its frame (`DBase` at offset 0) and the callee-saved registers of the task's entry, on a
run to its next site. Two instances: `site_dTaskEnd` (the drain's task, back at the load of `counter`, 121, its
site at once) and `site_dInlineEnd` (the inline task over `0..n`, `n > 0`, at 27, on the run through 197 to the
return).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

variable [Host]

/-- The dispatcher's frame in its local memory after its task's end. -/
theorem TEnd.dMap {c : Ctx} {x : DState} {ps : PS} {a : Aux} {s e : Nat} {cpu : MachineData}
    {win : BitVec 64 → Prop} {m1 m1' : MachineData} {σ' : CState} {g' : Ghost}
    (T : TEnd c x ps a c.i0 s e cpu win m1 m1' σ' g') {f : Nat → Option Run} (h : RelP c x ps a f) (t : Thread) :
    dMap c (locOf σ' g' c.i0 t) :=
  dMap_of T.ctx fun p hp ↦ by
    obtain ⟨ho, hm⟩ := h.dreg p hp
    exact ⟨by rw [T.gm hm]; exact ho, T.mapx hm⟩

/-- **The dispatcher's task end**, generic in the task's site. -/
theorem site_dEnd {O : Oracle} {c : Ctx} (hc : CtxOk c) (hIT : ∀ fs p, c.errno fs p → p ≠ inTaskOf fs)
    {U : BitVec 64 → Prop} {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hbj : x.2 c.i0 = true)
    {s e : Nat} {d' : DPh} {q' : Nat} {ret : Int64}
    (hcase : (ps.d = .task s e ∧ d' = .observe) ∨ (ps.d = .inlineTask ∧ d' = .done))
    (hact : Act c.F.n c.T ps .disp (dEndPS ps s e d')) (hse : s < e) (hen : e ≤ c.F.n)
    (hnd : (s, e) ∉ ps.done) (hdisj : ∀ r ∈ ps.done, r.2 ≤ s ∨ e ≤ r.1)
    (hout : ∀ p, c.F.out s e c.m0 p → (x.1.1.mem.get? p).isSome → x.1.2.own p = .thread c.i0)
    (hsite : ∀ st, dGoal c ps.d a.qd st → DBase c 8 1 st ∧ retOf st.data = ret ∧
      rq st .rsi = BitVec.ofNat 64 s ∧ rq st .rdx = BitVec.ofNat 64 e)
    (hseg : ∀ st0 st, dMap c st → dGoal c ps.d a.qd st0 → st.pc = ret → DBase c 0 1 st →
      (∀ r, calleeSaved r = true → rq st r = rq st0 r) →
      Eventually (lstep c.toEnv) Run.at ⟨st, dGoal c d' q', dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  intro t ht _
  refine ⟨fun _ ↦ ?_, fun hb ↦ absurd (hbj.symm.trans hb) (by decide),
    fun hb ↦ absurd (hbj.symm.trans hb) (by decide)⟩
  obtain ⟨t0, ht0, hs0, hr⟩ := h.disp
  rw [ht] at ht0
  cases ht0
  obtain ⟨-, hg⟩ := hr.2 hbj
  obtain ⟨hB, hret, hrsi, hrdx⟩ := hsite _ hg
  have hnT := hc.nT
  have hs : sOf t.cpu = s := by
    show (t.cpu.regs.get64 .rsi).toNat = s
    have : t.cpu.regs.get64 .rsi = BitVec.ofNat 64 s := hrsi
    have h64 : s < 2 ^ 64 := by omega
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h64
  have hes : eOf t.cpu = e := by
    show (t.cpu.regs.get64 .rdx).toNat = e
    have : t.cpu.regs.get64 .rdx = BitVec.ofNat 64 e := hrdx
    have h64 : e < 2 ^ 64 := by omega
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h64
  have hpr : ∀ p, privOf c.F c.m0 t.cpu p ↔
      c.F.out s e c.m0 p ∨ InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p := fun p ↦ by
    unfold privOf; rw [hs, hes]
  intro m1 m1' c' hm1 hview hvm hpost hrsp' hdomm hdom2 _ hc' hfs σ' g' hthr hlive hmem1 hmem2 hmemE hdirty hown
    hnew
  rw [hs, hes] at hview hpost
  have hrsp : rspOf t.cpu = rspOf c.m0 - 136#64 - BitVec.ofNat 64 8 := hB.rsp
  obtain ⟨hD0, -, -⟩ := hc.dstk
  have hD := hc.D
  have hwinD : ∀ p, InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p → InRange (stackWin c.D c.m0) c.D p :=
    fun p hp ↦ dwin_in (S := c.F.stack) (by omega) hD0 (by unfold stackWin at hp; rw [← hrsp]; exact hp)
  have hfsE : ∀ p, c.errno t.cpu.regs.fsBase.toBitVec p → c.errno c.m0.regs.fsBase.toBitVec p := fun p hE ↦ by
    have h0 : t.cpu.regs.fsBase = c.m0.regs.fsBase := hB.fs
    rw [h0] at hE; exact hE
  have T : TEnd c x ps a c.i0 s e t.cpu (InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8)) m1 m1' σ' g' :=
    { ctx := hc, inv := hinv, rel := ⟨f, h⟩, se := hse, en := hen, nd := hnd, disj := hdisj, pr := hpr
      memE := hmemE, errOwn := fun p hE ↦ h.ghost.disp p (.inr (.inr (hfsE p hE)))
      errW := fun p hE ↦ .inl (.inr (.inr (hfsE p hE))), errU := fun p hE ↦ .inr (.inr (.inl (hfsE p hE)))
      errIT := fun p hE ↦ hIT _ p hE
      winW := fun p hp ↦ .inl (.inl (hwinD p hp)), winU := fun p hp ↦ .inl (hwinD p hp)
      privOwn := fun p hp hm ↦ by
        rcases (hpr p).mp hp with ho | hw
        · exact hout p ho hm
        · exact h.ghost.disp p (.inl ((hwinD p hw).mono (Nat.le_add_right _ _)))
      view := hview, post := hpost, domm := hdomm, dom2 := hdom2, live := hlive, mem1 := hmem1, mem2 := hmem2
      dirty := hdirty, own := hown, vm := hvm, newOwn := hnew }
  obtain ⟨hretEq, hB', hcs⟩ :=
    dEnd_base T hB hm1 hvm hrsp' hc' hfs (t' := { t with cpu := c', pc := retOf m1 }) rfl
  have hst : t.status = .run := by
    rw [hs0]; rcases hcase with ⟨h1, -⟩ | ⟨h1, -⟩ <;> (rw [h1]; try rfl)
  exact I_act hinv hact (h.dEnd hcase T ht hthr rfl hst
    (hseg _ _ (T.dMap h _) hg (show retOf m1 = ret from hretEq.trans hret) hB' hcs))

/-- **The drain's task end** (the dispatcher's task over `s..e`): back at the load of `counter` (121). -/
theorem site_dTaskEnd {O : Oracle} {c : Ctx} (hc : CtxOk c) (hIT : ∀ fs p, c.errno fs p → p ≠ inTaskOf fs)
    {U : BitVec 64 → Prop} {x : DState} {ps : PS}
    {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hbj : x.2 c.i0 = true)
    {s e : Nat} (hd : ps.d = .task s e) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  have hpo : ps.d.post = true := by rw [hd]; rfl
  have hpend : (s, e) ∈ Pool.pend ps := by
    unfold Pool.pend
    exact List.mem_append_left _ (by rw [hd]; exact List.mem_singleton_self _)
  have hse := (hinv.cover hpo).1 (s, e) (List.mem_append_right _ hpend)
  refine site_dEnd (d' := .observe) (q' := 121) (ret := dA c.toEnv 121) hc hIT hinv h hbj (.inl ⟨hd, rfl⟩)
    (by show dNext c.F.n c.T ps _; unfold dNext; rw [hd]; try rfl) hse.1 (Nat.le_trans hse.2 (Nat.min_le_right _ _))
    (pend_not_done hinv hpo hpend) (fun r hr ↦ tiling_apart (hinv.cover hpo) hr hpend)
    (fun p ho hm ↦ h.ghost.held c.i0 (s, e) p (h.hold.dtask s e hd) ho hm) (fun st hg ↦ ?_)
    (fun st0 st _ hg0 hpc hB hcs ↦ ?_)
  · rw [hd] at hg
    obtain ⟨-, hret, hB, -, -, -, hrsi, hrdx⟩ := hg
    exact ⟨hB, hret, hrsi, hrdx⟩
  · rw [hd] at hg0
    obtain ⟨-, -, -, hJob, hr12, -⟩ := hg0
    refine .done _ ⟨hB, .inr ⟨rfl, hpc, ⟨?_, ?_, ?_, ?_⟩, (hcs .r12 rfl).trans hr12⟩⟩
    · exact (hcs .rbx rfl).trans hJob.1
    · exact (hcs .r13 rfl).trans hJob.2.1
    · exact (hcs .r14 rfl).trans hJob.2.2.1
    · exact (hcs .r15 rfl).trans hJob.2.2.2

/-- **The inline task's end** (`n > 0`): the range `0..n` done, the dispatcher at 27 on its run (`hseg`, through
`IN_TASK`'s clear at 197) to the return. -/
theorem site_dInlineEnd {O : Oracle} {c : Ctx} (hc : CtxOk c) (hIT : ∀ fs p, c.errno fs p → p ≠ inTaskOf fs)
    {U : BitVec 64 → Prop} {x : DState} {ps : PS}
    {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hbj : x.2 c.i0 = true)
    (hd : ps.d = .inlineTask) (hn : 0 < c.F.n) {q' : Nat}
    (hseg : ∀ st, dMap c st → st.pc = dA c.toEnv 27 → DBase c 0 1 st →
      Eventually (lstep c.toEnv) Run.at ⟨st, dGoal c .done q', dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  have h0 : c.F.n ≠ 0 := by omega
  have hpo : ps.d.post = false := by rw [hd]; rfl
  have hnil : ps.done = [] := hinv.pre hpo (by rw [hd]; exact fun e ↦ by cases e)
  refine site_dEnd (s := 0) (e := c.F.n) (d' := .done) (q' := q') (ret := dA c.toEnv 27) hc hIT hinv h hbj
    (.inr ⟨hd, rfl⟩) (by show dNext c.F.n c.T ps _; unfold dNext; rw [hd]; simp only [h0, ite_false]; try rfl)
    hn (Nat.le_refl _) (by rw [hnil]; exact List.not_mem_nil) (fun r hr ↦ by rw [hnil] at hr; cases hr)
    (fun p ho hm ↦ (h.ghost.out p ho hm).2 hpo) (fun st hg ↦ ?_) (fun _ st hm _ hpc hB _ ↦ hseg st hm hpc hB)
  rw [hd] at hg
  obtain ⟨hB, hg⟩ := hg
  simp only [h0, ite_false] at hB
  rcases hg with ⟨hn0, -⟩ | ⟨-, -, hret, -, hrsi, hrdx⟩
  · exact absurd hn0 h0
  · exact ⟨hB, hret, hrsi, hrdx⟩

end

end X86.Conc.Rel
