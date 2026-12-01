module

public import X86.Cfg.ConcLiftRFin

/-!
# The lifting theorem for allocating families: the pool's steps, the kit

* `RelR.poolR`: a step of a thread with no task in progress keeps the relation, from what it does to each kind of
  byte, thread, ghost and registry entry.
* `RelR.unseen3`: a state the real one does not show the pool thread (`Unseen3` under the real ghost) is one the
  two-phase state does not show it (`UnseenR` under the two-phase ghost).
* `localCall3_of_R`: so a pool call local on the two-phase machine (`LocalCallR`) is local on the real one.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-- **A call local over tasks' allocations is local** at every state it relates to the current one. -/
theorem localCall3_of_R {O : Oracle} (hKR : KeepsRunning O) {a : Int64} {σ σr : CState} {g gr : Ghost} {k : Nat}
    (hloc : LocalCallR O a σ g k) (hRr : UnseenR g k σ σr)
    (h3 : ∀ σ3, Unseen3 gr k σr σ3 → UnseenR g k σ σ3) : LocalCall3 O a σr gr k := by
  intro σ3 hu3
  have hR3 := h3 σ3 hu3
  refine ⟨(hloc σ3 hR3).1, fun σ3' hc3 ↦ ?_⟩
  obtain ⟨σ', hc', hsm3⟩ := (hloc σ3 hR3).2.1 σ3' hc3
  obtain ⟨σr', hcr, hsmr⟩ := (hloc σr hRr).2.2 σ' hc'
  refine ⟨σr', hcr, ?_, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩, fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩⟩
  · funext q
    by_cases hq : σ3.live q = σ.live q
    · rw [(hsm3.1 q).1 hq, (hsmr.1 q).1 (by rw [← hu3.1]; exact hq)]
    · rw [((hsm3.1 q).2 hq).1, ((hsmr.1 q).2 (by rw [← hu3.1]; exact hq)).1, hu3.1]
  · by_cases hq : normThreads σ3.threads j = normThreads σ.threads j
    · rw [(hsm3.2.1 j).1 hq, (hsmr.2.1 j).1 (hj ▸ hq)]
    · have h1 := ((hsm3.2.1 j).2 hq).1
      have h2 := ((hsmr.2.1 j).2 (fun e ↦ hq (hj.trans e))).1
      unfold normThreads at hj ⊢; rw [h1, h2]; exact hj
  · have hjk : j ≠ k := fun h ↦ by subst h; exact hj hu3.2.1
    rcases hu3.2.2.1 j hjk with e | ⟨⟨t, ht, hr⟩, t3, ht3, hr3⟩
    · exact absurd e hj
    · exact ⟨by rw [hKR a k σ3 σ3' hc3 j hjk t3 ht3 hr3, ht3], by rw [hKR a k σr σr' hcr j hjk t ht hr, ht]⟩
  · by_cases hq : σ3.mem[p]? = σ.mem[p]?
    · rw [(hsm3.2.2 p).1 hq, (hsmr.2.2 p).1 (hp ▸ hq)]
    · rw [((hsm3.2.2 p).2 hq).1, ((hsmr.2.2 p).2 (fun e ↦ hq (hp.trans e))).1, hp]
  · refine ⟨?_, ?_⟩
    · by_cases hq : σ3.mem[p]? = σ.mem[p]?
      · rw [(hsm3.2.2 p).1 hq, ((hsmr.2.2 p).2 (fun e ↦ hp (hq.trans e.symm))).2, hq]
      · exact ((hsm3.2.2 p).2 hq).1
    · by_cases hq : σr.mem[p]? = σ.mem[p]?
      · rw [(hsmr.2.2 p).1 hq, ((hsm3.2.2 p).2 (fun e ↦ hp (e.trans hq.symm))).2, hq]
      · exact ((hsmr.2.2 p).2 hq).1

section
variable [Host] {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
  {R0 : MachineData → Reg} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat}

omit [Host] in
theorem normThreads_run {ts ts' : Nat → Option Thread} {j : Nat} (h : normThreads ts' j = normThreads ts j)
    {t : Thread} (ht : ts j = some t) (hr : t.status = .run) : ∃ t', ts' j = some t' ∧ t'.status = .run := by
  unfold normThreads at h
  rw [ht] at h
  obtain ⟨t', ht', he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨t', ht', by have := congrArg Thread.status he; exact this.trans hr⟩

/-- **A state the real one does not show a pool thread is one the two-phase state does not show it.** -/
theorem RelR.unseen3 (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} (hk : pf k = none) {σ3 : CState}
    (hu : Unseen3 gr k σr σ3) : UnseenR x.1.2 k x.1.1 σ3 := by
  have hU := hrel.unseen hk
  refine ⟨fun q ↦ ?_, hu.2.1.trans hU.2.1, fun j hjk ↦ ?_, fun p ↦ ?_⟩
  · rw [hu.1]; exact hU.1 q
  · rcases hu.2.2.1 j hjk with e | ⟨h1, h2⟩
    · rcases hU.2.2.1 j hjk with e' | ⟨⟨t, ht, hr⟩, h3⟩
      · exact .inl (e.trans e')
      · obtain ⟨t3, ht3, hr3⟩ := h3
        exact .inr ⟨⟨t, ht, hr⟩, normThreads_run e ht3 hr3⟩
    · rcases hU.2.2.1 j hjk with e' | ⟨h3, _⟩
      · obtain ⟨t, ht, hr⟩ := h1
        exact .inr ⟨normThreads_run e'.symm ht hr, h2⟩
      · exact .inr ⟨h3, h2⟩
  · rcases hu.2.2.2 p with e | ⟨⟨j, hjk, hj⟩, -⟩
    · rcases hU.2.2.2 p with e' | h
      · left; rw [ExtHashMap.get?_eq_getElem?, e, ← ExtHashMap.get?_eq_getElem?]; exact e'
      · exact .inr h
    · right
      cases hx : x.1.1.mem.get? p with
      | some v => exact .inl ⟨j, hjk, by rw [← hrel.own_eq (by rw [hx]; rfl)]; exact hj⟩
      | none => exact .inr ⟨rfl, hrel.unmapped_pool hk hx⟩

/-- A byte a busy thread's run has is one it holds, or an input of the two-phase memory. -/
theorem RelR.run_cases (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {j : Nat} {q : PendRun} {ta tr : Thread}
    (hp : PendA stack ext F m0 R0 x.1.1 σr gr j q ta tr) {p : BitVec 64} (hm : (q.2.1.data.dmem.get? p).isSome) :
    heldR F m0 q p ∨ (F.ro m0 p ∧ (m0.dmem.get? p).isSome ∧ x.1.1.mem.get? p = m0.dmem.get? p) := by
  cases h1 : q.1.dmem.get? p with
  | none => exact .inl (.inr ⟨h1, hm⟩)
  | some v =>
    have h1' : (q.1.dmem.get? p).isSome := by rw [h1]; rfl
    by_cases hpr : privOf F m0 q.1 p
    · exact .inl (.inl ⟨hpr, h1'⟩)
    · obtain ⟨hro, hv⟩ := view_ro hp.view h1' hpr
      have hm0 : (m0.dmem.get? p).isSome := by rw [← hv]; exact h1'
      exact .inr ⟨hro, hm0, hrel.ro p hro hm0⟩

/-- **A pool step keeps the relation**, from what it does to each kind of byte, thread, ghost and entry. -/
theorem RelR.poolR (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} (hk : pf k = none) {σa' σr' : CState}
    {ga' gr' : Ghost}
    (hthr : ∀ j, pf j = none → normT (σr'.threads j) = normT (σa'.threads j))
    (hbusy : ∀ j q, pf j = some q → σr'.threads j = σr.threads j ∧ σa'.threads j = x.1.1.threads j)
    (hout : ∀ p, (∀ j q, pf j = some q → ¬ heldR F m0 q p) → (∀ j q, pf j = some q → ¬ errno (runFs q) p) →
      σr'.mem.get? p = σa'.mem.get? p)
    (hheld : ∀ j q p, pf j = some q → heldR F m0 q p ∨ errno (runFs q) p →
      σr'.mem.get? p = σr.mem.get? p ∧ σa'.mem.get? p = x.1.1.mem.get? p)
    (hlive : σr'.live = σr.live ∧ σa'.live = x.1.1.live)
    (hown : ∀ p, gr'.own p = ga'.own p ∨ (σa'.mem.get? p = none ∧ (∀ k', ga'.own p ≠ .thread k') ∧
      (gr'.own p = .free ∨ ∃ j q, pf j = some q ∧ gr'.own p = .thread j)))
    (hownr : ∀ j p, j ≠ k → gr.own p = .thread j → gr'.own p = .thread j)
    (hdirty : gr'.dirty = ga'.dirty) (hdirtya : ∀ j, j ≠ k → ga'.dirty j = x.1.2.dirty j)
    (hro : RoOwnB F m0 x.2 ga') (hin : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → σa'.mem.get? p = x.1.1.mem.get? p)
    (hufree : ∀ p k', σr'.mem.get? p = none → gr'.own p ≠ .thread k')
    (hfown : ∀ j q p k', pf j = some q → freshR q p → ga'.own p ≠ .thread k')
    (hentry : ∀ r, (F.ro m0 r ∨ F.out 0 F.n m0 r) → (m0.dmem.get? r).isSome → (σa'.mem.get? r).isSome) :
    RelR stack ext errno F m0 R0 ((σa', ga'), x.2) σr' gr' pf N := by
  refine ⟨hrel.bound, hrel.busy, hthr, fun j q hq ↦ ?_, hout, fun r ↦ ?_, hown, hdirty, fun p hr hm ↦ ?_, hro,
    fun j q hq ↦ ?_, hufree, fun hZ r ↦ by rw [hlive.1]; exact hrel.nozero hZ r, hfown, fun r h1 h2 ↦ ?_,
    fun j q hq p hpd ↦ (hheld j q p hq (.inl (.inl hpd))).2.trans (hrel.vmem j q hq p hpd), hrel.vfs,
    fun j q hq p he ↦ ?_⟩
  · obtain ⟨ta, tr, hp⟩ := hrel.pend j q hq
    have hjk := busy_ne hk hq
    refine ⟨ta, tr, { hp with
      hta := by rw [(hbusy j q hq).2]; exact hp.hta
      htr := by rw [(hbusy j q hq).1]; exact hp.htr
      priv := fun p hpd ↦ ?_
      fresh := fun p hf ↦ ?_
      rreal := fun r n hr ↦ by rw [hlive.1]; exact hp.rreal r n hr
      rns := fun r n p hr hx ↦ ?_
      rx := fun r hr ↦ ?_ }⟩
    · obtain ⟨e1, e2⟩ := hheld j q p hq (.inl (.inl hpd))
      obtain ⟨h1, h2, h3⟩ := hp.priv p hpd
      exact ⟨e1.trans h1, by rw [e2]; exact h2, hownr j p hjk h3⟩
    · obtain ⟨e1, e2⟩ := hheld j q p hq (.inl (.inr hf))
      obtain ⟨h1, h2, h3⟩ := hp.fresh p hf
      exact ⟨e1.trans h1, by rw [e2]; exact h2, hownr j p hjk h3⟩
    · refine hp.rns r n p hr ?_
      rcases hrel.run_cases hp (hp.rdom r (by rw [hr]; simp)) with h | ⟨hro, hm0, hx0⟩
      · rw [← (hheld j q r hq (.inl h)).2]; exact hx
      · rw [hin r hro hm0, hx0] at hx; rw [hx] at hm0; cases hm0
    · obtain ⟨h1, h2⟩ := hp.rx r hr
      refine ⟨by rw [hlive.2]; exact h1, ?_⟩
      rw [(hheld j q r hq (.inl (.inr (hrel.rx_fresh hp hr)))).2]; exact h2
  · rw [hlive.1]
    show σr.live r = σa'.live r ∨ _
    rw [hlive.2]; exact hrel.live r
  · rw [hin p hr hm]; exact hrel.ro p hr hm
  · rw [hdirtya j (busy_ne hk hq)]; exact hrel.clean j q hq
  · exact ⟨hentry r h1 h2, by rw [hlive.1]; exact (hrel.entry r h1 h2).2⟩
  · obtain ⟨e1, e2⟩ := hheld j q p hq (.inr he)
    obtain ⟨h1, h2, h3, h4⟩ := hrel.errB j q hq p he
    exact ⟨hownr j p (busy_ne hk hq) h1, by rw [e1]; exact h2, by rw [e2]; exact h3, h4⟩

end

end

end X86.Conc
