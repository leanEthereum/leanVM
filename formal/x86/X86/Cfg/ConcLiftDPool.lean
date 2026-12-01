module

public import X86.Cfg.ConcLiftDEnd

/-!
# The lifting theorem carrying the ghost: the pool's steps

A step of a thread `k` with no task in progress, away from the task's entry. Its view under the ghost is the same on
both machines (`RelD.restrict_acc`: the two memories differ only on bytes busy threads own), so an instruction has the
same outcomes on both, and the real memory after it is the two-phase one's off the tasks' private bytes
(`poolLockedD`, `poolUnlockedD`, by `RelD.after`). An external call's real state is one the two-phase state does not
see (`RelD.unseen`), so the call's locality on every such state (`athreadStepD`'s hypothesis) gives the real call's
outcomes and its locality (`poolExtD`).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {F : TaskFamily} {m0 : MachineData} {x : DState} {σr : CState} {pf : Nat → Option Pend} {N : Nat}

omit [Host] in
theorem normT_eq_none {a b : Option Thread} (h : normT a = normT b) (hb : b = none) : a = none := by
  cases a with
  | none => rfl
  | some _ => rw [hb] at h; cases h

/-- A thread the two-phase machine does not have, the real one does not have. -/
theorem RelD.none_thr (hrel : RelD F m0 x σr pf N) {k : Nat} (h : x.1.1.threads k = none) : σr.threads k = none := by
  cases hk : pf k with
  | none => exact normT_eq_none (hrel.thr k hk) h
  | some q =>
    obtain ⟨_, _, hp⟩ := hrel.pend k q hk
    rw [hp.hta] at h; cases h

omit [Host] in
/-- Outside the view a step ran on, its outcome has no byte. -/
theorem out_none {d M : DataMem} {A : BitVec 64 → Prop} (hdom : ∀ p, p ∈ d ↔ p ∈ restrictTo M A) {p : BitVec 64}
    (h : ¬ A p) : d.get? p = none := by
  have hn : p ∉ restrictTo M A := fun hm ↦ by
    rw [ExtHashMap.mem_iff_isSome_getElem?, getElem?_restrictTo_of_not h] at hm; cases hm
  rw [ExtHashMap.get?_eq_getElem?]
  exact ExtHashMap.getElem?_eq_none fun hm ↦ hn ((hdom p).mp hm)

/-- **After a pool instruction** of thread `k` (`tr` its real state) to `s'` on its view, with the ghost `g'`, the
machines are related. -/
theorem RelD.after (hrel : RelD F m0 x σr pf N) {k : Nat} (hk : pf k = none) {ta : Thread} {d : DataMem}
    {U : BitVec 64 → Prop} (hU : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → ¬ U p) {s' : MachineState}
    (hdom : ∀ p, p ∈ s'.data.dmem ↔ p ∈ restrictTo x.1.1.mem (accOf x.1.2 k ta)) {g' : Ghost}
    (hown : ∀ j p, j ≠ k → x.1.2.own p = .thread j → g'.own p = .thread j)
    (hdirty : ∀ j, j ≠ k → g'.dirty j = x.1.2.dirty j) (hro : RoOwn F m0 g')
    (hSO : SameOutside x.1.1.mem
      (x.1.1.after k ta ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩).mem U) :
    RelD F m0 ((x.1.1.after k ta ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem },
      s'.pc⟩, g'), x.2)
      (σr.after k (ta.withDmem d) ⟨{ s'.data with dmem := liftView σr.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩)
      pf N := by
  refine hrel.pool hk hrel.live (fun j hj ↦ ?_) (fun j q hq ↦ ?_) (fun p hno ↦ ?_) (fun j q p hq hpd ↦ ?_) hown
    hdirty hro (fun p hr hm ↦ hSO p (hU p hr hm))
  · by_cases hjk : j = k
    · subst hjk
      rw [threads_after_self, threads_after_self]
      rfl
    · rw [threads_after_ne hjk, threads_after_ne hjk]; exact hrel.thr j hj
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [hk] at hq; cases hq
    exact ⟨threads_after_ne hjk, threads_after_ne hjk⟩
  · show (liftView σr.mem _ s'.data.dmem).get? p = (liftView x.1.1.mem _ s'.data.dmem).get? p
    by_cases ha : accOf x.1.2 k ta p
    · rw [liftView_of ha, liftView_of ha]
    · rw [liftView_not ha (out_none hdom ha), liftView_not ha (out_none hdom ha)]; exact hrel.out p hno
  · have ha := hrel.not_acc hk hq hpd ta
    exact ⟨liftView_not ha (out_none hdom ha), liftView_not ha (out_none hdom ha)⟩

/-- **A locked pool instruction**: `dexec`'s locked arm on the real machine from the two-phase machine's. -/
theorem poolLockedD (hrel : RelD F m0 x σr pf N) {k : Nat} (hk : pf k = none) {ta : Thread} {d : DataMem}
    {U : BitVec 64 → Prop} (hU : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → ¬ U p) {P : DState → Prop}
    {Q : CState × Ghost → Prop} (hQ : ∀ x', P x' → ∀ σr', RelD F m0 x' σr' pf N → Q (σr', x'.1.2))
    (h : step1 Host.exe (ta.view (restrictTo x.1.1.mem (accOf x.1.2 k ta))) fun s' ↦
      (∀ p, s'.data.dmem[p]? ≠ (restrictTo x.1.1.mem (accOf x.1.2 k ta))[p]? →
        x.1.2.own p = .thread k ∨ x.1.2.own p = .shared) ∧
      ∃ g', LockedGhost x.1.2 g' k ∧
        SameOutside x.1.1.mem (x.1.1.after k ta
          ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩).mem U ∧
        RoOwn F m0 g' ∧
        P ((x.1.1.after k ta ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩,
          g'), x.2)) :
    step1 Host.exe ((ta.withDmem d).view (restrictTo σr.mem (accOf x.1.2 k (ta.withDmem d)))) fun s' ↦
      (∀ p, s'.data.dmem[p]? ≠ (restrictTo σr.mem (accOf x.1.2 k (ta.withDmem d)))[p]? →
        x.1.2.own p = .thread k ∨ x.1.2.own p = .shared) ∧
      ∃ g', LockedGhost x.1.2 g' k ∧
        Q (σr.after k (ta.withDmem d)
          ⟨{ s'.data with dmem := liftView σr.mem (accOf x.1.2 k (ta.withDmem d)) s'.data.dmem }, s'.pc⟩, g') := by
  rw [hrel.restrict_acc hk (ta.withDmem d)]
  refine step1_imp (krakenSameDom _ _ h) ?_
  rintro s' ⟨hdom, hw, g', hLG, hSO, hRO, hP⟩
  refine ⟨hw, g', hLG, hQ _ hP _ (hrel.after hk hU hdom (fun j p hjk ↦ (hLG.own_iff p hjk).mpr)
    (fun j hjk ↦ hLG.2.2 j hjk) hRO hSO)⟩

/-- **An unlocked pool instruction**: `dexec`'s unlocked arm on the real machine from the two-phase machine's. -/
theorem poolUnlockedD (hrel : RelD F m0 x σr pf N) {k : Nat} (hk : pf k = none) {ta : Thread} {d : DataMem}
    {U : BitVec 64 → Prop} (hU : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → ¬ U p) {P : DState → Prop}
    {Q : CState × Ghost → Prop} (hQ : ∀ x', P x' → ∀ σr', RelD F m0 x' σr' pf N → Q (σr', x'.1.2))
    (h : step1 Host.exe (ta.view (restrictTo x.1.1.mem (accOf x.1.2 k ta))) fun s' ↦
      UnlockedOk x.1.2 k ta (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem) ∧
        SameOutside x.1.1.mem (x.1.1.after k ta
          ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩).mem U ∧
        RoOwn F m0 { x.1.2 with dirty := (dexec.setDirty x.1.2 k ta
          (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem)) } ∧
        P ((x.1.1.after k ta ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩,
          { x.1.2 with dirty := (dexec.setDirty x.1.2 k ta
            (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem)) }), x.2)) :
    step1 Host.exe ((ta.withDmem d).view (restrictTo σr.mem (accOf x.1.2 k (ta.withDmem d)))) fun s' ↦
      UnlockedOk x.1.2 k (ta.withDmem d)
        (entryOf (ta.withDmem d) (restrictTo σr.mem (accOf x.1.2 k (ta.withDmem d))) s'.data.dmem) ∧
      Q (σr.after k (ta.withDmem d)
          ⟨{ s'.data with dmem := liftView σr.mem (accOf x.1.2 k (ta.withDmem d)) s'.data.dmem }, s'.pc⟩,
        { x.1.2 with dirty := (dexec.setDirty x.1.2 k (ta.withDmem d)
          (entryOf (ta.withDmem d) (restrictTo σr.mem (accOf x.1.2 k (ta.withDmem d))) s'.data.dmem)) }) := by
  rw [hrel.restrict_acc hk (ta.withDmem d)]
  refine step1_imp (krakenSameDom _ _ h) ?_
  rintro s' ⟨hdom, hw, hSO, hRO, hP⟩
  refine ⟨hw, hQ _ hP _ (hrel.after hk hU hdom (fun _ _ _ h ↦ h) (fun j hjk ↦ ?_) hRO hSO)⟩
  simp [dexec.setDirty, hjk]

/-- **A pool thread's external call**: `dexec`'s external arm and the call's locality on the real machine, from the
two-phase machine's arm and its locality on every state it does not see. -/
theorem poolExtD {O : Oracle} (hKR : KeepsRunning O) (hrel : RelD F m0 x σr pf N) {k : Nat} (hk : pf k = none)
    {a : Int64} {U : BitVec 64 → Prop} (hU : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → ¬ U p)
    {P : DState → Prop} {Q : CState × Ghost → Prop}
    (hQ : ∀ x', P x' → ∀ σr', RelD F m0 x' σr' pf N → Q (σr', x'.1.2))
    (hloc : ∀ σ2, Unseen3 x.1.2 k x.1.1 σ2 → LocalCall3 O a σ2 x.1.2 k)
    (hex : ∀ σ', O.call a k x.1.1 σ' →
      (∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → x.1.2.own p = .thread k ∨ x.1.1.mem[p]? = none) ∧
      ∃ g', ownFrame x.1.1 x.1.2 g' k ∧ SameOutside x.1.1.mem σ'.mem U ∧ RoOwn F m0 g' ∧ P ((σ', g'), x.2)) :
    ((∃ σr', O.call a k σr σr') ∧ ∀ σr', O.call a k σr σr' →
      (∀ p, σr'.mem[p]? ≠ σr.mem[p]? → x.1.2.own p = .thread k ∨ σr.mem[p]? = none) ∧
      ∃ g', ownFrame σr x.1.2 g' k ∧ Q (σr', g')) ∧ LocalCall3 O a σr x.1.2 k := by
  have hU3 := hrel.unseen hk
  refine ⟨?_, hloc σr hU3⟩
  obtain ⟨hexr, hmap⟩ := hloc x.1.1 (unseen3_refl _ _ _) σr hU3
  refine ⟨hexr, fun σr' hc ↦ ?_⟩
  obtain ⟨σ', hc', hsm⟩ := hmap σr' hc
  obtain ⟨hchg, g', hof, hSO, hRO, hP⟩ := hex σ' hc'
  have hout : ∀ p, (∀ j q, pf j = some q → ¬ privD F m0 q p) → σr.mem[p]? = x.1.1.mem[p]? := fun p hno ↦ by
    have := hrel.out p hno
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?] at this; exact this
  have hdiff : ∀ p, σr.mem[p]? ≠ x.1.1.mem[p]? → ∃ j q, pf j = some q ∧ privD F m0 q p := fun p hne ↦
    Classical.byContradiction fun hn ↦ hne (hout p fun j q hq hpd ↦ hn ⟨j, q, hq, hpd⟩)
  have hfree : ∀ p, σr.mem[p]? ≠ x.1.1.mem[p]? → x.1.2.own p ≠ .free := fun p hne hf ↦ by
    obtain ⟨j, q, hq, hpd⟩ := hdiff p hne
    rw [hrel.own hq hpd] at hf; cases hf
  have hne_k : ∀ j q, pf j = some q → j ≠ k := fun j q hq h ↦ by subst h; rw [hk] at hq; cases hq
  refine ⟨fun p hne ↦ ?_, g', ⟨fun p hne ↦ ?_, hof.2.1, hof.2.2⟩, hQ _ hP σr' ?_⟩
  · by_cases he : σr.mem[p]? = x.1.1.mem[p]?
    · rw [(hsm.2.2 p).1 he, he] at hne
      rcases hchg p hne with h | h
      · exact .inl h
      · exact .inr (he.trans h)
    · rw [((hsm.2.2 p).2 he).1] at hne; exact absurd rfl hne
  · obtain ⟨h1, h2⟩ := hof.1 p hne
    refine ⟨?_, h2.imp_right (Or.imp_right fun ⟨k', h1, h2⟩ ↦ ⟨k', h1, hrel.none_thr h2⟩)⟩
    rcases h1 with h | ⟨hf, hn⟩
    · exact .inl h
    · refine .inr ⟨hf, ?_⟩
      by_cases he : σr.mem[p]? = x.1.1.mem[p]?
      · exact he.trans hn
      · exact absurd hf (hfree p he)
  · refine hrel.pool hk hsm.1 (fun j hj ↦ (hsm.2.1 j).1 (hrel.thr j hj)) (fun j q hq ↦ ?_) (fun p hno ↦ ?_)
      (fun j q p hq hpd ↦ ?_) (fun j p hjk ↦ hof.own_of p hjk) (fun j hjk ↦ hof.2.2 j hjk) hRO
      (fun p hr hm ↦ hSO p (hU p hr hm))
    · obtain ⟨ta, tr, hp⟩ := hrel.pend j q hq
      exact ⟨by rw [hp.htr]; exact hKR a k σr σr' hc j (hne_k j q hq) tr hp.htr hp.status_eq,
        by rw [hp.hta]; exact hKR a k x.1.1 σ' hc' j (hne_k j q hq) ta hp.hta hp.run⟩
    · rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
      exact (hsm.2.2 p).1 (hout p hno)
    · rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?,
        ExtHashMap.get?_eq_getElem?]
      have hsame : σ'.mem[p]? = x.1.1.mem[p]? := Classical.byContradiction fun hn ↦ by
        obtain ⟨_, _, hpp⟩ := hrel.pend j q hq
        rcases hchg p hn with h | h
        · rw [hrel.own hq hpd] at h; exact hne_k j q hq (Owner.thread.inj h)
        · have := (hpp.priv p hpd).2.1
          rw [ExtHashMap.get?_eq_getElem?, h] at this; cases this
      by_cases he : σr.mem[p]? = x.1.1.mem[p]?
      · exact ⟨((hsm.2.2 p).1 he).trans (hsame.trans he.symm), hsame⟩
      · exact (hsm.2.2 p).2 he

end

end

end X86.Conc
