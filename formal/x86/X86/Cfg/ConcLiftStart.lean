module

public import X86.Cfg.ConcLiftStep

/-!
# The lifting theorem's simulation: a task's start

`start`: a real step of a thread at the task's entry with no task in progress is the first step of the task's run on
its view (`TaskSpecs`), matched by the two-phase machine's `TileStart`: the relation holds again with the task in
progress.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-- Threads equal up to their memory field agree on everything a step reads. -/
theorem normT_eq {a b : Thread} (h : normT (some a) = normT (some b)) (D : DataMem) :
    ({ a.cpu with dmem := D } : MachineData) = { b.cpu with dmem := D } ∧ a.pc = b.pc ∧ a.status = b.status ∧
      a.fs = b.fs ∧ a.spur = b.spur := by
  have h' := Option.some.inj h
  have e1 := congrArg (fun t : Thread ↦ ({ t.cpu with dmem := D } : MachineData)) h'
  have e2 := congrArg Thread.pc h'
  have e3 := congrArg Thread.status h'
  have e4 := congrArg Thread.fs h'
  have e5 := congrArg Thread.spur h'
  exact ⟨e1, e2, e3, e4, e5⟩

theorem thread_upd_eq {a b : Thread} (h2 : a.status = b.status) (h3 : a.spur = b.spur) (c : MachineData)
    (pc : Int64) : ({ a with cpu := c, pc := pc } : Thread) = { b with cpu := c, pc := pc } := by
  obtain ⟨_, _, _, _⟩ := a
  obtain ⟨_, _, _, _⟩ := b
  simp only at h2 h3
  subst h2 h3
  rfl

theorem ne_add8 (a : BitVec 64) : a ≠ a + 8#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add] at this
  have h8 : (8#64).toNat = 8 := rfl
  rw [h8] at this
  have := a.isLt
  omega

/-- A step confined to `taskW` changes no byte that is not private. -/
theorem keep_of_stepW {F : TaskFamily} {m0 m1 : MachineData} {d d0 : DataMem}
    (hdom : ∀ p, (d0.get? p).isSome ↔ (m1.dmem.get? p).isSome) (hso : SameOutside d d0 (taskW F m0 m1))
    (hk : ∀ p, ¬ privOf F m0 m1 p → d.get? p = m1.dmem.get? p) :
    ∀ p, ¬ privOf F m0 m1 p → d0.get? p = m1.dmem.get? p := by
  intro p hpr
  cases hq1 : m1.dmem.get? p with
  | none =>
    cases h0 : d0.get? p with
    | none => rfl
    | some v => have := (hdom p).mp (by rw [h0]; rfl); rw [hq1] at this; exact absurd this (by decide)
  | some v =>
    rw [hso p fun hw ↦ ?_, hk p hpr, hq1]
    rcases hw with (hw | hw) | hw
    · exact hpr (.inl hw)
    · exact hpr (.inr (inRange_succ8 hw))
    · rw [hq1] at hw; cases hw

/-- A run confined to `taskW` as a run of a task in progress. -/
theorem pend_ev [Host] {F : TaskFamily} {m0 m1 : MachineData} {s : MachineState}
    (h : Eventually (stepW Oracle1.none (taskW F m0 m1)) (TaskQ F m1) s) : Eventually (pstep F m0) (pQ F) (m1, s) := by
  induction h with
  | done s hq => exact .done _ hq
  | step s mid hs _ ih =>
    refine .step _ (fun y ↦ y.1 = m1 ∧ mid y.2)
      (by unfold pstep stepW; exact xstep_imp hs fun s' h ↦ ⟨h.1, rfl, h.2⟩) ?_
    rintro ⟨y1, y2⟩ ⟨rfl, hy⟩
    exact ih y2 hy

section
variable [Host] {F : TaskFamily} {m0 : MachineData} {x : AState} {σr : CState} {pf : Nat → Option Pend} {N : Nat}

/-- **A task's start**: the real thread's first step of the task, the two-phase machine's `TileStart`. -/
theorem start {O : Oracle} (hK : KrakenFrame) (hD : KrakenSameDom) (hX : ExtTraps O) (hTD : TileDisjoint F)
    (hd : F.dpre m0) (hT : TaskSpecs Oracle1.none F) (hrel : Rel F m0 x σr pf N) {k : Nat} {ta tr : Thread}
    (hk : pf k = none) (hta : x.1.threads k = some ta) (htr : σr.threads k = some tr) (hrun : tr.status = .run)
    (hpc : tr.pc = F.fn) {P : AState → Prop} (hst : TileStart F m0 x k ta P) :
    ¬ O.isExt tr.pc ∧ step1 Host.exe (tr.view σr.mem) fun s' ↦ ∃ x' y, P x' ∧
      Rel F m0 x' (σr.after k tr s') (upd pf k (some y)) (max N (k + 1)) := by
  obtain ⟨hlt, hle, hview, hP⟩ := hst
  have hn := hrel.thr k hk
  rw [htr, hta] at hn
  obtain ⟨hcpu, hpc', hst', -, hsp'⟩ := normT_eq hn σr.mem
  let m1 : MachineData := { ta.cpu with dmem := restrictTo x.1.mem (viewOf F m0 ta.cpu) }
  have hev0 : Eventually (pstep F m0) (pQ F) (m1, ⟨m1, F.fn⟩) :=
    pend_ev (hT m0 hd (sOf ta.cpu) (eOf ta.cpu) hlt hle m1 hview)
  cases hev0 with
  | done _ hq => exact absurd hq.2.1 (ne_add8 _)
  | step _ mid hs hrest =>
  have h1 := hs.2 fun h ↦ h
  refine ⟨fun he ↦ hX ⟨m1, F.fn⟩ _ (by rw [← hpc]; exact he) h1, ?_⟩
  have hv1 : ∀ p, (m1.dmem.get? p).isSome → σr.mem.get? p = m1.dmem.get? p ∧ (x.1.mem.get? p).isSome ∧
      viewOf F m0 ta.cpu p := by
    intro p hp
    have hV : viewOf F m0 ta.cpu p := Classical.byContradiction fun hV ↦ by
      have : m1.dmem.get? p = none := rget_not hV
      rw [this] at hp; exact absurd hp (by decide)
    have hm : m1.dmem.get? p = x.1.mem.get? p := rget_of hV
    have hs1 : (x.1.mem.get? p).isSome := by rw [← hm]; exact hp
    refine ⟨?_, hs1, hV⟩
    rw [hm]
    refine hrel.out p fun j q hq hpd ↦ ?_
    obtain ⟨_, _, hp'⟩ := hrel.pend j q hq
    rw [(hp'.priv p hpd).2] at hs1; exact absurd hs1 (by decide)
  have hview' : tr.view σr.mem =
      ⟨{ (⟨m1, F.fn⟩ : MachineState).data with dmem := σr.mem }, (⟨m1, F.fn⟩ : MachineState).pc⟩ := by
    show (⟨{ tr.cpu with dmem := σr.mem }, tr.pc⟩ : MachineState) = _
    rw [hcpu, hpc]
  rw [hview']
  refine step1_imp (view_step hK hD (fun p hp ↦ (hv1 p hp).1) h1) ?_
  rintro s' ⟨s0, ⟨hso, hmid⟩, hdom, hpcs, hdata, hmem⟩
  have hkeep := keep_of_stepW hdom hso fun _ _ ↦ rfl
  let σa' : CState := { x.1 with mem := restrictTo x.1.mem fun p ↦ ¬ privOf F m0 ta.cpu p }
  refine ⟨(σa', setB x.2 k true), (m1, s0),
    hP σa' rfl rfl (fun p hp ↦ rget_not fun h ↦ h hp) (fun p hp ↦ rget_of hp), ?_⟩
  have hk1 : ∀ p, (m1.dmem.get? p).isSome → ¬ privOf F m0 m1 p → σa'.mem.get? p = m1.dmem.get? p := by
    intro p hp hpr
    rw [rget_of hpr]; exact (rget_of (hv1 p hp).2.2).symm
  have hnot : ∀ p, ¬ (m1.dmem.get? p).isSome → (σr.after k tr s').mem.get? p = σr.mem.get? p := by
    intro p hp
    show s'.data.dmem.get? p = _
    rw [hmem p]; simp only [hp, Bool.false_eq_true, ↓reduceIte]
  have hpriv : ∀ j q p, pf j = some q → privD F m0 q p → ¬ (m1.dmem.get? p).isSome := by
    intro j q p hq hpd hm
    obtain ⟨_, _, hp'⟩ := hrel.pend j q hq
    have := (hv1 p hm).2.1
    rw [(hp'.priv p hpd).2] at this; exact absurd this (by decide)
  have hσa' : ∀ p, ¬ (m1.dmem.get? p).isSome → σa'.mem.get? p = x.1.mem.get? p := by
    intro p hp
    by_cases hpr : privOf F m0 ta.cpu p
    · rw [rget_not fun h ↦ h hpr]
      have hV : viewOf F m0 ta.cpu p := .inr hpr
      have : m1.dmem.get? p = x.1.mem.get? p := rget_of hV
      cases hx : x.1.mem.get? p with
      | none => rfl
      | some v => rw [hx] at this; rw [this] at hp; exact absurd rfl hp
    · exact rget_of hpr
  refine ⟨fun j hj ↦ ?_, hrel.live, fun j ↦ ?_, fun j hj ↦ ?_, fun j a ha ↦ ?_, ?_, fun p hno ↦ ?_, fun p hro hm ↦ ?_⟩
  · have hjk : j ≠ k := by omega
    rw [upd_ne _ _ hjk]; exact hrel.bound j (by omega)
  · by_cases hjk : j = k
    · subst hjk; simp only [setB, upd, ↓reduceIte, Option.isSome_some]
    · simp only [setB, upd, hjk, ↓reduceIte]; exact hrel.busy j
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [upd_self] at hj; cases hj
    rw [upd_ne _ _ hjk] at hj
    rw [threads_after_ne hjk]; exact hrel.thr j hj
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha
      refine ⟨ta, { tr with cpu := s'.data, pc := s'.pc }, ⟨hta, by rw [← hst']; exact hrun,
        by rw [← hpc', hpc], rfl, hlt, hle, hview, threads_after_self, thread_upd_eq hst'.symm hsp'.symm _ _,
        hpcs.symm, hdata, hrest _ hmid, hdom, hkeep, fun p hpd ↦ ⟨?_, ?_⟩⟩⟩
      · show s'.data.dmem.get? p = s0.data.dmem.get? p
        rw [hmem p]; simp only [hpd.2, ↓reduceIte]
      · exact rget_not fun h ↦ h hpd.1
    · rw [upd_ne _ _ hjk] at ha
      obtain ⟨ta', tr', hp'⟩ := hrel.pend j a ha
      refine ⟨ta', tr', { hp' with htr := by rw [threads_after_ne hjk]; exact hp'.htr, priv := fun p hpd ↦ ⟨?_, ?_⟩ }⟩
      · rw [hnot p (hpriv j a p ha hpd)]; exact (hp'.priv p hpd).1
      · rw [hσa' p (hpriv j a p ha hpd)]; exact (hp'.priv p hpd).2
  · intro j j' a b hne ha hb p hpa hpb
    by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha
      rw [upd_ne _ _ (Ne.symm hne)] at hb
      exact hpriv j' b p hb hpb hpa.2
    · rw [upd_ne _ _ hjk] at ha
      by_cases hjk' : j' = k
      · subst hjk'; rw [upd_self] at hb; cases hb
        exact hpriv j a p ha hpa hpb.2
      · rw [upd_ne _ _ hjk'] at hb
        exact hrel.disj j j' a b hne ha hb p hpa hpb
  · have hno' : ∀ j q, pf j = some q → ¬ privD F m0 q p := fun j q hq h ↦ by
      by_cases hjk : j = k
      · subst hjk; rw [hk] at hq; cases hq
      · exact hno j q (by rw [upd_ne _ _ hjk]; exact hq) h
    by_cases hm : (m1.dmem.get? p).isSome
    · have hpr : ¬ privOf F m0 m1 p := fun h ↦ hno k (m1, s0) (upd_self _ _ _) ⟨h, hm⟩
      show s'.data.dmem.get? p = _
      rw [hmem p, hk1 p hm hpr]; simp only [hm, ↓reduceIte]
      exact hkeep p hpr
    · rw [hnot p hm, hσa' p hm]; exact hrel.out p hno'
  · have hpr : ¬ privOf F m0 m1 p := fun h ↦ privOf_not_ro (m1 := m1) hTD hd hview hlt hle h hro
    show (restrictTo x.1.mem _).get? p = _
    rw [rget_of hpr]; exact hrel.ro p hro hm

end

end

end X86.Conc
