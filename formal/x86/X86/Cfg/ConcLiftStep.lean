module

public import X86.Cfg.ConcLiftKit

/-!
# The lifting theorem's simulation: a step of a task in progress

`stutter`: a real step of a thread whose task is in progress is a step of its run on its view (Kraken's frame property
with the rest of memory as the frame), the two-phase machine standing still: the relation holds again with that task
one step further.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-! ## Facts about a task's view -/

theorem inRange_succ8 {a p : BitVec 64} {n : Nat} (h : InRange a n p) : InRange a (n + 8) p := by
  unfold InRange at *; omega

/-- A private byte is not an input. -/
theorem privOf_not_ro {F : TaskFamily} {m0 m1 : MachineData} (hTD : TileDisjoint F) (hd : F.dpre m0)
    (hv : TaskView F (sOf m1) (eOf m1) m0 m1) (hs : sOf m1 < eOf m1) (he : eOf m1 ≤ F.n) {p : BitVec 64}
    (hp : privOf F m0 m1 p) : ¬ F.ro m0 p := by
  rcases hp with h | h
  · exact ((hTD m0 hd).1 _ _ p hs he h).2
  · exact fun hr ↦ hv.apart p h (.inl hr)

/-- A byte of a task's view that is not private is an input with the entry's value. -/
theorem view_ro {F : TaskFamily} {m0 m1 : MachineData} (hv : TaskView F (sOf m1) (eOf m1) m0 m1) {p : BitVec 64}
    (hm : (m1.dmem.get? p).isSome) (hp : ¬ privOf F m0 m1 p) : F.ro m0 p ∧ m1.dmem.get? p = m0.dmem.get? p := by
  have hr : F.ro m0 p := Classical.byContradiction fun hr ↦ by
    have := hv.only p fun h ↦ by
      rcases h with h | h | h
      · exact hr h
      · exact hp (.inl h)
      · exact hp (.inr h)
    rw [this] at hm; exact absurd hm (by decide)
  exact ⟨hr, hv.shared p (.inl hr)⟩

/-- `D` is `d` plus the bytes of `D` outside `d`'s domain. -/
theorem combines_of {d D : DataMem} (h : ∀ p, (d.get? p).isSome → D.get? p = d.get? p) :
    Combines d (restrictTo D fun p ↦ ¬ (d.get? p).isSome) D := by
  refine ⟨fun p hp ↦ rget_not (by simpa using hp), fun p ↦ ?_⟩
  by_cases hp : (d.get? p).isSome
  · rw [h p hp]; cases hd : d.get? p with
    | none => rw [hd] at hp; exact absurd hp (by decide)
    | some v => rfl
  · rw [rget_of hp]; cases hd : d.get? p with
    | none => rfl
    | some v => rw [hd] at hp; exact absurd rfl hp

theorem isSome_iff_mem {d : DataMem} {p : BitVec 64} : (d.get? p).isSome ↔ p ∈ d := by
  rw [ExtHashMap.mem_iff_isSome_getElem?]; rfl

section
variable [Host] {F : TaskFamily} {m0 : MachineData} {x : AState} {σr : CState} {pf : Nat → Option Pend} {N : Nat}

/-- A task in progress' view is `σr`'s memory on its domain. -/
theorem pend_view (hTD : TileDisjoint F) (hd : F.dpre m0) (hrel : Rel F m0 x σr pf N) {k : Nat} {q : Pend}
    {ta tr : Thread} (hp : PendAt F m0 x.1 σr k q ta tr) :
    ∀ p, (q.2.data.dmem.get? p).isSome → σr.mem.get? p = q.2.data.dmem.get? p := by
  intro p hs
  have hm := (hp.dom p).mp hs
  by_cases hpr : privOf F m0 q.1 p
  · exact (hp.priv p ⟨hpr, hm⟩).1
  · obtain ⟨hro, hv⟩ := view_ro hp.view hm hpr
    rw [hp.keep p hpr, hv, hrel.out p fun j q' hq' hpd ↦ ?_, hrel.ro p hro (by rwa [← hv])]
    obtain ⟨ta', tr', hp'⟩ := hrel.pend j q' hq'
    exact privOf_not_ro hTD hd hp'.view hp'.lt hp'.le hpd.1 hro

/-- A step of a state whose memory is part of `D`, run on `D`: an outcome of the state's step, the rest of `D` kept. -/
theorem view_step (hK : KrakenFrame) (hD : KrakenSameDom) {s : MachineState} {D : DataMem}
    (hs : ∀ p, (s.data.dmem.get? p).isSome → D.get? p = s.data.dmem.get? p) {P : MachineState → Prop}
    (h : step1 Host.exe s P) :
    step1 Host.exe ⟨{ s.data with dmem := D }, s.pc⟩ fun s' ↦ ∃ s0, P s0 ∧
      (∀ p, (s0.data.dmem.get? p).isSome ↔ (s.data.dmem.get? p).isSome) ∧ s0.pc = s'.pc ∧
      { s'.data with dmem := s0.data.dmem } = s0.data ∧
      ∀ p, s'.data.dmem.get? p = if (s.data.dmem.get? p).isSome then s0.data.dmem.get? p else D.get? p := by
  refine step1_imp (hK s _ D _ (combines_of hs) (hD s P h)) ?_
  rintro s' ⟨s0, ⟨hdom, hP⟩, hpc, hdata, hc⟩
  have hdom' : ∀ p, (s0.data.dmem.get? p).isSome ↔ (s.data.dmem.get? p).isSome := fun p ↦ by
    rw [isSome_iff_mem, isSome_iff_mem]; exact hdom p
  refine ⟨s0, hP, hdom', hpc, hdata, fun p ↦ ?_⟩
  rw [hc.2 p]
  by_cases hp : (s.data.dmem.get? p).isSome
  · simp only [hp, ↓reduceIte]
    cases h0 : s0.data.dmem.get? p with
    | none => have := (hdom' p).mpr hp; rw [h0] at this; exact absurd this (by decide)
    | some v => rfl
  · have h0 : s0.data.dmem.get? p = none := by
      cases h0 : s0.data.dmem.get? p with
      | none => rfl
      | some v => exact absurd ((hdom' p).mp (by rw [h0]; rfl)) hp
    simp only [hp, h0, Option.none_or, Bool.false_eq_true, ↓reduceIte]
    exact rget_of hp

omit [Host] in
theorem privD_congr {F : TaskFamily} {m0 : MachineData} {a b : Pend} (h : a.1 = b.1) (p : BitVec 64) :
    privD F m0 a p ↔ privD F m0 b p := by
  unfold privD; rw [h]

omit [Host] in
theorem threads_after_ne {σ : CState} {i j : Nat} {t : Thread} {s' : MachineState} (h : j ≠ i) :
    (σ.after i t s').threads j = σ.threads j := by
  simp only [CState.after, setThread, h, ↓reduceIte]

omit [Host] in
theorem threads_after_self {σ : CState} {i : Nat} {t : Thread} {s' : MachineState} :
    (σ.after i t s').threads i = some { t with cpu := s'.data, pc := s'.pc } := by
  simp only [CState.after, setThread, ↓reduceIte]

/-- **A step of a task in progress** is a step of its run on its view; the two-phase machine stands still. -/
theorem stutter {O : Oracle} (hK : KrakenFrame) (hD : KrakenSameDom) (hX : ExtTraps O) (hTD : TileDisjoint F)
    (hd : F.dpre m0) (hrel : Rel F m0 x σr pf N) {k : Nat} {q : Pend} {tr : Thread} (hk : pf k = some q)
    (htr : σr.threads k = some tr) {mid : Pend → Prop} (hs : pstep F m0 q mid) :
    ¬ O.isExt tr.pc ∧ step1 Host.exe (tr.view σr.mem) fun s' ↦ ∃ y, mid y ∧
      (Eventually (pstep F m0) (pQ F) y → Rel F m0 x (σr.after k tr s') (upd pf k (some y)) N) := by
  obtain ⟨ta, tr', hp⟩ := hrel.pend k q hk
  obtain rfl : tr' = tr := by have := hp.htr; rw [htr] at this; exact (Option.some.inj this).symm
  have h1 := hs.2 fun h ↦ h
  refine ⟨fun he ↦ hX q.2 _ (by rw [← hp.rpc]; exact he) h1, ?_⟩
  have e : ({ tr'.cpu with dmem := σr.mem } : MachineData) = { q.2.data with dmem := σr.mem } :=
    congrArg (fun c : MachineData ↦ { c with dmem := σr.mem }) hp.rcpu
  have hview : tr'.view σr.mem = ⟨{ q.2.data with dmem := σr.mem }, q.2.pc⟩ := by
    show (⟨{ tr'.cpu with dmem := σr.mem }, tr'.pc⟩ : MachineState) = _
    rw [e, hp.rpc]
  rw [hview]
  refine step1_imp (view_step hK hD (pend_view hTD hd hrel hp) h1) ?_
  rintro s' ⟨s0, ⟨hso, hmid⟩, hdom, hpc, hdata, hmem⟩
  refine ⟨(q.1, s0), hmid, fun hev ↦ ?_⟩
  have hdom1 : ∀ p, (s0.data.dmem.get? p).isSome ↔ (q.1.dmem.get? p).isSome := fun p ↦ (hdom p).trans (hp.dom p)
  have hkeep : ∀ p, ¬ privOf F m0 q.1 p → s0.data.dmem.get? p = q.1.dmem.get? p := by
    intro p hpr
    cases hq1 : q.1.dmem.get? p with
    | none =>
      cases h0 : s0.data.dmem.get? p with
      | none => rfl
      | some v => have := (hdom1 p).mp (by rw [h0]; rfl); rw [hq1] at this; exact absurd this (by decide)
    | some v =>
      rw [hso p fun hw ↦ ?_, hp.keep p hpr, hq1]
      rcases hw with (hw | hw) | hw
      · exact hpr (.inl hw)
      · exact hpr (.inr (inRange_succ8 hw))
      · rw [hq1] at hw; cases hw
  have heq : ∀ p, ¬ privD F m0 q p → s'.data.dmem.get? p = σr.mem.get? p := by
    intro p hpd
    rw [hmem p]
    by_cases hq2 : (q.2.data.dmem.get? p).isSome
    · simp only [hq2, ↓reduceIte]
      have hm := (hp.dom p).mp hq2
      have hpr : ¬ privOf F m0 q.1 p := fun h ↦ hpd ⟨h, hm⟩
      rw [hkeep p hpr, pend_view hTD hd hrel hp p hq2, hp.keep p hpr]
    · simp only [hq2, Bool.false_eq_true, ↓reduceIte]
  have hpf : ∀ j a, upd pf k (some (q.1, s0)) j = some a → ∃ a', pf j = some a' ∧ a.1 = a'.1 := by
    intro j a ha
    by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha; exact ⟨q, hk, rfl⟩
    · rw [upd_ne _ _ hjk] at ha; exact ⟨a, ha, rfl⟩
  refine ⟨fun j hj ↦ ?_, hrel.live, fun j ↦ ?_, fun j hj ↦ ?_, fun j a ha ↦ ?_, ?_, fun p hno ↦ ?_, hrel.ro⟩
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [hrel.bound _ hj] at hk; cases hk
    rw [upd_ne _ _ hjk]; exact hrel.bound j hj
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self, hrel.busy, hk]; rfl
    · rw [upd_ne _ _ hjk]; exact hrel.busy j
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [upd_self] at hj; cases hj
    rw [upd_ne _ _ hjk] at hj
    rw [threads_after_ne hjk]; exact hrel.thr j hj
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha
      refine ⟨ta, { tr' with cpu := s'.data, pc := s'.pc }, ⟨hp.hta, hp.run, hp.pc, hp.cpu, hp.lt, hp.le, hp.view,
        threads_after_self, ?_, hpc.symm, hdata, hev, hdom1, hkeep, fun p hpd ↦ ⟨?_, (hp.priv p hpd).2⟩⟩⟩
      · rw [← hp.same]
      · show s'.data.dmem.get? p = s0.data.dmem.get? p
        rw [hmem p]; simp only [(hp.dom p).mpr hpd.2, ↓reduceIte]
    · rw [upd_ne _ _ hjk] at ha
      obtain ⟨ta', tr'', hp'⟩ := hrel.pend j a ha
      refine ⟨ta', tr'', { hp' with htr := by rw [threads_after_ne hjk]; exact hp'.htr, priv := fun p hpd ↦ ⟨?_,
        (hp'.priv p hpd).2⟩ }⟩
      show s'.data.dmem.get? p = _
      rw [heq p fun h ↦ hrel.disj j k a q hjk ha hk p hpd h]; exact (hp'.priv p hpd).1
  · intro j j' a b hne ha hb p hpa hpb
    obtain ⟨a', ha', h1⟩ := hpf j a ha
    obtain ⟨b', hb', h2⟩ := hpf j' b hb
    exact hrel.disj j j' a' b' hne ha' hb' p ((privD_congr h1 p).mp hpa) ((privD_congr h2 p).mp hpb)
  · show s'.data.dmem.get? p = _
    rw [heq p fun h ↦ hno k (q.1, s0) (upd_self _ _ _) h]
    refine hrel.out p fun j a ha h ↦ ?_
    by_cases hjk : j = k
    · subst hjk; rw [hk] at ha; cases ha; exact hno _ (q.1, s0) (upd_self _ _ _) h
    · exact hno j a (by rw [upd_ne _ _ hjk]; exact ha) h

end

end

end X86.Conc
