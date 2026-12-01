module

public import X86.Cfg.ConcLiftRPoolKit

/-!
# The lifting theorem for allocating families: the pool's steps

A step of a thread `k` with no task in progress, away from the task's entry. Its view is the same on both machines
(`RelR.restrict_acc`), so an instruction has the same outcomes on both (`poolLockedR`, `poolUnlockedR`, through
`RelR.instrR`); an external call's real state is one the two-phase state does not show it (`RelR.unseen`), so the
pool's `LocalCallR` relates the outcomes and gives the real call's locality (`poolExtR`). The real ghost follows the
two-phase one but at bytes the two ghosts disagree on (`realG`), which the two-phase machine does not have.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
  {R0 : MachineData → Reg} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat}

open Classical in
/-- The real ghost after a pool step whose two-phase ghost is `g'`, the step leaving `K` out of data memory: the
real ghost where the ghosts disagreed at bytes of `K`, `g'` elsewhere. -/
noncomputable def realG (x : DState) (gr g' : Ghost) (K : BitVec 64 → Prop) : Ghost :=
  ⟨fun p ↦ if (x.1.1.mem.get? p = none ∧ gr.own p ≠ x.1.2.own p) ∧ K p then gr.own p else g'.own p, g'.dirty⟩

omit [Host] in
theorem realG_of {x : DState} {gr g' : Ghost} {K : BitVec 64 → Prop} {p : BitVec 64}
    (h : (x.1.1.mem.get? p = none ∧ gr.own p ≠ x.1.2.own p) ∧ K p) : (realG x gr g' K).own p = gr.own p := by
  unfold realG; exact ite_eq_left_of_eq_true _ _ (eq_true h)

omit [Host] in
theorem realG_not {x : DState} {gr g' : Ghost} {K : BitVec 64 → Prop} {p : BitVec 64}
    (h : ¬ ((x.1.1.mem.get? p = none ∧ gr.own p ≠ x.1.2.own p) ∧ K p)) : (realG x gr g' K).own p = g'.own p := by
  unfold realG; exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-- The ghost relation after a pool step of thread `k`, from what the step does to the two-phase ghost. -/
theorem RelR.ghost_after (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} {σa' : CState} {g' : Ghost}
    (hcl : ∀ p k', σa'.mem.get? p = none → g'.own p = .thread k' →
      x.1.1.mem.get? p = none ∧ x.1.2.own p = .thread k')
    (hoi : ∀ j p, j ≠ k → x.1.2.own p = .thread j → g'.own p = .thread j)
    (hfree : ∀ p, x.1.1.mem.get? p = none → gr.own p ≠ x.1.2.own p → (σa'.mem.get? p).isSome →
      gr.own p = .free) :
    (∀ p, (realG x gr g' fun p ↦ σa'.mem.get? p = none).own p = g'.own p ∨ (σa'.mem.get? p = none ∧
      (∀ k', g'.own p ≠ .thread k') ∧ ((realG x gr g' fun p ↦ σa'.mem.get? p = none).own p = .free ∨
        ∃ j q, pf j = some q ∧ (realG x gr g' fun p ↦ σa'.mem.get? p = none).own p = .thread j))) ∧
    ∀ j p, j ≠ k → gr.own p = .thread j → (realG x gr g' fun p ↦ σa'.mem.get? p = none).own p = .thread j := by
  refine ⟨fun p ↦ ?_, fun j p hjk ↦ ?_⟩
  · by_cases hK : (x.1.1.mem.get? p = none ∧ gr.own p ≠ x.1.2.own p) ∧ σa'.mem.get? p = none
    · rw [realG_of hK]
      rcases hrel.own p with e' | ⟨_, hnt, h3⟩
      · exact absurd e' hK.1.2
      · exact .inr ⟨hK.2, fun k' h ↦ hnt k' (hcl p k' hK.2 h).2, h3⟩
    · exact .inl (realG_not hK)
  · intro hg0
    by_cases hK : (x.1.1.mem.get? p = none ∧ gr.own p ≠ x.1.2.own p) ∧ σa'.mem.get? p = none
    · rw [realG_of hK]; exact hg0
    · rw [realG_not hK]
      by_cases hg : gr.own p = x.1.2.own p
      · exact hoi j p hjk (hg ▸ hg0)
      · rcases hrel.own p with e' | ⟨hx, _, _⟩
        · exact absurd e' hg
        · have hs : (σa'.mem.get? p).isSome := by
            cases hs : σa'.mem.get? p with
            | none => exact absurd ⟨⟨hx, hg⟩, hs⟩ hK
            | some _ => rfl
          rw [hfree p hx hg hs] at hg0; cases hg0

omit [Host] in
/-- After an instruction on the view `A` of `M`, a byte `M` does not have is still not data memory. -/
theorem liftView_none {M : DataMem} {A : BitVec 64 → Prop} {s' : MachineState}
    (hdom : ∀ p, p ∈ s'.data.dmem ↔ p ∈ restrictTo M A) {p : BitVec 64} (h : M.get? p = none) :
    (liftView M A s'.data.dmem).get? p = none := by
  have hs : s'.data.dmem.get? p = none := by
    rw [ExtHashMap.get?_eq_getElem?]
    refine ExtHashMap.getElem?_eq_none fun hm ↦ ?_
    have := (hdom p).mp hm
    rw [ExtHashMap.mem_iff_isSome_getElem?] at this
    by_cases ha : A p
    · rw [getElem?_restrictTo_of ha, ← ExtHashMap.get?_eq_getElem?, h] at this; cases this
    · rw [getElem?_restrictTo_of_not ha] at this; cases this
  by_cases ha : A p
  · rw [liftView_of ha]; exact hs
  · rw [liftView_not ha hs]; exact h

/-- **After a pool instruction** of thread `k` to `s'` on its view, with the two-phase ghost `g'`, the machines are
related, the real ghost `realG`. -/
theorem RelR.instrR (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} (hk : pf k = none) {ta : Thread}
    {d : DataMem} {U : BitVec 64 → Prop} (hU : ∀ p, F.ro m0 p → ¬ U p) {s' : MachineState}
    (hdom : ∀ p, p ∈ s'.data.dmem ↔ p ∈ restrictTo x.1.1.mem (accOf x.1.2 k ta)) {g' : Ghost}
    (hPS : PoolStepA F m0 U x.2 x.1 (x.1.1.after k ta
      ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩, g'))
    (hoi : ∀ j p, j ≠ k → x.1.2.own p = .thread j → g'.own p = .thread j)
    (hda : ∀ j, j ≠ k → g'.dirty j = x.1.2.dirty j) :
    RelR stack ext errno F m0 R0 ((x.1.1.after k ta
        ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩, g'), x.2)
      (σr.after k (ta.withDmem d)
        ⟨{ s'.data with dmem := liftView σr.mem (accOf gr k (ta.withDmem d)) s'.data.dmem }, s'.pc⟩)
      (realG x gr g' fun p ↦ (liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem).get? p = none) pf N := by
  let A := accOf x.1.2 k ta
  let A' := accOf gr k (ta.withDmem d)
  have hAA : ∀ p, ¬ (A p ↔ A' p) → x.1.1.mem.get? p = none := fun p h ↦ by
    rcases hrel.own p with e | ⟨hx, -⟩
    · exact absurd (by show accOf x.1.2 k ta p ↔ accOf gr k (ta.withDmem d) p; unfold accOf; rw [e, hrel.dirty]; rfl) h
    · exact hx
  have hsn : ∀ p, ¬ (A p ∧ (x.1.1.mem.get? p).isSome) → s'.data.dmem.get? p = none := fun p h ↦ by
    rw [ExtHashMap.get?_eq_getElem?]
    refine ExtHashMap.getElem?_eq_none fun hm ↦ h ?_
    have := (hdom p).mp hm
    rw [ExtHashMap.mem_iff_isSome_getElem?] at this
    by_cases ha : A p
    · rw [getElem?_restrictTo_of ha, ← ExtHashMap.get?_eq_getElem?] at this; exact ⟨ha, this⟩
    · rw [getElem?_restrictTo_of_not ha] at this; cases this
  have hLa : ∀ p, ¬ A p → (liftView x.1.1.mem A s'.data.dmem).get? p = x.1.1.mem.get? p := fun p h ↦
    liftView_not h (hsn p fun h' ↦ h h'.1)
  have hLr : ∀ p, ¬ A' p → (liftView σr.mem A' s'.data.dmem).get? p = σr.mem.get? p := fun p h ↦ by
    refine liftView_not h (hsn p fun h' ↦ h ?_)
    by_cases hc : A p ↔ A' p
    · exact hc.mp h'.1
    · rw [hAA p hc] at h'; exact absurd h'.2 (by simp)
  have hxn : ∀ p, x.1.1.mem.get? p = none → (liftView x.1.1.mem A s'.data.dmem).get? p = none :=
    fun p h ↦ liftView_none hdom h
  have hnot : ∀ j q p, pf j = some q → heldR F m0 q p ∨ errno (runFs q) p → ¬ A' p := fun j q p hq h ↦
    h.elim (fun h ↦ hrel.not_acc hk hq h (ta.withDmem d))
      fun he ↦ not_acc_of_own (busy_ne hk hq) (ta.withDmem d) (hrel.err_own hq he)
  have hσr : ∀ p, (∀ j q, pf j = some q → ¬ heldR F m0 q p) → (∀ j q, pf j = some q → ¬ errno (runFs q) p) →
      (liftView σr.mem A' s'.data.dmem).get? p = (liftView x.1.1.mem A s'.data.dmem).get? p := by
    intro p hno hne
    by_cases ha : A p
    · by_cases ha' : A' p
      · rw [liftView_of ha, liftView_of ha']
      · have hx := hAA p (fun h ↦ ha' (h.mp ha))
        rw [hLr p ha', hxn p hx, hrel.out p hno hne, hx]
    · by_cases ha' : A' p
      · have hx := hAA p (fun h ↦ ha (h.mpr ha'))
        rw [liftView_of ha', hLa p ha, hsn p fun h ↦ ha h.1, hx]
      · rw [hLr p ha', hLa p ha]; exact hrel.out p hno hne
  obtain ⟨hown, hownr⟩ := hrel.ghost_after (σa' := x.1.1.after k ta
      ⟨{ s'.data with dmem := liftView x.1.1.mem A s'.data.dmem }, s'.pc⟩) hPS.2.2.2 hoi
    (fun p hx _ hs ↦ by
      have := hxn p hx
      change (liftView x.1.1.mem A s'.data.dmem).get? p = none at this
      change ((liftView x.1.1.mem A s'.data.dmem).get? p).isSome = true at hs
      rw [this] at hs; cases hs)
  refine hrel.poolR hk (fun j hj ↦ ?_) (fun j q hq ↦ ?_) (fun p hno hne ↦ hσr p hno hne) (fun j q p hq hp ↦ ?_)
    ⟨rfl, rfl⟩ hown hownr rfl hda hPS.2.1 (fun p hr _ ↦ hPS.1 p fun h ↦ hU p hr h.1) (fun p k' hn ↦ ?_)
    (fun j q p k' hq hf ↦ ?_) (fun r h1 h2 ↦ ?_)
  · by_cases hjk : j = k
    · rw [hjk, threads_after_self, threads_after_self]; rfl
    · rw [threads_after_ne hjk, threads_after_ne hjk]; exact hrel.thr j hj
  · have hjk := busy_ne hk hq
    exact ⟨threads_after_ne hjk, threads_after_ne hjk⟩
  · have ha' := hnot j q p hq hp
    refine ⟨hLr p ha', ?_⟩
    show (liftView x.1.1.mem A s'.data.dmem).get? p = _
    by_cases ha : A p
    · have hx := hAA p (fun h ↦ ha' (h.mp ha))
      rw [hxn p hx, hx]
    · exact hLa p ha
  · change (liftView σr.mem A' s'.data.dmem).get? p = none at hn
    have hσ : σr.mem.get? p = none := by
      by_cases ha' : A' p
      · have hno : ∀ j q, pf j = some q → ¬ heldR F m0 q p := fun j q hq h ↦ hnot j q p hq (.inl h) ha'
        have hne : ∀ j q, pf j = some q → ¬ errno (runFs q) p := fun j q hq h ↦ hnot j q p hq (.inr h) ha'
        rw [hσr p hno hne] at hn
        rw [hrel.out p hno hne]
        cases hx : x.1.1.mem.get? p with
        | none => rfl
        | some v =>
          exfalso
          have hx' : (x.1.1.mem.get? p).isSome := by rw [hx]; rfl
          by_cases ha : A p
          · rw [liftView_of ha] at hn
            have := hdom p
            rw [ExtHashMap.mem_iff_isSome_getElem?, ExtHashMap.mem_iff_isSome_getElem?, getElem?_restrictTo_of ha,
              ← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?, hn, hx'] at this
            simp at this
          · rw [hLa p ha, hx] at hn; cases hn
      · rw [hLr p ha'] at hn; exact hn
    have hx : x.1.1.mem.get? p = none := by
      cases hx : x.1.1.mem.get? p with
      | none => rfl
      | some v => have := hrel.mapped (p := p) (by rw [hx]; rfl); rw [hσ] at this; cases this
    by_cases hK : (x.1.1.mem.get? p = none ∧ gr.own p ≠ x.1.2.own p) ∧
        (liftView x.1.1.mem A s'.data.dmem).get? p = none
    · rw [realG_of hK]; exact hrel.ufree p k' hσ
    · rw [realG_not hK]
      intro hg
      have hg' := (hPS.2.2.2 p k' (hxn p hx) hg).2
      have he : gr.own p = x.1.2.own p := Classical.byContradiction fun h ↦ hK ⟨⟨hx, h⟩, hxn p hx⟩
      exact hrel.ufree p k' hσ (he.trans hg')
  · obtain ⟨_, _, hpa⟩ := hrel.pend j q hq
    have hx := (hpa.fresh p hf).2.1
    intro hg
    exact hrel.fown j q p k' hq hf (hPS.2.2.2 p k' (hxn p hx) hg).2
  · rw [show (x.1.1.after k ta _).mem.get? r = _ from hPS.1 r fun h ↦ ?_]
    · exact (hrel.entry r h1 h2).1
    · rcases h1 with h1 | h1
      · exact hU r h1 h.1
      · exact h.2 h1

end

end

end X86.Conc
