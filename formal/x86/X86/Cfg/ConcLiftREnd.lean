module

public import X86.Cfg.ConcLiftRStepX

/-!
# The lifting theorem for allocating families: a task's start and end

Both are steps of the two-phase machine with the real machine standing still. `startR`: the run starts at the real
thread's state with the registry `regStart` (the dispatch entry's at the inputs and outputs it holds, the real one's
there by `RelR.entry`). `finishR`: a returned run ends (`TileEndR`): the two-phase memory takes its private and fresh
bytes, the two-phase registry its changed entries, the two-phase ghost its fresh bytes.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

theorem regIn_of_none {F : TaskFamily} {m0 m : MachineData} {s e : Nat} {L : Reg} {q : BitVec 64}
    (h : m.dmem.get? q = none) : regIn F m0 s e m L q = none := by
  have hr : q ∉ m.dmem := by rw [ExtHashMap.mem_iff_isSome_getElem?, ← ExtHashMap.get?_eq_getElem?, h]; simp
  simp [regIn, hr]

theorem regIn_cond {F : TaskFamily} {m0 m : MachineData} {s e : Nat} {L : Reg} {q : BitVec 64}
    (h : regIn F m0 s e m L q ≠ none) : (F.ro m0 q ∨ F.out s e m0 q) ∧ (m.dmem.get? q).isSome := by
  unfold regIn at h
  exact Classical.byContradiction fun hc ↦ h (ite_eq_right_of_eq_false _ _ (eq_false hc))

theorem regIn_of_cond {F : TaskFamily} {m0 m : MachineData} {s e : Nat} {L : Reg} {q : BitVec 64}
    (hc : (F.ro m0 q ∨ F.out s e m0 q) ∧ (m.dmem.get? q).isSome) : regIn F m0 s e m L q = L q := by
  unfold regIn; exact ite_eq_left_of_eq_true _ _ (eq_true hc)

section
variable [Host] {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
  {R0 : MachineData → Reg} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat}

/-- An entry of a run's registry that differs from its first is at a byte it allocated. -/
theorem RelR.rx_fresh (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {j : Nat} {q : PendRun} {ta tr : Thread}
    (hp : PendA stack ext F m0 R0 x.1.1 σr gr j q ta tr) {r : BitVec 64} (hr : q.2.2 r ≠ regStart F m0 R0 q.1 r) :
    freshR q r := by
  obtain ⟨_, hx⟩ := hp.rx r hr
  have hq1 : q.1.dmem.get? r = none := by
    cases h : q.1.dmem.get? r with
    | none => rfl
    | some v =>
      exfalso
      have hm : (q.1.dmem.get? r).isSome := by rw [h]; rfl
      by_cases hpr : privOf F m0 q.1 r
      · have := (hp.priv r ⟨hpr, hm⟩).2.1; rw [hx] at this; cases this
      · obtain ⟨hro, hv⟩ := view_ro hp.view hm hpr
        have hm0 : (m0.dmem.get? r).isSome := by rw [← hv]; exact hm
        have := hrel.ro r hro hm0; rw [hx] at this; rw [← this] at hm0; cases hm0
  have hL : q.2.2 r ≠ none := by
    intro h; apply hr; rw [h]
    exact (regIn_of_none hq1).symm
  exact ⟨hq1, hp.rdom r hL⟩

/-- **A task's start**: the two-phase machine's `TileStartD`, the real machine standing still. -/
theorem startR (hT : TaskSpecsSR stack ext R0 F) (hTD : TileDisjoint F) (hd : F.dpre m0)
    (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} {ta : Thread}
    (hk : pf k = none) (hta : x.1.1.threads k = some ta) (hrun : ta.status = .run) (hpc : ta.pc = F.fn)
    {P : DState → Prop} (hes : ErrnoStart errno F m0 x k ta) (hra : RoAcc F m0 x.1.2 k)
    (hst : TileStartD F m0 x k ta P) :
    ∃ x' y, P x' ∧ RelR stack ext errno F m0 R0 x' σr gr (upd pf k (some y)) (max N (k + 1)) ∧ x'.1 = x.1 := by
  obtain ⟨hlt, hle, hview, hown, hdirty, hP⟩ := hst
  have hn := hrel.thr k hk
  rw [hta] at hn
  cases htr : σr.threads k with
  | none => rw [htr] at hn; cases hn
  | some tr =>
  rw [htr] at hn
  obtain ⟨_, hpc', hst', -, hsp'⟩ := normT_eq hn σr.mem
  let m1 : MachineData := { ta.cpu with dmem := restrictTo x.1.1.mem (viewOf F m0 ta.cpu) }
  let y : PendRun := (m1, (⟨m1, F.fn⟩, regStart F m0 R0 m1))
  have hkey : ∀ j a, upd pf k (some y) j = some a → j ≠ k → pf j = some a := fun j a ha hjk ↦ by
    rwa [upd_ne _ _ hjk] at ha
  have hpriv : ∀ p, privR F m0 y p → σr.mem.get? p = m1.dmem.get? p ∧ (x.1.1.mem.get? p).isSome ∧
      gr.own p = .thread k := by
    intro p hpd
    have hV : viewOf F m0 ta.cpu p := .inr hpd.1
    have hm : m1.dmem.get? p = x.1.1.mem.get? p := rget_of hV
    have hs : (x.1.1.mem.get? p).isSome := by rw [← hm]; exact hpd.2
    have ho := hown p hpd.1 hs
    refine ⟨?_, hs, (hrel.own_eq hs).trans ho⟩
    rw [hm]
    refine hrel.out p (fun j' q hq hpd' ↦ ?_) fun j' q hq he ↦ ?_
    · have := (hrel.held_own hq hpd').symm.trans ((hrel.own_eq hs).trans ho)
      obtain rfl := Owner.thread.inj this
      rw [hk] at hq; cases hq
    · have := (hrel.err_own hq he).symm.trans ((hrel.own_eq hs).trans ho)
      obtain rfl := Owner.thread.inj this
      rw [hk] at hq; cases hq
  have hnf : ∀ p, ¬ freshR y p := fun p h ↦ by
    have h1 : m1.dmem.get? p = none := h.1
    have h2 : (m1.dmem.get? p).isSome := h.2
    rw [h1] at h2; cases h2
  have hheld : ∀ p, heldR F m0 y p → privR F m0 y p := fun p h ↦ h.resolve_right (hnf p)
  refine ⟨(x.1, setB x.2 k true), y, hP, ⟨fun j hj ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun j a ha ↦ ?_,
    fun p hno hne ↦ ?_, fun r ↦ ?_, fun p ↦ ?_, hrel.dirty, hrel.ro,
    fun j hj ↦ if hjk : j = k then by subst hjk; exact hra else hrel.roOwn j (by simpa [setB, hjk] using hj),
    fun j a ha ↦ ?_, hrel.ufree, hrel.nozero, fun j a p k' ha hf ↦ ?_, hrel.entry, fun j a ha p hp ↦ ?_,
    fun j a ha ↦ ?_, fun j a ha p he ↦ ?_⟩, rfl⟩
  · have hjk : j ≠ k := by omega
    rw [upd_ne _ _ hjk]; exact hrel.bound j (by omega)
  · by_cases hjk : j = k
    · rw [hjk]; simp only [setB, upd, ↓reduceIte, Option.isSome_some]
    · simp only [setB, upd, hjk, ↓reduceIte]; exact hrel.busy j
  · have hjk : j ≠ k := fun h ↦ by rw [h, upd_self] at hj; cases hj
    rw [upd_ne _ _ hjk] at hj
    exact hrel.thr j hj
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha
      refine ⟨ta, tr, ⟨hta, hrun, hpc, rfl, hlt, hle, hview, htr, thread_upd_eq hst'.symm hsp'.symm _ _,
        hpc'.trans hpc, (normT_eq hn _).1, pend_evR (hT m0 hd _ _ hlt hle m1 hview), fun _ h ↦ h,
        fun _ _ _ ↦ rfl, hpriv, fun p h ↦ absurd h (hnf p), fun r hr ↦ ?_, fun r n hr ↦ ?_,
        fun r n p hr hx ↦ ?_, fun r hr ↦ absurd rfl hr⟩⟩
      · exact (regIn_cond hr).2
      · have hc : (F.ro m0 r ∨ F.out (sOf m1) (eOf m1) m0 r) ∧ (m1.dmem.get? r).isSome :=
          regIn_cond (show regStart F m0 R0 m1 r ≠ none from fun h ↦ by
          have hr' : regStart F m0 R0 m1 r = some n := hr; rw [hr'] at h; cases h)
        have e : regStart F m0 R0 m1 r = R0 m0 r := regIn_of_cond hc
        have hm0 : (m0.dmem.get? r).isSome := by
          rw [← hview.shared r hc.1]; exact hc.2
        have hro : F.ro m0 r ∨ F.out 0 F.n m0 r := hc.1.imp id fun h ↦ ((hTD m0 hd).1 _ _ r hlt hle h).1
        rw [(hrel.entry r hro hm0).2, ← e]; exact hr
      · exfalso
        have hc : (m1.dmem.get? r).isSome :=
          (regIn_cond (show regStart F m0 R0 m1 r ≠ none from fun h ↦ by
          have hr' : regStart F m0 R0 m1 r = some n := hr; rw [hr'] at h; cases h)).2
        have : m1.dmem.get? r = x.1.1.mem.get? r := by
          by_cases hv : viewOf F m0 ta.cpu r
          · exact rget_of hv
          · rw [rget_not hv] at hc; cases hc
        rw [this, hx] at hc; cases hc
    · exact hrel.pend j a (hkey j a ha hjk)
  · refine hrel.out p (fun j q hq hpd ↦ hno j q ?_ hpd) fun j q hq he ↦ hne j q ?_ he
    · rw [upd_ne _ _ (busy_ne hk hq)]; exact hq
    · rw [upd_ne _ _ (busy_ne hk hq)]; exact hq
  · rcases hrel.live r with e | ⟨j, a, ha, hne⟩
    · exact .inl e
    · exact .inr ⟨j, a, by rw [upd_ne _ _ (busy_ne hk ha)]; exact ha, hne⟩
  · rcases hrel.own p with e | ⟨h1, h2, h3 | ⟨j, a, ha, hj⟩⟩
    · exact .inl e
    · exact .inr ⟨h1, h2, .inl h3⟩
    · exact .inr ⟨h1, h2, .inr ⟨j, a, by rw [upd_ne _ _ (busy_ne hk ha)]; exact ha, hj⟩⟩
  · by_cases hjk : j = k
    · rw [hjk]; exact hdirty
    · exact hrel.clean j a (hkey j a ha hjk)
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha; exact absurd hf (hnf p)
    · exact hrel.fown j a p k' (hkey j a ha hjk) hf
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha
      exact (rget_of (show viewOf F m0 ta.cpu p from .inr hp.1)).symm
    · exact hrel.vmem j a (hkey j a ha hjk) p hp
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha; rfl
    · exact hrel.vfs j a (hkey j a ha hjk)
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha
      obtain ⟨ho, hx, hv⟩ := hes p he
      refine ⟨(hrel.own_eq hx).trans ho, hrel.mapped hx, hx, rget_not hv, rget_not hv⟩
    · exact hrel.errB j a (hkey j a ha hjk) p he

end

end

end X86.Conc
