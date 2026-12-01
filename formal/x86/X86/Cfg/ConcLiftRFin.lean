module

public import X86.Cfg.ConcLiftREnd

/-!
# The lifting theorem for allocating families: a task's end

`finishR`: a task in progress whose run returned ends on the two-phase machine (`TileEndR`), its result the run's
final state: the two-phase memory takes the real memory on the bytes the task holds, the two-phase registry the real
one at the entries the run changed, the two-phase ghost the run's fresh bytes; the real machine stands still.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
  {R0 : MachineData → Reg} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat}

open Classical in
/-- **A task's end**: the run returned, the two-phase machine's `TileEndR` with the run's result. -/
theorem finishR (hTD : TileDisjoint F) (hd : F.dpre m0) (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat}
    {q : PendRun} (hk : pf k = some q) (hq : pQR F q) {P : DState → Prop}
    (hend : ∀ ta, x.1.1.threads k = some ta → TileEndR errno F m0 x k ta P) :
    ∃ x', P x' ∧ RelR stack ext errno F m0 R0 x' σr gr (upd pf k none) N := by
  obtain ⟨ta, tr, hp⟩ := hrel.pend k q hk
  have hs : sOf q.1 = sOf ta.cpu := by rw [← hp.cpu]; rfl
  have he : eOf q.1 = eOf ta.cpu := by rw [← hp.cpu]; rfl
  have hreg : ta.cpu.regs = q.1.regs := by have e := congrArg MachineData.regs hp.cpu; exact e
  have hpr : ∀ p, privOf F m0 ta.cpu p ↔ privOf F m0 q.1 p := privOf_congr hreg
  have hpr' := hpr
  have hheld : ∀ p, heldR F m0 q p ↔ ((privOf F m0 ta.cpu p ∧ (q.1.dmem.get? p).isSome) ∨
      (q.1.dmem.get? p = none ∧ (q.2.1.data.dmem.get? p).isSome)) := fun p ↦ by
    unfold heldR privR freshR; rw [hpr]
  have hσr : ∀ p, heldR F m0 q p → σr.mem.get? p = q.2.1.data.dmem.get? p := fun p h ↦ by
    rcases h with h | h
    · exact (hp.priv p h).1
    · exact (hp.fresh p h).1
  have hrmap : ∀ p, heldR F m0 q p → (σr.mem.get? p).isSome := fun p h ↦ by
    rw [hσr p h]
    rcases h with h | h
    · exact hp.dom p h.2
    · exact h.2
  let H : BitVec 64 → Prop := fun p ↦ heldR F m0 q p ∨ errno (runFs q) p
  let σ' : CState := ⟨liftView x.1.1.mem H (restrictTo σr.mem H),
    setThread x.1.1.threads k { ta with cpu := tr.cpu, pc := retOf q.1 },
    fun r ↦ if q.2.2 r ≠ regStart F m0 R0 q.1 r then σr.live r else x.1.1.live r⟩
  let g' : Ghost := ⟨fun p ↦ if freshR q p then .thread k else x.1.2.own p, x.1.2.dirty⟩
  have hσH : ∀ p, H p → σ'.mem.get? p = σr.mem.get? p := fun p h ↦ by
    show (liftView _ H _).get? p = _
    rw [liftView_of h, rget_of h]
  have hσ1 : ∀ p, heldR F m0 q p → σ'.mem.get? p = σr.mem.get? p := fun p h ↦ hσH p (.inl h)
  have hσE : ∀ p, errno (runFs q) p → σ'.mem.get? p = σr.mem.get? p := fun p h ↦ hσH p (.inr h)
  have hσ2 : ∀ p, ¬ heldR F m0 q p → ¬ errno (runFs q) p → σ'.mem.get? p = x.1.1.mem.get? p := fun p h he ↦
    liftView_not (fun h' ↦ h'.elim h he) (rget_not fun h' ↦ h'.elim h he)
  have hfsq : ta.fs = runFs q := by
    unfold Thread.fs runFs; rw [hreg]
  have hEx : ∀ p, errno (runFs q) p → (x.1.1.mem.get? p).isSome := fun p he ↦ (hrel.errB k q hk p he).2.2.1
  have hnE : ∀ j a, j ≠ k → pf j = some a → ∀ p, heldR F m0 a p ∨ errno (runFs a) p → ¬ errno (runFs q) p :=
    fun j a hjk ha p h he ↦ h.elim (hrel.err_not_held hk ha he) fun he' ↦
      hjk (Owner.thread.inj ((hrel.err_own ha he').symm.trans (hrel.err_own hk he)))
  have hlive : ∀ r, σ'.live r = if q.2.2 r ≠ regStart F m0 R0 q.1 r then σr.live r else x.1.1.live r :=
    fun _ ↦ rfl
  have hg1 : ∀ p, freshR q p → g'.own p = .thread k := fun p h ↦ by simp [g', h]
  have hg2 : ∀ p, ¬ freshR q p → g'.own p = x.1.2.own p := fun p h ↦ by simp [g', h]
  have hP := hend ta hp.hta q.1 q.2.1.data tr.cpu hp.cpu (by rw [← hs, ← he]; exact hp.view)
    (fun p hpr hm ↦ (hrel.vmem k q hk p ⟨(hpr' p).mp hpr, hm⟩).symm)
    (by rw [← hs, ← he]; exact hq.2.2) hq.2.1 hp.dom
    (fun p h ↦ by
      cases h1 : q.1.dmem.get? p with
      | some _ => exact .inl rfl
      | none => exact .inr (hp.fresh p ⟨h1, h⟩).2.1)
    (fun p h hm ↦ hp.keep p (fun h' ↦ h ((hpr p).mpr h')) hm) hp.rcpu
    (by
      have e1 := congrArg MachineData.regs hp.rcpu
      have e2 := congrArg MachineData.regs hp.cpu
      have e1' : tr.cpu.regs = q.2.1.data.regs := e1
      have e2' : ta.cpu.regs = q.1.regs := e2
      rw [e1', e2']; exact hrel.vfs k q hk) σ' g' rfl
    (fun r hr ↦ by
      rw [hlive] at hr
      by_cases hc : q.2.2 r ≠ regStart F m0 R0 q.1 r
      · exact (hp.rx r hc).2
      · simp [hc] at hr)
    (fun p h ↦ by rw [hσ1 p ((hheld p).mpr h)]; exact hσr p ((hheld p).mpr h))
    (fun p h he ↦ hσ2 p (fun h' ↦ h ((hheld p).mp h')) (by rw [← hfsq]; exact he))
    (fun p he ↦ by rw [hfsq] at he; rw [hσE p he]; exact ⟨fun _ ↦ hEx p he, fun _ ↦ (hrel.errB k q hk p he).2.1⟩)
    rfl
    (fun p hne ↦ by
      by_cases hf : freshR q p
      · exact ⟨hf.1, hf.2, (hp.fresh p hf).2.1, hg1 p hf⟩
      · exact absurd (hg2 p hf) hne)
    fun p h1 h2 ↦ hg1 p ⟨h1, h2⟩
  have hcj : ∀ j a r, j ≠ k → pf j = some a → a.2.2 r ≠ regStart F m0 R0 a.1 r →
      ¬ (q.2.2 r ≠ regStart F m0 R0 q.1 r) := by
    intro j a r hjk ha h1 h2
    obtain ⟨_, _, hpa⟩ := hrel.pend j a ha
    exact hrel.held_disj hjk ha hk r (.inr (hrel.rx_fresh hpa h1)) (.inr (hrel.rx_fresh hp h2))
  have hkown : ∀ p, gr.own p = .thread k → x.1.1.mem.get? p = none → heldR F m0 q p := by
    intro p ho hx
    cases hsr : σr.mem.get? p with
    | none => exact absurd ho (hrel.ufree p k hsr)
    | some v =>
      refine Classical.byContradiction fun hn ↦ ?_
      have hne : ∃ j a, pf j = some a ∧ heldR F m0 a p := Classical.byContradiction fun h ↦ by
        have := hrel.out p (fun j a ha h' ↦ h ⟨j, a, ha, h'⟩) fun j a ha he ↦ by
          have := (hrel.errB j a ha p he).2.2.1; rw [hx] at this; cases this
        rw [hsr, hx] at this; cases this
      obtain ⟨j, a, ha, hh⟩ := hne
      have := (hrel.held_own ha hh).symm.trans ho
      obtain rfl := Owner.thread.inj this
      rw [hk] at ha; cases ha; exact hn hh
  refine ⟨_, hP, ⟨fun j hj ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun j a ha ↦ ?_, fun p hno hne ↦ ?_, fun r ↦ ?_,
    fun p ↦ ?_, hrel.dirty, fun p hro hm ↦ ?_, fun j' hj' p hro hm ↦ ?_, fun j a ha ↦ ?_, hrel.ufree, hrel.nozero,
    fun j a p k' ha hf ↦ ?_, fun r h1 h2 ↦ ?_, fun j a ha p hpd ↦ ?_,
    fun j a ha ↦ ?_, fun j a ha p he ↦ ?_⟩⟩
  · by_cases hjk : j = k
    · rw [hjk]; exact upd_self _ _ _
    · rw [upd_ne _ _ hjk]; exact hrel.bound j hj
  · by_cases hjk : j = k
    · rw [hjk]; simp only [setB, upd, ↓reduceIte, Option.isSome_none]
    · simp only [setB, upd, hjk, ↓reduceIte]; exact hrel.busy j
  · by_cases hjk : j = k
    · rw [hjk]
      have ht : ({ ta with cpu := tr.cpu, pc := retOf q.1 } : Thread) = tr := by
        rw [← hq.1, ← hp.rpc]; exact hp.same
      show normT (σr.threads k) = normT (setThread x.1.1.threads k _ k)
      simp only [setThread, ↓reduceIte, ht, hp.htr]
    · rw [upd_ne _ _ hjk] at hj
      show _ = normT (setThread x.1.1.threads k _ j)
      simp only [setThread, hjk, ↓reduceIte]; exact hrel.thr j hj
  · have hjk : j ≠ k := fun h ↦ by rw [h, upd_self] at ha; cases ha
    rw [upd_ne _ _ hjk] at ha
    obtain ⟨ta', tr', hp'⟩ := hrel.pend j a ha
    refine ⟨ta', tr', { hp' with
      hta := (by show setThread x.1.1.threads k _ j = _; simp only [setThread, hjk, ↓reduceIte]; exact hp'.hta)
      priv := fun p hpd ↦ ?_
      fresh := fun p hf ↦ ?_
      rns := fun r n p hr hx ↦ ?_
      rx := fun r hr ↦ ?_ }⟩
    · obtain ⟨h1, h2, h3⟩ := hp'.priv p hpd
      exact ⟨h1, by rw [hσ2 p (hrel.held_disj hjk ha hk p (.inl hpd)) (hnE j a hjk ha p (.inl (.inl hpd)))]; exact h2,
        h3⟩
    · obtain ⟨h1, h2, h3⟩ := hp'.fresh p hf
      exact ⟨h1, by rw [hσ2 p (hrel.held_disj hjk ha hk p (.inr hf)) (hnE j a hjk ha p (.inl (.inr hf)))]; exact h2,
        h3⟩
    · refine hp'.rns r n p hr ?_
      by_cases hh : heldR F m0 q r
      · rw [hσ1 r hh] at hx; have := hrmap r hh; rw [hx] at this; cases this
      by_cases he : errno (runFs q) r
      · rw [hσE r he] at hx; have := (hrel.errB k q hk r he).2.1; rw [hx] at this; cases this
      · rw [hσ2 r hh he] at hx; exact hx
    · obtain ⟨h1, h2⟩ := hp'.rx r hr
      have hf := hrel.rx_fresh hp' hr
      refine ⟨?_, by rw [hσ2 r (hrel.held_disj hjk ha hk r (.inr hf)) (hnE j a hjk ha r (.inl (.inr hf)))]; exact h2⟩
      rw [hlive, ite_eq_right_of_eq_false _ _ (eq_false (hcj j a r hjk ha hr))]; exact h1
  · show σr.mem.get? p = σ'.mem.get? p
    by_cases hh : heldR F m0 q p
    · exact (hσ1 p hh).symm
    by_cases he : errno (runFs q) p
    · exact (hσE p he).symm
    · rw [hσ2 p hh he]
      refine hrel.out p (fun j a ha h ↦ ?_) fun j a ha h ↦ ?_
      · by_cases hjk : j = k
        · rw [hjk, hk] at ha; cases ha; exact hh h
        · exact hno j a (by rw [upd_ne _ _ hjk]; exact ha) h
      · by_cases hjk : j = k
        · rw [hjk, hk] at ha; cases ha; exact he h
        · exact hne j a (by rw [upd_ne _ _ hjk]; exact ha) h
  · by_cases hc : q.2.2 r ≠ regStart F m0 R0 q.1 r
    · left; show σr.live r = σ'.live r; rw [hlive, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    · rcases hrel.live r with e | ⟨j, a, ha, hne⟩
      · left; show σr.live r = σ'.live r; rw [hlive, ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact e
      · have hjk : j ≠ k := fun h ↦ by rw [h, hk] at ha; cases ha; exact hc hne
        exact .inr ⟨j, a, by rw [upd_ne _ _ hjk]; exact ha, hne⟩
  · by_cases hf : freshR q p
    · left; show gr.own p = g'.own p; rw [hg1 p hf]; exact (hp.fresh p hf).2.2
    · show gr.own p = g'.own p ∨ (σ'.mem.get? p = none ∧ (∀ k', g'.own p ≠ .thread k') ∧ _)
      rw [hg2 p hf]
      rcases hrel.own p with e | ⟨hx, hnt, h3⟩
      · exact .inl e
      · have hh : ¬ heldR F m0 q p := fun h ↦ by
          rcases h with h | h
          · have := (hp.priv p h).2.1; rw [hx] at this; cases this
          · exact hf h
        have he : ¬ errno (runFs q) p := fun he ↦ by have := hEx p he; rw [hx] at this; cases this
        refine .inr ⟨by rw [hσ2 p hh he]; exact hx, hnt, ?_⟩
        rcases h3 with h3 | ⟨j, a, ha, hj⟩
        · exact .inl h3
        · have hjk : j ≠ k := fun h ↦ by rw [h] at hj; exact hh (hkown p hj hx)
          exact .inr ⟨j, a, by rw [upd_ne _ _ hjk]; exact ha, hj⟩
  · have hh : ¬ heldR F m0 q p := fun h ↦ by
      rcases h with h | h
      · exact privOf_not_ro hTD hd hp.view hp.lt hp.le h.1 hro
      · have := (hp.fresh p h).2.1; rw [hrel.ro p hro hm] at this; rw [this] at hm; cases hm
    have hx : (x.1.1.mem.get? p).isSome := by rw [hrel.ro p hro hm]; exact hm
    have he : ¬ errno (runFs q) p := fun he ↦ by
      have h1 := (hrel.errB k q hk p he).2.2.2.1
      rw [hp.view.shared p (.inl hro), ← Option.not_isSome_iff_eq_none] at h1
      exact h1 hm
    show σ'.mem.get? p = _
    rw [hσ2 p hh he]; exact hrel.ro p hro hm
  · have hx : (x.1.1.mem.get? p).isSome := by rw [hrel.ro p hro hm]; exact hm
    have hf : ¬ freshR q p := fun h ↦ by rw [(hp.fresh p h).2.1] at hx; cases hx
    have hj : x.2 j' = true := by
      by_cases hjk : j' = k
      · subst hjk; simp [setB] at hj'
      · simpa [setB, hjk] using hj'
    show g'.own p = _ ∨ g'.own p = _
    rw [hg2 p hf]; exact hrel.roOwn j' hj p hro hm
  · have hjk : j ≠ k := fun h ↦ by rw [h, upd_self] at ha; cases ha
    rw [upd_ne _ _ hjk] at ha; exact hrel.clean j a ha
  · have hjk : j ≠ k := fun h ↦ by rw [h, upd_self] at ha; cases ha
    rw [upd_ne _ _ hjk] at ha
    show g'.own p ≠ _
    rw [hg2 p fun h ↦ hrel.held_disj hjk ha hk p (.inr hf) (.inr h)]
    exact hrel.fown j a p k' ha hf
  · obtain ⟨hx, hl⟩ := hrel.entry r h1 h2
    refine ⟨?_, hl⟩
    show (σ'.mem.get? r).isSome
    by_cases hh : heldR F m0 q r
    · rw [hσ1 r hh]; exact hrmap r hh
    by_cases he : errno (runFs q) r
    · rw [hσE r he]; exact (hrel.errB k q hk r he).2.1
    · rw [hσ2 r hh he]; exact hx
  · have hjk : j ≠ k := fun h ↦ by rw [h, upd_self] at ha; cases ha
    rw [upd_ne _ _ hjk] at ha
    show σ'.mem.get? p = _
    rw [hσ2 p (hrel.held_disj hjk ha hk p (.inl hpd)) (hnE j a hjk ha p (.inl (.inl hpd)))]
    exact hrel.vmem j a ha p hpd

  · have hjk : j ≠ k := fun h ↦ by rw [h, upd_self] at ha; cases ha
    rw [upd_ne _ _ hjk] at ha
    exact hrel.vfs j a ha
  · have hjk : j ≠ k := fun h ↦ by rw [h, upd_self] at ha; cases ha
    rw [upd_ne _ _ hjk] at ha
    obtain ⟨e1, e2, e3, e4, e5⟩ := hrel.errB j a ha p he
    have hnh : ¬ heldR F m0 q p := hrel.err_not_held ha hk he
    exact ⟨e1, e2, by show (σ'.mem.get? p).isSome; rw [hσ2 p hnh (hnE j a hjk ha p (.inr he))]; exact e3, e4, e5⟩
end

end

end X86.Conc
