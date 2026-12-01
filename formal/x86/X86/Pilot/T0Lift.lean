module

public import X86.Pilot.PoolEndMT
public import X86.Cfg.ConcLiftStep
public import X86.Cfg.TsoKrakenRed2
public import X86.Cfg.ConcLiftDStep

/-!
# Thread 0's lift: a run of the view host as a run of the disciplined machine

A run of the single-thread machine (`stepX`, in a view host) on thread 0's view lifts to the disciplined SC machine
with local external calls (`DEventually3`), through a relation `R s x` between a view state `s` and a disciplined state
`x`:

* `lift0`: a derivation `Eventually stepX G s` lifts, given that each `stepX` step of a related state lifts to a run
  reaching a related state of the step's postcondition, or Abort.
* `lift_step`: a step lifts from three obligations: the other threads' steps keep the relation with the same view
  state and a lower measure (`hw`; the idle workers), thread 0's instruction step reaches a related state of the
  step's postcondition (`h0`), and an external call of the view host (the allocator, `dispatch`) lifts as a run
  (`hext`). `around` interleaves the other threads with one step of thread 0.
* `dexec0_view`: thread 0's instruction step from its view `d` (bytes the machine's, owned by thread 0, thread 0 not
  dirty): Kraken's step on `d`, each outcome's memory `d`'s step on `d`'s bytes and the machine's elsewhere, the ghost
  unchanged.
* `dispStep_single`: `dispatch` at thread 0's call over one family, from `DispatchSpecMT`: `DispatchKit.Post` on the
  view of the bytes `V`, `MTInv` and the owners between dispatches again, or Abort.
-/

namespace X86.Pilot.T0Lift

open Std X86 X86.Conc X86.Conc.Rel X86.Pilot.DispatchKit X86.Pilot.PoolEnd

@[expose] public section

section
variable [Host]

theorem dexec3_imp {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {P Q : CState × Ghost → Prop}
    (hPQ : ∀ y, P y → Q y) (h : dexec3 O σ g i P) : dexec3 O σ g i Q := by
  refine ⟨fun t ht hr ↦ ?_, h.2⟩
  obtain ⟨h1, h2, h3⟩ := h.1 t ht hr
  refine ⟨fun he ↦ ?_, fun he hl ↦ ?_, fun he hl ↦ ?_⟩
  · obtain ⟨hex, hall⟩ := h1 he
    exact ⟨hex, fun σ' hc ↦ by obtain ⟨hw, g', hf, hp⟩ := hall σ' hc; exact ⟨hw, g', hf, hPQ _ hp⟩⟩
  · exact step1_imp (h2 he hl) fun _ ⟨hw, g', hg, hp⟩ ↦ ⟨hw, g', hg, hPQ _ hp⟩
  · exact step1_imp (h3 he hl) fun _ ⟨hw, hp⟩ ↦ ⟨hw, hPQ _ hp⟩

/-- **The other threads around one step of thread 0**: from states `S` where thread 0 can run, the other threads'
steps keep `S` with a lower measure and thread 0's step reaches `P`, the machine inevitably reaches `P`. -/
theorem around {O : Oracle} {S P : CState × Ghost → Prop} {μ : CState × Ghost → Nat}
    (hen : ∀ x, S x → Enabled x.1 0)
    (hw : ∀ x, S x → ∀ i, i ≠ 0 → Enabled x.1 i → dexec3 O x.1 x.2 i fun y ↦ S y ∧ μ y < μ x)
    (h0 : ∀ x, S x → dexec3 O x.1 x.2 0 P) (x : CState × Ghost) (hS : S x) : DEventually3 O P x := by
  suffices h : ∀ n x, μ x = n → S x → DEventually3 O P x from h _ x rfl hS
  intro n
  refine Nat.strongRecOn (motive := fun n ↦ ∀ x, μ x = n → S x → DEventually3 O P x) n ?_
  intro n ih
  intro x hn hS
  refine .step x (fun y ↦ P y ∨ (S y ∧ μ y < μ x)) ⟨⟨0, hen x hS⟩, fun i hi ↦ ?_⟩ fun y hy ↦ ?_
  · by_cases h : i = 0
    · subst h
      exact dexec3_imp (fun _ h ↦ .inl h) (h0 x hS)
    · exact dexec3_imp (fun _ h ↦ .inr h) (hw x hS i h hi)
  · rcases hy with hy | ⟨hS', hlt⟩
    · exact .done y hy
    · exact ih (μ y) (hn ▸ hlt) y rfl hS'

end

section
variable [XHostV]

/-- **The lift of a run of the view host**: each step of a related state lifting to a run that reaches a related
state of its postcondition or Abort, a derivation reaching `G` lifts to one reaching a related state of `G` or Abort. -/
theorem lift0 {O : Oracle} {R : MachineState → CState × Ghost → Prop}
    (hstep : ∀ s x mid, R s x → stepX s mid →
      DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x)
    {G : MachineState → Prop} {s : MachineState} (h : Eventually stepX G s) :
    ∀ x, R s x → DEventually3 O (fun y ↦ (∃ s', G s' ∧ R s' y) ∨ Aborted y.1) x := by
  induction h with
  | done s hG => exact fun x hR ↦ .done x (.inl ⟨s, hG, hR⟩)
  | step s mid hs _ ih =>
    intro x hR
    refine eventually_trans _ _ _ x (hstep s x mid hR hs) fun y hy ↦ ?_
    rcases hy with ⟨s', hm, hR'⟩ | ha
    · exact ih s' hm y hR'
    · exact .done y (.inr ha)

/-- **One step of the view host, lifted**: the other threads keep the relation with the same view state and a lower
measure, thread 0's instruction step reaches a related state of the step's postcondition, an external call of the
view host lifts as a run. -/
theorem lift_step {O : Oracle} {R : MachineState → CState × Ghost → Prop} {μ : CState × Ghost → Nat}
    (hen : ∀ s x, R s x → Enabled x.1 0)
    (hw : ∀ s x, R s x → ∀ i, i ≠ 0 → Enabled x.1 i → dexec3 O x.1 x.2 i fun y ↦ R s y ∧ μ y < μ x)
    (h0 : ∀ s x mid, R s x → XHost0.ext s.pc = none → step1 Host.exe s mid →
      dexec3 O x.1 x.2 0 fun y ↦ ∃ s', mid s' ∧ R s' y)
    (hext : ∀ s x mid c, R s x → XHost0.ext s.pc = some c → extCall c s mid →
      DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x) :
    ∀ s x mid, R s x → stepX s mid → DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x := by
  intro s x mid hR hs
  unfold stepX at hs
  cases hc : XHost0.ext s.pc with
  | some c =>
    rw [hc] at hs
    exact hext s x mid c hR hc hs
  | none =>
    rw [hc] at hs
    exact around (S := R s) (hen s) (hw s) (fun y hy ↦ dexec3_imp (fun _ h ↦ .inl h) (h0 s y mid hy hc hs)) x hR

end

/-! ## Thread 0's instruction step -/

section
variable [Host]

omit [Host] in
/-- The machine after thread 0's step to `s0`, memory `M`. -/
def after0 (σ : CState) (t : Thread) (s0 : MachineState) (M : DataMem) : CState :=
  { σ with mem := M, threads := setThread σ.threads 0 { t with cpu := { s0.data with dmem := M }, pc := s0.pc } }

omit [Host] in
theorem get_eq {d : DataMem} {p : BitVec 64} : d.get? p = d[p]? := ExtHashMap.get?_eq_getElem?

/-- **Thread 0's instruction step from its view** `d`: `d`'s bytes are the machine's and thread 0's, thread 0 is not
dirty and not at an external function. Each outcome is `d`'s step on `d`'s bytes and the machine's memory elsewhere,
the ghost unchanged. -/
theorem dexec0_view (hok : ProgStoresOk) {O : Oracle} {σ : CState} {g : Ghost} {t : Thread} {d : DataMem}
    {P : MachineState → Prop} {Q : CState × Ghost → Prop} (ht : σ.threads 0 = some t) (hx : ¬ O.isExt t.pc)
    (hdirty : g.dirty 0 = false)
    (hd : ∀ p, (d.get? p).isSome → σ.mem.get? p = d.get? p ∧ g.own p = .thread 0)
    (hs : step1 Host.exe (t.view d) P)
    (hQ : ∀ s0 M, P s0 → (∀ p, (s0.data.dmem.get? p).isSome ↔ (d.get? p).isSome) →
      (∀ p, M.get? p = if (d.get? p).isSome then s0.data.dmem.get? p else σ.mem.get? p) →
      Q (after0 σ t s0 M, g)) :
    dexec3 O σ g 0 Q := by
  refine ⟨fun t' ht' _ ↦ ?_, fun t' ht' _ he ↦ ?_⟩
  rotate_left
  · rw [ht] at ht'
    cases ht'
    exact absurd he hx
  rw [ht] at ht'
  cases ht'
  have hA : ∀ p, (d.get? p).isSome → (restrictTo σ.mem (accOf g 0 t)).get? p = d.get? p := fun p hp ↦ by
    rw [rget_of (Or.inl (hd p hp).2)]
    exact (hd p hp).1
  have hv := view_step krakenFrame krakenSameDom (s := t.view d) hA ((krakenStores hok t d P hs).1)
  have hM : ∀ (s' s0 : MachineState),
      (∀ p, s'.data.dmem.get? p = if (d.get? p).isSome then s0.data.dmem.get? p else
        (restrictTo σ.mem (accOf g 0 t)).get? p) →
      ∀ p, (liftView σ.mem (accOf g 0 t) s'.data.dmem).get? p =
        if (d.get? p).isSome then s0.data.dmem.get? p else σ.mem.get? p := by
    intro s' s0 hm p
    by_cases hp : (d.get? p).isSome
    · rw [liftView_of (Or.inl (hd p hp).2), hm p]
      simp only [hp, ↓reduceIte]
    · by_cases hAp : accOf g 0 t p
      · rw [liftView_of hAp, hm p]
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact rget_of hAp
      · rw [liftView_not hAp (by rw [hm p]; simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact rget_not hAp)]
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
  have hst : ∀ (s' s0 : MachineState), s0.pc = s'.pc → { s'.data with dmem := s0.data.dmem } = s0.data →
      σ.after 0 t ⟨{ s'.data with dmem := liftView σ.mem (accOf g 0 t) s'.data.dmem }, s'.pc⟩ =
        after0 σ t s0 (liftView σ.mem (accOf g 0 t) s'.data.dmem) := by
    intro s' s0 hpc hdata
    unfold after0 CState.after
    rw [← hpc, ← hdata]
  have hch : ∀ (s' s0 : MachineState),
      (∀ p, s'.data.dmem.get? p = if (d.get? p).isSome then s0.data.dmem.get? p else
        (restrictTo σ.mem (accOf g 0 t)).get? p) →
      ∀ p, s'.data.dmem[p]? ≠ (restrictTo σ.mem (accOf g 0 t))[p]? → (d.get? p).isSome := by
    intro s' s0 hm p hne
    refine Classical.byContradiction fun hp ↦ ?_
    rw [← get_eq, ← get_eq, hm p] at hne
    simp only [hp, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  refine ⟨fun he ↦ absurd he hx, fun _ _ ↦ step1_imp hv ?_, fun _ _ ↦ step1_imp hv ?_⟩
  · rintro s' ⟨s0, ⟨hP, -⟩, hdom, hpc, hdata, hm⟩
    replace hm : ∀ p, s'.data.dmem.get? p = if (d.get? p).isSome then s0.data.dmem.get? p else
        (restrictTo σ.mem (accOf g 0 t)).get? p := hm
    refine ⟨fun p hne ↦ .inl (hd p (hch s' s0 hm p hne)).2, g, ⟨fun p h ↦ absurd rfl h, hdirty, fun _ _ ↦ rfl⟩, ?_⟩
    rw [hst s' s0 hpc hdata]
    exact hQ s0 _ hP hdom (hM s' s0 hm)
  · rintro s' ⟨s0, ⟨hP, hW⟩, hdom, hpc, hdata, hm⟩
    replace hm : ∀ p, s'.data.dmem.get? p = if (d.get? p).isSome then s0.data.dmem.get? p else
        (restrictTo σ.mem (accOf g 0 t)).get? p := hm
    have hown : ∀ p, p ∈ (entryOf t (restrictTo σ.mem (accOf g 0 t)) s'.data.dmem).bytes →
        g.own p = .thread 0 := by
      intro p hp
      have hwr := written_of_mem_entry hp
      by_cases hdp : (d.get? p).isSome
      · exact (hd p hdp).2
      · exfalso
        have hw0 : written t d s0.data.dmem p = true := by
          unfold written at hwr ⊢
          rcases Bool.or_eq_true_iff.mp hwr with h | h
          · exact Bool.or_eq_true_iff.mpr (.inl h)
          · have := of_decide_eq_true h
            rw [← get_eq, ← get_eq, hm p] at this
            simp only [hdp, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at this
        exact hdp (isSome_iff_mem.mpr (hW p hw0))
    refine ⟨.inl hown, ?_⟩
    have hsd := setDirty_owned (t := t) hown
    rw [hsd, hst s' s0 hpc hdata]
    exact hQ s0 _ hP hdom (hM s' s0 hm)

end

/-! ## `dispatch` over one family -/

section
variable [XHostV]

/-- **`dispatch` at thread 0's call over one family**, from `DispatchSpecMT`: on the view of the bytes `V` (data
memory outside the pool's bytes, holding the footprint, the family reading the same there), thread 0 returns with
`DispatchKit.Post`, `MTInv` and the owners between dispatches again, or a thread aborted. -/
theorem dispStep_single {O : Oracle} {e : Env} {D : Nat} (hS : DispatchSpecMT O e D) {F : Family} {σ : CState}
    {t : Thread} {fs : BitVec 64} {g : Ghost} (ht : σ.threads e.i0 = some t) (hrun : t.status = .run)
    (hpc : t.pc = Labels.label X86.End.dispatchLabel) (hP : Pre D F (dstate σ t)) (hE : MTEntry e D F σ t)
    (hI : MTInv e fs σ) (hG : IdleOwn e σ g) {V : BitVec 64 → Prop}
    (hV : ∀ p, V p → (σ.mem.get? p).isSome ∧ ¬ usesFn e σ p)
    (hfp : ∀ p, F.ro (dstate σ t) p ∨ F.out (dstate σ t) 0 (nOf (dstate σ t)) p → V p)
    (hF : SameFam F (dstate σ t) (tdata t (restrictTo σ.mem V))) :
    DEventually3 O (fun y ↦ (∃ t', y.1.threads e.i0 = some t' ∧ t'.status = .run ∧ t'.pc = retOf (dstate σ t) ∧
      rspOf t'.cpu = rspOf t.cpu + 8#64 ∧
      Post D F (tdata t (restrictTo σ.mem V)) (tdata t' (restrictTo y.1.mem V)) ∧ MTInv e fs y.1 ∧
      IdleOwn e y.1 y.2) ∨ Aborted y.1) (σ, g) := by
  refine eventually_weaken _ _ _ _ (fun y h ↦ ?_) (hS F σ t fs g ht hrun hpc hP hE hI hG)
  rcases h with ⟨hp, hi⟩ | ha
  rotate_left
  · exact .inr ha
  refine .inl ?_
  have hI' := hI.post hp
  obtain ⟨t'', ht'', hpost⟩ := hp.view hP hV hfp hF
  obtain ⟨t', ht', hst, hpc', hrsp, -⟩ := hp
  rw [ht'] at ht''
  have e := Option.some.inj ht''
  subst e
  exact ⟨t', ht', hst, hpc', hrsp, hpost, hI', hi⟩

/-- `dispatch`'s contract over one family `F` in the view host, entry condition `X`. -/
def singleC (D : Nat) (F : Family) (X : MachineData → Prop) : Contract :=
  ⟨fun m ↦ Pre D F m ∧ X m, Post D F, true⟩

/-- **A call of the one-family contract, lifted**, the relation `R` bridged to `dispStep_single`'s inputs at the call
(`hin`: thread 0 at `dispatch` with view `V`, the machine's `Pre`, `MTEntry`, `MTInv`, the owners, the footprint in `V`,
the family reading the same, the return address read the same) and back at the return (`hout`). -/
theorem ext_single {O : Oracle} {e : Env} {D : Nat} (hS : DispatchSpecMT O e D) {F : Family}
    {X : MachineData → Prop} {R : MachineState → CState × Ghost → Prop}
    (hin : ∀ s x, R s x → Pre D F s.data → X s.data → ∃ t V fs, x.1.threads e.i0 = some t ∧ t.status = .run ∧
      t.pc = Labels.label X86.End.dispatchLabel ∧ s.data = tdata t (restrictTo x.1.mem V) ∧
      Pre D F (dstate x.1 t) ∧ MTEntry e D F x.1 t ∧ MTInv e fs x.1 ∧ IdleOwn e x.1 x.2 ∧
      (∀ p, V p → (x.1.mem.get? p).isSome ∧ ¬ usesFn e x.1 p) ∧
      (∀ p, F.ro (dstate x.1 t) p ∨ F.out (dstate x.1 t) 0 (nOf (dstate x.1 t)) p → V p) ∧
      SameFam F (dstate x.1 t) (tdata t (restrictTo x.1.mem V)) ∧
      retOf (tdata t (restrictTo x.1.mem V)) = retOf (dstate x.1 t) ∧
      ∀ y t', y.1.threads e.i0 = some t' → t'.status = .run → t'.pc = retOf (dstate x.1 t) →
        rspOf t'.cpu = rspOf t.cpu + 8#64 →
        Post D F (tdata t (restrictTo x.1.mem V)) (tdata t' (restrictTo y.1.mem V)) → MTInv e fs y.1 →
        IdleOwn e y.1 y.2 → R ⟨tdata t' (restrictTo y.1.mem V), t'.pc⟩ y)
    (s : MachineState) (x : CState × Ghost) (mid : MachineState → Prop) (hR : R s x)
    (hc : extCall (singleC D F X) s mid) :
    DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x := by
  obtain ⟨⟨hP, hX⟩, -, hpost⟩ := hc
  obtain ⟨t, V, fs, ht, hrun, hpc, hsd, hPm, hE, hI, hG, hV, hfp, hF, hret, hout⟩ := hin s x hR hP hX
  refine eventually_weaken _ _ _ _ (fun y h ↦ h.imp_left fun ⟨t', ht', hst, hpc', hrsp, hpo, hI', hG'⟩ ↦ ?_)
    (dispStep_single hS ht hrun hpc hPm hE hI hG hV hfp hF)
  refine ⟨_, ?_, hout y t' ht' hst hpc' hrsp hpo hI' hG'⟩
  have hr : t'.pc = retOf s.data := by rw [hpc', hsd, hret]
  rw [hr]
  refine hpost _ (by rw [hsd]; exact hpo) ?_
  show rspOf t'.cpu = rspOf s.data + 8#64
  rw [hsd, hrsp]
  rfl

end

end

end X86.Pilot.T0Lift
