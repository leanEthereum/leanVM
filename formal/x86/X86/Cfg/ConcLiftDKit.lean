module

public import X86.Cfg.ConcLiftD

/-!
# The lifting theorem carrying the ghost: the relation

`RelD x σr pf N` relates a state `x` of the two-phase machine with the ghost to the real state `σr`, whose ghost is
`x`'s: as `ConcLiftKit.Rel`, except that a task in progress keeps its private bytes in the two-phase machine's memory
(frozen there), owned by its thread; the two memories differ only on them. So a pool thread's view (`accOf`) is the
same on both machines (`RelD.restrict_acc`), and the real state differs from the two-phase one only in bytes other
threads own (`RelD.unseen`).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

variable [Host]

/-- Whether thread `t`'s instruction names `p` as stored to (`written`'s first part). -/
def named (t : Thread) (p : BitVec 64) : Bool := match instrAt t.pc with
  | some (i, n) =>
    (instrStores i t.cpu.regs t.cpu.df ⟨t.pc, t.pc + Int64.ofNat n⟩).any fun r ↦ decide ((p - r.1).toNat < r.2)
  | none => false

theorem written_eq (t : Thread) (V D : DataMem) (p : BitVec 64) :
    written t V D p = (named t p || decide (D[p]? ≠ V[p]?)) := rfl

theorem storesOf_of_named {t : Thread} {s : MachineState} (hpc : t.pc = s.pc)
    (hc : { t.cpu with dmem := s.data.dmem } = s.data) {p : BitVec 64} (h : named t p = true) : storesOf s p := by
  have hr : t.cpu.regs = s.data.regs := by have e := congrArg MachineData.regs hc; exact e
  have hd : t.cpu.df = s.data.df := by have e := congrArg MachineData.df hc; exact e
  unfold named at h
  unfold storesOf
  rw [← hpc, ← hr, ← hd]
  cases hi : instrAt t.pc with
  | none => rw [hi] at h; cases h
  | some x =>
    obtain ⟨i, n⟩ := x
    rw [hi] at h
    obtain ⟨r, hr', hq⟩ := List.any_eq_true.mp h
    have hq' : (p - r.1).toNat < r.2 := of_decide_eq_true hq
    exact ⟨r, hr', hq'⟩

/-- A task's step, its stores named and its writes in `taskW`. -/
def pstepS (F : TaskFamily) (m0 : MachineData) (q : Pend) (P : Pend → Prop) : Prop :=
  stepS (taskW F m0 q.1) q.2 fun s' ↦ P (q.1, s')

theorem pend_evS {F : TaskFamily} {m0 m1 : MachineData} {s : MachineState}
    (h : Eventually (stepS (taskW F m0 m1)) (TaskQ F m1) s) : Eventually (pstepS F m0) (pQ F) (m1, s) := by
  induction h with
  | done s hq => exact .done _ hq
  | step s mid hs _ ih =>
    refine .step _ (fun y ↦ y.1 = m1 ∧ mid y.2) ⟨hs.1, ?_⟩ ?_
    · unfold stepW; exact xstep_imp hs.2 fun s' h ↦ ⟨h.1, rfl, h.2⟩
    · rintro ⟨y1, y2⟩ ⟨rfl, hy⟩
      exact ih y2 hy

/-- **Thread `j`'s task in progress** `q` (as `PendAt`): its private bytes of data memory are data memory of the
two-phase machine `σa` too, and owned by `j` in the ghost `g`. -/
structure PendD (F : TaskFamily) (m0 : MachineData) (σa σr : CState) (g : Ghost) (j : Nat) (q : Pend)
    (ta tr : Thread) : Prop where
  hta : σa.threads j = some ta
  run : ta.status = .run
  pc : ta.pc = F.fn
  cpu : { ta.cpu with dmem := q.1.dmem } = q.1
  lt : sOf q.1 < eOf q.1
  le : eOf q.1 ≤ F.n
  view : TaskView F (sOf q.1) (eOf q.1) m0 q.1
  htr : σr.threads j = some tr
  same : { ta with cpu := tr.cpu, pc := tr.pc } = tr
  rpc : tr.pc = q.2.pc
  rcpu : { tr.cpu with dmem := q.2.data.dmem } = q.2.data
  ev : Eventually (pstepS F m0) (pQ F) q
  dom : ∀ p, (q.2.data.dmem.get? p).isSome ↔ (q.1.dmem.get? p).isSome
  keep : ∀ p, ¬ privOf F m0 q.1 p → q.2.data.dmem.get? p = q.1.dmem.get? p
  priv : ∀ p, privD F m0 q p →
    σr.mem.get? p = q.2.data.dmem.get? p ∧ (σa.mem.get? p).isSome ∧ g.own p = .thread j

theorem PendD.status_eq {F : TaskFamily} {m0 : MachineData} {σa σr : CState} {g : Ghost} {j : Nat} {q : Pend}
    {ta tr : Thread} (hp : PendD F m0 σa σr g j q ta tr) : tr.status = .run := by
  rw [← hp.same]; exact hp.run

/-- **The simulation relation carrying the ghost**: the real state `σr` with the ghost `x.1.2`. -/
structure RelD (F : TaskFamily) (m0 : MachineData) (x : DState) (σr : CState) (pf : Nat → Option Pend) (N : Nat) :
    Prop where
  bound : ∀ k, N ≤ k → pf k = none
  live : σr.live = x.1.1.live
  busy : ∀ j, x.2 j = (pf j).isSome
  thr : ∀ j, pf j = none → normT (σr.threads j) = normT (x.1.1.threads j)
  pend : ∀ j q, pf j = some q → ∃ ta tr, PendD F m0 x.1.1 σr x.1.2 j q ta tr
  out : ∀ p, (∀ j q, pf j = some q → ¬ privD F m0 q p) → σr.mem.get? p = x.1.1.mem.get? p
  ro : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → x.1.1.mem.get? p = m0.dmem.get? p
  roOwn : RoOwn F m0 x.1.2
  clean : ∀ j q, pf j = some q → x.1.2.dirty j = false

/-! ## Facts -/

/-- A byte another thread owns is not in a thread's view. -/
theorem not_acc_of_own {g : Ghost} {j k : Nat} (hjk : j ≠ k) (t : Thread) {p : BitVec 64}
    (h : g.own p = .thread j) : ¬ accOf g k t p := by
  unfold accOf
  rw [h]
  simp [hjk]

omit [Host] in
theorem unseen3_refl (g : Ghost) (k : Nat) (σ : CState) : Unseen3 g k σ σ :=
  ⟨rfl, rfl, fun _ _ ↦ .inl rfl, fun _ ↦ .inl rfl⟩

omit [Host] in
/-- The memory after a step on the view `A`, at a byte of `A`. -/
theorem liftView_of {m d : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (h : A p) :
    (liftView m A d).get? p = d.get? p := by
  unfold liftView
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_union, getElem?_restrictTo_of_not (fun h' ↦ h' h),
    Option.or_none, ExtHashMap.get?_eq_getElem?]

omit [Host] in
/-- The memory after a step on the view `A`, outside `A`, where the outcome has no byte. -/
theorem liftView_not {m d : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (h : ¬ A p) (hd : d.get? p = none) :
    (liftView m A d).get? p = m.get? p := by
  unfold liftView
  rw [ExtHashMap.get?_eq_getElem?] at hd
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_union, hd, Option.none_or,
    getElem?_restrictTo_of (A := fun p ↦ ¬ A p) h, ExtHashMap.get?_eq_getElem?]

section
variable {F : TaskFamily} {m0 : MachineData} {x : DState} {σr : CState} {pf : Nat → Option Pend} {N : Nat}

theorem RelD.own (hrel : RelD F m0 x σr pf N) {j : Nat} {q : Pend} (hq : pf j = some q) {p : BitVec 64}
    (hp : privD F m0 q p) : x.1.2.own p = .thread j := by
  obtain ⟨_, _, h⟩ := hrel.pend j q hq; exact (h.priv p hp).2.2

theorem RelD.disj (hrel : RelD F m0 x σr pf N) {j j' : Nat} {q q' : Pend} (hne : j ≠ j') (hq : pf j = some q)
    (hq' : pf j' = some q') (p : BitVec 64) (hp : privD F m0 q p) : ¬ privD F m0 q' p := fun h' ↦
  hne (Owner.thread.inj ((hrel.own hq hp).symm.trans (hrel.own hq' h')))

theorem RelD.not_acc (hrel : RelD F m0 x σr pf N) {k : Nat} (hk : pf k = none) {j : Nat} {q : Pend}
    (hq : pf j = some q) {p : BitVec 64} (hp : privD F m0 q p) (t : Thread) : ¬ accOf x.1.2 k t p :=
  not_acc_of_own (fun h ↦ by subst h; rw [hk] at hq; cases hq) t (hrel.own hq hp)

/-- **A pool thread's view is the same on both machines.** -/
theorem RelD.restrict_acc (hrel : RelD F m0 x σr pf N) {k : Nat} (hk : pf k = none) (t : Thread) :
    restrictTo σr.mem (accOf x.1.2 k t) = restrictTo x.1.1.mem (accOf x.1.2 k t) :=
  mem_ext fun p ↦ by
    by_cases ha : accOf x.1.2 k t p
    · rw [rget_of ha, rget_of ha]; exact hrel.out p fun j q hq hp ↦ hrel.not_acc hk hq hp t ha
    · rw [rget_not ha, rget_not ha]

/-- **The real state differs from the two-phase one only in what a pool thread cannot see.** -/
theorem RelD.unseen (hrel : RelD F m0 x σr pf N) {k : Nat} (hk : pf k = none) : Unseen3 x.1.2 k x.1.1 σr := by
  refine ⟨hrel.live, hrel.thr k hk, fun j _ ↦ ?_, fun p ↦ ?_⟩
  · cases hj : pf j with
    | none => exact .inl (hrel.thr j hj)
    | some q =>
      obtain ⟨ta, tr, hp⟩ := hrel.pend j q hj
      exact .inr ⟨⟨ta, hp.hta, hp.run⟩, tr, hp.htr, hp.status_eq⟩
  · by_cases ho : ∃ j q, pf j = some q ∧ privD F m0 q p
    · obtain ⟨j, q, hq, hp⟩ := ho
      obtain ⟨_, _, h⟩ := hrel.pend j q hq
      obtain ⟨h1, h2, h3⟩ := h.priv p hp
      refine .inr ⟨⟨j, fun h' ↦ ?_, h3⟩, ?_⟩
      · subst h'; rw [hk] at hq; cases hq
      · have e1 : (σr.mem.get? p).isSome := by rw [h1]; exact (h.dom p).mpr hp.2
        exact ⟨fun _ ↦ isSome_iff_mem.mp h2, fun _ ↦ isSome_iff_mem.mp e1⟩
    · left
      have := hrel.out p fun j q hq hp ↦ ho ⟨j, q, hq, hp⟩
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?] at this
      exact this

/-- A task in progress' view is the real memory on its domain, and in its thread's view. -/
theorem RelD.view (hTD : TileDisjoint F) (hd : F.dpre m0) (hrel : RelD F m0 x σr pf N) {k : Nat} {q : Pend}
    {ta tr : Thread} (hp : PendD F m0 x.1.1 σr x.1.2 k q ta tr) :
    ∀ p, (q.2.data.dmem.get? p).isSome → σr.mem.get? p = q.2.data.dmem.get? p ∧ accOf x.1.2 k tr p := by
  intro p hs
  have hm := (hp.dom p).mp hs
  by_cases hpr : privOf F m0 q.1 p
  · obtain ⟨h1, _, h3⟩ := hp.priv p ⟨hpr, hm⟩
    exact ⟨h1, .inl h3⟩
  · obtain ⟨hro, hv⟩ := view_ro hp.view hm hpr
    have hm0 : (m0.dmem.get? p).isSome := by rw [← hv]; exact hm
    refine ⟨?_, .inr (.inl (hrel.roOwn p hro hm0))⟩
    rw [hp.keep p hpr, hv, hrel.out p fun j q' hq' hpd ↦ ?_, hrel.ro p hro hm0]
    obtain ⟨_, _, hp'⟩ := hrel.pend j q' hq'
    exact privOf_not_ro hTD hd hp'.view hp'.lt hp'.le hpd.1 hro

/-- **A pool step keeps the relation**, from what it does to each kind of byte, thread and owner. -/
theorem RelD.pool (hrel : RelD F m0 x σr pf N) {k : Nat} (hk : pf k = none) {σa' σr' : CState} {g' : Ghost}
    (hlive : σr'.live = σa'.live)
    (hthr : ∀ j, pf j = none → normT (σr'.threads j) = normT (σa'.threads j))
    (hbusy : ∀ j q, pf j = some q → σr'.threads j = σr.threads j ∧ σa'.threads j = x.1.1.threads j)
    (hout : ∀ p, (∀ j q, pf j = some q → ¬ privD F m0 q p) → σr'.mem.get? p = σa'.mem.get? p)
    (hpriv : ∀ j q p, pf j = some q → privD F m0 q p →
      σr'.mem.get? p = σr.mem.get? p ∧ σa'.mem.get? p = x.1.1.mem.get? p)
    (hown : ∀ j p, j ≠ k → (g'.own p = .thread j ↔ x.1.2.own p = .thread j))
    (hdirty : ∀ j, j ≠ k → g'.dirty j = x.1.2.dirty j) (hro : RoOwn F m0 g')
    (hin : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → σa'.mem.get? p = x.1.1.mem.get? p) :
    RelD F m0 ((σa', g'), x.2) σr' pf N := by
  have hne : ∀ j q, pf j = some q → j ≠ k := fun j q hq h ↦ by subst h; rw [hk] at hq; cases hq
  refine ⟨hrel.bound, hlive, hrel.busy, hthr, fun j q hq ↦ ?_, hout, fun p hr hm ↦ ?_, hro, fun j q hq ↦ ?_⟩
  · obtain ⟨ta, tr, hp⟩ := hrel.pend j q hq
    refine ⟨ta, tr, { hp with
      hta := by rw [(hbusy j q hq).2]; exact hp.hta
      htr := by rw [(hbusy j q hq).1]; exact hp.htr
      priv := fun p hpd ↦ ?_ }⟩
    obtain ⟨h1, h2, h3⟩ := hp.priv p hpd
    obtain ⟨e1, e2⟩ := hpriv j q p hq hpd
    exact ⟨e1.trans h1, by rw [e2]; exact h2, (hown j p (hne j q hq)).mpr h3⟩
  · rw [hin p hr hm]; exact hrel.ro p hr hm
  · rw [hdirty j (hne j q hq)]; exact hrel.clean j q hq

/-- With no task in progress, `RelD` is `Rel`. -/
theorem RelD.toRel (hrel : RelD F m0 x σr pf N) (hnb : ∀ j, x.2 j = false) : Rel F m0 (x.1.1, x.2) σr pf N := by
  have hpf : ∀ j, pf j = none := fun j ↦ by
    have := hrel.busy j; rw [hnb j] at this
    cases h : pf j with
    | none => rfl
    | some _ => rw [h] at this; cases this
  refine ⟨hrel.bound, hrel.live, hrel.busy, hrel.thr, fun j q hq ↦ ?_, fun j _ q _ _ hq ↦ ?_, hrel.out, hrel.ro⟩
  · rw [hpf j] at hq; cases hq
  · rw [hpf j] at hq; cases hq

/-- **At `dispatch`'s entry** the machines are related, no task in progress. -/
theorem relD_init (σ : CState) (t : Thread) (g : Ghost) (hro : RoOwn F (dstate σ t) g) :
    RelD F (dstate σ t) ((σ, g), fun _ ↦ false) σ (fun _ ↦ none) 0 :=
  ⟨fun _ _ ↦ rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (by cases h), fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, hro,
    fun _ _ h ↦ (by cases h)⟩

end

end

end X86.Conc
