module

public import X86.Cfg.ConcLiftRView

/-!
# The lifting theorem for allocating families: the relation

`RelR x σr gr pf N` relates a state `x` of the two-phase machine (with its ghost) to the real state `σr` with the real
ghost `gr`. As `ConcLiftDKit.RelD`, a task in progress keeps its private bytes frozen in the two-phase memory; besides,
its run holds bytes it allocated (`freshR`), which the two-phase machine does not have and which the real ghost gives to
its thread and the two-phase one to no thread; the two ghosts differ only at bytes that are not data memory of the
two-phase machine, where the two-phase one gives no thread a byte. The two registries differ only at entries in-flight
tasks changed (`regStart` their runs' first registries). A run's registry (`PendA`) holds entries of the real one, in
the run's domain, no entry inside a block the run allocated but its start, and differs from its first only at addresses
the two-phase machine has neither as data memory nor in its registry. No byte that is not data memory is a thread's
(`ufree`), no block is of size zero, and the inputs and outputs that were data memory at the dispatch entry are data
memory of the two-phase machine with their entries `R0 m0`.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-- A task in progress: its entry, its run with its registry. -/
abbrev PendRun := MachineData × RState

variable [Host]

/-- A task's step, its registry carried. -/
def pstepR (stack : Nat) (ext : Int64 → Option AllocFn) (F : TaskFamily) (m0 : MachineData) (q : PendRun)
    (P : PendRun → Prop) : Prop :=
  stepRA stack ext (taskW F m0 q.1) (fun p ↦ q.1.dmem.get? p = none) q.2 fun y ↦ P (q.1, y)

omit [Host] in
/-- A task has returned. -/
def pQR (F : TaskFamily) (q : PendRun) : Prop := TaskQ F q.1 q.2.1

omit [Host] in
/-- A task's private bytes of data memory at its entry. -/
def privR (F : TaskFamily) (m0 : MachineData) (q : PendRun) (p : BitVec 64) : Prop :=
  privOf F m0 q.1 p ∧ (q.1.dmem.get? p).isSome

omit [Host] in
/-- A task's fresh bytes: not data memory at its entry, data memory of its run. -/
def freshR (q : PendRun) (p : BitVec 64) : Prop := q.1.dmem.get? p = none ∧ (q.2.1.data.dmem.get? p).isSome

omit [Host] in
/-- The FS base a task in progress entered with. -/
def runFs (q : PendRun) : BitVec 64 := q.1.regs.fsBase.toBitVec

omit [Host] in
/-- The bytes a task in progress holds. -/
def heldR (F : TaskFamily) (m0 : MachineData) (q : PendRun) (p : BitVec 64) : Prop :=
  privR F m0 q p ∨ freshR q p

omit [Host] in
/-- The registry a task's run started with. -/
noncomputable def regStart (F : TaskFamily) (m0 : MachineData) (R0 : MachineData → Reg) (m1 : MachineData) : Reg :=
  regIn F m0 (sOf m1) (eOf m1) m1 (R0 m0)

/-- **Thread `j`'s task in progress** `q`. -/
structure PendA (stack : Nat) (ext : Int64 → Option AllocFn) (F : TaskFamily) (m0 : MachineData)
    (R0 : MachineData → Reg) (σa σr : CState) (gr : Ghost) (j : Nat) (q : PendRun) (ta tr : Thread) : Prop where
  hta : σa.threads j = some ta
  run : ta.status = .run
  pc : ta.pc = F.fn
  cpu : { ta.cpu with dmem := q.1.dmem } = q.1
  lt : sOf q.1 < eOf q.1
  le : eOf q.1 ≤ F.n
  view : TaskView F (sOf q.1) (eOf q.1) m0 q.1
  htr : σr.threads j = some tr
  same : { ta with cpu := tr.cpu, pc := tr.pc } = tr
  rpc : tr.pc = q.2.1.pc
  rcpu : { tr.cpu with dmem := q.2.1.data.dmem } = q.2.1.data
  ev : Eventually (pstepR stack ext F m0) (pQR F) q
  dom : ∀ p, (q.1.dmem.get? p).isSome → (q.2.1.data.dmem.get? p).isSome
  keep : ∀ p, ¬ privOf F m0 q.1 p → (q.1.dmem.get? p).isSome → q.2.1.data.dmem.get? p = q.1.dmem.get? p
  priv : ∀ p, privR F m0 q p →
    σr.mem.get? p = q.2.1.data.dmem.get? p ∧ (σa.mem.get? p).isSome ∧ gr.own p = .thread j
  fresh : ∀ p, freshR q p → σr.mem.get? p = q.2.1.data.dmem.get? p ∧ σa.mem.get? p = none ∧ gr.own p = .thread j
  rdom : ∀ r, q.2.2 r ≠ none → (q.2.1.data.dmem.get? r).isSome
  rreal : ∀ r n, q.2.2 r = some n → σr.live r = some n
  rns : ∀ r n p, q.2.2 r = some n → σa.mem.get? r = none → p ≠ r → InRange r n p → q.2.2 p = none
  rx : ∀ r, q.2.2 r ≠ regStart F m0 R0 q.1 r → σa.live r = none ∧ σa.mem.get? r = none

theorem PendA.status_eq {stack : Nat} {ext : Int64 → Option AllocFn} {F : TaskFamily} {m0 : MachineData}
    {R0 : MachineData → Reg} {σa σr : CState} {gr : Ghost} {j : Nat} {q : PendRun} {ta tr : Thread}
    (hp : PendA stack ext F m0 R0 σa σr gr j q ta tr) : tr.status = .run := by
  rw [← hp.same]; exact hp.run

/-- **The simulation relation, tasks allocating**: the two-phase state `x`, the real state `σr` with ghost `gr`. -/
structure RelR (stack : Nat) (ext : Int64 → Option AllocFn) (errno : BitVec 64 → BitVec 64 → Prop) (F : TaskFamily)
    (m0 : MachineData) (R0 : MachineData → Reg) (x : DState) (σr : CState) (gr : Ghost) (pf : Nat → Option PendRun)
    (N : Nat) : Prop where
  bound : ∀ k, N ≤ k → pf k = none
  busy : ∀ j, x.2 j = (pf j).isSome
  thr : ∀ j, pf j = none → normT (σr.threads j) = normT (x.1.1.threads j)
  pend : ∀ j q, pf j = some q → ∃ ta tr, PendA stack ext F m0 R0 x.1.1 σr gr j q ta tr
  out : ∀ p, (∀ j q, pf j = some q → ¬ heldR F m0 q p) → (∀ j q, pf j = some q → ¬ errno (runFs q) p) →
    σr.mem.get? p = x.1.1.mem.get? p
  live : ∀ r, σr.live r = x.1.1.live r ∨ ∃ j q, pf j = some q ∧ q.2.2 r ≠ regStart F m0 R0 q.1 r
  own : ∀ p, gr.own p = x.1.2.own p ∨ (x.1.1.mem.get? p = none ∧ (∀ k, x.1.2.own p ≠ .thread k) ∧
    (gr.own p = .free ∨ ∃ j q, pf j = some q ∧ gr.own p = .thread j))
  dirty : gr.dirty = x.1.2.dirty
  ro : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → x.1.1.mem.get? p = m0.dmem.get? p
  roOwn : RoOwnB F m0 x.2 x.1.2
  clean : ∀ j q, pf j = some q → x.1.2.dirty j = false
  ufree : ∀ p k, σr.mem.get? p = none → gr.own p ≠ .thread k
  /-- No zero-sized block, when tasks may allocate. -/
  nozero : HasAlloc ext → ∀ r, σr.live r ≠ some 0
  fown : ∀ j q p k, pf j = some q → freshR q p → x.1.2.own p ≠ .thread k
  entry : ∀ r, (F.ro m0 r ∨ F.out 0 F.n m0 r) → (m0.dmem.get? r).isSome →
    (x.1.1.mem.get? r).isSome ∧ σr.live r = R0 m0 r
  /-- The two-phase memory keeps each task in progress its private bytes as at its entry. -/
  vmem : ∀ j q, pf j = some q → ∀ p, privR F m0 q p → x.1.1.mem.get? p = q.1.dmem.get? p
  /-- Each task in progress keeps its FS base. -/
  vfs : ∀ j q, pf j = some q → q.2.1.data.regs.fsBase = q.1.regs.fsBase
  /-- A task in progress's `errno` bytes: its thread's on both sides, data memory, outside its run. -/
  errB : ∀ j q, pf j = some q → ∀ p, errno (runFs q) p → gr.own p = .thread j ∧ (σr.mem.get? p).isSome ∧
    (x.1.1.mem.get? p).isSome ∧ q.1.dmem.get? p = none ∧ q.2.1.data.dmem.get? p = none

/-! ## Facts -/

theorem pend_evR {stack : Nat} {ext : Int64 → Option AllocFn} {F : TaskFamily} {m0 m1 : MachineData}
    {s : RState}
    (h : Eventually (stepRA stack ext (taskW F m0 m1) (fun p ↦ m1.dmem.get? p = none)) (fun y ↦ TaskQ F m1 y.1) s) :
    Eventually (pstepR stack ext F m0) (pQR F) (m1, s) := by
  induction h with
  | done s hq => exact .done _ hq
  | step s mid hs _ ih =>
    refine .step _ (fun y ↦ y.1 = m1 ∧ mid y.2) ?_ ?_
    · unfold pstepR stepRA at *
      dsimp only at hs ⊢
      split at hs
      · exact ⟨hs.1, fun y hy ↦ ⟨(hs.2 y hy).1, rfl, (hs.2 y hy).2⟩⟩
      · exact ⟨hs.1, xstep_imp hs.2 fun s' h ↦ ⟨h.1, rfl, h.2⟩⟩
    · rintro ⟨y1, y2⟩ ⟨rfl, hy⟩
      exact ih y2 hy

omit [Host] in
theorem busy_ne {pf : Nat → Option PendRun} {k : Nat} (hk : pf k = none) {j : Nat} {q : PendRun}
    (hq : pf j = some q) : j ≠ k :=
  fun h ↦ by subst h; rw [hk] at hq; cases hq

section
variable {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData} {R0 : MachineData → Reg}
  {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat}

theorem RelR.held_own (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {j : Nat} {q : PendRun} (hq : pf j = some q)
    {p : BitVec 64} (hp : heldR F m0 q p) : gr.own p = .thread j := by
  obtain ⟨_, _, h⟩ := hrel.pend j q hq
  rcases hp with hp | hp
  · exact (h.priv p hp).2.2
  · exact (h.fresh p hp).2.2

theorem RelR.held_disj (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {j j' : Nat} {q q' : PendRun} (hne : j ≠ j')
    (hq : pf j = some q) (hq' : pf j' = some q') (p : BitVec 64) (hp : heldR F m0 q p) : ¬ heldR F m0 q' p :=
  fun h' ↦ hne (Owner.thread.inj ((hrel.held_own hq hp).symm.trans (hrel.held_own hq' h')))

/-- A task in progress's `errno` byte is its thread's. -/
theorem RelR.err_own (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {j : Nat} {q : PendRun} (hq : pf j = some q)
    {p : BitVec 64} (hp : errno (runFs q) p) : gr.own p = .thread j :=
  (hrel.errB j q hq p hp).1

/-- A task in progress's `errno` byte is held by no task in progress. -/
theorem RelR.err_not_held (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {j j' : Nat} {q q' : PendRun}
    (hq : pf j = some q) (hq' : pf j' = some q') {p : BitVec 64} (he : errno (runFs q) p) : ¬ heldR F m0 q' p := by
  intro h
  by_cases hjj : j = j'
  · subst hjj; rw [hq] at hq'; cases hq'
    obtain ⟨-, -, -, h1, h2⟩ := hrel.errB j q hq p he
    rcases h with h | h
    · have := h.2; rw [h1] at this; cases this
    · have := h.2; rw [h2] at this; cases this
  · exact hjj (Owner.thread.inj ((hrel.err_own hq he).symm.trans (hrel.held_own hq' h)))

/-- A byte the two-phase machine has is one the real machine has. -/
theorem RelR.mapped (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {p : BitVec 64}
    (h : (x.1.1.mem.get? p).isSome) : (σr.mem.get? p).isSome := by
  by_cases ho : ∃ j q, pf j = some q ∧ heldR F m0 q p
  · obtain ⟨j, q, hq, hp⟩ := ho
    obtain ⟨_, _, hpa⟩ := hrel.pend j q hq
    rcases hp with hp | hp
    · rw [(hpa.priv p hp).1]; exact hpa.dom p hp.2
    · rw [(hpa.fresh p hp).2.1] at h; cases h
  by_cases he : ∃ j q, pf j = some q ∧ errno (runFs q) p
  · obtain ⟨j, q, hq, hp⟩ := he
    exact (hrel.errB j q hq p hp).2.1
  rw [hrel.out p (fun j q hq hp ↦ ho ⟨j, q, hq, hp⟩) fun j q hq hp ↦ he ⟨j, q, hq, hp⟩]; exact h

/-- The real ghost is the two-phase one at bytes the two-phase machine has. -/
theorem RelR.own_eq (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {p : BitVec 64}
    (h : (x.1.1.mem.get? p).isSome) : gr.own p = x.1.2.own p := by
  rcases hrel.own p with e | ⟨hn, -⟩
  · exact e
  · rw [hn] at h; cases h

/-- A byte the real ghost gives a thread with no task in progress is that thread's in the two-phase ghost. -/
theorem RelR.own_pool (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} (hk : pf k = none) {p : BitVec 64} :
    gr.own p = .thread k ↔ x.1.2.own p = .thread k := by
  rcases hrel.own p with e | ⟨_, hnt, hf⟩
  · rw [e]
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (hnt k)⟩
    rcases hf with hf | ⟨j, q, hq, hj⟩
    · rw [hf] at h; cases h
    · rw [hj] at h; cases h; rw [hk] at hq; cases hq

/-- A byte the two-phase machine does not have is no pool thread's in its ghost. -/
theorem RelR.unmapped_pool (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} (hk : pf k = none)
    {p : BitVec 64} (hn : x.1.1.mem.get? p = none) : x.1.2.own p ≠ .thread k := by
  intro h
  rcases hrel.own p with e | ⟨_, hnt, _⟩
  · cases hs : σr.mem.get? p with
    | none => exact hrel.ufree p k hs (by rw [e, h])
    | some v =>
      by_cases ho : ∃ j q, pf j = some q ∧ heldR F m0 q p
      · obtain ⟨j, q, hq, hp⟩ := ho
        rw [← e, hrel.held_own hq hp] at h
        exact busy_ne hk hq (Owner.thread.inj h)
      by_cases he : ∃ j q, pf j = some q ∧ errno (runFs q) p
      · obtain ⟨j, q, hq, hp⟩ := he
        have := (hrel.errB j q hq p hp).2.2.1; rw [hn] at this; cases this
      rw [hrel.out p (fun j q hq hp ↦ ho ⟨j, q, hq, hp⟩) fun j q hq hp ↦ he ⟨j, q, hq, hp⟩, hn] at hs; cases hs
  · exact hnt k h

/-- A byte a task in progress holds is not in another thread's real view. -/
theorem RelR.not_acc (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} (hk : pf k = none) {j : Nat}
    {q : PendRun} (hq : pf j = some q) {p : BitVec 64} (hp : heldR F m0 q p) (t : Thread) : ¬ accOf gr k t p :=
  not_acc_of_own (busy_ne hk hq) t (hrel.held_own hq hp)

/-- **A pool thread's view is the same on both machines** (each under its ghost). -/
theorem RelR.restrict_acc (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} (hk : pf k = none) (t : Thread) :
    restrictTo σr.mem (accOf gr k t) = restrictTo x.1.1.mem (accOf x.1.2 k t) := by
  refine mem_ext fun p ↦ ?_
  rcases hrel.own p with e | ⟨hn, hnt, hf⟩
  · have hacc : accOf gr k t p ↔ accOf x.1.2 k t p := by
      unfold accOf; rw [e, hrel.dirty]
    by_cases ha : accOf x.1.2 k t p
    · rw [rget_of (hacc.mpr ha), rget_of ha]
      exact hrel.out p (fun j q hq hp ↦ hrel.not_acc hk hq hp t (hacc.mpr ha))
        fun j q hq hp ↦ not_acc_of_own (busy_ne hk hq) t (hrel.err_own hq hp) (hacc.mpr ha)
    · rw [rget_not (fun h ↦ ha (hacc.mp h)), rget_not ha]
  · have hna : ¬ accOf gr k t p := by
      unfold accOf
      rcases hf with hf | ⟨j, q, hq, hj⟩
      · rw [hf]; simp
      · rw [hj]; simp [busy_ne hk hq]
    rw [rget_not hna]
    by_cases ha : accOf x.1.2 k t p
    · rw [rget_of ha, hn]
    · rw [rget_not ha]

/-- **The real state differs from the two-phase one only where a pool thread does not look.** -/
theorem RelR.unseen (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} (hk : pf k = none) :
    UnseenR x.1.2 k x.1.1 σr := by
  refine ⟨fun r ↦ ?_, hrel.thr k hk, fun j _ ↦ ?_, fun p ↦ ?_⟩
  · rcases hrel.live r with e | ⟨j, q, hq, hne⟩
    · exact .inl e
    · obtain ⟨_, _, hpa⟩ := hrel.pend j q hq
      obtain ⟨_, hmn⟩ := hpa.rx r hne
      exact .inr (.inr ⟨hmn, hrel.unmapped_pool hk hmn⟩)
  · cases hj : pf j with
    | none => exact .inl (hrel.thr j hj)
    | some q =>
      obtain ⟨ta, tr, hp⟩ := hrel.pend j q hj
      exact .inr ⟨⟨ta, hp.hta, hp.run⟩, tr, hp.htr, hp.status_eq⟩
  · by_cases ho : ∃ j q, pf j = some q ∧ heldR F m0 q p
    · obtain ⟨j, q, hq, hp⟩ := ho
      obtain ⟨_, _, hpa⟩ := hrel.pend j q hq
      rcases hp with hp | hp
      · have := (hpa.priv p hp).2.1
        exact .inr (.inl ⟨j, busy_ne hk hq, by rw [← hrel.own_eq this]; exact (hpa.priv p hp).2.2⟩)
      · have hn := (hpa.fresh p hp).2.1
        refine .inr (.inr ⟨hn, fun h ↦ ?_⟩)
        rcases hrel.own p with e | ⟨_, hnt, _⟩
        · rw [← e, (hpa.fresh p hp).2.2] at h; exact busy_ne hk hq (Owner.thread.inj h)
        · exact hnt k h
    by_cases he : ∃ j q, pf j = some q ∧ errno (runFs q) p
    · obtain ⟨j, q, hq, hp⟩ := he
      obtain ⟨ho', -, hx, -⟩ := hrel.errB j q hq p hp
      exact .inr (.inl ⟨j, busy_ne hk hq, by rw [← hrel.own_eq hx]; exact ho'⟩)
    exact .inl (hrel.out p (fun j q hq hp ↦ ho ⟨j, q, hq, hp⟩) fun j q hq hp ↦ he ⟨j, q, hq, hp⟩)

/-- A task in progress' run is the real memory on its domain, and in its thread's real view. -/
theorem RelR.view (hTD : TileDisjoint F) (hd : F.dpre m0) (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat}
    {q : PendRun} {ta tr : Thread} (hk : pf k = some q) (hp : PendA stack ext F m0 R0 x.1.1 σr gr k q ta tr) :
    ∀ p, (q.2.1.data.dmem.get? p).isSome → σr.mem.get? p = q.2.1.data.dmem.get? p ∧ accOf gr k tr p := by
  intro p hs
  cases hm : q.1.dmem.get? p with
  | none =>
    have hf : freshR q p := ⟨hm, hs⟩
    exact ⟨(hp.fresh p hf).1, .inl (hp.fresh p hf).2.2⟩
  | some v =>
    have hm' : (q.1.dmem.get? p).isSome := by rw [hm]; rfl
    by_cases hpr : privOf F m0 q.1 p
    · obtain ⟨h1, _, h3⟩ := hp.priv p ⟨hpr, hm'⟩
      exact ⟨h1, .inl h3⟩
    · obtain ⟨hro, hv⟩ := view_ro hp.view hm' hpr
      have hm0 : (m0.dmem.get? p).isSome := by rw [← hv]; exact hm'
      have hx : (x.1.1.mem.get? p).isSome := by rw [hrel.ro p hro hm0]; exact hm0
      have hacc := hrel.roOwn k (by rw [hrel.busy, hk]; rfl) p hro hm0
      rw [← hrel.own_eq hx] at hacc
      refine ⟨?_, hacc.elim (fun h ↦ .inr (.inl h)) .inl⟩
      rw [hp.keep p hpr hm', hv, hrel.out p (fun j q' hq' hpd ↦ ?_) (fun j q' hq' he ↦ ?_), hrel.ro p hro hm0]
      · obtain ⟨_, _, hp'⟩ := hrel.pend j q' hq'
        rcases hpd with hpd | hpd
        · exact privOf_not_ro hTD hd hp'.view hp'.lt hp'.le hpd.1 hro
        · rw [(hp'.fresh p hpd).2.1] at hx; cases hx
      · have h1 := hrel.err_own hq' he
        rcases hacc with h2 | h2 <;> rw [h2] at h1 <;> cases h1
        rw [hk] at hq'
        cases hq'
        rw [(hrel.errB _ _ hk p he).2.2.2.1] at hm'
        exact absurd hm' (by simp)

end

end

end X86.Conc
