module

public import X86.Cfg.ConcLift

/-!
# The lifting theorem's simulation: the measure and the relation

**The measure** (`funEv`): the threads inside a task on the real machine each have a run of their task left, a
derivation of `Eventually`; a step of one of them makes its own smaller and leaves the others. `funEv` is the
induction over finitely many such derivations at once (indexed by thread, none past a bound).

**The relation** (`Rel x σr pf N`) between a state `x` of the two-phase machine and a state `σr` of the real one, with
the tasks in progress `pf j = some (m1, s)` (thread `j`'s task entered at `m1`, now at `s` on its view): the busy
threads are those with a task in progress; every other thread is the same up to the memory field it carries; each task
in progress has a run left from `s` (`PendOk`), its private bytes of data memory out of `x`'s memory and in `σr`'s with
`s`'s values; outside them both memories agree; the inputs keep the entry's values.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-- `f` with index `k` set to `y`. -/
def upd {α : Type} (f : Nat → Option α) (k : Nat) (y : Option α) : Nat → Option α := fun j ↦ if j = k then y else f j

theorem upd_self {α : Type} (f : Nat → Option α) (k : Nat) (y : Option α) : upd f k y k = y := by simp [upd]

theorem upd_ne {α : Type} (f : Nat → Option α) {k j : Nat} (y : Option α) (h : j ≠ k) : upd f k y j = f j := by
  simp [upd, h]

theorem upd_upd_self {α : Type} (f : Nat → Option α) (k : Nat) (y z : Option α) : upd (upd f k y) k z = upd f k z := by
  funext j; by_cases h : j = k <;> simp [upd, h]

theorem upd_comm {α : Type} (f : Nat → Option α) {k k' : Nat} (y z : Option α) (h : k ≠ k') :
    upd (upd f k y) k' z = upd (upd f k' z) k y := by
  funext j; by_cases h1 : j = k <;> by_cases h2 : j = k' <;> simp [upd, h1, h2] <;> omega

theorem upd_eq_of {α : Type} (f : Nat → Option α) (k : Nat) : upd f k (f k) = f := by
  funext j; by_cases h : j = k <;> simp [upd, h]

/-- The induction principle of `funEv`, below a bound. -/
theorem funEv_aux {α : Type} {step : α → (α → Prop) → Prop} {Q : α → Prop} (N : Nat) :
    ∀ G : (Nat → Option α) → Prop,
      (∀ f, (∀ k, N ≤ k → f k = none) → (∀ k x, f k = some x → Eventually step Q x) →
        (∀ k x, f k = some x → Q x ∨ ∃ mid, step x mid ∧ ∀ y, mid y → Eventually step Q y ∧ G (upd f k (some y))) →
        G f) →
      ∀ f, (∀ k, N ≤ k → f k = none) → (∀ k x, f k = some x → Eventually step Q x) → G f := by
  induction N with
  | zero =>
    intro G h f hb _
    exact h f hb (fun k x hk ↦ by rw [hb k (Nat.zero_le _)] at hk; cases hk)
      (fun k x hk ↦ by rw [hb k (Nat.zero_le _)] at hk; cases hk)
  | succ N ih =>
    intro G h f hb hev
    have key : ∀ x, Eventually step Q x → ∀ g : Nat → Option α, (∀ k, N ≤ k → g k = none) →
        (∀ k y, g k = some y → Eventually step Q y) → G (upd g N (some x)) := by
      intro x hx
      induction hx with
      | done x hq =>
        intro g hgb hgev
        refine ih (fun g ↦ G (upd g N (some x))) (fun g hgb' hgev' hst ↦ ?_) g hgb hgev
        refine h _ (fun k hk ↦ ?_) (fun k y hk ↦ ?_) (fun k y hk ↦ ?_)
        · rw [upd_ne _ _ (by omega)]; exact hgb' k (by omega)
        · by_cases hkN : k = N
          · subst hkN; rw [upd_self] at hk; cases hk; exact .done _ hq
          · rw [upd_ne _ _ hkN] at hk; exact hgev' k y hk
        · by_cases hkN : k = N
          · subst hkN; rw [upd_self] at hk; cases hk; exact .inl hq
          · rw [upd_ne _ _ hkN] at hk
            rcases hst k y hk with h1 | ⟨mid, hs, hm⟩
            · exact .inl h1
            · exact .inr ⟨mid, hs, fun z hz ↦ ⟨(hm z hz).1, by rw [upd_comm _ _ _ (Ne.symm hkN)]; exact (hm z hz).2⟩⟩
      | step x mid hs hrest ihx =>
        intro g hgb hgev
        refine ih (fun g ↦ G (upd g N (some x))) (fun g hgb' hgev' hst ↦ ?_) g hgb hgev
        refine h _ (fun k hk ↦ ?_) (fun k y hk ↦ ?_) (fun k y hk ↦ ?_)
        · rw [upd_ne _ _ (by omega)]; exact hgb' k (by omega)
        · by_cases hkN : k = N
          · subst hkN; rw [upd_self] at hk; cases hk; exact .step _ mid hs hrest
          · rw [upd_ne _ _ hkN] at hk; exact hgev' k y hk
        · by_cases hkN : k = N
          · subst hkN; rw [upd_self] at hk; cases hk
            refine .inr ⟨mid, hs, fun z hz ↦ ⟨hrest z hz, ?_⟩⟩
            rw [upd_upd_self]; exact ihx z hz g hgb' hgev'
          · rw [upd_ne _ _ hkN] at hk
            rcases hst k y hk with h1 | ⟨mid, hs, hm⟩
            · exact .inl h1
            · exact .inr ⟨mid, hs, fun z hz ↦ ⟨(hm z hz).1, by rw [upd_comm _ _ _ (Ne.symm hkN)]; exact (hm z hz).2⟩⟩
    have hg : ∀ k, N ≤ k → upd f N none k = none := fun k hk ↦ by
      by_cases hkN : k = N
      · subst hkN; exact upd_self _ _ _
      · rw [upd_ne _ _ hkN]; exact hb k (by omega)
    have hgev : ∀ k y, upd f N none k = some y → Eventually step Q y := fun k y hk ↦ by
      by_cases hkN : k = N
      · subst hkN; rw [upd_self] at hk; cases hk
      · rw [upd_ne _ _ hkN] at hk; exact hev k y hk
    cases hfN : f N with
    | none =>
      have : upd f N none = f := by rw [← hfN]; exact upd_eq_of f N
      rw [this] at hg hgev
      exact ih G (fun g hgb' hgev' hst ↦ h g (fun k hk ↦ hgb' k (by omega)) hgev' hst) f hg hgev
    | some x =>
      have := key x (hev N x hfN) _ hg hgev
      rwa [upd_upd_self, ← hfN, upd_eq_of] at this

/-- **Induction over finitely many runs at once**: to prove `G f` for every `f` holding finitely many states each with a
run to `Q`, prove it assuming it for `f` with one state moved one step along its run. -/
theorem funEv {α : Type} {step : α → (α → Prop) → Prop} {Q : α → Prop} (G : (Nat → Option α) → Prop)
    (h : ∀ f, (∀ k x, f k = some x → Eventually step Q x) →
      (∀ k x, f k = some x → Q x ∨ ∃ mid, step x mid ∧ ∀ y, mid y → Eventually step Q y ∧ G (upd f k (some y))) →
      G f)
    (N : Nat) (f : Nat → Option α) (hb : ∀ k, N ≤ k → f k = none) (hev : ∀ k x, f k = some x → Eventually step Q x) :
    G f :=
  funEv_aux N G (fun f _ hev hst ↦ h f hev hst) f hb hev

/-! ## Memory facts -/

theorem rget_of {m : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (h : A p) :
    (restrictTo m A).get? p = m.get? p := by
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]; exact getElem?_restrictTo_of h

theorem rget_not {m : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (h : ¬ A p) : (restrictTo m A).get? p = none := by
  rw [ExtHashMap.get?_eq_getElem?]; exact getElem?_restrictTo_of_not h

theorem mem_ext {d d' : DataMem} (h : ∀ p, d.get? p = d'.get? p) : d = d' := by
  apply ExtHashMap.ext_getElem?
  intro p
  rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact h p

theorem privOf_congr {F : TaskFamily} {m0 c c' : MachineData} (h : c.regs = c'.regs) (p : BitVec 64) :
    privOf F m0 c p ↔ privOf F m0 c' p := by
  simp only [privOf, sOf, eOf, stackWin, rspOf, reg, h]

/-! ## The relation -/

/-- A task in progress: its entry and its state on its view. -/
abbrev Pend := MachineData × MachineState

/-- A task's step, its writes in `taskW`. -/
def pstep [Host] (F : TaskFamily) (m0 : MachineData) (q : Pend) (P : Pend → Prop) : Prop :=
  stepW Oracle1.none (taskW F m0 q.1) q.2 fun s' ↦ P (q.1, s')

/-- A task has returned. -/
def pQ (F : TaskFamily) (q : Pend) : Prop := TaskQ F q.1 q.2

/-- A task's private bytes of data memory at its entry. -/
def privD (F : TaskFamily) (m0 : MachineData) (q : Pend) (p : BitVec 64) : Prop :=
  privOf F m0 q.1 p ∧ (q.1.dmem.get? p).isSome

/-- **Thread `j`'s task in progress** `q`: on the two-phase machine `σa` the thread is busy at the task's entry with
`q.1`'s registers, a `TaskView`; on the real machine `σr` it is at `q.2` with the same other fields; a run from `q.2`
returns; `q.2`'s memory has the entry's domain and values but on private bytes; those are out of `σa`'s memory and
`q.2`'s in `σr`'s. -/
structure PendAt [Host] (F : TaskFamily) (m0 : MachineData) (σa σr : CState) (j : Nat) (q : Pend) (ta tr : Thread) :
    Prop where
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
  ev : Eventually (pstep F m0) (pQ F) q
  dom : ∀ p, (q.2.data.dmem.get? p).isSome ↔ (q.1.dmem.get? p).isSome
  keep : ∀ p, ¬ privOf F m0 q.1 p → q.2.data.dmem.get? p = q.1.dmem.get? p
  priv : ∀ p, privD F m0 q p → σr.mem.get? p = q.2.data.dmem.get? p ∧ σa.mem.get? p = none

/-- Thread `j`'s task in progress, for some threads `ta` and `tr` (`PendAt`). -/
def PendOk [Host] (F : TaskFamily) (m0 : MachineData) (σa σr : CState) (j : Nat) (q : Pend) : Prop :=
  ∃ ta tr, PendAt F m0 σa σr j q ta tr

/-- **The simulation relation**. -/
structure Rel [Host] (F : TaskFamily) (m0 : MachineData) (x : AState) (σr : CState) (pf : Nat → Option Pend) (N : Nat) :
    Prop where
  bound : ∀ k, N ≤ k → pf k = none
  live : σr.live = x.1.live
  busy : ∀ j, x.2 j = (pf j).isSome
  thr : ∀ j, pf j = none → normT (σr.threads j) = normT (x.1.threads j)
  pend : ∀ j q, pf j = some q → PendOk F m0 x.1 σr j q
  disj : ∀ j j' q q', j ≠ j' → pf j = some q → pf j' = some q' → ∀ p, privD F m0 q p → ¬ privD F m0 q' p
  out : ∀ p, (∀ j q, pf j = some q → ¬ privD F m0 q p) → σr.mem.get? p = x.1.mem.get? p
  ro : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → x.1.mem.get? p = m0.dmem.get? p

end

end X86.Conc
