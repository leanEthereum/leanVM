module

public import X86.Cfg.PoolRelEndKit

/-!
# A task's end, generic in the thread

`TEnd`: a thread `j` ends its task over `s..e` (`TileEndR`'s hypotheses, the task's private bytes the outputs and a
window `win` among the thread's local bytes, owned by `j`). From it, for any next protocol state and extra state with
the range done and its run recorded: the ghost (`TEnd.ghost`), the join (`TEnd.join`), and the relation's frame
fields (`mapped`, `frame`, `apartW`, `outKeep`); the bytes other threads own and the pool's words kept
(`TEnd.getk`, `TEnd.geq`, `TEnd.words`); the thread's own bytes outside the private ones kept (`TEnd.keepx`,
`TEnd.gm`). The thread's `errno` bytes (`errno` at the `%fs` base of `cpu`) are its own local bytes, apart from
`IN_TASK`; the end may leave any values there (`memE`), so `keepx` excludes them.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

variable [Host]

/-- **A task's end by thread `j`**: the context, the relation before, the range `s..e` not done and apart from the
ranges done, the private bytes of the entry registers `cpu` the outputs and `win`, and `TileEndR`'s facts. -/
structure TEnd (c : Ctx) (x : DState) (ps : PS) (a : Aux) (j s e : Nat) (cpu : MachineData)
    (win : BitVec 64 → Prop) (m1 m1' : MachineData) (σ' : CState) (g' : Ghost) : Prop where
  ctx : CtxOk c
  inv : Inv c.F.n c.T ps
  rel : ∃ f, RelP c x ps a f
  se : s < e
  en : e ≤ c.F.n
  nd : (s, e) ∉ ps.done
  disj : ∀ r ∈ ps.done, r.2 ≤ s ∨ e ≤ r.1
  pr : ∀ p, privOf c.F c.m0 cpu p ↔ c.F.out s e c.m0 p ∨ win p
  winW : ∀ p, win p → dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p
  winU : ∀ p, win p → InRange (stackWin c.D c.m0) c.D p ∨ usesOf c.toEnv c.m0.regs.fsBase.toBitVec a.ws p
  privOwn : ∀ p, privOf c.F c.m0 cpu p → (x.1.1.mem.get? p).isSome → x.1.2.own p = .thread j
  view : TaskView c.F s e c.m0 m1
  post : c.F.post s e m1 m1'
  domm : ∀ p, (m1.dmem.get? p).isSome → (m1'.dmem.get? p).isSome
  dom2 : ∀ p, (m1'.dmem.get? p).isSome → (m1.dmem.get? p).isSome ∨ x.1.1.mem.get? p = Option.none
  live : ∀ q, σ'.live q ≠ x.1.1.live q → x.1.1.mem.get? q = Option.none
  mem1 : ∀ p, (privOf c.F c.m0 cpu p ∧ (m1.dmem.get? p).isSome) ∨
    (m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome) → σ'.mem.get? p = m1'.dmem.get? p
  mem2 : ∀ p, ¬ ((privOf c.F c.m0 cpu p ∧ (m1.dmem.get? p).isSome) ∨
    (m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome)) → ¬ c.errno cpu.regs.fsBase.toBitVec p →
    σ'.mem.get? p = x.1.1.mem.get? p
  memE : ∀ p, c.errno cpu.regs.fsBase.toBitVec p → ((σ'.mem.get? p).isSome ↔ (x.1.1.mem.get? p).isSome)
  errOwn : ∀ p, c.errno cpu.regs.fsBase.toBitVec p → x.1.2.own p = .thread j
  errW : ∀ p, c.errno cpu.regs.fsBase.toBitVec p → dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p
  errU : ∀ p, c.errno cpu.regs.fsBase.toBitVec p → usesOf c.toEnv c.m0.regs.fsBase.toBitVec a.ws p
  errIT : ∀ p, c.errno cpu.regs.fsBase.toBitVec p → p ≠ inTaskOf cpu.regs.fsBase.toBitVec
  dirty : g'.dirty = x.1.2.dirty
  own : ∀ p, g'.own p ≠ x.1.2.own p → m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome ∧
    x.1.1.mem.get? p = Option.none ∧ g'.own p = .thread j
  vm : ∀ p, privOf c.F c.m0 cpu p → (m1.dmem.get? p).isSome → m1.dmem.get? p = x.1.1.mem.get? p
  newOwn : ∀ p, m1.dmem.get? p = Option.none → (m1'.dmem.get? p).isSome → g'.own p = .thread j

/-- A held range lies within `0..n`. -/
theorem RelP.holdIn {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps)
    (h : RelP c x ps a f) {j : Nat} {r : Nat × Nat} (hr : r ∈ a.hold j) : r.1 < r.2 ∧ r.2 ≤ c.F.n := by
  by_cases hpo : ps.d.post = true
  · have h1 := (hinv.cover hpo).1 r (h.hold.sub j r hr)
    exact ⟨h1.1, Nat.le_trans h1.2 (Nat.min_le_right _ _)⟩
  · rw [h.hold.pre (by simpa using hpo) j] at hr
    cases hr

namespace TEnd

variable {c : Ctx} {x : DState} {ps : PS} {a : Aux} {j s e : Nat} {cpu : MachineData} {win : BitVec 64 → Prop}
  {m1 m1' : MachineData} {σ' : CState} {g' : Ghost}

theorem ownM (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {p : BitVec 64} {k : Nat}
    (ho : x.1.2.own p = .thread k) : (x.1.1.mem.get? p).isSome := by
  obtain ⟨f, h⟩ := T.rel
  cases hm : x.1.1.mem.get? p with
  | some _ => rfl
  | none => have := h.ghost.free p hm; rw [ho] at this; cases this

/-- Another thread's bytes keep their owner through a task's end. -/
theorem ownK (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {k : Nat} (hk : k ≠ j) {p : BitVec 64}
    (ho : g'.own p = .thread k) : x.1.2.own p = .thread k := by
  refine Classical.byContradiction fun hne ↦ ?_
  have := (T.own p fun e ↦ hne (by rw [← e]; exact ho)).2.2.2
  rw [ho] at this
  exact hk (Owner.thread.inj this)

theorem frx (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {p : BitVec 64} (h1 : m1.dmem.get? p = Option.none)
    (h2 : (m1'.dmem.get? p).isSome) : x.1.1.mem.get? p = Option.none := by
  rcases T.dom2 p h2 with h3 | h3
  · rw [h1] at h3; cases h3
  · exact h3

/-- A data byte outside the private ones and the thread's `errno` keeps its value. -/
theorem keepx (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {p : BitVec 64} (hm : (x.1.1.mem.get? p).isSome)
    (hp : ¬ privOf c.F c.m0 cpu p) (he : ¬ c.errno cpu.regs.fsBase.toBitVec p) :
    σ'.mem.get? p = x.1.1.mem.get? p := by
  refine T.mem2 p (fun hc ↦ ?_) he
  rcases hc with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hp h1
  · rw [T.frx h1 h2] at hm; cases hm

theorem keepo (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {p : BitVec 64} (hm : (x.1.1.mem.get? p).isSome)
    (ho : x.1.2.own p ≠ .thread j) : σ'.mem.get? p = x.1.1.mem.get? p :=
  T.keepx hm (fun hp ↦ ho (T.privOwn p hp hm)) fun he ↦ ho (T.errOwn p he)

/-- A data byte keeps its owner. -/
theorem gm (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {p : BitVec 64} (hm : (x.1.1.mem.get? p).isSome) :
    g'.own p = x.1.2.own p :=
  Classical.byContradiction fun hne ↦ by have := (T.own p hne).2.2.1; rw [this] at hm; cases hm

/-- A byte the end makes data memory is the thread's. -/
theorem ownNew (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {p : BitVec 64}
    (hx : x.1.1.mem.get? p = Option.none) (hs : (σ'.mem.get? p).isSome) : g'.own p = .thread j := by
  by_cases hn : (privOf c.F c.m0 cpu p ∧ (m1.dmem.get? p).isSome) ∨
      (m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome)
  · rcases hn with ⟨hp, hm⟩ | ⟨h1, h2⟩
    · have := T.vm p hp hm; rw [hx] at this; rw [this] at hm; cases hm
    · exact T.newOwn p h1 h2
  · by_cases he : c.errno cpu.regs.fsBase.toBitVec p
    · have := (T.memE p he).mp hs; rw [hx] at this; cases this
    · rw [T.mem2 p hn he, hx] at hs; cases hs

theorem mapx (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {p : BitVec 64} (hm : (x.1.1.mem.get? p).isSome) :
    (σ'.mem.get? p).isSome := by
  by_cases he : c.errno cpu.regs.fsBase.toBitVec p
  · exact (T.memE p he).mpr hm
  by_cases hc : (privOf c.F c.m0 cpu p ∧ (m1.dmem.get? p).isSome) ∨
      (m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome)
  · rcases hc with ⟨hp, h1⟩ | ⟨h1, h2⟩
    · rw [T.mem1 p (.inl ⟨hp, h1⟩)]; exact T.domm p h1
    · rw [T.frx h1 h2] at hm; cases hm
  · rw [T.mem2 p hc he]; exact hm

/-- Another thread's bytes: the same owner. -/
theorem geq (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {k : Nat} (p : BitVec 64) (hk : k ≠ j) :
    g'.own p = .thread k ↔ x.1.2.own p = .thread k := by
  obtain ⟨f, h⟩ := T.rel
  by_cases he : g'.own p = x.1.2.own p
  · rw [he]
  · obtain ⟨-, -, hx, ho⟩ := T.own p he
    rw [ho, h.ghost.free p hx]
    exact ⟨fun e ↦ by cases e; exact absurd rfl hk, fun e ↦ by cases e⟩

/-- Another thread's bytes: the same values. -/
theorem getk (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {k : Nat} (hk : k ≠ j) (p : BitVec 64)
    (ho : x.1.2.own p = .thread k) : σ'.mem[p]? = x.1.1.mem[p]? := by
  rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
  exact T.keepo (T.ownM ho) (by rw [ho]; exact fun e ↦ hk (Owner.thread.inj e))

/-- **The words** carry over (the pool's bytes and `NUM_THREADS` are no thread's). -/
theorem words (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {ps' : PS} {a' : Aux}
    (hw : Words c ps' a' x.1.1.mem) : Words c ps' a' σ'.mem := by
  obtain ⟨f, h⟩ := T.rel
  have hc := T.ctx
  refine words_congr hw (fun p hb ↦ ?_) fun p hn ↦ ?_
  · rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    refine T.keepo (h.mapped p (hc.poolApart p hb).2) ?_
    rw [h.ghost.pool p hb]; exact fun e ↦ by cases e
  · rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    have ho := h.ghost.num p hn
    have hm : (x.1.1.mem.get? p).isSome := by
      cases hm : x.1.1.mem.get? p with
      | some _ => rfl
      | none => have := h.ghost.free p hm; rw [ho] at this; cases this
    refine T.keepo hm ?_
    rw [ho]; exact fun e ↦ by cases e

/-- **The ghost** after the end, for a next state with the same phase's `post`, the same held ranges and workers. -/
theorem ghost (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {ps' : PS} {a' : Aux}
    (hpo : ps'.d.post = ps.d.post) (hlock : ps'.d.locked = ps.d.locked) (hj : ps.d.locked = true ∨ j = c.i0)
    (hhold : a'.hold = a.hold) (hws : a'.ws = a.ws)
    (hdirty : ∀ i, x.1.2.dirty i = true → i = c.i0 ∧ ps'.d = .publish ∧ a'.qd ≠ 34) : GhostOk c ps' a' σ' g' := by
  obtain ⟨f, h⟩ := T.rel
  have hc := T.ctx
  have hg := h.ghost
  have hmapO : ∀ p, x.1.2.own p ≠ .free → (x.1.1.mem.get? p).isSome := fun p ho ↦ by
    cases hm : x.1.1.mem.get? p with
    | some _ => rfl
    | none => exact absurd (hg.free p hm) ho
  refine
    { pool := fun p hb ↦ by rw [T.gm (h.mapped p (hc.poolApart p hb).2)]; exact hg.pool p hb
      num := fun p hn ↦ by
        rw [T.gm (hmapO p (by rw [hg.num p hn]; exact fun e ↦ by cases e))]; exact hg.num p hn
      ro := fun p hp ↦ by rw [T.gm (h.mapped p hp.2.1), hlock]; exact hg.ro p hp
      out := fun p ho _ ↦ by
        have hm := h.mapped p (hc.outMapped p ho)
        rw [T.gm hm, hpo, hhold]; exact hg.out p ho hm
      held := fun i r p hr ho _ ↦ by
        rw [hhold] at hr
        have h1 := h.holdIn T.inv hr
        have hm := h.mapped p (hc.outMapped p (hc.sub _ _ p h1.1 h1.2 ho))
        rw [T.gm hm]; exact hg.held i r p hr ho hm
      wk := fun d' hd' p hp ↦ by
        rw [hws] at hd'
        have := hg.wk d' hd' p hp
        rw [T.gm (T.ownM this)]; exact this
      disp := fun p hp ↦ by
        have := hg.disp p hp
        rw [T.gm (T.ownM this)]; exact this
      free := fun p hn ↦ ?_
      dirty := fun i hi ↦ by rw [T.dirty] at hi; exact hdirty i hi
      cls := fun p hs ↦ ?_ }
  rotate_left
  · cases hx : x.1.1.mem.get? p with
    | some v =>
      have hm : (x.1.1.mem.get? p).isSome := by rw [hx]; rfl
      rw [T.gm hm, hlock, hws]
      exact hg.cls p hm
    | none =>
      rw [T.ownNew hx hs]
      refine ⟨fun e ↦ (by cases e), fun _ _ _ hl ↦ ?_⟩
      rw [hlock] at hl
      rcases hj with hj | rfl
      · rw [hj] at hl; cases hl
      · rfl
  have hx : x.1.1.mem.get? p = Option.none := by
    cases hx : x.1.1.mem.get? p with
    | none => rfl
    | some v => have := T.mapx (p := p) (by rw [hx]; rfl); rw [hn] at this; cases this
  by_cases he : g'.own p = x.1.2.own p
  · rw [he]; exact hg.free p hx
  · obtain ⟨h1, h2, -, -⟩ := T.own p he
    have := T.mem1 p (.inr ⟨h1, h2⟩)
    rw [hn] at this
    rw [← this] at h2
    cases h2

/-- **The join** with the range done, its run `m1` to `m1'` recorded. -/
theorem join (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {ps' : PS} {a' : Aux}
    (hdone : ps'.done = ps.done ++ [(s, e)])
    (hruns : a'.runs = fun r ↦ if r = (s, e) then (m1, m1') else a.runs r) : JoinOk c ps' a' σ' := by
  obtain ⟨f, h⟩ := T.rel
  have hc := T.ctx
  have hj := h.join
  have hrunsE : ∀ r, r ≠ (s, e) → a'.runs r = a.runs r := fun r hr ↦ by rw [hruns]; simp [hr]
  have hrunsN : a'.runs (s, e) = (m1, m1') := by rw [hruns]; simp
  have hfrNew : ∀ p, m1.dmem.get? p = Option.none → (m1'.dmem.get? p).isSome → c.m0.dmem.get? p = Option.none :=
    fun p h1 h2 ↦ by
      cases h0 : c.m0.dmem.get? p with
      | none => rfl
      | some v => have := h.mapped p (by rw [h0]; rfl); rw [T.frx h1 h2] at this; cases this
  have hfrOld : ∀ r ∈ ps.done, ∀ p, (a.runs r).1.dmem.get? p = Option.none → ((a.runs r).2.dmem.get? p).isSome →
      (x.1.1.mem.get? p).isSome := fun r hr p h1 h2 ↦ by
    rw [(hj.run r hr).2.2 p (.inr ⟨h1, h2⟩)]; exact h2
  have hnd := T.nd
  refine ⟨fun r hr ↦ ?_, fun r hr p h1 h2 ↦ ?_, fun r hr r' hr' hne p h1 h2 ↦ ?_, fun p hp ↦ ?_,
    fun q hq ↦ ?_⟩
  · rw [hdone] at hr
    rcases List.mem_append.mp hr with hr | hr
    · have hne : r ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr)
      rw [hrunsE r hne]
      obtain ⟨h1, h2, h3⟩ := hj.run r hr
      refine ⟨h1, h2, fun p hp ↦ ?_⟩
      rw [← h3 p hp]
      have hm : (x.1.1.mem.get? p).isSome := by
        rcases hp with hp | ⟨hn, hs'⟩
        · obtain ⟨hlt, hle⟩ := done_lt T.inv hr
          exact h.mapped p (hc.outMapped p (hc.sub _ _ p hlt hle hp))
        · exact hfrOld r hr p hn hs'
      refine T.keepx hm (fun hpp ↦ ?_) fun hE ↦ h.apartW p (T.errW p hE) r hr hp
      rcases (T.pr p).mp hpp with ho | hwn
      · rcases hp with hp | ⟨hn, hs'⟩
        · obtain ⟨hlt, hle⟩ := done_lt T.inv hr
          rcases T.disj r hr with hh | hh
          · exact hc.disj r.1 r.2 s e p hlt hh T.se T.en hp ho
          · exact hc.disj s e r.1 r.2 p T.se hh hlt hle ho hp
        · have h0 := hj.fresh r hr p hn hs'
          have := hc.outMapped p (hc.sub _ _ p T.se T.en ho)
          rw [h0] at this; cases this
      · exact h.apartW p (T.winW p hwn) r hr hp
    · rw [List.mem_singleton.mp hr, hrunsN]
      refine ⟨T.view, T.post, fun p hp ↦ T.mem1 p ?_⟩
      rcases hp with ho | hf
      · left
        refine ⟨(T.pr p).mpr (.inl ho), ?_⟩
        rw [T.view.shared p (.inr ho)]
        exact hc.outMapped p (hc.sub _ _ p T.se T.en ho)
      · exact .inr hf
  · rw [hdone] at hr
    rcases List.mem_append.mp hr with hr | hr
    · have hne : r ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr)
      rw [hrunsE r hne] at h1 h2
      exact hj.fresh r hr p h1 h2
    · rw [List.mem_singleton.mp hr, hrunsN] at h1 h2
      exact hfrNew p h1 h2
  · rintro ⟨h1', h2'⟩
    rw [hdone] at hr hr'
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hr' with hr' | hr'
    · have hne1 : r ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr)
      have hne2 : r' ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr')
      rw [hrunsE r hne1] at h1 h2
      rw [hrunsE r' hne2] at h1' h2'
      exact hj.apart r hr r' hr' hne p h1 h2 ⟨h1', h2'⟩
    · have hne1 : r ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr)
      rw [hrunsE r hne1] at h1 h2
      rw [List.mem_singleton.mp hr', hrunsN] at h1' h2'
      have := hfrOld r hr p h1 h2
      rw [T.frx h1' h2'] at this; cases this
    · have hne2 : r' ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr')
      rw [hrunsE r' hne2] at h1' h2'
      rw [List.mem_singleton.mp hr, hrunsN] at h1 h2
      have := hfrOld r' hr' p h1' h2'
      rw [T.frx h1 h2] at this; cases this
    · exact hne ((List.mem_singleton.mp hr).trans (List.mem_singleton.mp hr').symm)
  · rw [← hj.ro p hp]
    refine T.keepx (h.mapped p (hc.roMapped p hp)) (fun hpp ↦ ?_) fun hE ↦ (h.wOut p (T.errW p hE)).1 hp
    rcases (T.pr p).mp hpp with ho | hwn
    · exact hc.nro s e p T.se T.en ho hp
    · exact (h.wOut p (T.winW p hwn)).1 hp
  · by_cases he : σ'.live q = x.1.1.live q
    · exact hj.live q (by rw [← he]; exact hq)
    · have hx := T.live q he
      cases h0 : c.m0.dmem.get? q with
      | none => rfl
      | some v => have := h.mapped q (by rw [h0]; rfl); rw [hx] at this; cases this

theorem mapped (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') :
    ∀ p, (c.m0.dmem.get? p).isSome → (σ'.mem.get? p).isSome := fun p hm ↦ by
  obtain ⟨f, h⟩ := T.rel
  exact T.mapx (h.mapped p hm)

theorem frame (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') :
    ∀ p, (c.m0.dmem.get? p).isSome → ¬ c.F.out 0 c.F.n c.m0 p → ¬ InRange (stackWin c.D c.m0) c.D p →
      ¬ usesOf c.toEnv c.m0.regs.fsBase.toBitVec a.ws p → σ'.mem.get? p = c.m0.dmem.get? p := by
  obtain ⟨f, h⟩ := T.rel
  intro p hm ho hw' hu
  rw [← h.frame p hm ho hw' hu]
  refine T.keepx (h.mapped p hm) (fun hpp ↦ ?_) fun hE ↦ hu (T.errU p hE)
  rcases (T.pr p).mp hpp with h1 | h1
  · exact ho (T.ctx.sub _ _ p T.se T.en h1)
  · rcases T.winU p h1 with h2 | h2
    · exact hw' h2
    · exact hu h2

theorem apartW (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {ps' : PS} {a' : Aux}
    (hdone : ps'.done = ps.done ++ [(s, e)])
    (hruns : a'.runs = fun r ↦ if r = (s, e) then (m1, m1') else a.runs r) :
    ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) → ∀ r ∈ ps'.done, ¬ (c.F.out r.1 r.2 c.m0 p ∨
      ((a'.runs r).1.dmem.get? p = Option.none ∧ ((a'.runs r).2.dmem.get? p).isSome)) := by
  obtain ⟨f, h⟩ := T.rel
  have hnd := T.nd
  intro p hp r hr
  rw [hdone] at hr
  rcases List.mem_append.mp hr with hr | hr
  · have hne : r ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr)
    rw [hruns]
    simp only [hne, ite_false]
    exact h.apartW p hp r hr
  · rw [List.mem_singleton.mp hr, hruns]
    simp only [ite_true]
    rintro (ho | ⟨h1, h2⟩)
    · exact (h.wOut p hp).2 (T.ctx.sub _ _ p T.se T.en ho)
    · have hx := T.frx h1 h2
      have hm : (x.1.1.mem.get? p).isSome := by
        rcases hp with (hp | hp | hp) | ⟨d', hd', hp⟩
        · exact T.ownM (h.ghost.disp p (.inl (hp.mono (Nat.le_add_right _ _))))
        · exact T.ownM (h.ghost.disp p (.inr (.inl hp)))
        · exact T.ownM (h.ghost.disp p (.inr (.inr hp)))
        · exact T.ownM (h.ghost.wk d' hd' p hp)
      rw [hx] at hm; cases hm

theorem outKeep (T : TEnd c x ps a j s e cpu win m1 m1' σ' g') {ps' : PS}
    (hdone : ps'.done = ps.done ++ [(s, e)]) :
    ∀ p, c.F.out 0 c.F.n c.m0 p → (∀ r ∈ ps'.done, ¬ c.F.out r.1 r.2 c.m0 p) →
      σ'.mem.get? p = c.m0.dmem.get? p := by
  obtain ⟨f, h⟩ := T.rel
  intro p ho hnd'
  rw [hdone] at hnd'
  have hnse : ¬ c.F.out s e c.m0 p := fun h' ↦
    hnd' (s, e) (List.mem_append_right _ (List.mem_singleton_self _)) h'
  rw [← h.outKeep p ho (fun r hr ↦ hnd' r (List.mem_append_left _ hr))]
  refine T.keepx (h.mapped p (T.ctx.outMapped p ho)) (fun hpp ↦ ?_) fun hE ↦ (h.wOut p (T.errW p hE)).2 ho
  rcases (T.pr p).mp hpp with h1 | h1
  · exact hnse h1
  · exact (h.wOut p (T.winW p h1)).2 ho

end TEnd

end

end X86.Conc.Rel
