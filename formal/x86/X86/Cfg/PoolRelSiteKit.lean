module

public import X86.Cfg.PoolRelSite
public import X86.Cfg.PoolInvW2
public import X86.Cfg.PoolLiveW

/-!
# Site lemmas' kit

* `athread_site`: a site step of a thread neither busy nor at the task's entry nor at an external entry is a `dexec`
  step whose outcome keeps `PoolStepA` (`poolStepA_site`: writes in `U`, the inputs `ro`, the registry kept, unmapped
  bytes free).
* `I_act`, `I_stut`: the relation after the step in `eventually_runsE`'s invariant, the measure lower (the protocol's
  rank, `rank_step`, or the stuttering sites left).
* `act_wk`: a worker's action at its index; `words_wk`, `hold_wk`, `ghost_same`: the words, the held ranges and the
  ghost after a worker's action that moves no byte and changes neither `sleeping`, `running` nor its work.
* `RelP.wkSite`, `RelP.dSite`: at its site, a thread's state and its control point's site predicate.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

/-! ## The protocol at a worker's index -/

theorem set_decomp {l : List Wk} {k : Nat} {w : Wk} (hw : l[k]? = some w) (w' : Wk) :
    l = l.take k ++ w :: l.drop (k + 1) ∧ l.set k w' = l.take k ++ w' :: l.drop (k + 1) ∧ (l.take k).length = k := by
  obtain ⟨hk, hwk⟩ := List.getElem?_eq_some_iff.mp hw
  refine ⟨?_, by simp [List.set_eq_take_append_cons_drop, hk], by simp [Nat.min_eq_left (Nat.le_of_lt hk)]⟩
  rw [← hwk, ← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-- **A worker's action** at its index `k`. -/
theorem act_wk {n T k : Nat} {s s' : PS} {w w' : Wk} (hw : s.ws[k]? = some w) (hn : wNext n s w w' s') :
    Act n T s (.wk k) { s' with ws := s.ws.set k w' } := by
  obtain ⟨h1, h2, h3⟩ := set_decomp hw w'
  exact ⟨_, w, _, w', s', h1, h3, hn, by rw [h2]⟩

theorem countP_set {l : List Wk} {k : Nat} {w w' : Wk} (hw : l[k]? = some w) {p : Wk → Bool} (he : p w' = p w) :
    (l.set k w').countP p = l.countP p := by
  obtain ⟨h1, h2, -⟩ := set_decomp hw w'
  rw [h2]
  conv => rhs; rw [h1]
  exact countP_mid_eq he

theorem getElem?_set_ne' {l : List Wk} {k k' : Nat} {w' : Wk} (h : k' ≠ k) : (l.set k w')[k']? = l[k']? := by
  rw [List.getElem?_set]
  simp [Ne.symm h]

theorem filterMap_set {l : List Wk} {k : Nat} {w w' : Wk} (hw : l[k]? = some w) {g : Wk → Option (Nat × Nat)}
    (he : g w' = g w) : (l.set k w').filterMap g = l.filterMap g := by
  obtain ⟨h1, h2, -⟩ := set_decomp hw w'
  rw [h2]
  conv => rhs; rw [h1]
  rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons, List.filterMap_cons, he]

variable [Host]

/-! ## The relation's parts after a worker's action -/

/-- **The words** after a worker's action that keeps `sleeping` and `running`. -/
theorem words_wk {c : Ctx} {ps : PS} {a a' : Aux} {m : DataMem} (h : Words c ps a m) {k : Nat} {w w' : Wk}
    (hw : ps.ws[k]? = some w) (hs : w'.ph.sleep = w.ph.sleep) (ho : w'.owes = w.owes) (hpub : a'.pub = a.pub)
    (hqd : a'.qd = a.qd) : Words c { ps with ws := ps.ws.set k w' } a' m := by
  have hsl : ({ ps with ws := ps.ws.set k w' } : PS).sleeping = ps.sleeping := countP_set hw hs
  have hrn : ({ ps with ws := ps.ws.set k w' } : PS).running = ps.running := countP_set hw ho
  exact
    { lock := h.lock, pub := hpub ▸ h.pub, sleeping := hsl ▸ h.sleeping, started := h.started, panic := h.panic
      counter := hqd ▸ h.counter, running := by rw [hrn, hqd]; exact h.running, fn := hqd ▸ h.fn
      data := hqd ▸ h.data, n := hqd ▸ h.n, thr := hqd ▸ h.thr, num := h.num, unpub := hpub ▸ h.unpub }

/-- **The owners unchanged**, the memory's domain kept, the dispatcher's phase as far as the ghost reads it. -/
theorem ghost_same {c : Ctx} {ps ps' : PS} {a a' : Aux} {σ σ' : CState} {g g' : Ghost} (h : GhostOk c ps a σ g)
    (hown : g'.own = g.own) (hdom : ∀ p, (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome)
    (hpost : ps'.d.post = ps.d.post) (hlock : ps'.d.locked = ps.d.locked) (hhold : a'.hold = a.hold)
    (hws : a'.ws = a.ws) (hdirty : ∀ j, g'.dirty j = true → j = c.i0 ∧ ps'.d = .publish ∧ a'.qd ≠ 34) :
    GhostOk c ps' a' σ' g' where
  pool := hown ▸ h.pool
  num := hown ▸ h.num
  ro := fun p hp ↦ by rw [hown, hlock]; exact h.ro p hp
  out := fun p ho hs ↦ by rw [hpost, hhold, hown]; exact h.out p ho (hdom p ▸ hs)
  held := fun j r p hr ho hs ↦ by rw [hown]; exact h.held j r p (hhold ▸ hr) ho (hdom p ▸ hs)
  wk := by rw [hws, hown]; exact h.wk
  disp := hown ▸ h.disp
  free := fun p hn ↦ hown ▸ h.free p (by
    have := hdom p
    rw [hn] at this
    cases h' : σ.mem.get? p with
    | none => rfl
    | some v => rw [h'] at this; cases this)
  dirty := hdirty
  cls := fun p hp ↦ by rw [hown, hws, hlock]; exact h.cls p (hdom p ▸ hp)

omit [Host] in
/-- **The held ranges** after a worker's action outside its drain. -/
theorem hold_wk {c : Ctx} {ps : PS} {a a' : Aux} (h : HoldOk c ps a) {k : Nat} {w w' : Wk} {d : WkD}
    (hw : ps.ws[k]? = some w) (hd : a.ws[k]? = some d) (hwk : w.ph.work = false) (hwk' : w'.ph.work = false)
    (hhold : a'.hold = a.hold) (hws : a'.ws = a.ws) : HoldOk c { ps with ws := ps.ws.set k w' } a' := by
  have ht : w'.ph.task? = w.ph.task? := by
    rw [WPh.task?_none_of_work hwk, WPh.task?_none_of_work hwk']
  have hpend : Pool.pend { ps with ws := ps.ws.set k w' } = Pool.pend ps := by
    unfold Pool.pend
    exact congrArg _ (filterMap_set hw ht)
  have hnil : a.hold d.tid = [] := by
    refine Classical.byContradiction fun hne ↦ ?_
    rw [h.wk k d w hd hw hne] at hwk
    cases hwk
  refine
    { sub := fun j r hr ↦ by rw [hpend]; exact h.sub j r (hhold ▸ hr)
      pre := fun hp j ↦ by rw [hhold]; exact h.pre hp j
      wk := fun k' d' w'' hd' hw'' hne ↦ ?_
      task := fun k' d' w'' s e hd' hw'' hph ↦ ?_
      dtask := fun s e hs ↦ by rw [hhold]; exact h.dtask s e hs
      other := fun j hj hn ↦ by rw [hhold]; exact h.other j hj (hws ▸ hn) }
  · rw [hws] at hd'
    rw [hhold] at hne
    by_cases hk : k' = k
    · subst hk
      rw [hd] at hd'
      cases hd'
      exact absurd hnil hne
    · rw [getElem?_set_ne' hk] at hw''
      exact h.wk k' d' w'' hd' hw'' hne
  · rw [hws] at hd'
    rw [hhold]
    by_cases hk : k' = k
    · subst hk
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
      cases hw''
      rw [hph] at hwk'
      cases hwk'
    · rw [getElem?_set_ne' hk] at hw''
      exact h.task k' d' w'' s e hd' hw'' hph

/-! ## The step -/

omit [Host] in
/-- **A site step's frame.** -/
theorem poolStepA_site {F : TaskFamily} {m0 : MachineData} {U : BitVec 64 → Prop} {σ σ' : CState} {g g' : Ghost}
    {b : Nat → Bool} (hU : ∀ p, σ'.mem.get? p ≠ σ.mem.get? p → U p ∧ ¬ F.out 0 F.n m0 p) (hro : RoOwnB F m0 b g')
    (hlive : σ'.live = σ.live) (hfree : ∀ p, σ'.mem.get? p = none → g'.own p = .free) :
    PoolStepA F m0 U b (σ, g) (σ', g') :=
  ⟨fun p hp ↦ Classical.byContradiction fun hne ↦ hp (hU p hne), hro, hlive,
    fun p k hn ho ↦ by rw [hfree p hn] at ho; cases ho⟩

/-- **A site step** of a thread neither busy nor at the task's entry nor at an external entry. -/
theorem athread_site {O : Oracle} {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
    {U : BitVec 64 → Prop} {x : DState} {j : Nat} {P : DState → Prop}
    (h : ∀ t, x.1.1.threads j = some t → t.status = .run → x.2 j = false ∧ t.pc ≠ F.fn ∧ ¬ O.isExt t.pc ∧
      dexec O x.1.1 x.1.2 j fun y ↦ PoolStepA F m0 U x.2 x.1 y ∧ P (y, x.2)) :
    athreadStepR O errno F m0 U x j P := by
  intro t ht hr
  obtain ⟨hb, hfn, hx, hd⟩ := h t ht hr
  exact ⟨fun hb' ↦ absurd (hb.symm.trans hb') (by decide), fun _ hf ↦ absurd hf hfn,
    fun _ _ ↦ ⟨fun hx' ↦ absurd hx' hx, hd⟩⟩

/-- **After a protocol action**: the invariant, the rank lower. -/
theorem I_act {c : Ctx} {y : DState} {ps ps' : PS} {a' : Aux} {f' : Nat → Option Run} {i : Tid} {m2 : Nat}
    (hinv : Inv c.F.n c.T ps) (ha : Act c.F.n c.T ps i ps') (h : RelP c y ps' a' f') :
    ∃ m' f'', I c y m' f'' ∧ ltM m' (μ c.F.n c.T ps, m2) :=
  ⟨_, f', ⟨ps', a', inv_step hinv ha, h, rfl⟩, .inl (rank_step hinv ha)⟩

/-- **After a stuttering site**: the protocol state kept, fewer stuttering sites left. -/
theorem I_stut {c : Ctx} {y : DState} {ps : PS} {a' : Aux} {f' : Nat → Option Run} {m2 : Nat}
    (hinv : Inv c.F.n c.T ps) (h : RelP c y ps a' f') (hs : stut c ps a' y.2 < m2) :
    ∃ m' f'', I c y m' f'' ∧ ltM m' (μ c.F.n c.T ps, m2) :=
  ⟨_, f', ⟨ps, a', hinv, h, rfl⟩, .inr ⟨rfl, hs⟩⟩

/-! ## At a site -/

/-- **A worker at its site**: its thread, not busy, its local state at its control point's site. -/
theorem RelP.wkSite {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) {r : Run}
    (hr : f d.tid = some r) (hat : r.at) :
    ∃ t, x.1.1.threads d.tid = some t ∧ t.status = wStatus w.ph ∧ x.2 d.tid = false ∧
      wGoal c d (seenOf a.pub w) w.ph (a.qw k) (locOf x.1.1 x.1.2 d.tid t) := by
  obtain ⟨t, ht, hs, h1, h2⟩ := h.wk k d w hd hw
  cases hb : x.2 d.tid
  · obtain ⟨r0, hr0, hrs, hg, -⟩ := h1 hb
    rw [hr] at hr0
    cases hr0
    refine ⟨t, ht, hs, rfl, ?_⟩
    have := hat
    unfold Run.at at this
    rw [hg, hrs] at this
    exact this
  · rw [(h2 hb).1] at hr
    cases hr

/-- **The dispatcher at its site.** -/
theorem RelP.dSite {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {r : Run} (hr : f c.i0 = some r) (hat : r.at) :
    ∃ t, x.1.1.threads c.i0 = some t ∧ t.status = dStatus ps.d ∧ x.2 c.i0 = false ∧
      dGoal c ps.d a.qd (locOf x.1.1 x.1.2 c.i0 t) := by
  obtain ⟨t, ht, hs, h1, h2⟩ := h.disp
  cases hb : x.2 c.i0
  · obtain ⟨r0, hr0, hrs, hg, -⟩ := h1 hb
    rw [hr] at hr0
    cases hr0
    refine ⟨t, ht, hs, rfl, ?_⟩
    have := hat
    unfold Run.at at this
    rw [hg, hrs] at this
    exact this
  · rw [(h2 hb).1] at hr
    cases hr

omit [Host] in
theorem inWin2' {r : BitVec 64} {D A i : Nat} (hD : D ≤ r.toNat) (hA : A ≤ D) (hi : i < A) :
    InRange (r - BitVec.ofNat 64 D) D (r - BitVec.ofNat 64 A + BitVec.ofNat 64 i) := by
  unfold InRange
  have hlt : D < 2 ^ 64 := Nat.lt_of_le_of_lt hD r.isLt
  have e : r - BitVec.ofNat 64 A + BitVec.ofNat 64 i - (r - BitVec.ofNat 64 D) = BitVec.ofNat 64 (D - A + i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat]
  omega

/-! ## The frames in a thread's local memory -/

/-- The dispatcher's frame bytes are in its window with the return address. -/
theorem dFrame_win {c : Ctx} (hc : CtxOk c) {i : Nat} (hi : i < 152) :
    InRange (stackWin c.D c.m0) (c.D + 8) (dFrame c - 8#64 + BitVec.ofNat 64 i) := by
  obtain ⟨hD0, -, -⟩ := hc.dstk
  have hD := hc.D
  have hlt : c.D < 2 ^ 64 := Nat.lt_of_le_of_lt hD0 (rspOf c.m0).isLt
  unfold InRange stackWin dFrame
  have e : rspOf c.m0 - 136#64 - 8#64 + BitVec.ofNat 64 i - (rspOf c.m0 - BitVec.ofNat 64 c.D) =
      BitVec.ofNat 64 (c.D - 144 + i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat]
  omega

/-- The dispatcher's frame bytes are its region's. -/
theorem dFrame_reg {c : Ctx} (hc : CtxOk c) {i : Nat} (hi : i < 152) :
    dRegion c (dFrame c - 8#64 + BitVec.ofNat 64 i) := .inl (dFrame_win hc hi)

/-- **The dispatcher's frame in its local memory**, its region its own and mapped. -/
theorem dMap_of {c : Ctx} (hc : CtxOk c) {σ : CState} {g : Ghost} {t : Thread}
    (h : ∀ p, dRegion c p → g.own p = .thread c.i0 ∧ (σ.mem.get? p).isSome) : dMap c (locOf σ g c.i0 t) := by
  intro i hi
  obtain ⟨ho, hm⟩ := h _ (dFrame_reg hc hi)
  show (restrictTo σ.mem (ownOf g c.i0)).get? _ |>.isSome
  rw [rget_of ho]
  exact hm

/-- **A worker's frame in its local memory**, its region its own and mapped. -/
theorem wMap_of {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {d : WkD} (hsp : c.stk ≤ d.sp.toNat)
    {σ : CState} {g : Ghost} {t : Thread}
    (h : ∀ p, wRegion c.toEnv d p → g.own p = .thread d.tid ∧ (σ.mem.get? p).isSome) :
    wMap d (locOf σ g d.tid t) := by
  have hk : 80 ≤ c.stk := by have := hc.stk; omega
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hp : wRegion c.toEnv d (d.sp - 80#64 + BitVec.ofNat 64 i) :=
      .inl ((inWin2' hsp hk hi).mono (Nat.le_add_right _ _))
    obtain ⟨ho, hm⟩ := h _ hp
    show (restrictTo σ.mem (ownOf g d.tid)).get? _ |>.isSome
    rw [rget_of ho]
    exact hm
  · obtain ⟨ho, hm⟩ := h _ (.inr (he.itIn d.fs))
    show (restrictTo σ.mem (ownOf g d.tid)).get? _ |>.isSome
    rw [rget_of ho]
    exact hm

/-- A related state's dispatcher region: its own, mapped. -/
theorem RelP.dreg {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    (p : BitVec 64) (hp : dRegion c p) : x.1.2.own p = .thread c.i0 ∧ (x.1.1.mem.get? p).isSome := by
  have ho := h.ghost.disp p hp
  refine ⟨ho, ?_⟩
  cases e : x.1.1.mem.get? p
  · have := h.ghost.free p e
    rw [ho] at this; cases this
  · rfl

/-- A related state's worker region: its own, mapped. -/
theorem RelP.wreg {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {d : WkD} (hd : d ∈ a.ws) (p : BitVec 64) (hp : wRegion c.toEnv d p) :
    x.1.2.own p = .thread d.tid ∧ (x.1.1.mem.get? p).isSome := by
  have ho := h.ghost.wk d hd p hp
  refine ⟨ho, ?_⟩
  cases e : x.1.1.mem.get? p
  · have := h.ghost.free p e
    rw [ho] at this; cases this
  · rfl

/-- **The dispatcher's frame in its local memory**, from the ghost. -/
theorem GhostOk.dMap {c : Ctx} (hc : CtxOk c) {ps : PS} {a : Aux} {σ : CState} {g : Ghost}
    (hg : GhostOk c ps a σ g) (t : Thread) : dMap c (locOf σ g c.i0 t) :=
  dMap_of hc fun p hp ↦ by
    have ho := hg.disp p hp
    refine ⟨ho, ?_⟩
    cases e : σ.mem.get? p
    · have := hg.free p e
      rw [ho] at this; cases this
    · rfl

/-- **A worker's frame in its local memory**, from the ghost. -/
theorem GhostOk.wMap {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {ps : PS} {a : Aux}
    {σ : CState} {g : Ghost} (hg : GhostOk c ps a σ g) {d : WkD} (hd : d ∈ a.ws) (hsp : c.stk ≤ d.sp.toNat)
    (t : Thread) : wMap d (locOf σ g d.tid t) :=
  wMap_of he hc hsp fun p hp ↦ by
    have ho := hg.wk d hd p hp
    refine ⟨ho, ?_⟩
    cases e : σ.mem.get? p
    · have := hg.free p e
      rw [ho] at this; cases this
    · rfl

/-- The dispatcher's frame in a related state's local memory. -/
theorem RelP.dMapL {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (h : RelP c x ps a f) (t : Thread) : dMap c (locOf x.1.1 x.1.2 c.i0 t) := h.ghost.dMap hc t

/-- A worker's frame in a related state's local memory. -/
theorem RelP.wMapL {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (h : RelP c x ps a f) {d : WkD} (hd : d ∈ a.ws) (t : Thread) :
    wMap d (locOf x.1.1 x.1.2 d.tid t) := h.ghost.wMap he hc hd (h.wStk d hd).2.1 t

/-- The dispatcher's frame in its local memory after a step that keeps the domain and its region's owner. -/
theorem RelP.dMapD {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (h : RelP c x ps a f) {σ' : CState} {g' : Ghost}
    (hdom : ∀ p, dRegion c p → (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome)
    (hown : ∀ p, dRegion c p → x.1.2.own p = .thread c.i0 → g'.own p = .thread c.i0) (t : Thread) :
    dMap c (locOf σ' g' c.i0 t) :=
  dMap_of hc fun p hp ↦ ⟨hown p hp (h.dreg p hp).1, by rw [hdom p hp]; exact (h.dreg p hp).2⟩

/-- The dispatcher's frame in its local memory after a step that keeps the memory and the ghost. -/
theorem RelP.dMapE {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (h : RelP c x ps a f) {σ' : CState} (hm : σ'.mem = x.1.1.mem) (t : Thread) : dMap c (locOf σ' x.1.2 c.i0 t) :=
  h.dMapD hc (fun p _ ↦ by rw [hm]) (fun _ _ ho ↦ ho) t

end

end X86.Conc.Rel
