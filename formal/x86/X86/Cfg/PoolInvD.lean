module

public import X86.Cfg.PoolInv

/-!
# The dispatcher's actions keep the pool's invariant

`inv_disp`: from `Inv n T s`, every action of the dispatcher (`dNext`) leads to a state of `Inv n T`. The actions
between `publish` and `release` that change only the dispatcher's control point, `counter` and the ranges done go
through `inv_post_g`; the others (`publish` makes every worker one behind, `wakeP` wakes the blocked ones, `spawn`
adds one, `release` hands the lock back) are proved one by one.
-/

namespace X86.Conc.Pool

open X86.Conc

@[expose] public section

theorem DPh.locked_of_post {d : DPh} (h : d.post = true) : d.locked = true := by
  cases d <;> simp_all [DPh.post, DPh.locked]

theorem Inv.noStale {n T : Nat} {s : PS} (h : Inv n T s) (h1 : s.d ≠ .wakeCheck) (h2 : s.d ≠ .wakeP) :
    ∀ w ∈ s.ws, w.ph = .blocked → w.cur = false → False :=
  fun w hw hb hc ↦ (h.stale w hw hb hc).elim h1 h2

theorem spinLimit_pos : 1 ≤ spinLimit := by decide

theorem perm_of_count {a b : List (Nat × Nat)} (h : ∀ x, a.count x = b.count x) : a.Perm b :=
  List.perm_iff_count.2 h

/-- **An action between `publish` and `release` that changes only the dispatcher's control point, `counter` (up) and
the ranges done.** -/
theorem inv_post_g {n T : Nat} {s : PS} {c' : Nat} {d' : DPh} {dn : List (Nat × Nat)} (h : Inv n T s)
    (hp : s.d.post = true) (hp' : d'.post = true)
    (hstale : ∀ w ∈ s.ws, w.ph = .blocked → w.cur = false → d' = .wakeCheck ∨ d' = .wakeP)
    (hdblk : d' = .blockedR → s.running = 0 → ∃ w ∈ s.ws, w.ph = .wakeR ∧ w.cur = true)
    (hcov : Tiling (min c' n) (dn ++ pend { s with counter := c', d := d', done := dn }))
    (hdr : d'.drained = true → n ≤ c')
    (hw : ∀ r, d' = .waitR r → s.running ≤ r ∧ 0 < r ∧ r < T)
    (hs : ∀ b, d' = .spinR b → 1 ≤ b) (hc : ∀ b, d' = .claim b → 1 ≤ b)
    (hr : d' = .release → s.running = 0) : Inv n T { s with counter := c', d := d', done := dn } where
  lock := by rw [h.lock]; simp [DPh.locked_of_post hp, DPh.locked_of_post hp']
  wok := fun w hw ↦ by
    have := h.wok w hw
    rw [hp] at this
    show WOk d'.post w
    rw [hp']
    exact this
  job := fun _ ↦ h.job hp
  stale := hstale
  dblk := hdblk
  lockT := fun hd ↦ by subst hd; simp [DPh.post] at hp'
  spawn := fun k hd ↦ by subst hd; simp [DPh.post] at hp'
  setSt := fun hd ↦ by subst hd; simp [DPh.post] at hp'
  stPost := fun _ ↦ h.stPost (.inr hp)
  started := h.started
  fresh := fun _ hl ↦ by simp [DPh.locked_of_post hp'] at hl
  pre := fun hn ↦ by simp [hp'] at hn
  cover := fun _ ↦ hcov
  drained := hdr
  waitR := hw
  spinR := hs
  claimD := hc
  rel := hr
  fin := fun hd ↦ by subst hd; simp [DPh.post] at hp'

/-! ## Before `publish` -/

theorem inv_entry {n T : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .entry) :
    Inv n T { s with d := if T ≤ 1 ∨ n ≤ 1 then .inlineTask else .lockAcq } := by
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  have hw : ∀ w ∈ s.ws, WOk false w := by simpa [hd, DPh.post] using h.wok
  have hdn : s.done = [] := h.pre (by simp [hd, DPh.post]) (by simp [hd])
  have hl : s.lock = 0 := by simpa [hd, DPh.locked, DPh.post] using h.lock
  split
  next hT =>
    exact {
      lock := by simp [hl, DPh.locked, DPh.post], wok := hw, job := fun h ↦ by simp [DPh.post] at h,
      stale := fun w hw hb hc ↦ (ns w hw hb hc).elim, dblk := fun h ↦ (nomatch h), lockT := fun h ↦ (nomatch h),
      spawn := fun _ h ↦ (nomatch h), setSt := fun h ↦ (nomatch h),
      stPost := fun h ↦ by simp [DPh.post] at h, started := h.started,
      fresh := fun hs _ ↦ h.fresh hs (by simp [hd, DPh.locked, DPh.post]), pre := fun _ _ ↦ hdn,
      cover := fun h ↦ by simp [DPh.post] at h, drained := fun h ↦ by simp [DPh.drained] at h,
      waitR := fun _ h ↦ (nomatch h), spinR := fun _ h ↦ (nomatch h), claimD := fun _ h ↦ (nomatch h),
      rel := fun h ↦ (nomatch h), fin := fun h ↦ nomatch h }
  next hT =>
    exact {
      lock := by simp [hl, DPh.locked, DPh.post], wok := hw, job := fun h ↦ by simp [DPh.post] at h,
      stale := fun w hw hb hc ↦ (ns w hw hb hc).elim, dblk := fun h ↦ (nomatch h), lockT := fun _ ↦ by omega,
      spawn := fun _ h ↦ (nomatch h), setSt := fun h ↦ (nomatch h),
      stPost := fun h ↦ by simp [DPh.post] at h, started := h.started,
      fresh := fun hs _ ↦ h.fresh hs (by simp [hd, DPh.locked, DPh.post]), pre := fun _ _ ↦ hdn,
      cover := fun h ↦ by simp [DPh.post] at h, drained := fun h ↦ by simp [DPh.drained] at h,
      waitR := fun _ h ↦ (nomatch h), spinR := fun _ h ↦ (nomatch h), claimD := fun _ h ↦ (nomatch h),
      rel := fun h ↦ (nomatch h), fin := fun h ↦ nomatch h }

theorem tiling_inline (n : Nat) : Tiling n (if n = 0 then [] else [(0, n)]) := by
  split
  next hn => exact ⟨fun _ h ↦ (by cases h), fun i hi ↦ (by omega)⟩
  next hn =>
    refine ⟨fun t ht ↦ ?_, fun i hi ↦ ?_⟩
    · rw [List.mem_singleton.1 ht]
      omega
    · rw [List.countP_cons_of_pos (by simp <;> omega), List.countP_nil]

theorem inv_inline {n T : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .inlineTask) :
    Inv n T { s with d := .done, done := if n = 0 then s.done else s.done ++ [(0, n)] } := by
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  have hw : ∀ w ∈ s.ws, WOk false w := by simpa [hd, DPh.post] using h.wok
  have hdn : s.done = [] := h.pre (by simp [hd, DPh.post]) (by simp [hd])
  have hl : s.lock = 0 := by simpa [hd, DPh.locked, DPh.post] using h.lock
  exact {
    lock := by simp [hl, DPh.locked, DPh.post], wok := hw, job := fun h ↦ by simp [DPh.post] at h,
    stale := fun w hw hb hc ↦ (ns w hw hb hc).elim, dblk := fun h ↦ (nomatch h), lockT := fun h ↦ (nomatch h),
    spawn := fun _ h ↦ (nomatch h), setSt := fun h ↦ (nomatch h),
    stPost := fun h ↦ by simp [DPh.post] at h, started := h.started,
    fresh := fun hs _ ↦ h.fresh hs (by simp [hd, DPh.locked, DPh.post]), pre := fun _ h ↦ (h rfl).elim,
    cover := fun h ↦ by simp [DPh.post] at h, drained := fun h ↦ by simp [DPh.drained] at h,
    waitR := fun _ h ↦ (nomatch h), spinR := fun _ h ↦ (nomatch h), claimD := fun _ h ↦ (nomatch h),
    rel := fun h ↦ (nomatch h), fin := fun _ ↦ by simp only [hdn, List.nil_append]; exact tiling_inline n }

theorem inv_lockAcq {n T : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .lockAcq) :
    Inv n T { s with lock := 1, d := if s.started then .publish else .spawn (T - 1) } := by
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  have hw : ∀ w ∈ s.ws, WOk false w := by simpa [hd, DPh.post] using h.wok
  have hdn : s.done = [] := h.pre (by simp [hd, DPh.post]) (by simp [hd])
  have hT := h.lockT hd
  split
  next hs =>
    exact {
      lock := by simp [DPh.locked], wok := hw, job := fun h ↦ by simp [DPh.post] at h,
      stale := fun w hw hb hc ↦ (ns w hw hb hc).elim, dblk := fun h ↦ (nomatch h), lockT := fun h ↦ (nomatch h),
      spawn := fun _ h ↦ (nomatch h), setSt := fun h ↦ (nomatch h),
      stPost := fun _ ↦ hs, started := h.started,
      fresh := fun hs' _ ↦ (by rw [hs] at hs'; cases hs'), pre := fun _ _ ↦ hdn,
      cover := fun h ↦ by simp [DPh.post] at h, drained := fun h ↦ by simp [DPh.drained] at h,
      waitR := fun _ h ↦ (nomatch h), spinR := fun _ h ↦ (nomatch h), claimD := fun _ h ↦ (nomatch h),
      rel := fun h ↦ (nomatch h), fin := fun h ↦ nomatch h }
  next hs =>
    have hs' : s.started = false := by simpa using hs
    have hnil : s.ws = [] := h.fresh hs' (by simp [hd, DPh.locked, DPh.post])
    exact {
      lock := by simp [DPh.locked], wok := hw, job := fun h ↦ by simp [DPh.post] at h,
      stale := fun w hw hb hc ↦ (ns w hw hb hc).elim, dblk := fun h ↦ (nomatch h), lockT := fun h ↦ (nomatch h),
      spawn := fun k hk ↦ by
        cases hk
        exact ⟨hs', by simp only [hnil, List.length_nil]; omega⟩,
      setSt := fun h ↦ (nomatch h),
      stPost := fun h ↦ by simp [DPh.post] at h, started := h.started,
      fresh := fun _ hl ↦ by simp [DPh.locked] at hl, pre := fun _ _ ↦ hdn,
      cover := fun h ↦ by simp [DPh.post] at h, drained := fun h ↦ by simp [DPh.drained] at h,
      waitR := fun _ h ↦ (nomatch h), spinR := fun _ h ↦ (nomatch h), claimD := fun _ h ↦ (nomatch h),
      rel := fun h ↦ (nomatch h), fin := fun h ↦ nomatch h }

theorem inv_spawn {n T k b : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .spawn k) :
    Inv n T (if k = 0 then { s with d := .setStarted }
      else { s with ws := s.ws ++ [⟨.boot, true⟩], d := .spawn (k - 1), budget := s.budget + b }) := by
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  have hw : ∀ w ∈ s.ws, WOk false w := by simpa [hd, DPh.post] using h.wok
  have hdn : s.done = [] := h.pre (by simp [hd, DPh.post]) (by simp [hd])
  have hl : s.lock = 1 := by simpa [hd, DPh.locked] using h.lock
  obtain ⟨hs, hT⟩ := h.spawn k hd
  split
  next hk =>
    subst hk
    exact {
      lock := by simp [hl, DPh.locked], wok := hw, job := fun h ↦ by simp [DPh.post] at h,
      stale := fun w hw hb hc ↦ (ns w hw hb hc).elim, dblk := fun h ↦ (nomatch h), lockT := fun h ↦ (nomatch h),
      spawn := fun _ h ↦ (nomatch h), setSt := fun _ ↦ ⟨hs, by omega⟩,
      stPost := fun h ↦ by simp [DPh.post] at h, started := fun h ↦ (by rw [hs] at h; cases h),
      fresh := fun _ hl ↦ by simp [DPh.locked] at hl, pre := fun _ _ ↦ hdn,
      cover := fun h ↦ by simp [DPh.post] at h, drained := fun h ↦ by simp [DPh.drained] at h,
      waitR := fun _ h ↦ (nomatch h), spinR := fun _ h ↦ (nomatch h), claimD := fun _ h ↦ (nomatch h),
      rel := fun h ↦ (nomatch h), fin := fun h ↦ nomatch h }
  next hk =>
    have hnew : WOk false ⟨.boot, true⟩ :=
      ⟨.inl ⟨rfl, .inl rfl⟩, fun _ h ↦ (nomatch h), fun _ h ↦ nomatch h⟩
    exact {
      lock := by simp [hl, DPh.locked],
      wok := fun w hw' ↦ by
        rcases List.mem_append.1 hw' with hw' | hw'
        · exact hw w hw'
        · rw [List.mem_singleton.1 hw']; exact hnew,
      job := fun h ↦ by simp [DPh.post] at h,
      stale := fun w hw' hb hc ↦ by
        rcases List.mem_append.1 hw' with hw' | hw'
        · exact (ns w hw' hb hc).elim
        · rw [List.mem_singleton.1 hw'] at hb; simp at hb,
      dblk := fun h ↦ (nomatch h), lockT := fun h ↦ (nomatch h),
      spawn := fun k' hk' ↦ by
        cases hk'
        exact ⟨hs, by simp only [List.length_append, List.length_singleton]; omega⟩,
      setSt := fun h ↦ (nomatch h),
      stPost := fun h ↦ by simp [DPh.post] at h, started := fun h ↦ (by rw [hs] at h; cases h),
      fresh := fun _ hl ↦ by simp [DPh.locked] at hl, pre := fun _ _ ↦ hdn,
      cover := fun h ↦ by simp [DPh.post] at h, drained := fun h ↦ by simp [DPh.drained] at h,
      waitR := fun _ h ↦ (nomatch h), spinR := fun _ h ↦ (nomatch h), claimD := fun _ h ↦ (nomatch h),
      rel := fun h ↦ (nomatch h), fin := fun h ↦ nomatch h }

theorem inv_setStarted {n T : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .setStarted) :
    Inv n T { s with started := true, d := .publish } := by
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  have hw : ∀ w ∈ s.ws, WOk false w := by simpa [hd, DPh.post] using h.wok
  have hdn : s.done = [] := h.pre (by simp [hd, DPh.post]) (by simp [hd])
  have hl : s.lock = 1 := by simpa [hd, DPh.locked] using h.lock
  obtain ⟨_, hT⟩ := h.setSt hd
  exact {
    lock := by simp [hl, DPh.locked], wok := hw, job := fun h ↦ by simp [DPh.post] at h,
    stale := fun w hw hb hc ↦ (ns w hw hb hc).elim, dblk := fun h ↦ (nomatch h), lockT := fun h ↦ (nomatch h),
    spawn := fun _ h ↦ (nomatch h), setSt := fun h ↦ (nomatch h),
    stPost := fun _ ↦ rfl, started := fun _ ↦ hT,
    fresh := fun h ↦ (nomatch h), pre := fun _ _ ↦ hdn,
    cover := fun h ↦ by simp [DPh.post] at h, drained := fun h ↦ by simp [DPh.drained] at h,
    waitR := fun _ h ↦ (nomatch h), spinR := fun _ h ↦ (nomatch h), claimD := fun _ h ↦ (nomatch h),
    rel := fun h ↦ (nomatch h), fin := fun h ↦ nomatch h }

theorem inv_publish {n T : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .publish) :
    Inv n T { s with jobCur := true, counter := 0, ws := s.ws.map staleW, d := .wakeCheck } := by
  have hw : ∀ w ∈ s.ws, WOk false w := by simpa [hd, DPh.post] using h.wok
  have hdn : s.done = [] := h.pre (by simp [hd, DPh.post]) (by simp [hd])
  have hl : s.lock = 1 := by simpa [hd, DPh.locked] using h.lock
  have hst : s.started = true := h.stPost (.inl hd)
  have hT := h.started hst
  have hidle : ∀ w ∈ s.ws, w.cur = true ∧ w.ph.idle = true := fun w hw' ↦ idle_of_post_false (hw w hw')
  exact {
    lock := by simp [hl, DPh.locked, DPh.post],
    wok := fun w hw' ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw'
      exact ⟨.inr ⟨rfl, rfl, .inl (hidle x hx).2⟩, (hw x hx).spin, (hw x hx).claim⟩,
    job := fun _ ↦ rfl,
    stale := fun _ _ _ _ ↦ .inl rfl, dblk := fun h ↦ (nomatch h), lockT := fun h ↦ (nomatch h),
    spawn := fun _ h ↦ (nomatch h), setSt := fun h ↦ (nomatch h),
    stPost := fun _ ↦ hst, started := fun _ ↦ by simp only [List.length_map]; exact hT,
    fresh := fun h ↦ (by rw [hst] at h; cases h), pre := fun h ↦ by simp [DPh.post] at h,
    cover := fun _ ↦ by
      have : pend { s with jobCur := true, counter := 0, ws := s.ws.map staleW, d := .wakeCheck } = [] := by
        simp only [pend, DPh.task?, Option.toList_none, List.nil_append, List.filterMap_map]
        apply pend_ws_nil
        intro w hw'
        exact WPh.task?_none_of_idle (hidle w hw').2
      rw [this, hdn, List.append_nil]
      exact tiling_nil n,
    drained := fun h ↦ by simp [DPh.drained] at h,
    waitR := fun _ h ↦ (nomatch h), spinR := fun _ h ↦ (nomatch h), claimD := fun _ h ↦ (nomatch h),
    rel := fun h ↦ (nomatch h), fin := fun h ↦ nomatch h }

end

end X86.Conc.Pool
