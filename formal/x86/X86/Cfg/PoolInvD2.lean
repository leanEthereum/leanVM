module

public import X86.Cfg.PoolInvD

/-!
# The dispatcher's actions keep the pool's invariant: from `publish` to `done`

The actions between `publish` and `release` (`wakeCheck`, `wakeP`, the drain, the wait on `running`), `release`, and
`inv_disp`: every action of the dispatcher keeps `Inv`.
-/

namespace X86.Conc.Pool

open X86.Conc

@[expose] public section

theorem pend_eq (s : PS) : pend s = s.d.task?.toList ++ s.ws.filterMap fun w ↦ w.ph.task? := rfl

theorem pend_d {s : PS} {c' : Nat} {d' : DPh} {dn : List (Nat × Nat)} (h1 : d'.task? = none)
    (h2 : s.d.task? = none) : pend { s with counter := c', d := d', done := dn } = pend s := by
  simp only [pend, h1, h2]

theorem wakeW_task (w : Wk) : (wakeW w).ph.task? = w.ph.task? := by
  unfold wakeW
  split <;> simp_all [WPh.task?]

theorem wakeW_ne (w : Wk) : (wakeW w).ph ≠ .blocked := by
  unfold wakeW
  split <;> simp_all

theorem wok_wakeW {po : Bool} {w : Wk} (h : WOk po w) : WOk po (wakeW w) := by
  unfold wakeW
  split
  next =>
    refine ⟨?_, fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩
    rcases h.cls with ⟨hc, _⟩ | ⟨hp, hc, _⟩
    · exact .inl ⟨hc, .inl rfl⟩
    · exact .inr ⟨hp, hc, .inl rfl⟩
  next => exact h

theorem inv_wakeCheck {n T : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .wakeCheck) :
    Inv n T { s with d := if s.sleeping = 0 then .observe else .wakeP } := by
  have hp : s.d.post = true := by rw [hd]; rfl
  have hn : s.d.task? = none := by rw [hd]; rfl
  split
  next hz =>
    have h0 : ∀ w ∈ s.ws, w.ph.sleep = false := by
      intro w hw
      unfold PS.sleeping at hz
      rw [List.countP_eq_zero] at hz
      simpa using hz w hw
    exact inv_post_g (c' := s.counter) (dn := s.done) h hp rfl
      (fun w hw hb _ ↦ by have := h0 w hw; rw [hb] at this; simp [WPh.sleep] at this) (fun h ↦ nomatch h)
      (by rw [pend_d rfl hn]; exact h.cover hp) (fun h ↦ by simp [DPh.drained] at h) (fun _ h ↦ nomatch h)
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun h ↦ nomatch h)
  next =>
    exact inv_post_g (c' := s.counter) (dn := s.done) h hp rfl (fun _ _ _ _ ↦ .inr rfl) (fun h ↦ nomatch h)
      (by rw [pend_d rfl hn]; exact h.cover hp) (fun h ↦ by simp [DPh.drained] at h) (fun _ h ↦ nomatch h)
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun h ↦ nomatch h)

theorem inv_wakeP {n T : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .wakeP) :
    Inv n T { s with ws := s.ws.map wakeW, d := .observe } := by
  have hp : s.d.post = true := by rw [hd]; rfl
  have hl : s.lock = 1 := by simpa [hd, DPh.locked, DPh.post] using h.lock
  have hst : s.started = true := h.stPost (.inr hp)
  have e : pend { s with ws := s.ws.map wakeW, d := .observe } = pend s := by
    simp only [pend, hd, DPh.task?, List.filterMap_map, Function.comp_def, wakeW_task]
  exact {
    lock := by simp [hl, DPh.locked, DPh.post]
    wok := fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
      have := h.wok x hx
      rw [hp] at this
      exact wok_wakeW this
    job := fun _ ↦ h.job hp
    stale := fun w hw hb _ ↦ by
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hw
      exact absurd hb (wakeW_ne x)
    dblk := fun h ↦ nomatch h
    lockT := fun h ↦ nomatch h
    spawn := fun _ h ↦ nomatch h
    setSt := fun h ↦ nomatch h
    stPost := fun _ ↦ hst
    started := fun _ ↦ by simp only [List.length_map]; exact h.started hst
    fresh := fun h ↦ by rw [hst] at h; cases h
    pre := fun h ↦ by simp [DPh.post] at h
    cover := fun _ ↦ by rw [e]; exact h.cover hp
    drained := fun h ↦ by simp [DPh.drained] at h
    waitR := fun _ h ↦ nomatch h
    spinR := fun _ h ↦ nomatch h
    claimD := fun _ h ↦ nomatch h
    rel := fun h ↦ nomatch h
    fin := fun h ↦ nomatch h }

theorem inv_observe {n T : Nat} {s s' : PS} (h : Inv n T s) (hd : s.d = .observe)
    (ha : n ≤ s.counter ∧ s' = { s with d := .spinR spinLimit } ∨
      s.counter < n ∧ ∃ b, 1 ≤ b ∧ s' = { s with d := .claim b }) : Inv n T s' := by
  have hp : s.d.post = true := by rw [hd]; rfl
  have hn : s.d.task? = none := by rw [hd]; rfl
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  rcases ha with ⟨hle, rfl⟩ | ⟨_, b, hb, rfl⟩
  · exact inv_post_g (c' := s.counter) (dn := s.done) h hp rfl (fun w hw hb hc ↦ (ns w hw hb hc).elim)
      (fun h ↦ nomatch h) (by rw [pend_d rfl hn]; exact h.cover hp) (fun _ ↦ hle) (fun _ h ↦ nomatch h)
      (fun b hb ↦ by injection hb with e; rw [← e]; exact spinLimit_pos) (fun _ h ↦ nomatch h) (fun h ↦ nomatch h)
  · exact inv_post_g (c' := s.counter) (dn := s.done) h hp rfl (fun w hw hb hc ↦ (ns w hw hb hc).elim)
      (fun h ↦ nomatch h) (by rw [pend_d rfl hn]; exact h.cover hp) (fun h ↦ by simp [DPh.drained] at h)
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun b' hb' ↦ by injection hb' with e; rw [← e]; exact hb)
      (fun h ↦ nomatch h)

theorem inv_claim {n T b : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .claim b) :
    Inv n T { s with
      counter := s.counter + b
      d := if n ≤ s.counter then .spinR spinLimit else .task s.counter (min (s.counter + b) n) } := by
  have hp : s.d.post = true := by rw [hd]; rfl
  have hn : s.d.task? = none := by rw [hd]; rfl
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  have hb1 := h.claimD b hd
  have hc0 := h.cover hp
  split
  next hle =>
    exact inv_post_g (dn := s.done) h hp rfl (fun w hw hb hc ↦ (ns w hw hb hc).elim) (fun h ↦ nomatch h)
      (by rw [pend_d rfl hn]; exact tiling_claim_ge hle hc0) (fun _ ↦ by omega) (fun _ h ↦ nomatch h)
      (fun b hb ↦ by injection hb with e; rw [← e]; exact spinLimit_pos) (fun _ h ↦ nomatch h) (fun h ↦ nomatch h)
  next hlt =>
    have hlt' : s.counter < n := by omega
    rw [pend_eq, hn] at hc0
    refine inv_post_g (dn := s.done) h hp rfl (fun w hw hb hc ↦ (ns w hw hb hc).elim) (fun h ↦ nomatch h) ?_
      (fun h ↦ by simp [DPh.drained] at h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      (fun h ↦ nomatch h)
    refine (tiling_perm ?_).1 (tiling_claim hb1 hlt' hc0)
    simp only [pend, DPh.task?, Option.toList_some, Option.toList_none]
    apply perm_of_count
    intro x
    simp only [List.count_append, List.count_nil]
    omega

theorem inv_task {n T a e : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .task a e) :
    Inv n T { s with done := s.done ++ [(a, e)], d := .observe } := by
  have hp : s.d.post = true := by rw [hd]; rfl
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  have hc0 := h.cover hp
  rw [pend_eq, hd] at hc0
  refine inv_post_g (c' := s.counter) h hp rfl (fun w hw hb hc ↦ (ns w hw hb hc).elim) (fun h ↦ nomatch h) ?_
    (fun h ↦ by simp [DPh.drained] at h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun h ↦ nomatch h)
  refine (tiling_perm ?_).1 hc0
  simp only [pend, DPh.task?, Option.toList_some, Option.toList_none]
  apply perm_of_count
  intro x
  simp only [List.count_append, List.count_nil]
  omega

theorem inv_spinR {n T b : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .spinR b) :
    Inv n T { s with d := if s.running = 0 ∨ b ≤ 1 then .checkR else .spinR (b - 1) } := by
  have hp : s.d.post = true := by rw [hd]; rfl
  have hn : s.d.task? = none := by rw [hd]; rfl
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  have hdr := h.drained (by rw [hd]; rfl)
  split
  next =>
    exact inv_post_g (c' := s.counter) (dn := s.done) h hp rfl (fun w hw hb hc ↦ (ns w hw hb hc).elim)
      (fun h ↦ nomatch h) (by rw [pend_d rfl hn]; exact h.cover hp) (fun _ ↦ hdr) (fun _ h ↦ nomatch h)
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun h ↦ nomatch h)
  next hc =>
    exact inv_post_g (c' := s.counter) (dn := s.done) h hp rfl (fun w hw hb hc ↦ (ns w hw hb hc).elim)
      (fun h ↦ nomatch h) (by rw [pend_d rfl hn]; exact h.cover hp) (fun _ ↦ hdr) (fun _ h ↦ nomatch h)
      (fun b' hb' ↦ by injection hb' with e; omega) (fun _ h ↦ nomatch h) (fun h ↦ nomatch h)

theorem inv_checkR {n T : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .checkR) :
    Inv n T { s with d := if s.running = 0 then .release else .waitR s.running } := by
  have hp : s.d.post = true := by rw [hd]; rfl
  have hn : s.d.task? = none := by rw [hd]; rfl
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  have hdr := h.drained (by rw [hd]; rfl)
  split
  next hz =>
    exact inv_post_g (c' := s.counter) (dn := s.done) h hp rfl (fun w hw hb hc ↦ (ns w hw hb hc).elim)
      (fun h ↦ nomatch h) (by rw [pend_d rfl hn]; exact h.cover hp) (fun _ ↦ hdr) (fun _ h ↦ nomatch h)
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ ↦ hz)
  next hz =>
    exact inv_post_g (c' := s.counter) (dn := s.done) h hp rfl (fun w hw hb hc ↦ (ns w hw hb hc).elim)
      (fun h ↦ nomatch h) (by rw [pend_d rfl hn]; exact h.cover hp) (fun _ ↦ hdr)
      (fun r hr ↦ by
        injection hr with e
        have h1 := List.countP_le_length (p := Wk.owes) (l := s.ws)
        have h2 := h.started (h.stPost (.inr hp))
        unfold PS.running at hz
        rw [← e]; unfold PS.running; omega) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      (fun h ↦ nomatch h)

theorem inv_waitR {n T r : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .waitR r) :
    Inv n T { s with d := if s.running = r then .blockedR else .checkR } := by
  have hp : s.d.post = true := by rw [hd]; rfl
  have hn : s.d.task? = none := by rw [hd]; rfl
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  have hdr := h.drained (by rw [hd]; rfl)
  have hr := h.waitR r hd
  split
  next he =>
    exact inv_post_g (c' := s.counter) (dn := s.done) h hp rfl (fun w hw hb hc ↦ (ns w hw hb hc).elim)
      (fun _ hz ↦ by omega) (by rw [pend_d rfl hn]; exact h.cover hp) (fun _ ↦ hdr) (fun _ h ↦ nomatch h)
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun h ↦ nomatch h)
  next =>
    exact inv_post_g (c' := s.counter) (dn := s.done) h hp rfl (fun w hw hb hc ↦ (ns w hw hb hc).elim)
      (fun h ↦ nomatch h) (by rw [pend_d rfl hn]; exact h.cover hp) (fun _ ↦ hdr) (fun _ h ↦ nomatch h)
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun h ↦ nomatch h)

theorem inv_release {n T : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .release) :
    Inv n T { s with lock := 0, d := .done } := by
  have hp : s.d.post = true := by rw [hd]; rfl
  have hst : s.started = true := h.stPost (.inr hp)
  have ho := running_eq_zero (h.rel hd)
  have hwok : ∀ w ∈ s.ws, WOk false w := fun w hw ↦ wok_owes (h.wok w hw) (ho w hw)
  have hpend : pend s = [] := by
    rw [pend_eq, hd]
    simp only [DPh.task?, Option.toList_none, List.nil_append]
    apply pend_ws_nil
    intro w hw
    exact WPh.task?_none_of_work (owes_false (ho w hw)).2
  have hfin : Tiling n s.done := by
    have := h.cover hp
    rw [hpend, List.append_nil] at this
    exact tiling_final (h.drained (by rw [hd]; rfl)) this
  exact {
    lock := by simp [DPh.locked, DPh.post]
    wok := hwok
    job := fun h ↦ by simp [DPh.post] at h
    stale := fun w hw _ hc ↦ by rw [(owes_false (ho w hw)).1] at hc; cases hc
    dblk := fun h ↦ nomatch h
    lockT := fun h ↦ nomatch h
    spawn := fun _ h ↦ nomatch h
    setSt := fun h ↦ nomatch h
    stPost := fun h ↦ by simp [DPh.post] at h
    started := h.started
    fresh := fun h ↦ by rw [hst] at h; cases h
    pre := fun _ hne ↦ (hne rfl).elim
    cover := fun h ↦ by simp [DPh.post] at h
    drained := fun h ↦ by simp [DPh.drained] at h
    waitR := fun _ h ↦ nomatch h
    spinR := fun _ h ↦ nomatch h
    claimD := fun _ h ↦ nomatch h
    rel := fun h ↦ nomatch h
    fin := fun _ ↦ hfin }

/-- A spurious return from the wait on `running`. -/
theorem inv_waitR_spur {n T r b : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .waitR r) :
    Inv n T { s with d := .checkR, budget := b } := by
  have hp : s.d.post = true := by rw [hd]; rfl
  have hn : s.d.task? = none := by rw [hd]; rfl
  have ns := h.noStale (by rw [hd]; simp) (by rw [hd]; simp)
  have hdr := h.drained (by rw [hd]; rfl)
  exact inv_budget (s := { s with d := .checkR }) (inv_post_g (c' := s.counter) (dn := s.done) h hp rfl
    (fun w hw hb hc ↦ (ns w hw hb hc).elim) (fun h ↦ nomatch h) (by rw [pend_d rfl hn]; exact h.cover hp)
    (fun _ ↦ hdr) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun h ↦ nomatch h))

/-- **Every action of the dispatcher keeps the invariant.** -/
theorem inv_disp {n T : Nat} {s s' : PS} (h : Inv n T s) (ha : dNext n T s s') : Inv n T s' := by
  unfold dNext at ha
  split at ha
  next hd => subst ha; exact inv_entry h hd
  next hd => subst ha; exact inv_inline h hd
  next hd => obtain ⟨_, rfl⟩ := ha; exact inv_lockAcq h hd
  next hd => obtain ⟨_, rfl⟩ := ha; exact inv_spawn h hd
  next hd => subst ha; exact inv_setStarted h hd
  next hd => subst ha; exact inv_publish h hd
  next hd => subst ha; exact inv_wakeCheck h hd
  next hd => subst ha; exact inv_wakeP h hd
  next hd => exact inv_observe h hd ha
  next hd => subst ha; exact inv_claim h hd
  next hd => subst ha; exact inv_task h hd
  next hd => subst ha; exact inv_spinR h hd
  next hd => subst ha; exact inv_checkR h hd
  next hd =>
    rcases ha with rfl | ⟨_, rfl⟩
    · exact inv_waitR h hd
    · exact inv_waitR_spur h hd
  next => exact ha.elim
  next hd => subst ha; exact inv_release h hd
  next => exact ha.elim

end

end X86.Conc.Pool
