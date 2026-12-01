module

public import X86.Cfg.PoolLive

/-!
# The pool terminates under every schedule: the workers' actions, and the theorem

`rank_worker`: every action of a worker decreases the measure (a `wakeR` that wakes the dispatcher pays its
resumption). `pool_live`: from every state of the invariant, under every schedule, the dispatcher inevitably returns
with the invariant; `dispatch_protocol`: from the dispatcher's entry, it returns with the ranges done tiling `0..n`;
`idle_next`: the next dispatch, of any size, starts from the invariant again.
-/

namespace X86.Conc.Pool

open X86.Conc

@[expose] public section

theorem dFine_le {n : Nat} {s s' : PS} (hd : s'.d = s.d) (hr : s'.running ≤ s.running)
    (hc : s.counter ≤ s'.counter) (hl : s'.ws.length = s.ws.length) : dFine n s' ≤ dFine n s := by
  have := left_anti (n := n) hc
  unfold dFine
  rw [hd]
  split <;> omega

theorem running_mid {s s'' : PS} {l₁ l₂ : List Wk} {w w' : Wk} (hws : s.ws = l₁ ++ w :: l₂)
    (hs : s''.ws = l₁ ++ w' :: l₂) (h : w'.owes = true → w.owes = true) : s''.running ≤ s.running := by
  unfold PS.running
  rw [hws, hs]
  simp only [List.countP_append, List.countP_cons]
  have := h
  cases h1 : w'.owes <;> cases h2 : w.owes <;> simp [h1, h2] at this ⊢

/-- A worker's action decreases `S` when its rank plus the dispatcher's falls. -/
theorem S_wk {n : Nat} {s : PS} {l₁ l₂ : List Wk} {w w' : Wk} {c' : Nat} {d' : DPh} {dn : List (Nat × Nat)}
    (hws : s.ws = l₁ ++ w :: l₂) (hc : s.counter ≤ c')
    (hlt : dFine n { s with counter := c', d := d', done := dn, ws := l₁ ++ w' :: l₂ } +
      wRank n (resume s) c' w' < dFine n s + wRank n (resume s) s.counter w) :
    S n { s with counter := c', d := d', done := dn, ws := l₁ ++ w' :: l₂ } < S n s := by
  have hR : resume { s with counter := c', d := d', done := dn, ws := l₁ ++ w' :: l₂ } = resume s := by
    simp [resume, hws]
  have h1 := sum_anti (n := n) (R := resume s) hc l₁
  have h2 := sum_anti (n := n) (R := resume s) hc l₂
  unfold S
  rw [hR]
  simp only [hws, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- A worker's action that leaves the dispatcher's control point. -/
theorem rank_wk_gen {n T : Nat} {s : PS} {l₁ l₂ : List Wk} {w w' : Wk} {c' : Nat} {dn : List (Nat × Nat)}
    (hws : s.ws = l₁ ++ w :: l₂) (hc : s.counter ≤ c') (ho : w'.owes = true → w.owes = true)
    (hw : wRank n (resume s) c' w' < wRank n (resume s) s.counter w) :
    Lt3 (μ n T { s with counter := c', done := dn, ws := l₁ ++ w' :: l₂ }) (μ n T s) :=
  lt3_right rfl rfl (S_wk (d' := s.d) hws hc (Nat.add_lt_add_of_le_of_lt
    (dFine_le rfl (running_mid hws rfl ho) hc (by simp [hws])) hw))

/-- A worker's action that changes only itself. -/
theorem rank_wk_simple {n T : Nat} {s : PS} {l₁ l₂ : List Wk} {w w' : Wk} (hws : s.ws = l₁ ++ w :: l₂)
    (ho : w'.owes = true → w.owes = true)
    (hw : wRank n (resume s) s.counter w' < wRank n (resume s) s.counter w) :
    Lt3 (μ n T { s with ws := l₁ ++ w' :: l₂ }) (μ n T s) :=
  rank_wk_gen (c' := s.counter) (dn := s.done) hws (Nat.le_refl _) ho hw

theorem owes_idle {w w' : Wk} (hi : w.ph.idle = true) (hi' : w'.ph.idle = true) (hc : w'.cur = w.cur) :
    w'.owes = true → w.owes = true := fun h1 ↦ owes_eq_of_idle hi hi' hc ▸ h1

/-- **Every action of a worker decreases the measure.** -/
theorem rank_worker {n T k : Nat} {s s'' : PS} (h : Inv n T s) (ha : Act n T s (.wk k) s'') :
    Lt3 (μ n T s'') (μ n T s) := by
  obtain ⟨l₁, w, l₂, w', s', hws, -, hn, rfl⟩ := ha
  have hw : WOk s.d.post w := h.wok w (by rw [hws]; exact List.mem_append_right _ List.mem_cons_self)
  unfold wNext at hn
  split at hn
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    refine rank_wk_simple hws (owes_idle (by rw [hp]; rfl) rfl rfl) ?_
    cases hc : w.cur <;> simp [wRank, hp, hc]
  next b hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    have hb1 := hw.spin b hp
    split
    next hcd =>
      refine rank_wk_simple hws (owes_idle (by rw [hp]; rfl) rfl rfl) ?_
      cases hc : w.cur <;> simp [wRank, hp, hc] <;> omega
    next hcd =>
      have : ¬ b ≤ 1 := fun h ↦ hcd (.inr h)
      have hc : w.cur = true := by simpa using fun h ↦ hcd (.inl h)
      refine rank_wk_simple hws (owes_idle (by rw [hp]; rfl) rfl rfl) ?_
      simp [wRank, hp, hc]
      omega
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    split
    next hc =>
      refine rank_wk_simple hws (owes_idle (by rw [hp]; rfl) rfl rfl) ?_
      simp [wRank, hp, hc]
    next hc =>
      have hc' : w.cur = false := by simpa using hc
      refine rank_wk_simple hws (fun _ ↦ by simp [Wk.owes, hc']) ?_
      simp [wRank, hp, hc']
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    refine rank_wk_simple hws (owes_idle (by rw [hp]; rfl) rfl rfl) ?_
    cases hc : w.cur <;> simp [wRank, hp, hc]
  next hp =>
    rcases hn with ⟨rfl, hs⟩ | ⟨hb, rfl, rfl⟩
    rotate_left
    · exact lt3_mid rfl (by show s.budget - 1 < s.budget; omega)
    subst s'
    split
    next hc =>
      refine rank_wk_simple hws (owes_idle (by rw [hp]; rfl) rfl rfl) ?_
      simp [wRank, hp, hc]
    next hc =>
      have hc' : w.cur = false := by simpa using hc
      refine rank_wk_simple hws (owes_idle (by rw [hp]; rfl) rfl rfl) ?_
      simp [wRank, hp, hc']
  next => exact hn.elim
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    refine rank_wk_simple hws (owes_idle (by rw [hp]; rfl) rfl rfl) ?_
    cases hc : w.cur <;> simp [wRank, hp, hc]
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    have hc' : w.cur = false := by
      rcases hw.cls with ⟨_, hi | ⟨_, hwk⟩⟩ | ⟨_, hc, _⟩
      · rw [hp] at hi; simp [WPh.idle] at hi
      · rw [hp] at hwk; simp [WPh.work] at hwk
      · exact hc
    refine rank_wk_simple hws (fun _ ↦ by simp [Wk.owes, hc']) ?_
    simp [wRank, hp] <;> omega
  next hp =>
    obtain ⟨hn, hs⟩ := hn
    subst s'
    have hwk : w.ph.work = true := by rw [hp]; rfl
    rcases hn with ⟨_, rfl⟩ | ⟨_, b, _, rfl⟩
    · refine rank_wk_simple hws (fun _ ↦ by simp [Wk.owes, hwk]) ?_
      simp [wRank, hp] <;> omega
    · refine rank_wk_simple hws (fun _ ↦ by simp [Wk.owes, hwk]) ?_
      simp [wRank, hp] <;> omega
  next b hp =>
    obtain ⟨rfl, rfl⟩ := hn
    have hwk : w.ph.work = true := by rw [hp]; rfl
    have hb1 := hw.claim b hp
    split
    next hle =>
      refine rank_wk_gen (s := s) hws (Nat.le_add_right _ _) (fun _ ↦ by simp [Wk.owes, hwk]) ?_
      simp [wRank, hp] <;> omega
    next hlt =>
      refine rank_wk_gen (s := s) hws (Nat.le_add_right _ _) (fun _ ↦ by simp [Wk.owes, hwk]) ?_
      simp only [wRank, hp, left]
      omega
  next a e hp =>
    obtain ⟨rfl, rfl⟩ := hn
    have hwk : w.ph.work = true := by rw [hp]; rfl
    refine rank_wk_gen (s := s) (c' := s.counter) hws (Nat.le_refl _) (fun _ ↦ by simp [Wk.owes, hwk]) ?_
    simp [wRank, hp] <;> omega
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    have hwk : w.ph.work = true := by rw [hp]; rfl
    obtain ⟨_, hc⟩ := hw.of_work hwk
    split
    next =>
      refine rank_wk_simple hws (fun h1 ↦ by simp [Wk.owes, hc, WPh.work] at h1) ?_
      simp [wRank, hp, hc] <;> omega
    next =>
      refine rank_wk_simple hws (fun h1 ↦ by simp [Wk.owes, hc, WPh.work] at h1) ?_
      simp [wRank, hp, hc] <;> omega
  next hp =>
    obtain ⟨rfl, rfl⟩ := hn
    by_cases hb : s.d = .blockedR
    · simp only [hb, ↓reduceIte]
      have hl : (l₁ ++ ({ ph := .spin spinLimit, cur := w.cur } : Wk) :: l₂).length = s.ws.length := by simp [hws]
      have hrw : (l₁ ++ ({ ph := .spin spinLimit, cur := w.cur } : Wk) :: l₂).countP Wk.owes ≤ s.ws.length :=
        hl ▸ List.countP_le_length
      refine lt3_right (by simp [μ, hb, dM]) rfl (S_wk (s := s) (c' := s.counter) (dn := s.done) hws (Nat.le_refl _) ?_)
      simp only [dFine, hb, PS.running, resume]
      generalize List.countP Wk.owes (l₁ ++ ({ ph := .spin spinLimit, cur := w.cur } : Wk) :: l₂) = r at hrw ⊢
      cases hc : w.cur <;> simp [wRank, hp, hc] <;> omega
    · simp only [hb, ↓reduceIte]
      refine rank_wk_simple hws (owes_idle (by rw [hp]; rfl) rfl rfl) ?_
      cases hc : w.cur <;> simp [wRank, hp, hc] <;> omega

/-- **Every action of every thread decreases the measure.** -/
theorem rank_step {n T : Nat} {s s' : PS} {i : Tid} (h : Inv n T s) (ha : Act n T s i s') :
    Lt3 (μ n T s') (μ n T s) := by
  cases i with
  | disp => exact rank_disp h ha
  | wk k => exact rank_worker h ha

/-- **The protocol terminates under every schedule**: from every state of the invariant the dispatcher inevitably
returns, the invariant kept, with no deadlock on the way. -/
theorem pool_live {n T : Nat} : ∀ s, Inv n T s → Eventually (pstep n T) (fun s ↦ s.d = .done ∧ Inv n T s) s :=
  eventually_wf (InvImage.wf (μ n T) lt3_wf) fun _ hs hq ↦
    ⟨enabled_of_inv hs fun hd ↦ hq ⟨hd, hs⟩, fun _ _ _ ha ↦ ⟨inv_step hs ha, rank_step hs ha⟩⟩

/-- **A dispatch on the protocol**: from the dispatcher's entry with the invariant, under every schedule the
dispatcher returns, the ranges whose task ran tile `0..n`, and the invariant holds again. -/
theorem dispatch_protocol {n T : Nat} {s : PS} (h : Idle n T s) :
    Eventually (pstep n T) (fun s' ↦ s'.d = .done ∧ Tiling n s'.done ∧ Inv n T s') s :=
  eventually_weaken _ _ _ _ (fun _ ⟨hd, hi⟩ ↦ ⟨hd, hi.fin hd, hi⟩) (pool_live s h.2)

/-- **The next dispatch** (`n'` tasks, the same threads) starts from the invariant. -/
theorem idle_next {n n' T : Nat} {s : PS} (h : Inv n T s) (hd : s.d = .done) :
    Idle n' T { s with d := .entry, done := [] } := by
  have hw : ∀ w ∈ s.ws, WOk false w := by simpa [hd, DPh.post] using h.wok
  have hl : s.lock = 0 := by simpa [hd, DPh.locked, DPh.post] using h.lock
  refine ⟨rfl, {
    lock := by simp [hl, DPh.locked, DPh.post]
    wok := hw
    job := fun h ↦ by simp [DPh.post] at h
    stale := fun w hw hb hc ↦ (h.noStale (by rw [hd]; simp) (by rw [hd]; simp) w hw hb hc).elim
    dblk := fun h ↦ nomatch h
    lockT := fun h ↦ nomatch h
    spawn := fun _ h ↦ nomatch h
    setSt := fun h ↦ nomatch h
    stPost := fun h ↦ by simp [DPh.post] at h
    started := h.started
    fresh := fun hs _ ↦ h.fresh hs (by simp [hd, DPh.locked, DPh.post])
    pre := fun _ _ ↦ rfl
    cover := fun h ↦ by simp [DPh.post] at h
    drained := fun h ↦ by simp [DPh.drained] at h
    waitR := fun _ h ↦ nomatch h
    spinR := fun _ h ↦ nomatch h
    claimD := fun _ h ↦ nomatch h
    rel := fun h ↦ nomatch h
    fin := fun h ↦ nomatch h }⟩

end

end X86.Conc.Pool
