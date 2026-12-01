module

public import X86.Cfg.PoolInvW

/-!
# Every action keeps the pool's invariant

`inv_worker`: each worker action of `wNext`, by control point; `inv_step`: every action of every thread.
-/

namespace X86.Conc.Pool

open X86.Conc

@[expose] public section

theorem WOk.mkWork {po : Bool} {w : Wk} (hc : w.cur = true) (hpo : po = true) (hwk : w.ph.work = true)
    (hcl : ∀ b, w.ph = .claim b → 1 ≤ b) : WOk po w :=
  ⟨.inl ⟨hc, .inr ⟨hpo, hwk⟩⟩, fun b hb ↦ by rw [hb] at hwk; simp [WPh.work] at hwk, hcl⟩

/-- An action from a drain control point to another, the range pending unchanged. -/
theorem inv_wk_work {n T : Nat} {s : PS} {l₁ l₂ : List Wk} {w w' : Wk} (h : Inv n T s)
    (hws : s.ws = l₁ ++ w :: l₂) (hw : WOk s.d.post w) (hwk : w.ph.work = true) (hwk' : w'.ph.work = true)
    (hcur : w'.cur = w.cur) (hcl : ∀ b, w'.ph = .claim b → 1 ≤ b) (ht : w'.ph.task? = w.ph.task?)
    (hr : w.ph ≠ .wakeR) : Inv n T { s with ws := l₁ ++ w' :: l₂ } := by
  obtain ⟨hpo, hc⟩ := hw.of_work hwk
  have ho : w'.owes = w.owes := by simp [Wk.owes, hwk, hwk']
  refine inv_wk (c' := s.counter) (dn := s.done) h hws
    ⟨.inl ⟨hcur ▸ hc, .inr ⟨hpo, hwk'⟩⟩, fun b hb ↦ by rw [hb] at hwk'; simp [WPh.work] at hwk', hcl⟩
    (fun _ hc' ↦ by rw [hcur, hc] at hc'; cases hc') (fun h1 ↦ ho ▸ h1) (fun _ hz ↦ .inl ⟨?_, hr⟩) (Nat.le_refl _)
    (fun _ ↦ rfl) (fun hp ↦ ?_)
  · unfold PS.running
    rw [hws, ← countP_mid_eq ho]
    exact hz
  · rw [filterMap_mid (f := fun w : Wk ↦ w.ph.task?) ht, ← hws]
    exact h.cover hp

theorem ne_wakeR {p : WPh} (h : p ≠ .wakeR) : p ≠ .wakeR := h

/-- **Every action of a worker keeps the invariant.** -/
theorem inv_worker {n T k : Nat} {s s'' : PS} (h : Inv n T s) (ha : Act n T s (.wk k) s'') : Inv n T s'' := by
  obtain ⟨l₁, w, l₂, w', s', hws, -, hn, rfl⟩ := ha
  have hw : WOk s.d.post w := h.wok w (by rw [hws]; exact List.mem_append_right _ List.mem_cons_self)
  unfold wNext at hn
  split at hn
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    exact inv_wk_idle h hws hw (by rw [hp]; rfl) rfl rfl (fun h ↦ (by simp at h)) (fun _ ↦ by rw [hp]; simp)
      (fun b hb ↦ by cases hb; exact spinLimit_pos)
  next b hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    have hb1 := hw.spin b hp
    split
    next =>
      exact inv_wk_idle h hws hw (by rw [hp]; rfl) rfl rfl (fun h ↦ (by simp at h)) (fun _ ↦ by rw [hp]; simp)
        (fun _ h ↦ (by simp at h))
    next hc =>
      have : ¬ b ≤ 1 := fun h ↦ hc (.inr h)
      exact inv_wk_idle h hws hw (by rw [hp]; rfl) rfl rfl (fun h ↦ (by simp at h)) (fun _ ↦ by rw [hp]; simp)
        (fun b' hb' ↦ by cases hb'; omega)
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    split
    next =>
      exact inv_wk_idle h hws hw (by rw [hp]; rfl) rfl rfl (fun h ↦ (by simp at h)) (fun _ ↦ by rw [hp]; simp)
        (fun _ h ↦ (by simp at h))
    next hc =>
      have hc' : w.cur = false := by simpa using hc
      have hpo := hw.post_of_not_cur hc'
      have ho : Wk.owes ⟨.pickup, w.cur⟩ = w.owes := by simp [Wk.owes, hc']
      refine inv_wk (c' := s.counter) (dn := s.done) h hws
        ⟨.inr ⟨hpo, hc', .inr rfl⟩, fun _ h ↦ (by simp at h), fun _ h ↦ (by simp at h)⟩
        (fun h ↦ (by simp at h)) (fun h1 ↦ ho ▸ h1) (fun _ hz ↦ .inl ⟨?_, by rw [hp]; simp⟩) (Nat.le_refl _)
        (fun _ ↦ rfl) (fun hp' ↦ ?_)
      · unfold PS.running
        rw [hws, ← countP_mid_eq ho]
        exact hz
      · rw [filterMap_mid (w := w) (w' := ⟨.pickup, w.cur⟩) (f := fun w : Wk ↦ w.ph.task?)
          (by simp [hp, WPh.task?]), ← hws]
        exact h.cover hp'
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    exact inv_wk_idle h hws hw (by rw [hp]; rfl) rfl rfl (fun h ↦ (by simp at h)) (fun _ ↦ by rw [hp]; simp)
      (fun _ h ↦ (by simp at h))
  next hp =>
    rcases hn with ⟨rfl, hs⟩ | ⟨_, rfl, rfl⟩
    · subst s'
      split
      next hc =>
        exact inv_wk_idle h hws hw (by rw [hp]; rfl) rfl rfl (fun _ ↦ hc) (fun _ ↦ by rw [hp]; simp)
          (fun _ h ↦ (by simp at h))
      next =>
        exact inv_wk_idle h hws hw (by rw [hp]; rfl) rfl rfl (fun h ↦ (by simp at h)) (fun _ ↦ by rw [hp]; simp)
          (fun _ h ↦ (by simp at h))
    · exact inv_budget (s := { s with ws := l₁ ++ ⟨.dec, w.cur⟩ :: l₂ })
        (inv_wk_idle h hws hw (by rw [hp]; rfl) rfl rfl (fun h ↦ (by simp at h)) (fun _ ↦ by rw [hp]; simp)
          (fun _ h ↦ (by simp at h)))
  next => exact hn.elim
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    exact inv_wk_idle h hws hw (by rw [hp]; rfl) rfl rfl (fun h ↦ (by simp at h)) (fun _ ↦ by rw [hp]; simp)
      (fun _ h ↦ (by simp at h))
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    have hc' : w.cur = false ∧ s.d.post = true := by
      rcases hw.cls with ⟨_, hi | ⟨_, hwk⟩⟩ | ⟨hpo, hc, _⟩
      · rw [hp] at hi; simp [WPh.idle] at hi
      · rw [hp] at hwk; simp [WPh.work] at hwk
      · exact ⟨hc, hpo⟩
    have ho : Wk.owes ⟨.observe, true⟩ = w.owes := by simp [Wk.owes, hc'.1, WPh.work]
    refine inv_wk (c' := s.counter) (dn := s.done) h hws
      ⟨.inl ⟨rfl, .inr ⟨hc'.2, rfl⟩⟩, fun _ h ↦ (by simp at h), fun _ h ↦ (by simp at h)⟩
      (fun h ↦ (by simp at h)) (fun h1 ↦ ho ▸ h1) (fun _ hz ↦ .inl ⟨?_, by rw [hp]; simp⟩) (Nat.le_refl _)
      (fun _ ↦ rfl) (fun hp' ↦ ?_)
    · unfold PS.running
      rw [hws, ← countP_mid_eq ho]
      exact hz
    · rw [filterMap_mid (w := w) (w' := ⟨.observe, true⟩) (f := fun w : Wk ↦ w.ph.task?)
        (by simp [hp, WPh.task?]), ← hws]
      exact h.cover hp'
  next hp =>
    obtain ⟨hn, hs⟩ := hn
    subst s'
    rcases hn with ⟨_, rfl⟩ | ⟨_, b, hb, rfl⟩
    · exact inv_wk_work h hws hw (by rw [hp]; rfl) rfl rfl (fun _ h ↦ (by simp at h)) (by rw [hp]; rfl)
        (by rw [hp]; simp)
    · exact inv_wk_work h hws hw (by rw [hp]; rfl) rfl rfl (fun b' hb' ↦ by cases hb'; exact hb)
        (by rw [hp]; rfl) (by rw [hp]; simp)
  next b hp =>
    obtain ⟨rfl, rfl⟩ := hn
    have hwk : w.ph.work = true := by rw [hp]; rfl
    obtain ⟨hpo, hc⟩ := hw.of_work hwk
    have hb1 := hw.claim b hp
    have hc0 := h.cover hpo
    split
    next hle =>
      have ho : Wk.owes ⟨.fin, w.cur⟩ = w.owes := by simp [Wk.owes, hc, hp, WPh.work]
      refine inv_wk (s := s) (dn := s.done) h hws (WOk.mkWork hc hpo rfl fun _ h ↦ by simp at h)
        (fun h ↦ (by simp at h)) (fun h1 ↦ ho ▸ h1) (fun _ hz ↦ .inl ⟨?_, by rw [hp]; simp⟩) (Nat.le_add_right _ _)
        (fun _ ↦ rfl) (fun _ ↦ ?_)
      · unfold PS.running
        rw [hws, ← countP_mid_eq ho]
        exact hz
      · rw [filterMap_mid (w := w) (w' := ⟨.fin, w.cur⟩) (f := fun w : Wk ↦ w.ph.task?)
          (by simp [hp, WPh.task?]), ← hws]
        exact tiling_claim_ge hle hc0
    next hlt =>
      have hlt' : s.counter < n := by omega
      have ho : Wk.owes ⟨.task s.counter (min (s.counter + b) n), w.cur⟩ = w.owes := by
        simp [Wk.owes, hc, hp, WPh.work]
      refine inv_wk (s := s) (dn := s.done) h hws (WOk.mkWork hc hpo rfl fun _ h ↦ by simp at h)
        (fun h ↦ (by simp at h)) (fun h1 ↦ ho ▸ h1) (fun _ hz ↦ .inl ⟨?_, by rw [hp]; simp⟩) (Nat.le_add_right _ _)
        (fun _ ↦ rfl) (fun _ ↦ ?_)
      · unfold PS.running
        rw [hws, ← countP_mid_eq ho]
        exact hz
      · rw [pend_eq, hws] at hc0
        simp only [List.filterMap_append, List.filterMap_cons, hp, WPh.task?] at hc0 ⊢
        refine (tiling_perm ?_).1 (tiling_claim hb1 hlt' hc0)
        apply perm_of_count
        intro x
        simp only [List.count_append, List.count_cons, List.count_nil]
        omega
  next a e hp =>
    obtain ⟨rfl, rfl⟩ := hn
    have hwk : w.ph.work = true := by rw [hp]; rfl
    obtain ⟨hpo, hc⟩ := hw.of_work hwk
    have hc0 := h.cover hpo
    have ho : Wk.owes ⟨.observe, w.cur⟩ = w.owes := by simp [Wk.owes, hc, hp, WPh.work]
    refine inv_wk (s := s) (c' := s.counter) h hws (WOk.mkWork hc hpo rfl fun _ h ↦ by simp at h)
      (fun h ↦ (by simp at h)) (fun h1 ↦ ho ▸ h1) (fun _ hz ↦ .inl ⟨?_, by rw [hp]; simp⟩) (Nat.le_refl _)
      (fun hf ↦ by simp [hpo] at hf) (fun _ ↦ ?_)
    · unfold PS.running
      rw [hws, ← countP_mid_eq ho]
      exact hz
    · rw [pend_eq, hws] at hc0
      simp only [List.filterMap_append, List.filterMap_cons, hp, WPh.task?] at hc0 ⊢
      refine (tiling_perm ?_).1 hc0
      apply perm_of_count
      intro x
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
  next hp =>
    obtain ⟨rfl, hs⟩ := hn
    subst s'
    have hwk : w.ph.work = true := by rw [hp]; rfl
    obtain ⟨hpo, hc⟩ := hw.of_work hwk
    have how : w.owes = true := by simp [Wk.owes, hwk]
    have hcnt : ∀ p : WPh, p.idle = true →
        (l₁ ++ ⟨p, w.cur⟩ :: l₂).countP Wk.owes + 1 = s.running := by
      intro p hi
      have e1 : Wk.owes ⟨p, w.cur⟩ = false := by simp [Wk.owes, hc, WPh.work_false_of_idle hi]
      unfold PS.running
      rw [hws]
      simp only [List.countP_append, List.countP_cons, e1, how]
      simp <;> omega
    have hwok : ∀ p : WPh, p.idle = true → (∀ b, p = .spin b → 1 ≤ b) → WOk s.d.post ⟨p, w.cur⟩ :=
      fun p hi hs ↦ ⟨.inl ⟨hc, .inl hi⟩, hs, fun b hb ↦ by cases hb; simp [WPh.idle] at hi⟩
    have hown : ∀ p : WPh, p.idle = true → Wk.owes ⟨p, w.cur⟩ = true → w.owes = true := fun _ _ _ ↦ how
    split
    next hle =>
      refine inv_wk (c' := s.counter) (dn := s.done) h hws (hwok .wakeR rfl fun _ h ↦ (by simp at h))
        (fun h ↦ (by simp at h)) (hown .wakeR rfl) (fun _ _ ↦ .inr ⟨rfl, hc⟩) (Nat.le_refl _) (fun _ ↦ rfl)
        (fun hp' ↦ ?_)
      rw [filterMap_mid (w := w) (w' := ⟨.wakeR, w.cur⟩) (f := fun w : Wk ↦ w.ph.task?)
        (by simp [hp, WPh.task?]), ← hws]
      exact h.cover hp'
    next hgt =>
      have hc1 := hcnt (.spin spinLimit) rfl
      refine inv_wk (c' := s.counter) (dn := s.done) h hws
        (hwok (.spin spinLimit) rfl fun b hb ↦ by cases hb; exact spinLimit_pos) (fun h ↦ (by simp at h))
        (hown (.spin spinLimit) rfl) (fun _ hz ↦ by omega) (Nat.le_refl _) (fun _ ↦ rfl) (fun hp' ↦ ?_)
      rw [filterMap_mid (w := w) (w' := ⟨.spin spinLimit, w.cur⟩) (f := fun w : Wk ↦ w.ph.task?)
        (by simp [hp, WPh.task?]), ← hws]
      exact h.cover hp'
  next hp =>
    obtain ⟨rfl, rfl⟩ := hn
    by_cases hb : s.d = .blockedR
    · have hp0 : s.d.post = true := by rw [hb]; rfl
      have h1 : Inv n T { s with d := .checkR } :=
        inv_post_g (c' := s.counter) (dn := s.done) h hp0 rfl
          (fun w hw hb' hc ↦ (h.noStale (by rw [hb]; simp) (by rw [hb]; simp) w hw hb' hc).elim)
          (fun h ↦ (by simp at h)) (by rw [pend_d rfl (by rw [hb]; rfl)]; exact h.cover hp0)
          (fun _ ↦ h.drained (by rw [hb]; rfl)) (fun _ h ↦ (by simp at h)) (fun _ h ↦ (by simp at h))
          (fun _ h ↦ (by simp at h)) (fun h ↦ (by simp at h))
      have e : (if s.d = DPh.blockedR then DPh.checkR else s.d) = DPh.checkR := by simp [hb]
      rw [e]
      have hw' : WOk ({ s with d := .checkR } : PS).d.post w := by
        have := hw
        rw [hp0] at this
        exact this
      exact inv_wk_idle h1 hws hw' (by rw [hp]; rfl) rfl rfl (fun h ↦ (by simp at h)) (fun h ↦ (by simp at h))
        (fun b hb ↦ by cases hb; exact spinLimit_pos)
    · have e : (if s.d = DPh.blockedR then DPh.checkR else s.d) = s.d := by simp [hb]
      rw [e]
      exact inv_wk_idle h hws hw (by rw [hp]; rfl) rfl rfl (fun h ↦ (by simp at h)) (fun hd ↦ absurd hd hb)
        (fun b hb ↦ by cases hb; exact spinLimit_pos)

/-- **Every action of every thread keeps the invariant.** -/
theorem inv_step {n T : Nat} {s s' : PS} {i : Tid} (h : Inv n T s) (ha : Act n T s i s') : Inv n T s' := by
  cases i with
  | disp => exact inv_disp h ha
  | wk k => exact inv_worker h ha

end

end X86.Conc.Pool
