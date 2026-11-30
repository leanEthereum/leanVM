module

public import X86.Cfg.PoolInvD2

/-!
# The workers' actions keep the pool's invariant

`inv_wk`: a worker's action keeps `Inv` when its new state is allowed, it does not start owing a `fin`, the counter
only grows and the tiling is kept; `inv_wk_idle` for the actions between idle control points; `inv_worker` for every
action of a worker (`wakeR` wakes the dispatcher blocked on `running`), and `inv_step` for every thread.
-/

namespace X86.Conc.Pool

open X86.Conc

@[expose] public section

theorem mem_mid {l₁ l₂ : List Wk} {w w' x : Wk} (hx : x ∈ l₁ ++ w' :: l₂) : x = w' ∨ x ∈ l₁ ++ w :: l₂ := by
  rcases List.mem_append.1 hx with hx | hx
  · exact .inr (List.mem_append_left _ hx)
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl rfl
    · exact .inr (List.mem_append_right _ (List.mem_cons_of_mem _ hx))

theorem countP_mid_eq {l₁ l₂ : List Wk} {w w' : Wk} {p : Wk → Bool} (he : p w' = p w) :
    (l₁ ++ w' :: l₂).countP p = (l₁ ++ w :: l₂).countP p := by
  simp [List.countP_append, List.countP_cons, he]

theorem filterMap_mid {l₁ l₂ : List Wk} {w w' : Wk} {f : Wk → Option (Nat × Nat)} (he : f w' = f w) :
    (l₁ ++ w' :: l₂).filterMap f = (l₁ ++ w :: l₂).filterMap f := by
  simp [List.filterMap_append, List.filterMap_cons, he]

/-- **A worker's action keeps the invariant** under these obligations. -/
theorem inv_wk {n T : Nat} {s : PS} {l₁ l₂ : List Wk} {w w' : Wk} {c' : Nat} {dn : List (Nat × Nat)}
    (h : Inv n T s) (hws : s.ws = l₁ ++ w :: l₂) (hwok : WOk s.d.post w')
    (hstale : w'.ph = .blocked → w'.cur = false → s.d = .wakeCheck ∨ s.d = .wakeP)
    (hown : w'.owes = true → w.owes = true)
    (hdblk : s.d = .blockedR → (l₁ ++ w' :: l₂).countP Wk.owes = 0 →
      (s.running = 0 ∧ w.ph ≠ .wakeR) ∨ (w'.ph = .wakeR ∧ w'.cur = true))
    (hc : s.counter ≤ c') (hpre : s.d.post = false → dn = s.done)
    (hcov : s.d.post = true →
      Tiling (min c' n) (dn ++ (s.d.task?.toList ++ (l₁ ++ w' :: l₂).filterMap fun w ↦ w.ph.task?))) :
    Inv n T { s with counter := c', done := dn, ws := l₁ ++ w' :: l₂ } := by
  have hlen : (l₁ ++ w' :: l₂).length = s.ws.length := by rw [hws]; simp
  have hrun : (l₁ ++ w' :: l₂).countP Wk.owes ≤ s.running := by
    unfold PS.running
    rw [hws]
    simp only [List.countP_append, List.countP_cons]
    have := hown
    cases h1 : w'.owes <;> cases h2 : w.owes <;> simp [h1, h2] at this ⊢
  exact {
    lock := h.lock
    wok := fun x hx ↦ (mem_mid hx).elim (fun e ↦ e ▸ hwok) fun hx ↦ h.wok x (hws ▸ hx)
    job := h.job
    stale := fun x hx hb hc ↦ (mem_mid hx).elim (fun e ↦ by subst e; exact hstale hb hc)
      fun hx ↦ h.stale x (hws ▸ hx) hb hc
    dblk := fun hd hz ↦ by
      rcases hdblk hd hz with ⟨h0, hne⟩ | ⟨hw1, hw2⟩
      · obtain ⟨x, hx, hx1, hx2⟩ := h.dblk hd h0
        rw [hws] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact ⟨x, List.mem_append_left _ hx, hx1, hx2⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact absurd hx1 hne
          · exact ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), hx1, hx2⟩
      · exact ⟨w', List.mem_append_right _ List.mem_cons_self, hw1, hw2⟩
    lockT := h.lockT
    spawn := fun k hk ↦ by obtain ⟨a, b⟩ := h.spawn k hk; exact ⟨a, by rw [hlen]; exact b⟩
    setSt := fun hk ↦ by obtain ⟨a, b⟩ := h.setSt hk; exact ⟨a, by rw [hlen]; exact b⟩
    stPost := h.stPost
    started := fun hs ↦ by rw [hlen]; exact h.started hs
    fresh := fun hs hl ↦ by have := h.fresh hs hl; rw [hws] at this; simp at this
    pre := fun hp hne ↦ by rw [hpre hp]; exact h.pre hp hne
    cover := hcov
    drained := fun hd ↦ Nat.le_trans (h.drained hd) hc
    waitR := fun r hr ↦ ⟨Nat.le_trans hrun (h.waitR r hr).1, (h.waitR r hr).2⟩
    spinR := h.spinR
    claimD := h.claimD
    rel := fun hr ↦ Nat.le_zero.1 (h.rel hr ▸ hrun)
    fin := fun hd ↦ by rw [hpre (by rw [hd]; rfl)]; exact h.fin hd }

theorem owes_eq_of_idle {w w' : Wk} (hi : w.ph.idle = true) (hi' : w'.ph.idle = true) (hcur : w'.cur = w.cur) :
    w'.owes = w.owes := by
  unfold Wk.owes
  rw [WPh.work_false_of_idle hi, WPh.work_false_of_idle hi', hcur]

/-- **An action between idle control points.** -/
theorem inv_wk_idle {n T : Nat} {s : PS} {l₁ l₂ : List Wk} {w w' : Wk} (h : Inv n T s)
    (hws : s.ws = l₁ ++ w :: l₂) (hw : WOk s.d.post w) (hi : w.ph.idle = true) (hi' : w'.ph.idle = true)
    (hcur : w'.cur = w.cur) (hb : w'.ph = .blocked → w'.cur = true) (hr : s.d = .blockedR → w.ph ≠ .wakeR)
    (hsp : ∀ b, w'.ph = .spin b → 1 ≤ b) : Inv n T { s with ws := l₁ ++ w' :: l₂ } := by
  have ho := owes_eq_of_idle hi hi' hcur
  have hwok : WOk s.d.post w' := by
    refine ⟨?_, hsp, fun b hc ↦ by rw [hc] at hi'; simp [WPh.idle] at hi'⟩
    rcases hw.cls with ⟨hc, _⟩ | ⟨hp, hc, _⟩
    · exact .inl ⟨hcur ▸ hc, .inl hi'⟩
    · exact .inr ⟨hp, hcur ▸ hc, .inl hi'⟩
  refine inv_wk (c' := s.counter) (dn := s.done) h hws hwok (fun hb' hc' ↦ by rw [hb hb'] at hc'; cases hc')
    (fun h1 ↦ ho ▸ h1) (fun hd hz ↦ .inl ⟨?_, hr hd⟩) (Nat.le_refl _) (fun _ ↦ rfl) (fun hp ↦ ?_)
  · unfold PS.running
    rw [hws, ← countP_mid_eq ho]
    exact hz
  · have e : (fun w : Wk ↦ w.ph.task?) w' = (fun w : Wk ↦ w.ph.task?) w := by
      simp only [WPh.task?_none_of_idle hi', WPh.task?_none_of_idle hi]
    rw [filterMap_mid e, ← hws]
    exact h.cover hp

theorem WOk.post_of_not_cur {po : Bool} {w : Wk} (h : WOk po w) (hc : w.cur = false) : po = true := by
  rcases h.cls with ⟨hc', _⟩ | ⟨hp, _⟩
  · rw [hc] at hc'
    cases hc'
  · exact hp

theorem WOk.of_work {po : Bool} {w : Wk} (h : WOk po w) (hw : w.ph.work = true) : po = true ∧ w.cur = true := by
  rcases h.cls with ⟨hc, hi | ⟨hp, _⟩⟩ | ⟨_, _, hi | hi⟩
  · rw [WPh.work_false_of_idle hi] at hw
    cases hw
  · exact ⟨hp, hc⟩
  · rw [WPh.work_false_of_idle hi] at hw
    cases hw
  · rw [hi] at hw
    cases hw

end

end X86.Conc.Pool
