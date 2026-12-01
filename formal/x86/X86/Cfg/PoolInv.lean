module

public import X86.Cfg.PoolProto

/-!
# The pool's invariant, and the dispatcher's actions keep it

`Inv n T s` (`pool-proof-plan.md`, section 3), over the protocol of `PoolProto`:

* the lock is held exactly from `lockAcq` to `release` (one dispatcher, the main thread);
* each worker (`WOk`): before `publish` and after `release`, current (`seen = published`) and idle; in between,
  current and idle or in its drain, or one behind and idle or at `pickup`; so `running` (`PS.running`, the workers
  that owe a `fin`) is 0 outside a dispatch;
* no lost wake-up: a worker one behind is blocked only while the dispatcher is at `wakeCheck` or `wakeP` (`stale`),
  and the dispatcher is blocked with `running = 0` only while a current worker is at `wakeR` (`dblk`);
* the workers: `T - 1` of them once started, none before, `k` left to spawn at `spawn k`;
* the claimed ranges, done or pending, tile `0..min(counter, n)` (`cover`); past the dispatcher's drain
  `n <= counter`; at `done` the ranges done tile `0..n` (`fin`).

It does not read the spurious-wake-up budget (`inv_budget`).

`inv_disp`: every action of the dispatcher keeps it (the workers' actions: `PoolInvW`).
-/

namespace X86.Conc.Pool

open X86.Conc

@[expose] public section

/-- **A worker's state is one the protocol allows**, `po` whether the dispatcher is between `publish` and
`release`. -/
structure WOk (po : Bool) (w : Wk) : Prop where
  cls : (w.cur = true ∧ (w.ph.idle = true ∨ (po = true ∧ w.ph.work = true))) ∨
    (po = true ∧ w.cur = false ∧ (w.ph.idle = true ∨ w.ph = .pickup))
  spin : ∀ b, w.ph = .spin b → 1 ≤ b
  claim : ∀ b, w.ph = .claim b → 1 ≤ b

/-- **The pool's invariant** for `n` tasks on `T` threads. -/
structure Inv (n T : Nat) (s : PS) : Prop where
  lock : s.lock = if s.d.locked then 1 else 0
  wok : ∀ w ∈ s.ws, WOk s.d.post w
  job : s.d.post = true → s.jobCur = true
  stale : ∀ w ∈ s.ws, w.ph = .blocked → w.cur = false → s.d = .wakeCheck ∨ s.d = .wakeP
  dblk : s.d = .blockedR → s.running = 0 → ∃ w ∈ s.ws, w.ph = .wakeR ∧ w.cur = true
  lockT : s.d = .lockAcq → 2 ≤ T
  spawn : ∀ k, s.d = .spawn k → s.started = false ∧ s.ws.length + k + 1 = T
  setSt : s.d = .setStarted → s.started = false ∧ s.ws.length + 1 = T
  stPost : s.d = .publish ∨ s.d.post = true → s.started = true
  started : s.started = true → s.ws.length + 1 = T
  fresh : s.started = false → s.d.locked = false → s.ws = []
  pre : s.d.post = false → s.d ≠ .done → s.done = []
  cover : s.d.post = true → Tiling (min s.counter n) (s.done ++ pend s)
  drained : s.d.drained = true → n ≤ s.counter
  waitR : ∀ r, s.d = .waitR r → s.running ≤ r ∧ 0 < r ∧ r < T
  spinR : ∀ b, s.d = .spinR b → 1 ≤ b
  claimD : ∀ b, s.d = .claim b → 1 ≤ b
  rel : s.d = .release → s.running = 0
  fin : s.d = .done → Tiling n s.done

/-- **Between dispatches**: the invariant at the dispatcher's entry, nothing done yet. -/
def Idle (n T : Nat) (s : PS) : Prop := s.d = .entry ∧ Inv n T s

/-- The invariant does not read the spurious-wake-up budget. -/
theorem inv_budget {n T b : Nat} {s : PS} (h : Inv n T s) : Inv n T { s with budget := b } :=
  ⟨h.lock, h.wok, h.job, h.stale, h.dblk, h.lockT, h.spawn, h.setSt, h.stPost, h.started, h.fresh, h.pre, h.cover,
    h.drained, h.waitR, h.spinR, h.claimD, h.rel, h.fin⟩

/-! ## Tilings -/

theorem tiling_perm {m : Nat} {a b : List (Nat × Nat)} (h : a.Perm b) : Tiling m a ↔ Tiling m b := by
  unfold Tiling
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun t ht ↦ h1 t (h.mem_iff.2 ht), fun i hi ↦ by rw [← h.countP_eq]; exact h2 i hi⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun t ht ↦ h1 t (h.mem_iff.1 ht), fun i hi ↦ by rw [h.countP_eq]; exact h2 i hi⟩

theorem tiling_nil (n : Nat) : Tiling (min 0 n) [] :=
  ⟨fun _ h ↦ (by cases h), fun i hi ↦ (by omega)⟩

/-- A claim at `c < n` of `b >= 1` indices extends the tiling by its range. -/
theorem tiling_claim {c b n : Nat} {L : List (Nat × Nat)} (hb : 1 ≤ b) (hc : c < n) (h : Tiling (min c n) L) :
    Tiling (min (c + b) n) (L ++ [(c, min (c + b) n)]) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun t ht ↦ ?_, fun i hi ↦ ?_⟩
  · rcases List.mem_append.1 ht with ht | ht
    · have := h1 t ht
      omega
    · rw [List.mem_singleton.1 ht]
      omega
  · rw [List.countP_append]
    by_cases hic : i < c
    · rw [h2 i (by omega), List.countP_cons_of_neg (by simp <;> omega), List.countP_nil]
    · have h0 : L.countP (fun t ↦ decide (t.1 ≤ i ∧ i < t.2)) = 0 := by
        rw [List.countP_eq_zero]
        intro t ht
        have := h1 t ht
        simp only [decide_eq_true_eq]
        omega
      rw [h0, List.countP_cons_of_pos (by simp <;> omega), List.countP_nil]

/-- A claim at `c >= n` changes no tiling. -/
theorem tiling_claim_ge {c b n : Nat} {L : List (Nat × Nat)} (hc : n ≤ c) (h : Tiling (min c n) L) :
    Tiling (min (c + b) n) L := by
  have e1 : min c n = n := by omega
  have e2 : min (c + b) n = n := by omega
  rw [e2]
  rw [e1] at h
  exact h

/-- Past the drain, with nothing pending, the ranges done tile `0..n`. -/
theorem tiling_final {c n : Nat} {L : List (Nat × Nat)} (hc : n ≤ c) (h : Tiling (min c n) L) : Tiling n L := by
  have e1 : min c n = n := by omega
  rw [e1] at h
  exact h

/-! ## Counting workers -/

theorem running_eq_zero {s : PS} (h : s.running = 0) : ∀ w ∈ s.ws, w.owes = false := by
  intro w hw
  unfold PS.running at h
  rw [List.countP_eq_zero] at h
  simpa using h w hw

theorem owes_false {w : Wk} (h : w.owes = false) : w.cur = true ∧ w.ph.work = false := by
  unfold Wk.owes at h
  cases hc : w.cur <;> cases hw : w.ph.work <;> simp_all

theorem idle_of_post_false {w : Wk} (h : WOk false w) : w.cur = true ∧ w.ph.idle = true := by
  rcases h.cls with ⟨hc, hi | ⟨hf, _⟩⟩ | ⟨hf, _⟩
  · exact ⟨hc, hi⟩
  · cases hf
  · cases hf

theorem WPh.task?_none_of_idle {p : WPh} (h : p.idle = true) : p.task? = none := by
  cases p <;> simp_all [WPh.idle, WPh.task?]

theorem WPh.task?_none_of_work {p : WPh} (h : p.work = false) : p.task? = none := by
  cases p <;> simp_all [WPh.work, WPh.task?]

theorem WPh.work_false_of_idle {p : WPh} (h : p.idle = true) : p.work = false := by
  cases p <;> simp_all [WPh.idle, WPh.work]

theorem WPh.sleep_of_blocked {p : WPh} (h : p = .blocked) : p.sleep = true := by
  subst h
  rfl

/-- A worker that owes nothing is current and idle, whatever the phase. -/
theorem wok_owes {po : Bool} {w : Wk} (h : WOk po w) (ho : w.owes = false) : WOk false w := by
  obtain ⟨hc, hw⟩ := owes_false ho
  refine ⟨.inl ⟨hc, ?_⟩, h.spin, h.claim⟩
  rcases h.cls with ⟨_, hi | ⟨_, hw'⟩⟩ | ⟨_, hc', _⟩
  · exact .inl hi
  · rw [hw] at hw'
    cases hw'
  · rw [hc] at hc'
    cases hc'

/-- A worker current and idle is allowed whatever the phase of the dispatcher. -/
theorem wok_idle {po : Bool} {w : Wk} (h : WOk false w) : WOk po w := by
  obtain ⟨hc, hi⟩ := idle_of_post_false h
  exact ⟨.inl ⟨hc, .inl hi⟩, h.spin, h.claim⟩

theorem pend_ws_nil {ws : List Wk} (h : ∀ w ∈ ws, w.ph.task? = none) : ws.filterMap (fun w ↦ w.ph.task?) = [] := by
  rw [List.filterMap_eq_nil_iff]
  exact h

end

end X86.Conc.Pool
