module

public import X86.Cfg.PoolInvW2

/-!
# The pool terminates under every schedule: the measure, and the dispatcher's actions decrease it

Every busy wait of the pool is bounded and then blocks on a futex word, a blocked thread runs again only when woken,
and spurious wake-ups are finitely many, so no fairness is needed: a lexicographic measure `μ = (dM, budget, S)`
decreases at every action of every enabled thread (`pool-proof-plan.md`, section 4).

* `dM`, the dispatcher's coarse phase: it decreases at the actions that make workers runnable or one behind
  (`spawn`, `publish`, `wakeP`).
* `budget`, the spurious wake-ups left: a spurious return spends one; only `spawn`, which lowers `dM`, adds any.
* `S`, the dispatcher's fine rank (`dFine`) plus every worker's (`wRank`): a drain's rank falls with every claim by
  anyone (`3 (n - min counter n)`); the wait on `running` falls with `running` (`spinR`, `checkR`) or is fixed by
  the value it expects (`waitR`); a blocked thread's rank is 0; a worker's `wakeR` pays the dispatcher's resumption
  (`resume`, more than `checkR`'s rank); a worker one behind ranks above its pickup and drain.

`rank_disp`: every action of the dispatcher decreases `μ` (the workers': `PoolLiveW`).
-/

namespace X86.Conc.Pool

open X86.Conc

@[expose] public section

/-- The dispatcher's coarse phase, `T` the thread count. -/
def dM (T : Nat) : DPh → Nat
  | .entry => T + 6
  | .inlineTask => 1
  | .lockAcq => T + 5
  | .spawn k => k + 4
  | .setStarted => 3
  | .publish => 2
  | .wakeCheck => 1
  | .wakeP => 1
  | _ => 0

/-- Indices not yet claimed. -/
def left (n c : Nat) : Nat := n - min c n

/-- More than the dispatcher's rank at `checkR`: what a wake-up of the dispatcher costs. -/
def resume (s : PS) : Nat := 3 * s.ws.length + 3

/-- The dispatcher's fine rank. -/
def dFine (n : Nat) (s : PS) : Nat :=
  match s.d with
  | .wakeCheck => 1
  | .observe => 3 * left n s.counter + 2 + (spinLimit + 3 * s.ws.length + 4)
  | .claim _ => 3 * left n s.counter + 1 + (spinLimit + 3 * s.ws.length + 4)
  | .task _ _ => 3 * left n s.counter + 3 + (spinLimit + 3 * s.ws.length + 4)
  | .spinR b => b + 3 * s.running + 3
  | .checkR => 3 * s.running + 2
  | .waitR q => 3 * q + 1
  | .release => 1
  | _ => 0

/-- A worker's rank, `R` the dispatcher's resumption, `c` the counter. -/
def wRank (n R c : Nat) (w : Wk) : Nat :=
  match w.ph with
  | .boot => if w.cur then spinLimit + 4 else 3 * left n c + spinLimit + R + 11
  | .spin b => if w.cur then b + 3 else 3 * left n c + spinLimit + R + 10
  | .check => if w.cur then 3 else 3 * left n c + spinLimit + R + 9
  | .inc => if w.cur then 2 else 3 * left n c + spinLimit + R + 12
  | .wait => if w.cur then 1 else 3 * left n c + spinLimit + R + 11
  | .blocked => 0
  | .dec => if w.cur then 4 else 3 * left n c + spinLimit + R + 10
  | .pickup => 3 * left n c + spinLimit + R + 8
  | .observe => 3 * left n c + spinLimit + R + 7
  | .claim _ => 3 * left n c + spinLimit + R + 6
  | .task _ _ => 3 * left n c + spinLimit + R + 8
  | .fin => spinLimit + R + 5
  | .wakeR => if w.cur then spinLimit + R + 4 else 3 * left n c + spinLimit + 2 * R + 11

/-- The fine part of the measure. -/
def S (n : Nat) (s : PS) : Nat := dFine n s + (s.ws.map (wRank n (resume s) s.counter)).sum

/-- **The measure.** -/
def μ (n T : Nat) (s : PS) : Nat × Nat × Nat := (dM T s.d, s.budget, S n s)

/-- The lexicographic order. -/
def Lt3 (p q : Nat × Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2.1 < q.2.1 ∨ (p.2.1 = q.2.1 ∧ p.2.2 < q.2.2)))

theorem lt3_wf : WellFounded Lt3 :=
  Subrelation.wf (fun h ↦ Prod.lex_def.2 (h.imp_right fun ⟨e, h'⟩ ↦ ⟨e, Prod.lex_def.2 h'⟩))
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf

/-- **Inevitability from a well-founded measure**: if from every state of `I` outside `Q` the step leads to states of
`I` below it, then from every state of `I` the machine inevitably reaches `Q`. -/
theorem eventually_wf {α : Type} {step : α → (α → Prop) → Prop} {Q I : α → Prop} {r : α → α → Prop}
    (hwf : WellFounded r) (hstep : ∀ s, I s → ¬ Q s → step s fun s' ↦ I s' ∧ r s' s) :
    ∀ s, I s → Eventually step Q s := by
  intro s
  induction s using hwf.induction with
  | _ s ih =>
    intro hs
    by_cases hq : Q s
    · exact .done s hq
    · exact .step s _ (hstep s hs hq) fun s' ⟨hs', hr⟩ ↦ ih s' hr hs'

/-! ## Monotonicity in the counter -/

theorem left_anti {n c c' : Nat} (h : c ≤ c') : left n c' ≤ left n c := by
  unfold left
  omega

theorem wRank_anti {n R c c' : Nat} (w : Wk) (h : c ≤ c') : wRank n R c' w ≤ wRank n R c w := by
  have := left_anti (n := n) h
  unfold wRank
  split <;> (try split) <;> omega

theorem sum_anti {n R c c' : Nat} (h : c ≤ c') (ws : List Wk) :
    (ws.map (wRank n R c')).sum ≤ (ws.map (wRank n R c)).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    have := wRank_anti (n := n) (R := R) w h
    omega

theorem running_le_length (s : PS) : s.running ≤ s.ws.length := List.countP_le_length

/-! ## Progress -/

/-- **No deadlock**: before the dispatcher's return some thread can run. -/
theorem enabled_of_inv {n T : Nat} {s : PS} (h : Inv n T s) (hd : s.d ≠ .done) : ∃ i, Enabled s i := by
  by_cases hb : s.d = .blockedR
  · by_cases hz : s.running = 0
    · obtain ⟨w, hw, hw1, _⟩ := h.dblk hb hz
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hw
      exact ⟨.wk k, w, hk, by rw [hw1]; simp⟩
    · have : 0 < s.ws.countP Wk.owes := Nat.pos_of_ne_zero hz
      obtain ⟨w, hw, ho⟩ := List.countP_pos_iff.1 this
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hw
      refine ⟨.wk k, w, hk, fun hbl ↦ ?_⟩
      have hwk : w.ph.work = false := by rw [hbl]; rfl
      have hc : w.cur = false := by simpa [Wk.owes, hwk] using ho
      rcases h.stale w hw hbl hc with e | e <;> rw [hb] at e <;> cases e
  · exact ⟨.disp, hb, hd⟩

/-! ## The dispatcher's actions -/

theorem lt3_left {p q : Nat × Nat × Nat} (h : p.1 < q.1) : Lt3 p q := .inl h

theorem lt3_mid {p q : Nat × Nat × Nat} (h1 : p.1 = q.1) (h2 : p.2.1 < q.2.1) : Lt3 p q := .inr ⟨h1, .inl h2⟩

theorem lt3_right {p q : Nat × Nat × Nat} (h1 : p.1 = q.1) (hb : p.2.1 = q.2.1) (h2 : p.2.2 < q.2.2) : Lt3 p q :=
  .inr ⟨h1, .inr ⟨hb, h2⟩⟩

/-- An action of the dispatcher that changes only its control point, within `dM`'s phase, its fine rank falling. -/
theorem lt3_d {n T : Nat} {s : PS} {d' : DPh} (hm : dM T d' = dM T s.d)
    (hf : dFine n { s with d := d' } < dFine n s) : Lt3 (μ n T { s with d := d' }) (μ n T s) :=
  lt3_right hm rfl (by show S n _ < S n s; unfold S; exact Nat.add_lt_add_right hf _)

/-- **Every action of the dispatcher decreases the measure.** -/
theorem rank_disp {n T : Nat} {s s' : PS} (h : Inv n T s) (ha : dNext n T s s') : Lt3 (μ n T s') (μ n T s) := by
  have hrw : s.ws.countP Wk.owes ≤ s.ws.length := List.countP_le_length
  unfold dNext at ha
  split at ha
  next hd =>
    subst ha; apply lt3_left
    by_cases hc : T ≤ 1 ∨ n ≤ 1 <;> simp [hc, μ, hd, dM]
  next hd => subst ha; apply lt3_left; simp [μ, hd, dM]
  next hd =>
    obtain ⟨_, rfl⟩ := ha; apply lt3_left
    by_cases hc : s.started = true <;> simp [hc, μ, hd, dM] <;> omega
  next k hd =>
    obtain ⟨_, rfl⟩ := ha; apply lt3_left
    by_cases hk : k = 0
    · simp [hk, μ, hd, dM]
    · simp only [hk, ↓reduceIte, μ, hd, dM]; omega
  next hd => subst ha; apply lt3_left; simp [μ, hd, dM]
  next hd => subst ha; apply lt3_left; simp [μ, hd, dM]
  next hd =>
    subst ha
    by_cases hz : s.sleeping = 0
    · simp only [hz, ↓reduceIte]; apply lt3_left; simp [μ, hd, dM]
    · simp only [hz, ↓reduceIte]; exact lt3_d (by simp [hd, dM]) (by simp [dFine, hd])
  next hd => subst ha; apply lt3_left; simp [μ, hd, dM]
  next hd =>
    rcases ha with ⟨_, rfl⟩ | ⟨_, b, _, rfl⟩
    · exact lt3_d (by simp [hd, dM]) (by simp only [dFine, hd, PS.running]; omega)
    · exact lt3_d (by simp [hd, dM]) (by simp only [dFine, hd]; omega)
  next b hd =>
    subst ha
    have hb := h.claimD b hd
    have hs := sum_anti (n := n) (R := resume s) (Nat.le_add_right s.counter b) s.ws
    simp only [resume] at hs
    by_cases hc : n ≤ s.counter
    · simp only [hc, ↓reduceIte]
      refine lt3_right (by simp [μ, hd, dM]) rfl ?_
      simp only [μ, S, dFine, hd, left, PS.running, resume]
      omega
    · simp only [hc, ↓reduceIte]
      refine lt3_right (by simp [μ, hd, dM]) rfl ?_
      simp only [μ, S, dFine, hd, left, resume]
      omega
  next a e hd =>
    subst ha
    exact lt3_right (by simp [μ, hd, dM]) rfl (by simp only [μ, S, dFine, hd, resume]; omega)
  next b hd =>
    subst ha
    have hb := h.spinR b hd
    by_cases hc : s.running = 0 ∨ b ≤ 1
    · simp only [hc, ↓reduceIte]
      exact lt3_d (by simp [hd, dM]) (by simp only [dFine, hd, PS.running]; omega)
    · simp only [hc, ↓reduceIte]
      have : ¬ b ≤ 1 := fun h ↦ hc (.inr h)
      exact lt3_d (by simp [hd, dM]) (by simp only [dFine, hd, PS.running]; omega)
  next hd =>
    subst ha
    by_cases hc : s.running = 0
    · simp only [hc, ↓reduceIte]
      exact lt3_d (by simp [hd, dM]) (by simp only [dFine, hd, PS.running]; omega)
    · simp only [hc, ↓reduceIte]
      exact lt3_d (by simp [hd, dM]) (by simp only [dFine, hd, PS.running]; omega)
  next r hd =>
    rcases ha with rfl | ⟨hb, rfl⟩
    rotate_left
    · exact lt3_mid (by simp [μ, hd, dM]) (by show s.budget - 1 < s.budget; omega)
    have hr := h.waitR r hd
    by_cases hc : s.running = r
    · simp only [hc, ↓reduceIte]
      exact lt3_d (by simp [hd, dM]) (by simp only [dFine, hd]; omega)
    · simp only [hc, ↓reduceIte]
      have : s.ws.countP Wk.owes < r := Nat.lt_of_le_of_ne hr.1 hc
      exact lt3_d (by simp [hd, dM]) (by simp only [dFine, hd, PS.running]; omega)
  next => exact ha.elim
  next hd =>
    subst ha
    exact lt3_right (by simp [μ, hd, dM]) rfl (by simp only [μ, S, dFine, hd, resume]; omega)
  next => exact ha.elim

end

end X86.Conc.Pool
