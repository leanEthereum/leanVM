module

public import X86.Cfg.TsoRed3

/-!
# The reduction's induction (`reduction3_of_oneStep`)

`TsoReduction3` follows from one step of the simulation (`OneStepSim`): from a TSO state outside the goal, coupled
with `(x, l, y)`, every move reaches the goal or a coupling smaller in the lexicographic measure. The measure: the SC
state `x` by the derivation (an outer induction on `DEventually3` at `x`, carrying every forced descendant of `x`, so
that one TSO move may run several SC steps), the replay's end `y` by `Succ` (accessible since the replay avoids `Q`),
and the total size of the buffers, below a bound past which every buffer is empty.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- The buffers from `N` on are empty. -/
def BufBelow (τ : TState) (N : Nat) : Prop := ∀ i, N ≤ i → τ.buf i = []

/-- The total size of the buffers below `N`. -/
def bufTotal (τ : TState) : Nat → Nat
  | 0 => 0
  | n + 1 => bufTotal τ n + bufSize (τ.buf n)

/-- The goal's predicate on SC states with a ghost. -/
abbrev QG (Q : CState → Prop) : CState × Ghost → Prop := fun x ↦ Q x.1

variable [Host]

/-- **What a TSO move from `τ` must reach**, `τ` coupled with `(x, l, y)` and its buffers below `N`, `mid` the
derivation's next states at `x`: the goal, or a coupling smaller in the lexicographic measure. -/
def Next (O : Oracle) (Q : CState → Prop) (x y : CState × Ghost) (τ : TState) (N : Nat)
    (mid : CState × Ghost → Prop) (τ' : TState) : Prop :=
  TsoGoal3 O Q τ' ∨ ∃ x' l' y', Coupled3 O τ' x' l' y' ∧
    ((x' = x ∧ ((∃ N', BufBelow τ' N') ∧ Succ (dstep3 O) (QG Q) y' y ∨
        y' = y ∧ BufBelow τ' N ∧ bufTotal τ' N < bufTotal τ N)) ∨
      (∃ N', BufBelow τ' N') ∧ (Relation.TransGen (Succ (dstep3 O) (QG Q)) x' x ∨ mid x'))

/-- **One step of the simulation**: from a coupled TSO state outside the goal, every move reaches `Next`. -/
def OneStepSim (O : Oracle) (Q : CState → Prop) : Prop :=
  ∀ x mid, dstep3 O x mid → (∀ m, mid m → DEventually3 O (QG Q) m) →
    ∀ τ l y N, Coupled3 O τ x l y → BufBelow τ N → ¬ TsoGoal3 O Q τ → tstep O τ (Next O Q x y τ N mid)

theorem Replay.nil_eq {O : Oracle} {x y : CState × Ghost} (h : Replay O x [] y) : y = x := by
  cases h
  rfl

/-- `Q` at the SC state is the goal. -/
theorem tsoGoal3_of_q {O : Oracle} {Q : CState → Prop} {τ : TState} {x y : CState × Ghost}
    {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) (hq : Q x.1) : TsoGoal3 O Q τ :=
  ⟨x, l, y, hc, [], l, x, rfl, .nil _, hc.replay, hq⟩

/-- Outside the goal no node of the replay is in `Q`. -/
theorem Coupled3.not_q {O : Oracle} {Q : CState → Prop} {τ : TState} {x y : CState × Ghost}
    {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) (hg : ¬ TsoGoal3 O Q τ) :
    ∀ l1 l2 z, l = l1 ++ l2 → Replay O x l1 z → Replay O z l2 y → ¬ QG Q z :=
  fun l1 l2 z h1 h2 h3 hq ↦ hg ⟨x, l, y, hc, l1, l2, z, h1, h2, h3, hq⟩

/-- Outside the goal the replay's end is the derivation's state or a forced descendant of it. -/
theorem Coupled3.end_desc {O : Oracle} {Q : CState → Prop} {τ : TState} {x y : CState × Ghost}
    {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) (hg : ¬ TsoGoal3 O Q τ) :
    y = x ∨ Relation.TransGen (Succ (dstep3 O) (QG Q)) y x := by
  by_cases hl : l = []
  · subst hl
    exact .inl hc.replay.nil_eq
  · exact .inr (hc.replay.transGen3 (hc.not_q hg) hl)

/-- Outside the goal the replay's end is accessible. -/
theorem Coupled3.acc_end {O : Oracle} {Q : CState → Prop} {τ : TState} {x y : CState × Ghost}
    {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) (hg : ¬ TsoGoal3 O Q τ) (he : DEventually3 O (QG Q) x) :
    Acc (Succ (dstep3 O) (QG Q)) y := by
  rcases hc.end_desc hg with rfl | h
  · exact acc_of_eventually he
  · exact acc_of_eventually (eventually_transGen he h)

/-- The inner induction, at a fixed SC state: the replay's end, then the buffers' size. -/
theorem reduction3_inner {O : Oracle} {Q : CState → Prop} (hstep : OneStepSim O Q) {x : CState × Ghost}
    {mid : CState × Ghost → Prop} (ht : dstep3 O x mid) (hm : ∀ m, mid m → DEventually3 O (QG Q) m)
    (ih : ∀ m, mid m → ∀ x', (x' = m ∨ Relation.TransGen (Succ (dstep3 O) (QG Q)) x' m) → ∀ τ l y N,
      Coupled3 O τ x' l y → BufBelow τ N → TEventually O (TsoGoal3 O Q) τ) :
    ∀ y, Acc (Succ (dstep3 O) (QG Q)) y → ∀ n τ l N, Coupled3 O τ x l y → BufBelow τ N → bufTotal τ N = n →
      TEventually O (TsoGoal3 O Q) τ := by
  intro y hy
  induction hy with
  | intro y _ ihy =>
    intro n
    induction n using Nat.strongRecOn with
    | _ n ihn =>
      intro τ l N hc hb hn
      by_cases hg : TsoGoal3 O Q τ
      · exact .done _ hg
      refine .step τ _ (hstep x mid ht hm τ l y N hc hb hg) fun τ' hn' ↦ ?_
      rcases hn' with hg' | ⟨x', l', y', hc', ⟨rfl, ⟨⟨N', hb'⟩, hs⟩ | ⟨rfl, hb', hlt⟩⟩ | ⟨⟨N', hb'⟩, htg | hmid⟩⟩
      · exact .done _ hg'
      · exact ihy y' hs _ τ' l' N' hc' hb' rfl
      · exact ihn _ (hn ▸ hlt) τ' l' N hc' hb' rfl
      · cases htg with
        | single h => exact ih x' (h.2 mid ht) x' (.inl rfl) τ' l' y' N' hc' hb'
        | tail hrc hsc => exact ih _ (hsc.2 mid ht) x' (.inr hrc) τ' l' y' N' hc' hb'
      · exact ih x' hmid x' (.inl rfl) τ' l' y' N' hc' hb'

/-- The outer induction, on the derivation at the SC state, over its forced descendants. -/
theorem reduction3_outer {O : Oracle} {Q : CState → Prop} (hstep : OneStepSim O Q) {x : CState × Ghost}
    (he : DEventually3 O (QG Q) x) :
    ∀ x', (x' = x ∨ Relation.TransGen (Succ (dstep3 O) (QG Q)) x' x) → ∀ τ l y N,
      Coupled3 O τ x' l y → BufBelow τ N → TEventually O (TsoGoal3 O Q) τ := by
  induction he with
  | done x hq =>
    intro x' hr τ l y N hc _
    rcases hr with rfl | htg
    · exact .done _ (tsoGoal3_of_q hc hq)
    · cases htg with
      | single h => exact (h.1 hq).elim
      | tail _ hsc => exact (hsc.1 hq).elim
  | step x mid ht hm ih =>
    intro x' hr τ l y N hc hb
    rcases hr with rfl | htg
    · by_cases hg : TsoGoal3 O Q τ
      · exact .done _ hg
      exact reduction3_inner hstep ht hm ih y (hc.acc_end hg (.step _ mid ht hm)) _ τ l N hc hb rfl
    · cases htg with
      | single h => exact ih x' (h.2 mid ht) x' (.inl rfl) τ l y N hc hb
      | tail hrc hsc => exact ih _ (hsc.2 mid ht) x' (.inr hrc) τ l y N hc hb

/-- **The reduction from one step of the simulation.** -/
theorem reduction3_of_oneStep {O : Oracle} {Q : CState → Prop} (hstep : OneStepSim O Q) {σ : CState} {g : Ghost}
    (h : DEventually3 O (QG Q) (σ, g)) : TEventually O (TsoGoal3 O Q) σ.toT :=
  reduction3_outer hstep h _ (.inl rfl) σ.toT [] (σ, g) 0 (coupled3_toT O σ g) fun _ _ ↦ rfl

/-- **`TsoReduction3` from the simulation's step**, under the Kraken obligations. -/
theorem tsoReduction3_of_oneStep {O : Oracle}
    (hstep : KrakenFrame → KrakenFrameConv → TsoReduction.KrakenKeeps → KrakenStores → ∀ Q, OneStepSim O Q) :
    TsoReduction3 O :=
  fun hF hC hK hS Q _ _ h ↦ reduction3_of_oneStep (hstep hF hC hK hS Q) h

end

end X86.Conc
