module

public import X86.Cfg.TsoRed3

/-!
# The simulation's step, stated (`Next`, `ClosedOut`, `NoQ`)

From a TSO state coupled with `(x, l, y)`, every move reaches a coupling smaller in the lexicographic measure: the SC
state `x` (later in a derivation or a forced descendant of it), the replay's end `y` by `Succ`, and the total size of
the buffers, below a bound past which every buffer is empty. Two goals: `Q` on SC states with a ghost, the one the
measure avoids (no node of the tracked replay is in it, `NoQ`), and `Qd` on SC states, where a re-replay after an
external or locked step may stop (`Next`'s first case). The SC states the coupling starts from are in a set `G` that
steps on outside `Qd` (`ClosedOut`): the derivation's states (`DEventually3`), or an invariant.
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

/-- No node of the replay from `x` to `y` along `l` is in `Q`. -/
def NoQ (O : Oracle) (Q : CState × Ghost → Prop) (x : CState × Ghost) (l : List (Nat × Entry))
    (y : CState × Ghost) : Prop :=
  ∀ l1 l2 z, l = l1 ++ l2 → Replay O x l1 z → Replay O z l2 y → ¬ Q z

theorem NoQ.mono {O : Oracle} {Q Q' : CState × Ghost → Prop} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (h : NoQ O Q x l y) (hQ : ∀ z, Q' z → Q z) : NoQ O Q' x l y :=
  fun l1 l2 z h1 h2 h3 hq ↦ h l1 l2 z h1 h2 h3 (hQ z hq)

/-- No coupling of `τ` from `x` has a node of its replay in `Q`. -/
def NoQX (O : Oracle) (Q : CState × Ghost → Prop) (τ : TState) (x : CState × Ghost) : Prop :=
  ∀ l y, Coupled3 O τ x l y → NoQ O Q x l y

theorem Coupled3.noQ {O : Oracle} {Q : CState × Ghost → Prop} {τ : TState} {x y : CState × Ghost}
    {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) (hg : NoQX O Q τ x) : NoQ O Q x l y :=
  hg l y hc

/-- `x` takes a step of the disciplined machine into `G`. -/
def StepsIn (O : Oracle) (G : CState × Ghost → Prop) (x : CState × Ghost) : Prop :=
  ∃ mid, dstep3 O x mid ∧ ∀ m, mid m → G m

/-- **`G` steps on outside `Q`**: each state of `G` outside `Q` takes a step into `G`. The states from which every
schedule reaches `Q` are such a set (`closedOut_eventually`), an invariant with `Q` empty another. -/
def ClosedOut (O : Oracle) (Q G : CState × Ghost → Prop) : Prop := ∀ x, G x → ¬ Q x → StepsIn O G x

theorem closedOut_eventually (O : Oracle) (Q : CState × Ghost → Prop) : ClosedOut O Q (DEventually3 O Q) :=
  fun _ he hq ↦ by
    cases he with
    | done _ h => exact absurd h hq
    | step _ mid ht hm => exact ⟨mid, ht, hm⟩

/-- A forced descendant (outside `Q`) of a state stepping into `G` is in `G`. -/
theorem StepsIn.transGen {O : Oracle} {Q Q' G : CState × Ghost → Prop} (hG : ClosedOut O Q' G)
    (hQ : ∀ z, Q' z → Q z) {x y : CState × Ghost} (hx : StepsIn O G x)
    (h : Relation.TransGen (Succ (dstep3 O) Q) y x) : G y := by
  induction h with
  | single h =>
    obtain ⟨mid, ht, hm⟩ := hx
    exact hm _ (h.2 mid ht)
  | @tail b _ h1 hs ih =>
    obtain ⟨mid, ht, hm⟩ := hx
    have hnq : ¬ Q b := by
      cases h1 with
      | single h => exact h.1
      | tail _ h => exact h.1
    exact ih (hG _ (hm _ (hs.2 mid ht)) fun h ↦ hnq (hQ _ h))

/-- **What a TSO move from `τ` must reach**, `τ` coupled with `(x, l, y)` and its buffers below `N`, `mid` the
next states at `x`: a coupling whose replay passes through `Qd`, or a coupling smaller in the lexicographic
measure. -/
def Next (O : Oracle) (Q : CState × Ghost → Prop) (Qd : CState → Prop) (x y : CState × Ghost) (τ : TState) (N : Nat)
    (mid : CState × Ghost → Prop) (τ' : TState) : Prop :=
  TsoGoal3 O Qd τ' ∨ ∃ x' l' y', Coupled3 O τ' x' l' y' ∧
    ((x' = x ∧ ((∃ N', BufBelow τ' N') ∧ Succ (dstep3 O) Q y' y ∨
        y' = y ∧ BufBelow τ' N ∧ bufTotal τ' N < bufTotal τ N)) ∨
      (∃ N', BufBelow τ' N') ∧ (Relation.TransGen (Succ (dstep3 O) Q) x' x ∨ mid x'))

theorem Replay.nil_eq {O : Oracle} {x y : CState × Ghost} (h : Replay O x [] y) : y = x := by
  cases h
  rfl

/-- `Q` at the SC state is the goal. -/
theorem tsoGoal3_of_q {O : Oracle} {Q : CState → Prop} {τ : TState} {x y : CState × Ghost}
    {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) (hq : Q x.1) : TsoGoal3 O Q τ :=
  ⟨x, l, y, hc, [], l, x, rfl, .nil _, hc.replay, hq⟩

/-- Outside the goal no node of a coupling's replay is in `Q`. -/
theorem noQX_of_not {O : Oracle} {Q : CState → Prop} {τ : TState} (hg : ¬ TsoGoal3 O Q τ) (x : CState × Ghost) :
    NoQX O (QG Q) τ x :=
  fun l y hc l1 l2 z h1 h2 h3 hq ↦ hg ⟨x, l, y, hc, l1, l2, z, h1, h2, h3, hq⟩

/-- Outside `Q` the replay's end is its start or a forced descendant of it. -/
theorem Coupled3.end_desc {O : Oracle} {Q : CState × Ghost → Prop} {τ : TState} {x y : CState × Ghost}
    {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) (hg : NoQ O Q x l y) :
    y = x ∨ Relation.TransGen (Succ (dstep3 O) Q) y x := by
  by_cases hl : l = []
  · subst hl
    exact .inl hc.replay.nil_eq
  · exact .inr (hc.replay.transGen3 hg hl)

/-- Outside `Q` the replay's end is accessible. -/
theorem Coupled3.acc_end {O : Oracle} {Q : CState × Ghost → Prop} {τ : TState} {x y : CState × Ghost}
    {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) (hg : NoQ O Q x l y) (he : DEventually3 O Q x) :
    Acc (Succ (dstep3 O) Q) y := by
  rcases hc.end_desc hg with rfl | h
  · exact acc_of_eventually he
  · exact acc_of_eventually (eventually_transGen he h)

end

end X86.Conc
