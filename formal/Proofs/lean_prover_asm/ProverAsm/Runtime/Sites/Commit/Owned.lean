module

public import ProverAsm.Runtime.Sites.Common

/-!
# Tasks that own their slots

The schema of the commitment's dispatch sites whose tasks read what they write
(`ProverAsm/Runtime/Sites-A-sites-c2c5.md`): the NTT's passes rewrite their own rows from their own
rows, so a task's new value at a slot depends on more than the slot's old value, which
`mapRange` does not cover.

Slot `p` belongs to task `own p`, or to no task (`none`). Task `t` sets each of its slots `p` to
`G v p`, the new state `G v` read at `p` (`ownEff`). If `G` at a slot reads only the slots of the
slot's own task and the slots no task owns (`Reads`), tasks commute, and every tiling of `n` tasks
in every order sets each slot that a task below `n` owns to `G v` and leaves the others
(`owned_deterministic`). `Reads` usually comes from a finer key, a function of which the owner is
(`ReadsKey`, `ReadsKey.reads`): the NTT's layers keep a row's block and its residue.
-/

namespace ProverAsm.Runtime

@[expose] public section

variable {β : Type}

/-- Task `t` sets each slot `p` it owns to `G v p`. -/
def ownEff (own : Nat → Option Nat) (G : (Nat → β) → Nat → β) (t : Nat) (v : Nat → β) : Nat → β :=
  fun p ↦ if own p = some t then G v p else v p

/-- `G` at a slot `p` that a task owns reads only the slots of `p`'s task and the slots no task
owns. -/
def Reads (own : Nat → Option Nat) (G : (Nat → β) → Nat → β) : Prop :=
  ∀ v v' p, own p ≠ none → (∀ q, own q = own p ∨ own q = none → v q = v' q) → G v p = G v' p

theorem Reads.const (own : Nat → Option Nat) (R : Nat → β) : Reads own fun _ ↦ R :=
  fun _ _ _ _ _ ↦ rfl

/-- `G` at slot `p` reads only the slots of `p`'s key. -/
def ReadsKey {κ : Type} (key : Nat → κ) (G : (Nat → β) → Nat → β) : Prop :=
  ∀ v v' p, (∀ q, key q = key p → v q = v' q) → G v p = G v' p

theorem ReadsKey.id {κ : Type} (key : Nat → κ) : ReadsKey key (fun v : Nat → β ↦ v) :=
  fun _ _ p h ↦ h p rfl

theorem ReadsKey.const {κ : Type} (key : Nat → κ) (R : Nat → β) : ReadsKey key fun _ ↦ R :=
  fun _ _ _ _ ↦ rfl

theorem ReadsKey.comp {κ : Type} {key : Nat → κ} {G₁ G₂ : (Nat → β) → Nat → β}
    (h₁ : ReadsKey key G₁) (h₂ : ReadsKey key G₂) : ReadsKey key fun v ↦ G₂ (G₁ v) :=
  fun _ _ p h ↦ h₂ _ _ p fun q hq ↦ h₁ _ _ q fun q' hq' ↦ h q' (hq'.trans hq)

/-- A key that determines the owner gives `Reads`. -/
theorem ReadsKey.reads {κ : Type} {key : Nat → κ} {G : (Nat → β) → Nat → β} (h : ReadsKey key G)
    {own : Nat → Option Nat} (hk : ∀ p q, key q = key p → own q = own p) : Reads own G :=
  fun v v' p _ hv ↦ h v v' p fun q hq ↦ hv q (.inl (hk p q hq))

/-- `G₂` after `G₁`, `G₂` reading only a key that determines the owner. -/
theorem ReadsKey.comp_reads {κ : Type} {key : Nat → κ} {G₁ G₂ : (Nat → β) → Nat → β}
    (h₂ : ReadsKey key G₂) {own : Nat → Option Nat} (hk : ∀ p q, key q = key p → own q = own p)
    (h₁ : Reads own G₁) : Reads own fun v ↦ G₂ (G₁ v) := by
  intro v v' p hp h
  refine h₂ _ _ p fun q hq ↦ ?_
  have e := hk p q hq
  exact h₁ _ _ q (e ▸ hp) fun q' hq' ↦ h q' (e ▸ hq')

/-- Tasks that own different slots commute, when `G` reads only its task's slots and unowned ones. -/
theorem ownEff_comm {own : Nat → Option Nat} {G : (Nat → β) → Nat → β} (hG : Reads own G)
    {t t' : Nat} (hne : t ≠ t') (v : Nat → β) :
    ownEff own G t (ownEff own G t' v) = ownEff own G t' (ownEff own G t v) := by
  -- The other task's writes are invisible to `G` at a slot of this one.
  have hkeep : ∀ {a b p : Nat}, a ≠ b → own p = some a → G (ownEff own G b v) p = G v p := by
    intro a b p hab hp
    refine hG _ _ p (by rw [hp]; exact Option.some_ne_none a) fun q hq ↦ ite_eq_right fun hq' ↦ ?_
    rcases hq with hq | hq
    · rw [hq, hp] at hq'; exact hab (Option.some.inj hq')
    · rw [hq] at hq'; cases hq'
  funext p
  show (if own p = some t then G (ownEff own G t' v) p else ownEff own G t' v p) =
    (if own p = some t' then G (ownEff own G t v) p else ownEff own G t v p)
  by_cases h : own p = some t
  · have h' : ¬ own p = some t' := fun h' ↦ hne (Option.some.inj (h.symm.trans h'))
    rw [ite_eq_left h, ite_eq_right h', hkeep hne h]
    exact (ite_eq_left h).symm
  · by_cases h' : own p = some t'
    · rw [ite_eq_right h, ite_eq_left h', hkeep (Ne.symm hne) h']
      exact ite_eq_left h'
    · rw [ite_eq_right h, ite_eq_right h']
      exact (ite_eq_right h').trans (ite_eq_right h).symm

theorem owned_prefix {own : Nat → Option Nat} {G : (Nat → β) → Nat → β} (hG : Reads own G) :
    ∀ (k : Nat) (v : Nat → β), (List.range k).foldl (fun d i ↦ ownEff own G i d) v =
      fun p ↦ if (own p).any (fun t ↦ decide (t < k)) then G v p else v p
  | 0, v => by
    funext p
    cases own p <;> simp
  | k + 1, v => by
    rw [List.range_succ, List.foldl_append, owned_prefix hG k v, List.foldl_cons, List.foldl_nil]
    funext p
    show (if own p = some k then G _ p else _) = _
    by_cases h : own p = some k
    · have hany : (own p).any (fun t ↦ decide (t < k + 1)) = true := by rw [h]; simp
      rw [ite_eq_left h, ite_eq_left hany]
      refine hG _ _ p (by rw [h]; exact Option.some_ne_none k) fun q hq ↦ ?_
      have hq' : (own q).any (fun t ↦ decide (t < k)) = false := by
        rcases hq with hq | hq <;> rw [hq] <;> simp [h]
      simp [hq']
    · have hany : (own p).any (fun t ↦ decide (t < k + 1)) = (own p).any (fun t ↦ decide (t < k)) := by
        cases hp : own p with
        | none => rfl
        | some t =>
          have : t ≠ k := fun e ↦ h (hp.trans (congrArg some e))
          simp only [Option.any_some, decide_eq_decide]
          omega
      rw [ite_eq_right h, hany]

/-- **Tasks that own their slots are deterministic**: if `G` at a slot reads only the slot's task's
slots and unowned ones, every tiling of the `n` tasks among `T` workers, in every order that keeps
each worker's claims in order, sets each slot that a task below `n` owns to `G v` and leaves the
others. -/
theorem owned_deterministic {own : Nat → Option Nat} {G : (Nat → β) → Nat → β} (hG : Reads own G)
    {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → β) :
    runClaims (loopEff (ownEff own G)) π v =
      fun p ↦ if (own p).any (fun t ↦ decide (t < n)) then G v p else v p := by
  rw [forEach_deterministic _ (fun _ _ hij d ↦ ownEff_comm hG hij d) ht hr, owned_prefix hG]

end

end ProverAsm.Runtime
