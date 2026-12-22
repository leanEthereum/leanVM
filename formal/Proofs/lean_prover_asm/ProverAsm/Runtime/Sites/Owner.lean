module

public import ProverAsm.Runtime.Order

/-!
# Slots with one owner

The schema for tasks whose slots are scattered rather than a range of one buffer: task `t` updates
in place the slots `j` it owns (`mapOwn`, `own t j`), and different tasks own different slots
(`OwnDisjoint`). Every tiling and order of the tasks below `n` then updates each slot that one of
them owns (`mapOwn_deterministic`).

A site either proves that its ownership is disjoint (`Sites/Bus.lean`: `vertical::fold`'s groups
and `build_leaves`' blocks), or gives each slot its owner, `owner j = some t`, which makes the
ownership disjoint by construction (`ownerOf`, `ownerOf_deterministic`; `Sites/Whir.lean`'s
transposes).
-/

namespace ProverAsm.Runtime

@[expose] public section

variable {ι β : Type}

/-- A task that updates each slot `j` it owns by `g j`, in place. -/
def mapOwn (own : Nat → ι → Bool) (g : ι → β → β) (t : Nat) (v : ι → β) : ι → β :=
  fun j ↦ if own t j then g j (v j) else v j

/-- Different tasks own different slots. -/
def OwnDisjoint (own : Nat → ι → Bool) : Prop :=
  ∀ t t', t ≠ t' → ∀ j, own t j = true → own t' j = true → False

theorem mapOwn_comm {own : Nat → ι → Bool} (g : ι → β → β) (hd : OwnDisjoint own) :
    ∀ t t', t ≠ t' → ∀ v, mapOwn own g t (mapOwn own g t' v) =
      mapOwn own g t' (mapOwn own g t v) := by
  intro t t' htt v
  funext j
  simp only [mapOwn]
  by_cases h : own t j = true <;> by_cases h' : own t' j = true
  · exact (hd t t' htt j h h').elim
  · simp [h, h']
  · simp [h, h']
  · simp [h, h']

theorem mapOwn_prefix {own : Nat → ι → Bool} (g : ι → β → β) (hd : OwnDisjoint own) :
    ∀ (n : Nat) (v : ι → β),
      (List.range n).foldl (fun d t ↦ mapOwn own g t d) v =
        fun j ↦ if ∃ t, t < n ∧ own t j = true then g j (v j) else v j
  | 0, v => by funext j; simp
  | n + 1, v => by
    rw [List.range_succ, List.foldl_append, mapOwn_prefix g hd n v, List.foldl_cons,
      List.foldl_nil]
    funext j
    simp only [mapOwn]
    by_cases h : own n j = true
    · have hn : ¬ ∃ t, t < n ∧ own t j = true := fun ⟨t, ht, h'⟩ ↦
        hd n t (by omega) j h h'
      rw [ite_eq_left h, ite_eq_right hn, ite_eq_left ⟨n, by omega, h⟩]
    · have he : (∃ t, t < n + 1 ∧ own t j = true) ↔ ∃ t, t < n ∧ own t j = true :=
        ⟨fun ⟨t, ht, h'⟩ ↦ ⟨t, by
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
          · exact ht
          · exact absurd h' h, h'⟩,
          fun ⟨t, ht, h'⟩ ↦ ⟨t, by omega, h'⟩⟩
      rw [ite_eq_right h]
      by_cases h' : ∃ t, t < n ∧ own t j = true
      · rw [ite_eq_left h', ite_eq_left (he.mpr h')]
      · rw [ite_eq_right h', ite_eq_right (fun h'' ↦ h' (he.mp h''))]

/-- **Tasks that own disjoint slots are deterministic**: every tiling of the `n` tasks among `T`
workers, in every order that keeps each worker's claims in order, updates each slot that a task
below `n` owns by `g`, and leaves the others. -/
theorem mapOwn_deterministic {own : Nat → ι → Bool} (g : ι → β → β) (hd : OwnDisjoint own)
    {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : ι → β) :
    runClaims (loopEff (mapOwn own g)) π v =
      fun j ↦ if ∃ t, t < n ∧ own t j = true then g j (v j) else v j := by
  rw [forEach_deterministic _ (mapOwn_comm g hd) ht hr, mapOwn_prefix g hd]

/-! ## One owner per slot -/

/-- The ownership of an owner function: slot `j` belongs to task `t` when `owner j = some t`, to no
task when it is `none`. -/
def ownerOf (owner : ι → Option Nat) (t : Nat) (j : ι) : Bool := owner j == some t

theorem ownerOf_disjoint (owner : ι → Option Nat) : OwnDisjoint (ownerOf owner) := by
  intro t t' htt j h h'
  simp only [ownerOf, beq_iff_eq] at h h'
  exact htt (Option.some.inj (h.symm.trans h'))

/-- **Tasks that update the slots an owner function gives them are deterministic**: every tiling
of the `n` tasks updates each slot whose owner is below `n` by `g`, and leaves the others. -/
theorem ownerOf_deterministic (owner : ι → Option Nat) (g : ι → β → β) {T n : Nat}
    {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : ι → β) :
    runClaims (loopEff (mapOwn (ownerOf owner) g)) π v =
      fun j ↦ if ∃ t, t < n ∧ owner j = some t then g j (v j) else v j := by
  rw [mapOwn_deterministic g (ownerOf_disjoint owner) ht hr]
  simp only [ownerOf, beq_iff_eq]

end

end ProverAsm.Runtime
