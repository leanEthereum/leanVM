module

public import X86.Cfg.TsoRed3Locked

/-!
# The pool's ownership moves

Every move of the pool's ownership discipline is one set of bytes `A` given one owner `o` by the thread `i` at a
locked instruction or an external call (`moveG`), the thread made clean: a claimer's `lock xadd` takes its range's
outputs from `shared`, `lock decl running` and `lock incl published` give them back, `release`'s `xchg` takes every
output. `lockedGhost_move`: the move is a `LockedGhost` when `A` and `o` are movable by `i`; `ownFrame_clean`: an
external call that moves nothing. `moveG_thread`: another thread keeps its bytes.
-/

namespace X86.Conc

@[expose] public section

open Classical in
/-- The ghost with the bytes `A` given to `o` by thread `i`, which is clean after. -/
noncomputable def moveG (g : Ghost) (i : Nat) (A : BitVec 64 → Prop) (o : Owner) : Ghost :=
  ⟨fun p ↦ if A p then o else g.own p, fun j ↦ if j = i then false else g.dirty j⟩

theorem moveG_own_of {g : Ghost} {i : Nat} {A : BitVec 64 → Prop} {o : Owner} {p : BitVec 64} (h : A p) :
    (moveG g i A o).own p = o := by
  simp [moveG, h]

theorem moveG_own_not {g : Ghost} {i : Nat} {A : BitVec 64 → Prop} {o : Owner} {p : BitVec 64} (h : ¬ A p) :
    (moveG g i A o).own p = g.own p := by
  simp [moveG, h]

/-- **A move at a locked instruction**: the bytes and the new owner movable by the thread. -/
theorem lockedGhost_move {g : Ghost} {i : Nat} {A : BitVec 64 → Prop} {o : Owner}
    (hA : ∀ p, A p → Movable i (g.own p)) (ho : Movable i o) : LockedGhost g (moveG g i A o) i := by
  refine ⟨fun p hne ↦ ?_, by simp [moveG], fun j hj ↦ by simp [moveG, hj]⟩
  by_cases h : A p
  · rw [moveG_own_of h]; exact ⟨hA p h, ho⟩
  · rw [moveG_own_not h] at hne; exact absurd rfl hne

/-- **An external call that moves nothing**: the caller made clean. -/
theorem ownFrame_clean (σ : CState) (g : Ghost) (i : Nat) (o : Owner) :
    ownFrame σ g (moveG g i (fun _ ↦ False) o) i := by
  refine ⟨fun p hne ↦ ?_, by simp [moveG], fun j hj ↦ by simp [moveG, hj]⟩
  rw [moveG_own_not (fun h ↦ h)] at hne
  exact absurd rfl hne

/-- **Another thread keeps its bytes** under a move of bytes not its own to an owner not itself. -/
theorem moveG_thread {g : Ghost} {i j : Nat} {A : BitVec 64 → Prop} {o : Owner}
    (hA : ∀ p, A p → g.own p ≠ .thread j) (ho : o ≠ .thread j) (p : BitVec 64) :
    (moveG g i A o).own p = .thread j ↔ g.own p = .thread j := by
  by_cases h : A p
  · rw [moveG_own_of h]; exact ⟨fun e ↦ absurd e ho, fun e ↦ absurd e (hA p h)⟩
  · rw [moveG_own_not h]

end

end X86.Conc
