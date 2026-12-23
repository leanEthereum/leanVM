module

public import ProverAsm.Model.Segments.SerialInv

/-!
# The serial run keeps its written cells

A written cell stays written with its word along the serial run (`walk_written_kept`): a store of
another word on a written cell faults, a store of the same word rewrites it, `spread` writes only
by stores, a read marks a cell written without changing its word, a bump changes only a count,
and a link marks only an unwritten cell linked.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover

@[expose] public section

namespace Mem

variable {T : Type} {m m' m'' : Mem T}

/-- `m'` keeps every written cell of `m`, with its word. -/
def KeepsWritten (m m' : Mem T) : Prop :=
  ∀ k, (m.cells k).state = .written →
    (m'.cells k).state = .written ∧ (m'.cells k).word = (m.cells k).word

namespace KeepsWritten

theorem refl (m : Mem T) : KeepsWritten m m := fun _ h ↦ ⟨h, rfl⟩

theorem trans (h : KeepsWritten m m') (h' : KeepsWritten m' m'') : KeepsWritten m m'' :=
  fun k hk ↦ let ⟨a, b⟩ := h k hk; let ⟨c, d⟩ := h' k a; ⟨c, d.trans b⟩

end KeepsWritten

theorem keeps_ensure (m : Mem T) (c : Nat) : KeepsWritten m (m.ensure c) :=
  fun k h ↦ by rw [Execute.Mem.cells_ensure]; exact ⟨h, rfl⟩

theorem keeps_setLinks (m : Mem T) (c : Nat) (l : List Nat) : KeepsWritten m (m.setLinks c l) :=
  fun _ h ↦ ⟨h, rfl⟩

theorem keeps_store {c : Nat} {v : E} {b : Bool} (hs : m.store c v = .ok (b, m')) :
    KeepsWritten m m' := by
  rw [Execute.store_eq] at hs
  split at hs
  · cases hs
  · rename_i hne
    cases hs
    intro k hk
    simp only [Execute.Mem.cells_setCell, Execute.Mem.cells_ensure]
    split
    · subst_vars
      refine ⟨rfl, ?_⟩
      by_contra h
      exact hne ⟨hk, fun e ↦ h e.symm⟩
    · exact ⟨hk, rfl⟩

theorem keeps_spreadTo {v : E} : ∀ {ps todo todo' : List Nat} {m m' : Mem T},
    Mem.spreadTo v ps (todo, m) = .ok (todo', m') → KeepsWritten m m'
  | [], _, _, _, _, h => by cases h; exact .refl _
  | p :: ps, todo, todo', m, m', h => by
    rw [Execute.Mem.spreadTo_cons] at h
    split at h
    · cases h
    · rename_i b m1 hst
      exact (keeps_store hst).trans (keeps_spreadTo h)

theorem keeps_spreadLoop {v : E} : ∀ (n : Nat) {todo : List Nat} {m m' : Mem T},
    Mem.spreadLoop v n todo m = .ok m' → KeepsWritten m m'
  | 0, _, _, _, h => by cases h; exact .refl _
  | n + 1, todo, m, m', h => by
    rcases todo with _ | ⟨q, todo⟩
    · rw [Execute.Mem.spreadLoop_nil] at h; cases h; exact .refl _
    · rw [Execute.Mem.spreadLoop_cons] at h
      split at h
      · cases h
      · rename_i todo1 m1 hst
        exact (keeps_setLinks m q []).trans ((keeps_spreadTo hst).trans (keeps_spreadLoop n h))

theorem keeps_put {c : Nat} {v : E} (hs : m.put c v = .ok m') : KeepsWritten m m' := by
  rw [Execute.put_eq] at hs
  split at hs
  · cases hs
  · rename_i b m1 hst
    split at hs
    · exact (keeps_store hst).trans (keeps_spreadLoop _ hs)
    · cases hs; exact keeps_store hst

theorem keeps_linkTo (m : Mem T) (x y : Nat) : KeepsWritten m (m.linkTo x y) := by
  unfold Mem.linkTo
  dsimp only
  refine (keeps_ensure m x).trans (KeepsWritten.trans ?_ (keeps_setLinks _ _ _))
  split
  · rename_i hu
    intro k hk
    simp only [Execute.Mem.cells_setCell]
    split
    · subst_vars; rw [hu] at hk; cases hk
    · exact ⟨hk, rfl⟩
  · exact .refl _

theorem keeps_derefCell {a b : Nat} (hs : m.derefCell a b = .ok m') : KeepsWritten m m' := by
  unfold Mem.derefCell at hs
  split at hs
  · exact keeps_put hs
  · split at hs
    · exact keeps_put hs
    · cases hs; exact (keeps_linkTo m a b).trans (keeps_linkTo _ b a)

theorem keeps_read (m : Mem T) (c : Nat) : KeepsWritten m (m.read c).2.2 := by
  intro k hk
  rw [Execute.read_cells]
  split
  · subst_vars; exact ⟨rfl, rfl⟩
  · exact ⟨hk, rfl⟩

theorem keeps_bump (m : Mem T) (c : Nat) : KeepsWritten m (m.bump c).2 := by
  intro k hk
  rw [Execute.bump_cells]
  split
  · subst_vars; exact ⟨hk, rfl⟩
  · exact ⟨hk, rfl⟩

end Mem

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Cell CellState Plan Run WalkState GPowTable Machine Preserves
  walkStep walkStep_eq_M walkStepM_pres)

@[expose] public section

variable {T : Type} [GPowTable T]

/-- `Mem`'s operations keep what `m0` had written. -/
theorem mem_keepsWritten_preserves (m0 : Mem T) :
    Preserves (M := Mem T) (Mem.KeepsWritten m0) where
  ensure m c h := h.trans (Mem.keeps_ensure m c)
  written _ _ h := h
  get _ _ h := h
  read m c h := h.trans (Mem.keeps_read m c)
  put _ _ _ _ h hs := h.trans (Mem.keeps_put hs)
  bump m c h := h.trans (Mem.keeps_bump m c)
  derefCell _ _ _ _ h hs := h.trans (Mem.keeps_derefCell hs)
  row _ _ h := h
  gNote _ _ h := h
  gGrow _ _ h := h
  gPow _ _ h := h
  gLogBelow _ _ _ h := h

/-- **The serial walk keeps every written cell, with its word.** -/
theorem walk_written_kept {plan : Plan} {stop : Stop} {t : WalkState T} {b : Bool}
    {t' : WalkState T} (h : Walk (execInterp plan) stop t (.ok (b, t'))) :
    ∀ k, (t.1.cells k).state = .written →
      (t'.1.cells k).state = .written ∧ (t'.1.cells k).word = (t.1.cells k).word := by
  suffices ∀ {x : WalkState T}, Walk (execInterp plan) stop x (.ok (b, t')) →
      Mem.KeepsWritten t.1 x.1 → Mem.KeepsWritten t.1 t'.1 from
    this h (Mem.KeepsWritten.refl _)
  intro x hx
  generalize hr : (Except.ok (b, t') : Except Execute.ExecError (Bool × WalkState T)) = r at hx
  induction hx with
  | halt => cases hr; exact id
  | fault => cases hr
  | stopped => cases hr; exact id
  | fail => cases hr
  | next _ _ hst _ ih =>
    exact fun hk ↦ ih hr
      (walkStepM_pres (mem_keepsWritten_preserves t.1) hk ((walkStep_eq_M _ _ _ _).trans hst))

end

end ProverAsm.Model.Segments
