module

public import ProverAsm.Model.Segments.SegSim
public import ProverAsm.Model.Execute.Machine
public import ProverAsm.Model.Segments.Preserve

/-!
# C0: the simulation's escape is kept by every segment operation

A segment operation never lowers `abandoned` and only appends events, so a machine that gave up, or
whose events are not a prefix of the final ones, stays so.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Cell CellState GPowTable)

@[expose] public section

variable {T : Type}

/-- `t` is `s` after more operations: it abandoned if `s` did, and its events extend `s`'s. -/
def SegMem.Grows (s t : SegMem T) : Prop :=
  (s.seg.abandoned = true → t.seg.abandoned = true) ∧ s.seg.events.toList <+: t.seg.events.toList

namespace SegMem.Grows

theorem refl (s : SegMem T) : s.Grows s := ⟨id, List.prefix_refl _⟩

theorem trans {s t u : SegMem T} (h : s.Grows t) (h' : t.Grows u) : s.Grows u :=
  ⟨h'.1 ∘ h.1, h.2.trans h'.2⟩

theorem of_eq {s t : SegMem T} (h1 : t.seg.abandoned = s.seg.abandoned)
    (h2 : t.seg.events = s.seg.events) : s.Grows t := by
  refine ⟨fun h ↦ h1 ▸ h, ?_⟩
  rw [h2]

theorem esc {E : List Event} {s t : SegMem T} (h : s.Grows t) (hs : SegEsc E s) : SegEsc E t := by
  rcases hs with hs | hs
  · exact .inl (h.1 hs)
  · exact .inr fun ht ↦ hs (h.2.trans ht)

end SegMem.Grows

namespace SegMem

open Grows

theorem abandon_grows (s : SegMem T) : s.Grows s.abandon :=
  ⟨fun _ ↦ rfl, List.prefix_refl _⟩

theorem event_grows (s : SegMem T) (e : Event) : s.Grows (s.event e) :=
  ⟨id, by simp [event]⟩

theorem over_grows (s : SegMem T) (c : Nat) : s.Grows (s.over c).2 := by
  unfold over
  split
  · refine (abandon_grows s).trans ?_
    dsimp only
    split <;> exact of_eq rfl rfl
  · dsimp only
    split <;> exact of_eq rfl rfl

theorem slot_grows (s : SegMem T) (c : Nat) : s.Grows (s.slot c).2 := by
  unfold slot; split
  · exact refl s
  · exact over_grows s c

theorem setSlot_grows (s : SegMem T) (c : Nat) (x : Cell) : s.Grows (s.setSlot c x) := by
  unfold setSlot; split <;> exact of_eq rfl rfl

theorem ensure_grows (s : SegMem T) (c : Nat) : s.Grows (s.ensure c) := of_eq rfl rfl

theorem observe_grows (s : SegMem T) (c : Nat) : s.Grows (s.observe c).2 := by
  unfold observe
  split
  rename_i x s' hp
  have h1 : s.Grows s' := by have := slot_grows s c; rwa [hp] at this
  refine h1.trans ?_
  dsimp only
  split <;> first
    | exact refl _
    | (split <;> first | exact abandon_grows _ | exact event_grows _ _)
    | exact abandon_grows _
    | exact event_grows _ _

theorem store_grows (s : SegMem T) (c : Nat) (v : E) : s.Grows (s.store c v).2 := by
  unfold store
  split
  rename_i x s' hp
  have h1 : s.Grows s' := by have := slot_grows s c; rwa [hp] at this
  refine h1.trans ?_
  dsimp only
  split
  · exact abandon_grows _
  · refine (setSlot_grows s' c { x with word := v, state := .written }).trans ?_
    split
    · exact event_grows _ _
    · exact refl _

theorem spreadTo_grows (v : E) (ps : List Nat) :
    ∀ (acc : List Nat × SegMem T), acc.2.Grows (spreadTo v ps acc).2 := by
  induction ps with
  | nil => intro acc; exact refl _
  | cons p ps ih =>
    intro acc
    unfold spreadTo
    split
    rename_i l s' hp
    have h1 : acc.2.Grows s' := by have := store_grows acc.2 p v; rwa [hp] at this
    exact h1.trans (ih (if l = true then p :: acc.1 else acc.1, s'))

theorem spreadLoop_grows (v : E) : ∀ (n : Nat) (l : List Nat) (s : SegMem T),
    s.Grows (spreadLoop v n l s)
  | 0, _, s => refl s
  | _ + 1, [], s => refl s
  | n + 1, c :: todo, s => by
    unfold spreadLoop
    have h1 := spreadTo_grows v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] })
    exact (of_eq (t := { s with seg.links := setAt s.seg.links c [] }) rfl rfl).trans
      (h1.trans (spreadLoop_grows v n _ _))

theorem spread_grows (s : SegMem T) (c : Nat) (v : E) : s.Grows (s.spread c v) :=
  spreadLoop_grows _ _ _ _

theorem linkTo_grows (s : SegMem T) (x y : Nat) : s.Grows (s.linkTo x y) := by
  unfold linkTo
  dsimp only
  refine (ensure_grows s x).trans ?_
  have h1 := slot_grows (s.ensure x) x
  generalize (s.ensure x).slot x = pp at h1 ⊢
  obtain ⟨c, s2⟩ := pp
  dsimp only at h1 ⊢
  refine h1.trans ?_
  have : s2.Grows (if c.state = .unwritten then s2.setSlot x { c with state := .linked } else s2) := by
    split
    · exact setSlot_grows _ _ _
    · exact refl _
  exact this.trans (of_eq rfl rfl)

theorem link_grows (s : SegMem T) (a b : Nat) : s.Grows (s.link a b) :=
  (linkTo_grows s a b).trans (linkTo_grows _ b a)

theorem put_grows (s : SegMem T) (c : Nat) (v : E) : s.Grows (s.put c v) := by
  unfold put
  dsimp only
  refine (ensure_grows s c).trans ?_
  have h1 := store_grows (s.ensure c) c v
  generalize (s.ensure c).store c v = pp at h1 ⊢
  obtain ⟨l, s2⟩ := pp
  dsimp only at h1 ⊢
  refine h1.trans ?_
  split
  · exact spread_grows _ _ _
  · exact refl _

theorem bump_grows (s : SegMem T) (c : Nat) : s.Grows (s.bump c).2 := by
  unfold bump
  dsimp only
  refine (ensure_grows s c).trans ?_
  have h1 := slot_grows (s.ensure c) c
  generalize (s.ensure c).slot c = pp at h1 ⊢
  obtain ⟨x, s2⟩ := pp
  dsimp only at h1 ⊢
  refine h1.trans ?_
  refine (setSlot_grows s2 c { x with count := x.count + 1 }).trans ?_
  split <;> exact of_eq rfl rfl

theorem read_grows (s : SegMem T) (c : Nat) : s.Grows (s.read c).2.2 := by
  unfold read
  dsimp only
  refine (ensure_grows s c).trans ?_
  have h1 := slot_grows (s.ensure c) c
  generalize (s.ensure c).slot c = pp at h1 ⊢
  obtain ⟨x, s2⟩ := pp
  dsimp only at h1 ⊢
  refine h1.trans ?_
  have : s2.Grows (if x.state ≠ .written then s2.abandon else s2) := by
    split
    · exact abandon_grows _
    · exact refl _
  exact this.trans (bump_grows _ _)

theorem derefCell_grows (s : SegMem T) (a b : Nat) : s.Grows (s.derefCell a b) := by
  unfold derefCell
  dsimp only
  have h0 : s.Grows (if !(s.own a && s.own b) then s.event (.link a b) else s) := by
    split
    · exact event_grows _ _
    · exact refl _
  refine h0.trans ?_
  generalize (if !(s.own a && s.own b) then s.event (.link a b) else s) = s1
  have h2 := slot_grows s1 a
  generalize s1.slot a = pp at h2 ⊢
  obtain ⟨c2, s2⟩ := pp
  dsimp only at h2 ⊢
  refine h2.trans ?_
  have h3 := slot_grows s2 b
  generalize s2.slot b = pp at h3 ⊢
  obtain ⟨c3, s3⟩ := pp
  dsimp only at h3 ⊢
  refine h3.trans ?_
  split
  · exact put_grows _ _ _
  · split
    · exact put_grows _ _ _
    · exact link_grows _ _ _

theorem row_grows (s : SegMem T) (t : Nat) : s.Grows (s.row t) := of_eq rfl rfl

variable [GPowTable T] [SharedGPowTable T]

theorem gNote_grows (s : SegMem T) (k : Nat) : s.Grows (s.gNote k) := by
  unfold gNote; split
  · exact of_eq rfl rfl
  · exact abandon_grows _

omit [GPowTable T] in
theorem gGrow_grows (s : SegMem T) (k : Nat) : s.Grows (s.gGrow k) := by
  unfold gGrow; split
  · exact refl _
  · exact abandon_grows _

theorem gPow_grows (s : SegMem T) (k : Nat) : s.Grows (s.gPow k).2 := by
  unfold gPow; split
  · exact refl _
  · exact abandon_grows _

omit [GPowTable T] in
theorem gLogBelow_grows (s : SegMem T) (x : K) (b : Nat) : s.Grows (s.gLogBelow x b).2 := by
  unfold gLogBelow
  split
  · exact refl _
  · split
    · exact refl _
    · split <;> exact refl _

end SegMem

/-- **C0.** Every segment operation keeps the escape: `abandoned` only rises, events only grow. -/
theorem segEsc_preserves (E : List Event) [GPowTable T] [SharedGPowTable T] :
    Execute.Preserves (SegEsc (T := T) E) where
  ensure m c h := (SegMem.ensure_grows m c).esc h
  written m c h := (SegMem.observe_grows m c).esc h
  get m c h := (SegMem.observe_grows m c).esc h
  read m c h := (SegMem.read_grows m c).esc h
  put m c v m' h hp := by
    cases hp; exact (SegMem.put_grows m c v).esc h
  bump m c h := (SegMem.bump_grows m c).esc h
  derefCell m a b m' h hp := by
    cases hp; exact (SegMem.derefCell_grows m a b).esc h
  row m t h := (SegMem.row_grows m t).esc h
  gNote m k h := (SegMem.gNote_grows m k).esc h
  gGrow m k h := (SegMem.gGrow_grows m k).esc h
  gPow m k h := (SegMem.gPow_grows m k).esc h
  gLogBelow m x b h := (SegMem.gLogBelow_grows m x b).esc h

end

end ProverAsm.Model.Segments
