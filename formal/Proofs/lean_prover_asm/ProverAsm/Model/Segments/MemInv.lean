module

public import ProverAsm.Model.Segments.SegMachine
import ProverAsm.Model.Execute.MemFacts
import Mathlib.Data.Finset.Card

/-!
# Memory invariants: nothing past `used`, and `spread`'s passes suffice

Two facts the models of `Mem` (`ProverAsm.Model.Execute.Model`) and of a segment's machine
(`SegMem`, `ProverAsm.Model.Segments.SegMachine`) rely on, stated and proved as invariants.

- **Nothing past `used`.** `Mem.Clean`: every cell at or past `used` is unwritten, kept by every
  operation (`Mem.Clean.put`, `.bump`, `.link`, `.spread`, ...). `SegMem.Clean`: every cell the
  segment sees (`SegMem.view`) at or past the larger of its own and memory's `used` is unwritten,
  and its links lead below its `used`, kept by every operation of `impl Machine for Segment`.
  `segMerge_clean`: the merge leaves memory clean when only cells below the segment's `used` lay
  past memory's.
- **`spread`'s passes suffice.** A linked cell lies below `used` (`Mem.Clean.linked_lt`,
  `SegMem.Clean.linked_lt`). Each pass of `spread`'s loop pops a cell of its stack and pushes only
  cells it turns from linked to written, so the stack's length plus the number of linked cells
  below `used` (`linkedCount`) drops by one a pass, and the model's `used + 1` passes run the loop
  to its end: `spread` is the loop without a bound (`Mem.SpreadsTo`, `SegMem.SpreadsTo`), and so
  is the loop with any larger bound (`Mem.Clean.spreadLoop_eq`, `SegMem.Clean.spreadLoop_eq`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-- The linked cells of `f` below `u`. -/
def linkedCount (f : Nat → Cell) (u : Nat) : Nat :=
  ((Finset.range u).filter fun c ↦ (f c).state = .linked).card

theorem linkedCount_le_self (f : Nat → Cell) (u : Nat) : linkedCount f u ≤ u :=
  (Finset.card_filter_le _ _).trans (Finset.card_range u).le

/-- Fewer linked cells, fewer counted. -/
theorem linkedCount_le {f f' : Nat → Cell} {u : Nat}
    (h : ∀ c, (f' c).state = .linked → (f c).state = .linked) : linkedCount f' u ≤ linkedCount f u :=
  Finset.card_le_card fun c hc ↦ by
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, h c hc.2⟩

/-- A linked cell below `u` that is linked no more is one fewer counted. -/
theorem linkedCount_lt {f f' : Nat → Cell} {u p : Nat}
    (h : ∀ c, (f' c).state = .linked → (f c).state = .linked) (hp : (f p).state = .linked)
    (hp' : (f' p).state ≠ .linked) (hu : p < u) : linkedCount f' u < linkedCount f u :=
  Finset.card_lt_card ⟨fun c hc ↦ by
      simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, h c hc.2⟩,
    fun hs ↦ hp' (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, hp⟩))).2⟩

namespace Mem

variable {T : Type} {m m' : Mem T}

/-- Every cell from `u` on is unwritten. -/
def CleanFrom (m : Mem T) (u : Nat) : Prop := ∀ c, u ≤ c → m.cells c = .unwritten

/-- **Nothing past `used`**: every cell at or past `used` is unwritten. -/
def Clean (m : Mem T) : Prop := m.CleanFrom m.used

theorem CleanFrom.mono {u u' : Nat} (h : m.CleanFrom u) (hu : u ≤ u') : m.CleanFrom u' :=
  fun c hc ↦ h c (le_trans hu hc)

/-- A linked cell lies below `used`. -/
theorem Clean.linked_lt (h : m.Clean) {c : Nat} (hc : (m.cells c).state = .linked) : c < m.used := by
  by_contra hn
  rw [h c (Nat.le_of_not_lt hn)] at hc
  cases hc

theorem Clean.ensure (h : m.Clean) (c : Nat) : (m.ensure c).Clean := by
  intro i hi
  rw [cells_ensure]
  exact h i (le_trans (by rw [used_ensure]; exact le_max_left _ _) hi)

theorem Clean.setCell (h : m.Clean) {c : Nat} (hc : c < m.used) (x : Cell) : (m.setCell c x).Clean := by
  intro i hi
  rw [used_setCell] at hi
  simp only [cells_setCell, show i ≠ c by omega, ↓reduceIte]
  exact h i hi

theorem Clean.setLinks (h : m.Clean) (c : Nat) (l : List Nat) : (m.setLinks c l).Clean := h

/-- Cell `c` is below `used` once covered. -/
theorem lt_used_ensure (m : Mem T) (c : Nat) : c < (m.ensure c).used := by
  rw [used_ensure]; omega

theorem Clean.store {c : Nat} {v : E} {b : Bool} (h : m.Clean) (hs : m.store c v = .ok (b, m')) :
    m'.Clean := by
  rw [store_eq] at hs
  split at hs
  · cases hs
  · cases hs
    exact (h.ensure c).setCell (lt_used_ensure m c) _

theorem spreadTo_cons (v : E) (p : Nat) (ps todo : List Nat) (m : Mem T) :
    spreadTo v (p :: ps) (todo, m) =
      match m.store p v with
      | .error e => .error e
      | .ok (linked, m) => spreadTo v ps (if linked then p :: todo else todo, m) := by
  rw [Mem.spreadTo]
  simp only [bind, Except.bind]
  rcases m.store p v with _ | ⟨_, _⟩ <;> rfl

theorem spreadLoop_cons (v : E) (n c : Nat) (todo : List Nat) (m : Mem T) :
    spreadLoop v (n + 1) (c :: todo) m =
      match spreadTo v (m.links c) (todo, m.setLinks c []) with
      | .error e => .error e
      | .ok (todo, m) => spreadLoop v n todo m := by
  rw [Mem.spreadLoop]
  simp only [bind, Except.bind]
  rcases spreadTo v (m.links c) (todo, m.setLinks c []) with _ | ⟨_, _⟩ <;> rfl

theorem spreadLoop_nil (v : E) (n : Nat) (m : Mem T) : spreadLoop v n [] m = .ok m := by
  cases n <;> rfl

theorem Clean.spreadTo {v : E} {todo todo' : List Nat} (ps : List Nat) (h : m.Clean)
    (hs : spreadTo v ps (todo, m) = .ok (todo', m')) : m'.Clean := by
  induction ps generalizing todo m with
  | nil => cases hs; exact h
  | cons p ps ih =>
    rw [spreadTo_cons] at hs
    split at hs
    · cases hs
    · rename_i b m1 hst
      exact ih (h.store hst) hs

theorem Clean.spreadLoop {v : E} (n : Nat) {todo : List Nat} (h : m.Clean)
    (hs : spreadLoop v n todo m = .ok m') : m'.Clean := by
  induction n generalizing todo m with
  | zero => cases hs; exact h
  | succ n ih =>
    rcases todo with _ | ⟨c, todo⟩
    · rw [spreadLoop_nil] at hs; cases hs; exact h
    · rw [spreadLoop_cons] at hs
      split at hs
      · cases hs
      · rename_i todo1 m1 hst
        exact ih ((h.setLinks c []).spreadTo _ hst) hs

theorem Clean.spread {c : Nat} {v : E} (h : m.Clean) (hs : m.spread c v = .ok m') : m'.Clean :=
  h.spreadLoop _ hs

theorem Clean.put {c : Nat} {v : E} (h : m.Clean) (hs : m.put c v = .ok m') : m'.Clean := by
  rw [put_eq] at hs
  split at hs
  · cases hs
  · rename_i b m1 hst
    have h1 := h.store hst
    split at hs
    · exact h1.spread hs
    · cases hs; exact h1

theorem Clean.linkTo (h : m.Clean) (x y : Nat) : (m.linkTo x y).Clean := by
  unfold Mem.linkTo
  dsimp only
  split
  · exact ((h.ensure x).setCell (lt_used_ensure m x) _).setLinks _ _
  · exact (h.ensure x).setLinks _ _

theorem Clean.link (h : m.Clean) (a b : Nat) : (m.link a b).Clean := (h.linkTo a b).linkTo b a

theorem Clean.read (h : m.Clean) (c : Nat) : (m.read c).2.2.Clean := by
  intro i hi
  rw [read_used] at hi
  simp only [read_cells, show i ≠ c by have := lt_used_ensure m c; omega, ↓reduceIte]
  have := h.ensure c i hi
  rwa [cells_ensure] at this

theorem Clean.bump (h : m.Clean) (c : Nat) : (m.bump c).2.Clean := by
  intro i hi
  rw [bump_used] at hi
  simp only [bump_cells, show i ≠ c by have := lt_used_ensure m c; omega, ↓reduceIte]
  have := h.ensure c i hi
  rwa [cells_ensure] at this

theorem Clean.putCounted {c : Nat} {v : E} {n : Nat} (h : m.Clean)
    (hs : m.putCounted c v = .ok (n, m')) : m'.Clean := by
  unfold Mem.putCounted at hs
  simp only [bind, Except.bind] at hs
  split at hs
  · cases hs
  · rename_i m1 hp
    cases hs
    exact (h.put hp).bump c

theorem Clean.derefCell {a2 a3 : Nat} (h : m.Clean) (hs : m.derefCell a2 a3 = .ok m') :
    m'.Clean := by
  unfold Mem.derefCell at hs
  split at hs
  · exact h.put hs
  · split at hs
    · exact h.put hs
    · cases hs; exact h.link a2 a3

theorem Clean.reserve (h : m.Clean) (k : Nat) : (m.reserve k).Clean := h

/-! ### `spread` without a bound -/

/-- `Mem::spread`'s loop without a bound on its passes (`execute.rs:624`): from the stack `todo`,
it ends in `r`. -/
inductive SpreadsTo (v : E) : List Nat → Mem T → Except Fault (Mem T) → Prop
  | done (m : Mem T) : SpreadsTo v [] m (.ok m)
  | fail {c : Nat} {todo : List Nat} {m : Mem T} {e : Fault} :
      spreadTo v (m.links c) (todo, m.setLinks c []) = .error e →
      SpreadsTo v (c :: todo) m (.error e)
  | step {c : Nat} {todo todo' : List Nat} {m m' : Mem T} {r : Except Fault (Mem T)} :
      spreadTo v (m.links c) (todo, m.setLinks c []) = .ok (todo', m') →
      SpreadsTo v todo' m' r → SpreadsTo v (c :: todo) m r

theorem SpreadsTo.det {v : E} {todo : List Nat} {m : Mem T} {r r' : Except Fault (Mem T)}
    (h : SpreadsTo v todo m r) (h' : SpreadsTo v todo m r') : r = r' := by
  induction h generalizing r' with
  | done => cases h'; rfl
  | fail he =>
    cases h' with
    | fail he' => rw [he] at he'; cases he'; rfl
    | step he' _ => rw [he] at he'; cases he'
  | step he _ ih =>
    cases h' with
    | fail he' => rw [he] at he'; cases he'
    | step he' h2 => rw [he] at he'; cases he'; exact ih h2

/-- A pass's stores turn linked cells written and push only those: the stack's length plus the
linked cells below `u` does not grow, and no cell becomes linked. -/
theorem spreadTo_count {v : E} {u : Nat} : ∀ {ps todo todo' : List Nat} {m m' : Mem T},
    (∀ c, (m.cells c).state = .linked → c < u) →
    spreadTo v ps (todo, m) = .ok (todo', m') →
    (∀ c, (m'.cells c).state = .linked → (m.cells c).state = .linked) ∧
      todo'.length + linkedCount m'.cells u ≤ todo.length + linkedCount m.cells u
  | [], _, _, _, _, _, hs => by cases hs; exact ⟨fun _ h ↦ h, le_rfl⟩
  | p :: ps, todo, todo', m, m', hl, hs => by
    rw [spreadTo_cons] at hs
    split at hs
    · cases hs
    · rename_i b m1 hst
      rw [store_eq] at hst
      split at hst
      · cases hst
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, hm1⟩ := hst
        -- The store writes cell `p` and leaves every other one.
        have hcell : ∀ i, (m1.cells i).state = .linked → (m.cells i).state = .linked := by
          intro i hi
          rw [← hm1, cells_setCell, cells_ensure] at hi
          split at hi
          · cases hi
          · exact hi
        obtain ⟨hsub, hcount⟩ := spreadTo_count (fun c hc ↦ hl c (hcell c hc)) hs
        refine ⟨fun c hc ↦ hcell c (hsub c hc), ?_⟩
        by_cases hb : (m.cells p).state = .linked
        · simp only [hb, beq_self_eq_true, ↓reduceIte, List.length_cons] at hcount
          have := linkedCount_lt (u := u) hcell hb
            (by simp only [← hm1, cells_setCell, ↓reduceIte]; exact fun h ↦ by cases h) (hl p hb)
          omega
        · simp only [(Bool.eq_false_iff.2 fun h ↦ hb (beq_iff_eq.1 h) :
            ((m.cells p).state == .linked) = false), Bool.false_eq_true, ↓reduceIte] at hcount
          have := linkedCount_le (u := u) hcell
          omega

/-- With linked cells only below `u`, the loop with at least the stack's length plus the linked
cells below `u` passes is the loop without a bound. -/
theorem spreadLoop_spreadsTo {v : E} {u : Nat} : ∀ (n : Nat) {todo : List Nat} {m : Mem T},
    (∀ c, (m.cells c).state = .linked → c < u) → todo.length + linkedCount m.cells u ≤ n →
    SpreadsTo v todo m (spreadLoop v n todo m)
  | n, [], m, _, _ => by rw [spreadLoop_nil]; exact .done m
  | 0, _ :: _, _, _, hn => by simp only [List.length_cons] at hn; omega
  | n + 1, c :: todo, m, hl, hn => by
    rw [spreadLoop_cons]
    split
    · rename_i e hs
      exact .fail hs
    · rename_i todo' m' hs
      obtain ⟨hsub, hcount⟩ := spreadTo_count (m := m.setLinks c []) hl hs
      simp only [List.length_cons] at hn
      exact .step hs (spreadLoop_spreadsTo n (fun c' h ↦ hl c' (hsub c' h)) (by
        rw [cells_setLinks] at hcount; omega))

/-- **`spread` is the loop without a bound**: its `used + 1` passes suffice. -/
theorem Clean.spread_spreadsTo (h : m.Clean) (c : Nat) (v : E) : SpreadsTo v [c] m (m.spread c v) :=
  spreadLoop_spreadsTo _ (fun _ ↦ h.linked_lt) (by
    simp only [List.length_singleton]
    have := linkedCount_le_self m.cells m.used
    omega)

/-- Any bound past `used` runs `spread`'s loop to the same end. -/
theorem Clean.spreadLoop_eq (h : m.Clean) {c n : Nat} (v : E) (hn : m.used + 1 ≤ n) :
    Mem.spreadLoop v n [c] m = m.spread c v :=
  (spreadLoop_spreadsTo n (fun _ ↦ h.linked_lt) (by
    simp only [List.length_singleton]
    have := linkedCount_le_self m.cells m.used
    omega)).det (h.spread_spreadsTo c v)

section GPow

variable [GPowTable T]

theorem Clean.gNote (h : m.Clean) (k : Nat) : (m.gNote k).Clean := h
theorem Clean.gGrow (h : m.Clean) (k : Nat) : (m.gGrow k).Clean := h
theorem Clean.gLogBelow (h : m.Clean) (x : K) (b : Nat) : (m.gLogBelow x b).2.Clean := h

end GPow

end Mem

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState GPowTable WalkState linkedCount linkedCount_le
  linkedCount_lt linkedCount_le_self)

@[expose] public section

namespace SegMem

variable {T : Type} {s s' : SegMem T}

/-- Cell `c` as the segment sees it: an own cell in place, an overlay cell, or the cell `over`
would enter. -/
def view (s : SegMem T) (c : Nat) : Cell :=
  if s.own c then s.mem.cells c else ((s.seg.overlay c).map (·.cell)).getD (s.fresh c)

/-- The larger of the segment's `used` and memory's. -/
def used (s : SegMem T) : Nat := max s.seg.used s.mem.used

/-- **Nothing linked past `used`** for a segment: no cell it sees at or past `used` is linked (a
predicted argument may lie there, written), and its links lead below its `used`. -/
structure Clean (s : SegMem T) : Prop where
  above : ∀ c, s.used ≤ c → (s.view c).state ≠ .linked
  links : ∀ c p, p ∈ s.seg.links c → p < s.seg.used

/-- A linked cell lies below `used`. -/
theorem Clean.linked_lt (h : s.Clean) {c : Nat} (hc : (s.view c).state = .linked) : c < s.used := by
  by_contra hn
  exact h.above c (Nat.le_of_not_lt hn) hc

/-- A step that changes only cells below its `used`, raises no `used` but the segment's, and adds
only links below its `used`, keeps a segment clean. -/
theorem Clean.of_frame (h : s.Clean) (hv : ∀ i, s'.view i ≠ s.view i → i < s'.seg.used)
    (hu : s.seg.used ≤ s'.seg.used) (hm : s'.mem.used = s.mem.used)
    (hl : ∀ c p, p ∈ s'.seg.links c → p ∈ s.seg.links c ∨ p < s'.seg.used) : s'.Clean where
  above c hc := by
    have hc' : s.used ≤ c := le_trans (by unfold used; rw [hm]; omega) hc
    by_cases he : s'.view c = s.view c
    · rw [he]; exact h.above c hc'
    · have := hv c he; unfold used at hc; omega
  links c p hp := by
    rcases hl c p hp with hp | hp
    · exact lt_of_lt_of_le (h.links c p hp) hu
    · exact hp

/-- A step that changes no cell the segment sees, no `used` and no link keeps it clean. -/
theorem Clean.same (h : s.Clean) (hv : s'.view = s.view) (hu : s'.seg.used = s.seg.used)
    (hm : s'.mem.used = s.mem.used) (hl : s'.seg.links = s.seg.links) : s'.Clean :=
  h.of_frame (fun i hi ↦ absurd (congrFun hv i) hi) hu.ge hm fun _ _ hp ↦ .inl (hl ▸ hp)

/-! ### The cells a step sees -/

@[simp] theorem view_abandon : s.abandon.view = s.view := rfl
@[simp] theorem view_event (e : Event) : (s.event e).view = s.view := rfl
@[simp] theorem view_ensure (k : Nat) : (s.ensure k).view = s.view := rfl
@[simp] theorem view_row (t : Nat) : (s.row t).view = s.view := rfl

/-- `over` in its four cases: another segment's cell gives up; a cell not in the overlay enters
it. -/
theorem over_eq (s : SegMem T) (c : Nat) : s.over c =
    let s1 := if s.foreign c then s.abandon else s
    match s.seg.overlay c with
    | some o => (o.cell, s1)
    | none => (s.fresh c, { s1 with
        seg.overlay := setAt s.seg.overlay c (some ⟨s.fresh c, (s.fresh c).count, 0⟩)
        seg.overlayKeys := s.seg.overlayKeys ++ [c] }) := by
  unfold over
  cases s.foreign c <;> rfl

theorem over_mem (s : SegMem T) (c : Nat) : (s.over c).2.mem = s.mem := by
  rw [over_eq]; cases s.foreign c <;> cases s.seg.overlay c <;> rfl

theorem over_seg_used (s : SegMem T) (c : Nat) : (s.over c).2.seg.used = s.seg.used := by
  rw [over_eq]; cases s.foreign c <;> cases s.seg.overlay c <;> rfl

theorem over_links (s : SegMem T) (c : Nat) : (s.over c).2.seg.links = s.seg.links := by
  rw [over_eq]; cases s.foreign c <;> cases s.seg.overlay c <;> rfl

theorem over_own (s : SegMem T) (c : Nat) : (s.over c).2.own = s.own := by
  rw [over_eq]; cases s.foreign c <;> cases s.seg.overlay c <;> rfl

theorem over_entered (s : SegMem T) (c : Nat) : ((s.over c).2.seg.overlay c).isSome := by
  rw [over_eq]
  cases s.foreign c <;> cases ho : s.seg.overlay c <;> simp [ho, setAt, abandon]

/-- What `over` enters is what the segment sees. -/
theorem fresh_over (s : SegMem T) (c i : Nat) : ((s.over c).2).fresh i = s.fresh i := by
  rw [over_eq]; cases s.foreign c <;> cases s.seg.overlay c <;> rfl

theorem over_fst (s : SegMem T) {c : Nat} (hc : s.own c = false) : (s.over c).1 = s.view c := by
  rw [over_eq]
  cases s.foreign c <;> cases ho : s.seg.overlay c <;> simp [view, hc, ho]

theorem over_view (s : SegMem T) (c : Nat) : (s.over c).2.view = s.view := by
  funext i
  have hf := fresh_over s c i
  have ho := over_own s c
  unfold view
  rw [hf, ho, over_mem]
  congr 1
  rw [over_eq]
  by_cases hi : i = c
  · subst hi
    cases s.foreign i <;> cases hov : s.seg.overlay i <;> simp [hov, setAt, abandon]
  · cases s.foreign c <;> cases s.seg.overlay c <;> simp [hi, setAt, abandon]

theorem slot_fst (s : SegMem T) (c : Nat) : (s.slot c).1 = s.view c := by
  unfold slot
  cases hc : s.own c
  · exact over_fst s hc
  · simp [view, hc]

theorem slot_view (s : SegMem T) (c : Nat) : (s.slot c).2.view = s.view := by
  unfold slot; split
  · rfl
  · exact over_view s c

theorem slot_mem (s : SegMem T) (c : Nat) : (s.slot c).2.mem = s.mem := by
  unfold slot; split
  · rfl
  · exact over_mem s c

theorem slot_seg_used (s : SegMem T) (c : Nat) : (s.slot c).2.seg.used = s.seg.used := by
  unfold slot; split
  · rfl
  · exact over_seg_used s c

theorem slot_links (s : SegMem T) (c : Nat) : (s.slot c).2.seg.links = s.seg.links := by
  unfold slot; split
  · rfl
  · exact over_links s c

theorem slot_own (s : SegMem T) (c : Nat) : (s.slot c).2.own = s.own := by
  unfold slot; split
  · rfl
  · exact over_own s c

/-- After `slot`, a write through its reference has a cell to write. -/
theorem slot_entered (s : SegMem T) (c : Nat) :
    (s.slot c).2.own c = true ∨ ((s.slot c).2.seg.overlay c).isSome := by
  unfold slot; split
  · exact .inl ‹_›
  · exact .inr (over_entered s c)

/-- A write through `slot`'s reference changes the cell the segment sees, and only it. -/
theorem setSlot_view {c : Nat} (x : Cell) (he : s.own c = true ∨ (s.seg.overlay c).isSome) :
    (s.setSlot c x).view = setAt s.view c x := by
  funext i
  unfold setSlot
  by_cases hc : s.own c
  · simp only [hc, ↓reduceIte]
    by_cases hi : i = c
    · subst hi
      simp only [own] at hc
      simp [view, setAt, own, hc]
    · have hfr : ({ s with mem := s.mem.setCell c x } : SegMem T).fresh i = s.fresh i := by
        simp [fresh, foreign, hi]
      simp only [view, setAt, hi, ↓reduceIte, hfr]
      simp [own, hi]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (he.resolve_left hc)
    by_cases hi : i = c
    · subst hi
      simp only [own] at hc
      simp [view, setAt, own, ho, hc]
    · simp [view, setAt, own, hi, fresh, foreign]

theorem setSlot_seg_used (c : Nat) (x : Cell) : (s.setSlot c x).seg.used = s.seg.used := by
  unfold setSlot; split <;> rfl
theorem setSlot_mem_used (c : Nat) (x : Cell) : (s.setSlot c x).mem.used = s.mem.used := by
  unfold setSlot; split <;> rfl
theorem setSlot_links (c : Nat) (x : Cell) : (s.setSlot c x).seg.links = s.seg.links := by
  unfold setSlot; split <;> rfl
theorem setSlot_own (c : Nat) (x : Cell) : (s.setSlot c x).own = s.own := by
  unfold setSlot; split <;> rfl

theorem setAt_self {α : Type} (f : Nat → α) (c : Nat) : setAt f c (f c) = f := by
  funext i; unfold setAt; split
  · subst_vars; rfl
  · rfl

/-! ### A store -/

theorem store_eq (s : SegMem T) (c : Nat) (v : E) : s.store c v =
    if (s.view c).state = .written ∧ (s.view c).word ≠ v then (false, (s.slot c).2.abandon)
    else ((s.view c).state == .linked,
      let s2 := (s.slot c).2.setSlot c { s.view c with word := v, state := .written }
      if !s.own c && (s.view c).state != .written then s2.event (.put c v) else s2) := by
  rw [← slot_fst]
  rfl

theorem store_seg_used (s : SegMem T) (c : Nat) (v : E) : (s.store c v).2.seg.used = s.seg.used := by
  rw [store_eq]; split
  · exact slot_seg_used s c
  · dsimp only; split <;> (rw [← slot_seg_used s c]; exact setSlot_seg_used _ _)

theorem store_mem_used (s : SegMem T) (c : Nat) (v : E) : (s.store c v).2.mem.used = s.mem.used := by
  rw [store_eq]; split
  · exact congrArg Mem.used (slot_mem s c)
  · dsimp only
    split <;> (rw [← congrArg Mem.used (slot_mem s c)]; exact setSlot_mem_used _ _)

theorem store_links (s : SegMem T) (c : Nat) (v : E) : (s.store c v).2.seg.links = s.seg.links := by
  rw [store_eq]; split
  · exact slot_links s c
  · dsimp only; split <;> (rw [← slot_links s c]; exact setSlot_links _ _)

theorem store_own (s : SegMem T) (c : Nat) (v : E) : (s.store c v).2.own = s.own := by
  rw [store_eq]; split
  · exact slot_own s c
  · dsimp only; split <;> (rw [← slot_own s c]; exact setSlot_own _ _)

/-- A store changes only the cell it writes: to itself on a conflict, else written, and returns
whether it was linked. -/
theorem store_view (s : SegMem T) (c : Nat) (v : E) : ∃ x,
    (s.store c v).2.view = setAt s.view c x ∧ (x = s.view c ∨ x.state = .written) ∧
      ((s.store c v).1 = true → (s.view c).state = .linked ∧ x.state = .written) := by
  rw [store_eq]
  split
  · refine ⟨s.view c, ?_, .inl rfl, fun h ↦ by cases h⟩
    rw [setAt_self]; exact slot_view s c
  · refine ⟨{ s.view c with word := v, state := .written }, ?_, .inr rfl,
      fun h ↦ ⟨beq_iff_eq.1 h, rfl⟩⟩
    dsimp only
    have he := slot_entered s c
    have hv : ((s.slot c).2.setSlot c { s.view c with word := v, state := .written }).view =
        setAt s.view c { s.view c with word := v, state := .written } := by
      rw [setSlot_view _ he, slot_view]
    split
    · exact hv
    · exact hv

/-- A store below the segment's `used` keeps it clean. -/
theorem Clean.store (h : s.Clean) {c : Nat} (hc : c < s.seg.used) (v : E) :
    (s.store c v).2.Clean := by
  obtain ⟨x, hx, -, -⟩ := store_view s c v
  refine h.of_frame (fun i hi ↦ ?_) (store_seg_used s c v).ge (store_mem_used s c v)
    (fun c' p hp ↦ .inl (by rwa [store_links] at hp))
  rw [hx] at hi
  unfold setAt at hi
  split at hi
  · subst_vars; rw [store_seg_used]; exact hc
  · exact absurd rfl hi

/-! ### `spread` -/

theorem spreadTo_cons (v : E) (p : Nat) (ps todo : List Nat) (s : SegMem T) :
    spreadTo v (p :: ps) (todo, s) =
      spreadTo v ps (if (s.store p v).1 then p :: todo else todo, (s.store p v).2) := rfl

/-- `spread`'s loop with its stack's top cleared of links. -/
def clearLinks (s : SegMem T) (c : Nat) : SegMem T := { s with seg.links := setAt s.seg.links c [] }

theorem spreadLoop_cons (v : E) (n c : Nat) (todo : List Nat) (s : SegMem T) :
    spreadLoop v (n + 1) (c :: todo) s =
      spreadLoop v n (spreadTo v (s.seg.links c) (todo, s.clearLinks c)).1
        (spreadTo v (s.seg.links c) (todo, s.clearLinks c)).2 := rfl

theorem spreadLoop_nil (v : E) (n : Nat) (s : SegMem T) : spreadLoop v n [] s = s := by
  cases n <;> rfl

theorem spreadTo_frame (v : E) : ∀ (ps todo : List Nat) (s : SegMem T),
    (spreadTo v ps (todo, s)).2.seg.used = s.seg.used ∧
      (spreadTo v ps (todo, s)).2.mem.used = s.mem.used ∧
      (spreadTo v ps (todo, s)).2.seg.links = s.seg.links
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | p :: ps, todo, s => by
    rw [spreadTo_cons]
    obtain ⟨h1, h2, h3⟩ := spreadTo_frame v ps _ (s.store p v).2
    exact ⟨h1.trans (store_seg_used s p v), h2.trans (store_mem_used s p v),
      h3.trans (store_links s p v)⟩

theorem Clean.spreadTo (v : E) : ∀ {ps todo : List Nat} {s : SegMem T}, s.Clean →
    (∀ p ∈ ps, p < s.seg.used) → (spreadTo v ps (todo, s)).2.Clean
  | [], _, _, h, _ => h
  | p :: ps, _, s, h, hps => by
    rw [spreadTo_cons]
    exact Clean.spreadTo v (h.store (hps p (List.mem_cons_self ..)) v) fun q hq ↦ by
      rw [store_seg_used]; exact hps q (List.mem_cons_of_mem _ hq)

theorem Clean.clearLinks (h : s.Clean) (c : Nat) : (s.clearLinks c).Clean :=
  h.of_frame (fun _ hi ↦ absurd rfl hi) le_rfl rfl fun c' p hp ↦ .inl (by
    change p ∈ setAt s.seg.links c [] c' at hp
    unfold setAt at hp
    split at hp
    · cases hp
    · exact hp)

theorem Clean.spreadLoop (v : E) : ∀ (n : Nat) {todo : List Nat} {s : SegMem T}, s.Clean →
    (spreadLoop v n todo s).Clean
  | 0, _, _, h => h
  | _ + 1, [], _, h => h
  | n + 1, c :: todo, s, h => by
    rw [spreadLoop_cons]
    exact Clean.spreadLoop v n ((h.clearLinks c).spreadTo v fun p hp ↦ h.links c p hp)

theorem Clean.spread (h : s.Clean) (c : Nat) (v : E) : (s.spread c v).Clean := h.spreadLoop v _

/-- `Segment::spread`'s loop without a bound on its passes (`segments.rs:608`): from the stack
`todo`, it ends in `r`. -/
inductive SpreadsTo (v : E) : List Nat → SegMem T → SegMem T → Prop
  | done (s : SegMem T) : SpreadsTo v [] s s
  | step {c : Nat} {todo : List Nat} {s r : SegMem T} :
      SpreadsTo v (spreadTo v (s.seg.links c) (todo, s.clearLinks c)).1
        (spreadTo v (s.seg.links c) (todo, s.clearLinks c)).2 r →
      SpreadsTo v (c :: todo) s r

theorem SpreadsTo.det {v : E} {todo : List Nat} {s r r' : SegMem T}
    (h : SpreadsTo v todo s r) (h' : SpreadsTo v todo s r') : r = r' := by
  induction h with
  | done => cases h'; rfl
  | step _ ih => cases h' with
    | step h2 => exact ih h2

/-- A pass's stores turn linked cells written and push only those: the stack's length plus the
linked cells below `u` the segment sees does not grow, and no cell becomes linked. -/
theorem spreadTo_count (v : E) {u : Nat} : ∀ {ps todo : List Nat} {s : SegMem T},
    (∀ c, (s.view c).state = .linked → c < u) →
    (∀ c, ((spreadTo v ps (todo, s)).2.view c).state = .linked → (s.view c).state = .linked) ∧
      (spreadTo v ps (todo, s)).1.length + linkedCount (spreadTo v ps (todo, s)).2.view u ≤
        todo.length + linkedCount s.view u
  | [], _, _, _ => ⟨fun _ h ↦ h, le_rfl⟩
  | p :: ps, todo, s, hl => by
    rw [spreadTo_cons]
    obtain ⟨x, hx, hxs, hxl⟩ := store_view s p v
    have hcell : ∀ i, ((s.store p v).2.view i).state = .linked → (s.view i).state = .linked := by
      intro i hi
      rw [hx] at hi
      unfold setAt at hi
      split at hi
      · subst_vars
        rcases hxs with rfl | hw
        · exact hi
        · rw [hw] at hi; cases hi
      · exact hi
    obtain ⟨hsub, hcount⟩ := spreadTo_count v (fun c hc ↦ hl c (hcell c hc))
      (ps := ps) (todo := if (s.store p v).1 then p :: todo else todo) (s := (s.store p v).2)
    refine ⟨fun c hc ↦ hcell c (hsub c hc), ?_⟩
    cases hb : (s.store p v).1
    · rw [hb] at hcount
      simp only [Bool.false_eq_true, ↓reduceIte] at hcount ⊢
      have := linkedCount_le (u := u) hcell
      omega
    · rw [hb] at hcount
      simp only [↓reduceIte, List.length_cons] at hcount ⊢
      obtain ⟨hpl, hxw⟩ := hxl hb
      have := linkedCount_lt (u := u) hcell hpl
        (by rw [hx]; simp only [setAt, ↓reduceIte, hxw]; exact fun h ↦ by cases h) (hl p hpl)
      omega

/-- With linked cells only below `u`, the loop with at least the stack's length plus the linked
cells below `u` passes is the loop without a bound. -/
theorem spreadLoop_spreadsTo (v : E) {u : Nat} : ∀ (n : Nat) {todo : List Nat} {s : SegMem T},
    (∀ c, (s.view c).state = .linked → c < u) → todo.length + linkedCount s.view u ≤ n →
    SpreadsTo v todo s (spreadLoop v n todo s)
  | n, [], s, _, _ => by rw [spreadLoop_nil]; exact .done s
  | 0, _ :: _, _, _, hn => by simp only [List.length_cons] at hn; omega
  | n + 1, c :: todo, s, hl, hn => by
    rw [spreadLoop_cons]
    obtain ⟨hsub, hcount⟩ := spreadTo_count v (s := s.clearLinks c) (ps := s.seg.links c)
      (todo := todo) hl
    simp only [List.length_cons] at hn
    exact .step (spreadLoop_spreadsTo v n (fun c' h ↦ hl c' (hsub c' h)) (by
      change _ + linkedCount _ u ≤ todo.length + linkedCount s.view u at hcount
      omega))

/-- **`spread` is the loop without a bound**: its passes, the larger `used` and one, suffice. -/
theorem Clean.spread_spreadsTo (h : s.Clean) (c : Nat) (v : E) :
    SpreadsTo v [c] s (s.spread c v) :=
  spreadLoop_spreadsTo v _ (fun _ ↦ h.linked_lt) (by
    simp only [List.length_singleton]
    have := linkedCount_le_self s.view s.used
    have hu : s.used = max s.seg.used s.mem.used := rfl
    omega)

/-- Any larger bound runs `spread`'s loop to the same end. -/
theorem Clean.spreadLoop_eq (h : s.Clean) {c n : Nat} (v : E) (hn : s.used + 1 ≤ n) :
    SegMem.spreadLoop v n [c] s = s.spread c v :=
  (spreadLoop_spreadsTo v n (fun _ ↦ h.linked_lt) (by
    simp only [List.length_singleton]
    have := linkedCount_le_self s.view s.used
    omega)).det (h.spread_spreadsTo c v)

/-! ### The machine's operations -/

theorem Clean.ensure (h : s.Clean) (k : Nat) : (s.ensure k).Clean :=
  h.of_frame (fun _ hi ↦ absurd rfl hi) (le_max_left _ _) rfl fun _ _ hp ↦ .inl hp

theorem Clean.abandon (h : s.Clean) : s.abandon.Clean := h.same rfl rfl rfl rfl
theorem Clean.event (h : s.Clean) (e : Event) : (s.event e).Clean := h.same rfl rfl rfl rfl
theorem Clean.row (h : s.Clean) (t : Nat) : (s.row t).Clean := h.same rfl rfl rfl rfl

theorem Clean.slot (h : s.Clean) (c : Nat) : (s.slot c).2.Clean :=
  h.of_frame (fun i hi ↦ absurd (congrFun (slot_view s c) i) hi) (slot_seg_used s c).ge
    (congrArg Mem.used (slot_mem s c)) fun _ _ hp ↦ .inl (by rwa [slot_links] at hp)

theorem Clean.observe (h : s.Clean) (c : Nat) : (s.observe c).2.Clean := by
  have h1 := h.slot c
  unfold SegMem.observe
  dsimp only
  split <;> (try split) <;> first | exact h1 | exact h1.abandon | exact h1.event _

/-- A write through `slot`'s reference below the segment's `used` keeps it clean. -/
theorem Clean.setSlot (h : s.Clean) {c : Nat} (hc : c < s.seg.used) (x : Cell)
    (he : s.own c = true ∨ (s.seg.overlay c).isSome) : (s.setSlot c x).Clean := by
  refine h.of_frame (fun i hi ↦ ?_) (setSlot_seg_used c x).ge (setSlot_mem_used c x)
    fun _ _ hp ↦ .inl (by rwa [setSlot_links] at hp)
  rw [setSlot_view x he] at hi
  unfold setAt at hi
  split at hi
  · subst_vars; rw [setSlot_seg_used]; exact hc
  · exact absurd rfl hi

theorem Clean.put (h : s.Clean) (c : Nat) (v : E) : (s.put c v).Clean := by
  have h1 := (h.ensure c).store (show c < (s.ensure c).seg.used from by
    show c < max s.seg.used (c + 1); omega) v
  unfold SegMem.put
  dsimp only
  split
  · exact h1.spread c v
  · exact h1

theorem Clean.bump (h : s.Clean) (c : Nat) : (s.bump c).2.Clean := by
  have hc : c < ((s.ensure c).slot c).2.seg.used := by
    rw [slot_seg_used]; show c < max s.seg.used (c + 1); omega
  have h1 := ((h.ensure c).slot c).setSlot hc
    { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 }
    (by rw [slot_own]; exact (slot_own (s.ensure c) c) ▸ slot_entered (s.ensure c) c)
  unfold SegMem.bump
  dsimp only
  split
  · exact h1.same rfl rfl rfl rfl
  · exact h1.same rfl rfl rfl rfl

theorem Clean.read (h : s.Clean) (c : Nat) : (s.read c).2.2.Clean := by
  have h1 := (h.ensure c).slot c
  unfold SegMem.read
  dsimp only
  split
  · exact h1.abandon.bump c
  · exact h1.bump c

/-- `link`'s first direction changes only the cell it links and covers it. -/
theorem linkTo_view (s : SegMem T) (x y : Nat) : ∃ z, (s.linkTo x y).view = setAt s.view x z := by
  unfold linkTo
  dsimp only
  split
  · refine ⟨{ ((s.ensure x).slot x).1 with state := .linked }, ?_⟩
    show ((((s.ensure x).slot x).2).setSlot x _).view = _
    rw [setSlot_view _ (slot_entered _ _), slot_view, view_ensure]
  · refine ⟨s.view x, ?_⟩
    show (((s.ensure x).slot x).2).view = _
    rw [setAt_self, slot_view, view_ensure]

theorem linkTo_seg_used (s : SegMem T) (x y : Nat) :
    (s.linkTo x y).seg.used = max s.seg.used (x + 1) := by
  unfold linkTo
  dsimp only
  split
  · show ((((s.ensure x).slot x).2).setSlot x _).seg.used = _
    rw [setSlot_seg_used, slot_seg_used]; rfl
  · show (((s.ensure x).slot x).2).seg.used = _
    rw [slot_seg_used]; rfl

theorem linkTo_mem_used (s : SegMem T) (x y : Nat) : (s.linkTo x y).mem.used = s.mem.used := by
  unfold linkTo
  dsimp only
  split
  · show ((((s.ensure x).slot x).2).setSlot x _).mem.used = _
    rw [setSlot_mem_used, slot_mem]; rfl
  · show (((s.ensure x).slot x).2).mem.used = _
    rw [slot_mem]; rfl

theorem linkTo_links (s : SegMem T) (x y : Nat) :
    (s.linkTo x y).seg.links = setAt s.seg.links x (s.seg.links x ++ [y]) := by
  unfold linkTo
  dsimp only
  split
  · show setAt ((((s.ensure x).slot x).2).setSlot x _).seg.links x _ = _
    rw [setSlot_links, slot_links]; rfl
  · show setAt (((s.ensure x).slot x).2).seg.links x _ = _
    rw [slot_links]; rfl

theorem Clean.link (h : s.Clean) (a b : Nat) : (s.link a b).Clean := by
  obtain ⟨z1, hz1⟩ := linkTo_view s a b
  obtain ⟨z2, hz2⟩ := linkTo_view (s.linkTo a b) b a
  have hu : (s.link a b).seg.used = max (max s.seg.used (a + 1)) (b + 1) := by
    unfold SegMem.link; rw [linkTo_seg_used, linkTo_seg_used]
  refine h.of_frame (fun i hi ↦ ?_) (by rw [hu]; omega)
    (by unfold SegMem.link; rw [linkTo_mem_used, linkTo_mem_used]) (fun c p hp ↦ ?_)
  · unfold SegMem.link at hi
    rw [hz2, hz1] at hi
    unfold setAt at hi
    rw [hu]
    split at hi
    · omega
    · split at hi
      · omega
      · exact absurd rfl hi
  · unfold SegMem.link at hp
    rw [linkTo_links, linkTo_links] at hp
    rw [hu]
    unfold setAt at hp
    split at hp
    · rcases List.mem_append.1 hp with hp | hp
      · split at hp
        · rcases List.mem_append.1 hp with hp | hp
          · exact .inl (by subst_vars; exact hp)
          · simp only [List.mem_singleton] at hp; omega
        · exact .inl (by subst_vars; exact hp)
      · simp only [List.mem_singleton] at hp; omega
    · split at hp
      · rcases List.mem_append.1 hp with hp | hp
        · exact .inl (by subst_vars; exact hp)
        · simp only [List.mem_singleton] at hp; omega
      · exact .inl hp

theorem derefCell_eq (s : SegMem T) (a2 a3 : Nat) : s.derefCell a2 a3 =
    (fun s0 : SegMem T ↦
      if (s0.slot a2).1.state = .written then
        (((s0.slot a2).2.slot a3).2).put a3 (s0.slot a2).1.word
      else if ((s0.slot a2).2.slot a3).1.state = .written then
        (((s0.slot a2).2.slot a3).2).put a2 ((s0.slot a2).2.slot a3).1.word
      else (((s0.slot a2).2.slot a3).2).link a2 a3)
    (if !(s.own a2 && s.own a3) then s.event (.link a2 a3) else s) := rfl

theorem Clean.derefCell (h : s.Clean) (a2 a3 : Nat) : (s.derefCell a2 a3).Clean := by
  have h0 : (if !(s.own a2 && s.own a3) then s.event (.link a2 a3) else s).Clean := by
    split
    · exact h.event _
    · exact h
  rw [derefCell_eq]
  generalize (if !(s.own a2 && s.own a3) then s.event (.link a2 a3) else s) = s0 at h0 ⊢
  beta_reduce
  have h1 := (h0.slot a2).slot a3
  split
  · exact h1.put a3 _
  · split
    · exact h1.put a2 _
    · exact h1.link a2 a3

variable [GPowTable T] [SharedGPowTable T]

theorem Clean.gNote (h : s.Clean) (k : Nat) : (s.gNote k).Clean := by
  unfold SegMem.gNote; split
  · exact h.same rfl rfl rfl rfl
  · exact h.abandon
omit [GPowTable T] in
theorem Clean.gGrow (h : s.Clean) (k : Nat) : (s.gGrow k).Clean := by
  unfold SegMem.gGrow; split
  · exact h
  · exact h.abandon
theorem Clean.gPow (h : s.Clean) (k : Nat) : (s.gPow k).2.Clean := by
  unfold SegMem.gPow; split
  · exact h
  · exact h.abandon
omit [GPowTable T] in
theorem Clean.gLogBelow (h : s.Clean) (x : K) (b : Nat) : (s.gLogBelow x b).2.Clean := by
  unfold SegMem.gLogBelow
  split
  · exact h
  · split
    · exact h
    · exact h.same rfl rfl rfl rfl

end SegMem

/-! ## A segment's start and the merge -/

variable {T : Type}

/-- An invariant of each step is one of a fold that stops at a failed step. -/
private theorem foldlM_option_inv {α β : Type} {P : β → Prop} {f : β → α → Option β}
    (hf : ∀ b a b', P b → f b a = some b' → P b') :
    ∀ {l : List α} {b b' : β}, P b → l.foldlM f b = some b' → P b'
  | [], _, _, hb, h => by cases h; exact hb
  | a :: l, b, b', hb, h => by
    rw [List.foldlM_cons] at h
    cases hfa : f b a with
    | none => rw [hfa] at h; cases h
    | some b1 => rw [hfa] at h; exact foldlM_option_inv hf (hf b a b1 hb hfa) h

private theorem eq_of_ite_some {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : (if p then some a else none) = some b) : b = a := by
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem replay_clean {skip : Nat → Bool} {m m' : Mem T} {e : Event} (h : m.Clean)
    (hr : replay skip m e = some m') : m'.Clean := by
  cases e with
  | put c v =>
    simp only [replay] at hr
    by_cases hs : skip c = true
    · simp only [hs, ↓reduceIte, Option.some.injEq] at hr
      subst hr; exact h
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hr
      cases hp : m.put c v with
      | error => rw [hp] at hr; cases hr
      | ok m1 => rw [hp] at hr; cases hr; exact h.put hp
  | link a2 a3 =>
    cases h2 : skip a2 <;> cases h3 : skip a3 <;> simp only [replay, h2, h3] at hr
    · cases hd : m.derefCell a2 a3 with
      | error => rw [hd] at hr; cases hr
      | ok m1 => rw [hd] at hr; cases hr; exact h.derefCell hd
    · rw [eq_of_ite_some hr]; exact h
    · rw [eq_of_ite_some hr]; exact h
    · cases hr
  | unwritten c =>
    simp only [replay] at hr
    rw [eq_of_ite_some hr]; exact h

theorem putCount_clean {skip : Nat → Bool} {overlay : Nat → Option Over} {m : Mem T}
    (h : m.Clean) (c : Nat) : (putCount skip overlay m c).Clean := by
  unfold putCount
  split
  · split
    · exact (h.ensure c).setCell (Mem.lt_used_ensure m c) _
    · exact h
  · exact h

/-- **The merge leaves memory clean** when the cells past memory's `used` that are not unwritten
lie below the segment's: those are its own cells, written in place, which the merge covers. -/
theorem segMerge_clean {s s' : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (h : s.1.CleanFrom (max s.1.used g.2.1.used))
    (hm : segMerge s g p b last = some s') : s'.1.Clean := by
  obtain ⟨m, run, ks⟩ := s
  obtain ⟨r, seg, lanes⟩ := g
  dsimp only at h
  -- Memory covering the segment's cells.
  have h1 : (if m.used < seg.used then m.ensure (seg.used - 1) else m).Clean := by
    split
    · intro i hi
      rw [Mem.cells_ensure]
      rw [Mem.used_ensure] at hi
      exact h i (by omega)
    · exact h.mono (by omega)
  -- The counts an instruction changed, made serial cell by cell.
  have h4 : ∀ (skip : Nat → Bool) (f : Nat → Option Over) (l : List Nat) (m : Mem T), m.Clean →
      (l.foldl (putCount skip f) m).Clean := by
    intro skip f l
    induction l with
    | nil => exact fun _ hm ↦ hm
    | cons c l ih => exact fun m hm ↦ ih _ (putCount_clean hm c)
  unfold segMerge at hm
  dsimp only at hm
  generalize (if last = true then (0, 0) else seg.next) = held at hm
  split at hm
  · cases hm
  split at hm
  · cases hm
  split at hm
  · cases hm
  split at hm
  · cases hm
  · rename_i m3 hf
    cases hm
    rw [← Array.foldlM_toList] at hf
    have h3 : m3.Clean := by
      refine foldlM_option_inv (P := Mem.Clean) (fun _ _ _ hb he ↦ replay_clean hb he) ?_ hf
      exact h1
    exact h4 _ _ _ _ h3

/-- **A segment starts clean** when every cell past memory's `used` is not linked or another
segment's, and no predicted argument past it is linked. -/
theorem segInit_clean {s : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat}
    (hargs : ∀ x ∈ predArgs p (bs.getD c 0), s.1.used ≤ x.1 → x.2.state ≠ .linked)
    (hm : ∀ i, s.1.used ≤ i → (s.1.cells i).state ≠ .linked ∨
      ((toSegMem (segInit s p bs c)).foreign i = true ∧
        (toSegMem (segInit s p bs c)).own i = false)) :
    (toSegMem (segInit s p bs c)).Clean := by
  set s0 := toSegMem (segInit s p bs c) with hs0
  set Q : Nat → Prop := fun i ↦ s0.foreign i = true ∧ s0.own i = false
  -- Past `used`, memory's cells are the start's or arguments.
  have hfold : ∀ (l : List (Nat × Cell)) (m : Mem T),
      (∀ x ∈ l, m.used ≤ x.1 → x.2.state ≠ .linked) →
      (∀ i, m.used ≤ i → (m.cells i).state ≠ .linked ∨ Q i) →
      (l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m).used = m.used ∧
      ∀ i, m.used ≤ i →
        ((l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m).cells i).state ≠
          .linked ∨ Q i := by
    intro l
    induction l with
    | nil => exact fun _ _ hm ↦ ⟨rfl, hm⟩
    | cons x l ih =>
      intro m hl hm
      have hu1 : (if low ≤ x.1 then m.setCell x.1 x.2 else m).used = m.used := by split <;> rfl
      have hc1 : ∀ i, m.used ≤ i →
          ((if low ≤ x.1 then m.setCell x.1 x.2 else m).cells i).state ≠ .linked ∨ Q i := by
        intro i hi
        split
        · simp only [Mem.cells_setCell]
          split
          · subst_vars; exact .inl (hl x List.mem_cons_self hi)
          · exact hm i hi
        · exact hm i hi
      obtain ⟨ihu, ihc⟩ := ih _ (fun y hy h ↦ hl y (List.mem_cons_of_mem _ hy) (hu1 ▸ h))
        (fun i hi ↦ hc1 i (hu1 ▸ hi))
      exact ⟨ihu.trans hu1, fun i hi ↦ ihc i (hu1 ▸ hi)⟩
  have hmem : s0.mem.used = s.1.used ∧
      ∀ i, s.1.used ≤ i → (s0.mem.cells i).state ≠ .linked ∨ Q i := by
    simp only [hs0, toSegMem, segInit]
    split
    · exact ⟨rfl, hm⟩
    · exact hfold _ _ hargs hm
  constructor
  · intro i hi
    have hi' : s.1.used ≤ i := by
      have h0 : s0.seg.used = 0 := rfl
      unfold SegMem.used at hi
      rw [h0, hmem.1] at hi
      omega
    have hov : s0.seg.overlay i = none := rfl
    unfold SegMem.view
    rw [hov, Option.map_none, Option.getD_none]
    split
    · rename_i hown
      rcases hmem.2 i hi' with h | ⟨-, hno⟩
      · exact h
      · rw [hno] at hown; cases hown
    unfold SegMem.fresh
    split
    · rename_i seed hs
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      have hx' := List.find?_some hx
      have hmx := List.mem_of_find?_eq_some hx
      simp only [hs0, toSegMem, segInit, List.mem_filter] at hmx
      simp only [beq_iff_eq] at hx'
      exact hargs x hmx.1 (hx' ▸ hi')
    · split
      · exact fun h ↦ by cases h
      · rename_i hnf
        split
        · rcases hmem.2 i hi' with h | ⟨hf, -⟩
          · exact h
          · simp only [hf, Bool.or_true, not_true_eq_false] at hnf
        · exact fun h ↦ by cases h
  · intro c' q hq
    cases hq

end

end ProverAsm.Model.Segments
