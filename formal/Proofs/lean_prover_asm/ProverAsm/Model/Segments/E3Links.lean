module

public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.Sim.Esc

/-!
# E3's links and later cells (Group L of `STEP.md`, E3-discharge)

The hypotheses of `mergeRel_of_merge` on links, events and the overlay, from a segment's walk.

A segment that did not give up entered no other segment's cell (`over` gives up on one), and a
`link` event leaves each of its ends the segment's own or entered and not unwritten (`derefCell`
pushes the event, then writes or links both ends). `SegMem.Trace` is that, kept by every
operation (`trace_preserves`), so at the walk's end (`segWalk_trace`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState GPowTable LawfulGPowTable
  MemRel Preserves walkStepM_pres Arms)

@[expose] public section

namespace SegMem

variable {T : Type}

/-- A cell at an end of a `link` event: the segment's own, or entered and not unwritten. -/
def LinkEnd (s : SegMem T) (k : Nat) : Prop :=
  s.own k = true ∨ ((s.seg.overlay k).isSome ∧ (s.view k).state ≠ .unwritten)

/-- **What a segment that did not give up did**: it entered no other segment's cell, and a
`link` event's ends are its own or entered and not unwritten. -/
def Trace (s : SegMem T) : Prop :=
  s.seg.abandoned = true ∨ ((∀ k, (s.seg.overlay k).isSome → s.foreign k = false) ∧
    ∀ a b, Event.link a b ∈ s.seg.events.toList → s.LinkEnd a ∧ s.LinkEnd b)

/-- `t` is `s` after operations that push no `link` event: `abandoned` only rises, the own
ranges, the next frame and `parLo` stay, entered cells stay entered, a cell entered anew is not
another segment's unless `t` gave up, and a cell that was not unwritten stays so. -/
structure TrGrows (s t : SegMem T) : Prop where
  ab : s.seg.abandoned = true → t.seg.abandoned = true
  own : t.seg.own = s.seg.own
  next : t.seg.next = s.seg.next
  parLo : t.seg.parLo = s.seg.parLo
  keys : ∀ k, (s.seg.overlay k).isSome → (t.seg.overlay k).isSome
  newKeys : ∀ k, (t.seg.overlay k).isSome →
    (s.seg.overlay k).isSome ∨ t.foreign k = false ∨ t.seg.abandoned = true
  views : ∀ k, (s.view k).state ≠ .unwritten → (t.view k).state ≠ .unwritten
  links : ∀ a b, Event.link a b ∈ t.seg.events.toList → Event.link a b ∈ s.seg.events.toList

namespace TrGrows

variable {s t u : SegMem T}

theorem refl (s : SegMem T) : TrGrows s s :=
  ⟨id, rfl, rfl, rfl, fun _ h ↦ h, fun _ h ↦ .inl h, fun _ h ↦ h, fun _ _ h ↦ h⟩

theorem own_eq (h : TrGrows s t) (k : Nat) : t.own k = s.own k := by
  simp only [SegMem.own, h.own]

theorem foreign_eq (h : TrGrows s t) (k : Nat) : t.foreign k = s.foreign k := by
  simp only [SegMem.foreign, h.next, h.parLo]

theorem trans (h : TrGrows s t) (h' : TrGrows t u) : TrGrows s u where
  ab := h'.ab ∘ h.ab
  own := h'.own.trans h.own
  next := h'.next.trans h.next
  parLo := h'.parLo.trans h.parLo
  keys k hk := h'.keys k (h.keys k hk)
  newKeys k hk := by
    rcases h'.newKeys k hk with hk | hf | ha
    · rcases h.newKeys k hk with hs | hf | ha
      · exact .inl hs
      · exact .inr (.inl ((h'.foreign_eq k).trans hf))
      · exact .inr (.inr (h'.ab ha))
    · exact .inr (.inl hf)
    · exact .inr (.inr ha)
  views k hk := h'.views k (h.views k hk)
  links a b hl := h.links a b (h'.links a b hl)

/-- The trace is kept. -/
theorem trace (h : TrGrows s t) (hs : s.Trace) : t.Trace := by
  by_cases hab : t.seg.abandoned = true
  · exact .inl hab
  rcases hs with hs | ⟨hk, hl⟩
  · exact absurd (h.ab hs) hab
  have hend : ∀ k, s.LinkEnd k → t.LinkEnd k := by
    rintro k (ho | ⟨he, hv⟩)
    · exact .inl ((h.own_eq k).trans ho)
    · exact .inr ⟨h.keys k he, h.views k hv⟩
  refine .inr ⟨fun k he ↦ ?_, fun a b hab' ↦ ?_⟩
  · rcases h.newKeys k he with hs | hf | ha
    · exact (h.foreign_eq k).trans (hk k hs)
    · exact hf
    · exact absurd ha hab
  · obtain ⟨ha, hb⟩ := hl a b (h.links a b hab')
    exact ⟨hend a ha, hend b hb⟩

/-- Growth with the same entered cells and no new event. -/
theorem mk' (hab : s.seg.abandoned = true → t.seg.abandoned = true) (hown : t.seg.own = s.seg.own)
    (hnext : t.seg.next = s.seg.next) (hpar : t.seg.parLo = s.seg.parLo)
    (hkeys : ∀ k, (t.seg.overlay k).isSome = (s.seg.overlay k).isSome)
    (hviews : ∀ k, (s.view k).state ≠ .unwritten → (t.view k).state ≠ .unwritten)
    (hev : t.seg.events = s.seg.events) : TrGrows s t where
  ab := hab
  own := hown
  next := hnext
  parLo := hpar
  keys k h := (hkeys k).trans h
  newKeys k h := .inl ((hkeys k).symm.trans h)
  views := hviews
  links _ _ h := hev ▸ h

end TrGrows

open TrGrows

theorem abandon_tr (s : SegMem T) : TrGrows s s.abandon :=
  mk' (fun _ ↦ rfl) rfl rfl rfl (fun _ ↦ rfl) (fun _ h ↦ h) rfl

theorem event_tr (s : SegMem T) {e : Event} (he : ∀ a b, e ≠ .link a b) :
    TrGrows s (s.event e) where
  ab := id
  own := rfl
  next := rfl
  parLo := rfl
  keys _ h := h
  newKeys _ h := .inl h
  views _ h := h
  links a b h := by
    simp only [event, Array.toList_push, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact h
    · exact absurd h.symm (he a b)

theorem ensure_tr (s : SegMem T) (c : Nat) : TrGrows s (s.ensure c) :=
  mk' id rfl rfl rfl (fun _ ↦ rfl) (fun _ h ↦ h) rfl

theorem row_tr (s : SegMem T) (t : Nat) : TrGrows s (s.row t) :=
  mk' id rfl rfl rfl (fun _ ↦ rfl) (fun _ h ↦ h) rfl

theorem over_tr (s : SegMem T) (c : Nat) : TrGrows s (s.over c).2 := by
  have hv := over_view s c
  rw [over_eq] at hv ⊢
  cases hf : s.foreign c <;> cases ho : s.seg.overlay c <;>
    simp only [hf, ho, Bool.false_eq_true, ↓reduceIte] at hv ⊢
  all_goals try first
    | exact mk' id rfl rfl rfl (fun _ ↦ rfl) (fun _ h ↦ h) rfl
    | exact mk' (fun _ ↦ rfl) rfl rfl rfl (fun _ ↦ rfl) (fun _ h ↦ h) rfl
  · refine ⟨id, rfl, rfl, rfl, fun k h ↦ ?_, fun k h ↦ ?_, fun k h ↦ hv ▸ h, fun _ _ h ↦ h⟩
    · simp only [setAt]; split <;> simp_all
    · by_cases hk : k = c
      · subst hk; exact .inr (.inl hf)
      · simp only [setAt, hk, ↓reduceIte] at h; exact .inl h
  · refine ⟨fun _ ↦ rfl, rfl, rfl, rfl, fun k h ↦ ?_, fun k _ ↦ .inr (.inr rfl), fun k h ↦ hv ▸ h,
      fun _ _ h ↦ h⟩
    simp only [setAt]; split <;> simp_all

theorem slot_tr (s : SegMem T) (c : Nat) : TrGrows s (s.slot c).2 := by
  unfold slot; split
  · exact refl s
  · exact over_tr s c

theorem setSlot_tr (s : SegMem T) (c : Nat) (x : Cell)
    (he : s.own c = true ∨ (s.seg.overlay c).isSome)
    (hx : (s.view c).state ≠ .unwritten → x.state ≠ .unwritten) : TrGrows s (s.setSlot c x) := by
  have hv := setSlot_view x he
  refine mk' ?_ ?_ ?_ ?_ (fun k ↦ ?_) (fun k h ↦ ?_) ?_
  · unfold setSlot; split <;> exact id
  · unfold setSlot; split <;> rfl
  · unfold setSlot; split <;> rfl
  · unfold setSlot; split <;> rfl
  · unfold setSlot; split
    · rfl
    · simp only [setAt]; split
      · subst_vars; simp
      · rfl
  · rw [hv]; simp only [setAt]; split
    · subst_vars; exact hx h
    · exact h
  · unfold setSlot; split <;> rfl

theorem observe_tr (s : SegMem T) (c : Nat) : TrGrows s (s.observe c).2 := by
  unfold observe
  have h1 := slot_tr s c
  generalize s.slot c = pp at h1 ⊢
  obtain ⟨x, s1⟩ := pp
  refine h1.trans ?_
  dsimp only
  have hu : ∀ c', TrGrows s1 (s1.event (.unwritten c')) := fun _ ↦ event_tr _ (by
    intro a b h; cases h)
  split <;> first
    | exact refl _
    | exact abandon_tr _
    | exact hu _
    | (split <;> first | exact abandon_tr _ | exact hu _)

theorem store_tr (s : SegMem T) (c : Nat) (v : E) : TrGrows s (s.store c v).2 := by
  rw [store_eq]
  split
  · exact (slot_tr s c).trans (abandon_tr _)
  · dsimp only
    have h2 := (slot_tr s c).trans (setSlot_tr (s.slot c).2 c
      { s.view c with word := v, state := .written } (slot_entered s c) (fun _ h ↦ by cases h))
    split
    · exact h2.trans (event_tr _ (by intro a b h; cases h))
    · exact h2

theorem spreadTo_tr (v : E) : ∀ (ps todo : List Nat) (s : SegMem T),
    TrGrows s (spreadTo v ps (todo, s)).2
  | [], _, s => refl s
  | p :: ps, todo, s => by
    rw [spreadTo_cons]
    exact (store_tr s p v).trans (spreadTo_tr v ps _ _)

theorem clearLinks_tr (s : SegMem T) (c : Nat) : TrGrows s (s.clearLinks c) :=
  mk' id rfl rfl rfl (fun _ ↦ rfl) (fun _ h ↦ h) rfl

theorem spreadLoop_tr (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    TrGrows s (spreadLoop v n todo s)
  | 0, _, s => refl s
  | _ + 1, [], s => refl s
  | n + 1, c :: todo, s => by
    rw [spreadLoop_cons]
    exact (clearLinks_tr s c).trans ((spreadTo_tr v _ _ _).trans (spreadLoop_tr v n _ _))

theorem linkTo_tr (s : SegMem T) (x y : Nat) : TrGrows s (s.linkTo x y) := by
  unfold linkTo
  dsimp only
  refine (ensure_tr s x).trans ?_
  generalize s.ensure x = s1
  have h1 := slot_tr s1 x
  have he := slot_entered s1 x
  generalize s1.slot x = pp at h1 he ⊢
  obtain ⟨cx, s2⟩ := pp
  dsimp only at h1 he ⊢
  refine h1.trans ?_
  have h3 : TrGrows s2
      (if cx.state = .unwritten then s2.setSlot x { cx with state := .linked } else s2) := by
    split
    · exact setSlot_tr _ _ _ he (fun _ h ↦ by cases h)
    · exact refl _
  refine h3.trans ?_
  exact mk' id rfl rfl rfl (fun _ ↦ rfl) (fun _ h ↦ h) rfl

/-- After `linkTo x`, `x` is not unwritten. -/
theorem linkTo_end (s : SegMem T) (x y : Nat) : ((s.linkTo x y).view x).state ≠ .unwritten := by
  unfold linkTo
  dsimp only
  have hf := slot_fst (s.ensure x) x
  have hv := slot_view (s.ensure x) x
  have he := slot_entered (s.ensure x) x
  generalize (s.ensure x).slot x = pp at hf hv he ⊢
  obtain ⟨cx, s2⟩ := pp
  dsimp only at hf hv he ⊢
  split
  · rename_i hu
    show ((s2.setSlot x { cx with state := .linked }).view x).state ≠ _
    rw [setSlot_view _ he]
    simp [setAt]
  · rename_i hu
    show (s2.view x).state ≠ _
    rw [hv]
    rw [hf] at hu
    exact hu

theorem link_tr (s : SegMem T) (a b : Nat) : TrGrows s (s.link a b) :=
  (linkTo_tr s a b).trans (linkTo_tr _ b a)

theorem put_tr (s : SegMem T) (c : Nat) (v : E) : TrGrows s (s.put c v) := by
  unfold put
  dsimp only
  refine (ensure_tr s c).trans ?_
  have h := store_tr (s.ensure c) c v
  generalize (s.ensure c).store c v = r at h ⊢
  obtain ⟨l, s2⟩ := r
  dsimp only at h ⊢
  split
  · exact h.trans (spreadLoop_tr _ _ _ _)
  · exact h

/-- After a `put` of `c`, `c` is not unwritten, unless the segment gave up. -/
theorem put_end (s : SegMem T) (c : Nat) (v : E) :
    (s.put c v).seg.abandoned = true ∨ ((s.put c v).view c).state ≠ .unwritten := by
  unfold put
  dsimp only
  have h1 : ((s.ensure c).store c v).2.seg.abandoned = true ∨
      (((s.ensure c).store c v).2.view c).state ≠ .unwritten := by
    rw [store_eq]
    split
    · exact .inl rfl
    · right
      dsimp only
      have he := slot_entered (s.ensure c) c
      have hv : ((((s.ensure c).slot c).2.setSlot c
          { (s.ensure c).view c with word := v, state := .written }).view c).state =
            .written := by
        rw [setSlot_view _ he]; simp [setAt]
      split
      · show ((SegMem.event _ _).view c).state ≠ _
        rw [view_event, hv]; nofun
      · rw [hv]; nofun
  generalize (s.ensure c).store c v = r at h1 ⊢
  obtain ⟨l, s2⟩ := r
  dsimp only at h1 ⊢
  split
  · have h := spreadLoop_tr v (max s2.seg.used s2.mem.used + 1) [c] s2
    rcases h1 with h1 | h1
    · exact .inl (h.ab h1)
    · exact .inr (h.views c h1)
  · exact h1

theorem bump_tr (s : SegMem T) (c : Nat) : TrGrows s (s.bump c).2 := by
  unfold bump
  dsimp only
  refine (ensure_tr s c).trans ?_
  generalize s.ensure c = s1
  have h1 := slot_tr s1 c
  have he := slot_entered s1 c
  have hf := slot_fst s1 c
  have hv := slot_view s1 c
  generalize s1.slot c = pp at h1 he hf hv ⊢
  obtain ⟨x, s2⟩ := pp
  dsimp only at h1 he hf hv ⊢
  have h2 := h1.trans (setSlot_tr s2 c { x with count := x.count + 1 } he
    (fun h ↦ by rw [hv, ← hf] at h; exact h))
  refine h2.trans ?_
  split <;> exact mk' id rfl rfl rfl (fun _ ↦ rfl) (fun _ h ↦ h) rfl

theorem read_tr (s : SegMem T) (c : Nat) : TrGrows s (s.read c).2.2 := by
  unfold read
  dsimp only
  refine (ensure_tr s c).trans ?_
  generalize s.ensure c = s1
  have h1 := slot_tr s1 c
  generalize s1.slot c = pp at h1 ⊢
  obtain ⟨x, s2⟩ := pp
  dsimp only at h1 ⊢
  refine h1.trans ?_
  have h2 : TrGrows s2 (if x.state ≠ .written then s2.abandon else s2) := by
    split
    · exact abandon_tr _
    · exact refl _
  exact h2.trans (bump_tr _ _)

theorem LinkEnd.mono {s t : SegMem T} (h : TrGrows s t) {k : Nat} (hk : s.LinkEnd k) :
    t.LinkEnd k := by
  rcases hk with ho | ⟨he, hv⟩
  · exact .inl ((h.own_eq k).trans ho)
  · exact .inr ⟨h.keys k he, h.views k hv⟩

/-- **`derefCell` keeps the trace**: the `link` event it pushes is followed by a write or a link
of both its ends. -/
theorem derefCell_trace (s : SegMem T) (a b : Nat) (hs : s.Trace) : (s.derefCell a b).Trace := by
  rw [derefCell_eq]
  generalize hs0 : (if !(s.own a && s.own b) then s.event (.link a b) else s) = s0
  have h0ov : s0.seg.overlay = s.seg.overlay := by rw [← hs0]; split <;> rfl
  have h0own : s0.seg.own = s.seg.own := by rw [← hs0]; split <;> rfl
  have h0view : s0.view = s.view := by rw [← hs0]; split <;> rfl
  have h0ab : s0.seg.abandoned = s.seg.abandoned := by rw [← hs0]; split <;> rfl
  have h0for : ∀ k, s0.foreign k = s.foreign k := by
    intro k; rw [← hs0]; split <;> rfl
  have h0ev : ∀ x y, Event.link x y ∈ s0.seg.events.toList →
      Event.link x y ∈ s.seg.events.toList ∨ (x = a ∧ y = b) := by
    intro x y h
    rw [← hs0] at h
    split at h
    · simp only [event, Array.toList_push, List.mem_append, List.mem_singleton,
        Event.link.injEq] at h
      exact h
    · exact .inl h
  have h0end : ∀ k, s.LinkEnd k → s0.LinkEnd k := by
    rintro k (ho | ⟨he, hv⟩)
    · exact .inl (by simp only [SegMem.own, h0own] at ho ⊢; exact ho)
    · exact .inr ⟨by rw [h0ov]; exact he, by rw [h0view]; exact hv⟩
  have h0o : ∀ k, s0.own k = s.own k := by intro k; simp only [SegMem.own, h0own]
  beta_reduce
  have hT1 := slot_tr s0 a
  have he1 := slot_entered s0 a
  have hf1 := slot_fst s0 a
  have hv1 := slot_view s0 a
  generalize s0.slot a = p1 at hT1 he1 hf1 hv1 ⊢
  obtain ⟨c2, s1⟩ := p1
  dsimp only at hT1 he1 hf1 hv1 ⊢
  have hT2 := slot_tr s1 b
  have he2 := slot_entered s1 b
  have hf2 := slot_fst s1 b
  have hv2 := slot_view s1 b
  generalize s1.slot b = p2 at hT2 he2 hf2 hv2 ⊢
  obtain ⟨c3, s2⟩ := p2
  dsimp only at hT2 he2 hf2 hv2 ⊢
  have hT02 := hT1.trans hT2
  have hown2 : ∀ k, s2.own k = s.own k := fun k ↦ (hT02.own_eq k).trans (h0o k)
  have hentA : s.own a = false → (s2.seg.overlay a).isSome := by
    intro ho
    rcases he1 with h | h
    · rw [hT1.own_eq, h0o, ho] at h; cases h
    · exact hT2.keys a h
  have hentB : s.own b = false → (s2.seg.overlay b).isSome := by
    intro ho
    rcases he2 with h | h
    · rw [hT2.own_eq, hT1.own_eq, h0o, ho] at h; cases h
    · exact h
  -- An end the segment wrote or linked stays so; an own end is an end.
  have hend : ∀ r k, TrGrows s2 r → (s.own k = false → (s2.seg.overlay k).isSome) →
      (s.own k = false → (r.view k).state ≠ .unwritten) → r.LinkEnd k := by
    intro r k hT he hv
    cases ho : s.own k
    · exact .inr ⟨hT.keys k (he ho), hv ho⟩
    · exact .inl ((hT.own_eq k).trans ((hown2 k).trans ho))
  have fin : ∀ r, TrGrows s2 r → (r.seg.abandoned = true ∨ (r.LinkEnd a ∧ r.LinkEnd b)) →
      r.Trace := by
    intro r hT hE
    have hT0 := hT02.trans hT
    by_cases hab : r.seg.abandoned = true
    · exact .inl hab
    have hsab : s.seg.abandoned ≠ true := fun h ↦ hab (hT0.ab (h0ab ▸ h))
    obtain ⟨hk, hl⟩ := hs.resolve_left hsab
    obtain ⟨hEa, hEb⟩ := hE.resolve_left hab
    refine .inr ⟨fun k he ↦ ?_, fun x y hxy ↦ ?_⟩
    · rcases hT0.newKeys k he with h | h | h
      · rw [h0ov] at h
        rw [hT0.foreign_eq, h0for]; exact hk k h
      · exact h
      · exact absurd h hab
    · rcases h0ev x y (hT0.links x y hxy) with h | ⟨rfl, rfl⟩
      · obtain ⟨h1, h2⟩ := hl x y h
        exact ⟨LinkEnd.mono hT0 (h0end x h1), LinkEnd.mono hT0 (h0end y h2)⟩
      · exact ⟨hEa, hEb⟩
  have hva : (c2.state ≠ .unwritten) → (s2.view a).state ≠ .unwritten := fun h ↦
    hT2.views a (by rw [hv1, ← hf1]; exact h)
  have hvb : (c3.state ≠ .unwritten) → (s2.view b).state ≠ .unwritten := fun h ↦ by
    rw [hv2, ← hf2]; exact h
  split
  · rename_i h2
    have hT := put_tr s2 b c2.word
    refine fin _ hT ?_
    rcases put_end s2 b c2.word with h | h
    · exact .inl h
    · exact .inr ⟨hend _ a hT hentA fun _ ↦ hT.views a (hva (by rw [h2]; nofun)),
        hend _ b hT hentB fun _ ↦ h⟩
  · split
    · rename_i _ h3
      have hT := put_tr s2 a c3.word
      refine fin _ hT ?_
      rcases put_end s2 a c3.word with h | h
      · exact .inl h
      · exact .inr ⟨hend _ a hT hentA fun _ ↦ h,
          hend _ b hT hentB fun _ ↦ hT.views b (hvb (by rw [h3]; nofun))⟩
    · have hT := link_tr s2 a b
      refine fin _ hT (.inr ⟨hend _ a hT hentA fun _ ↦
          (linkTo_tr _ b a).views a (linkTo_end s2 a b),
        hend _ b hT hentB fun _ ↦ linkTo_end _ b a⟩)

variable [GPowTable T] [SharedGPowTable T]

theorem gNote_tr (s : SegMem T) (k : Nat) : TrGrows s (s.gNote k) := by
  unfold gNote; split
  · exact mk' id rfl rfl rfl (fun _ ↦ rfl) (fun _ h ↦ h) rfl
  · exact abandon_tr s

omit [GPowTable T] in
theorem gGrow_tr (s : SegMem T) (k : Nat) : TrGrows s (s.gGrow k) := by
  unfold gGrow; split
  · exact refl s
  · exact abandon_tr s

theorem gPow_tr (s : SegMem T) (k : Nat) : TrGrows s (s.gPow k).2 := by
  unfold gPow; split
  · exact refl s
  · exact abandon_tr s

omit [GPowTable T] in
theorem gLogBelow_tr (s : SegMem T) (x : K) (b : Nat) : TrGrows s (s.gLogBelow x b).2 := by
  unfold gLogBelow
  split
  · exact refl s
  · split
    · exact refl s
    · exact mk' id rfl rfl rfl (fun _ ↦ rfl) (fun _ h ↦ h) rfl

omit [GPowTable T] [SharedGPowTable T] in
/-- `derefCell` keeps the own ranges, the next frame and `parLo`. -/
theorem derefCell_frozen (s : SegMem T) (a b : Nat) :
    (s.derefCell a b).seg.own = s.seg.own ∧ (s.derefCell a b).seg.next = s.seg.next ∧
      (s.derefCell a b).seg.parLo = s.seg.parLo := by
  rw [derefCell_eq]
  generalize hs0 : (if !(s.own a && s.own b) then s.event (.link a b) else s) = s0
  have h0 : s0.seg.own = s.seg.own ∧ s0.seg.next = s.seg.next ∧ s0.seg.parLo = s.seg.parLo := by
    rw [← hs0]; split <;> exact ⟨rfl, rfl, rfl⟩
  beta_reduce
  have hT1 := slot_tr s0 a
  generalize s0.slot a = p1 at hT1 ⊢
  obtain ⟨c2, s1⟩ := p1
  have hT2 := slot_tr s1 b
  generalize s1.slot b = p2 at hT2 ⊢
  obtain ⟨c3, s2⟩ := p2
  dsimp only at hT1 hT2 ⊢
  have hT : ∀ r, TrGrows s2 r → r.seg.own = s.seg.own ∧ r.seg.next = s.seg.next ∧
      r.seg.parLo = s.seg.parLo := fun r h ↦
    let h' := (hT1.trans hT2).trans h
    ⟨h'.own.trans h0.1, h'.next.trans h0.2.1, h'.parLo.trans h0.2.2⟩
  split
  · exact hT _ (put_tr _ _ _)
  · split
    · exact hT _ (put_tr _ _ _)
    · exact hT _ (link_tr _ _ _)

/-- **Every segment operation keeps `parLo`.** -/
theorem parLo_preserves (P : Nat) : Preserves (M := SegMem T) fun s ↦ s.seg.parLo = P where
  ensure s c h := (ensure_tr s c).parLo.trans h
  written s c h := by
    show (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2.seg.parLo = P
    have := (observe_tr s c).parLo.trans h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show (match s.observe c with | (x, s) => (x.word, s)).2.seg.parLo = P
    have := (observe_tr s c).parLo.trans h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := (read_tr s c).parLo.trans h
  put s c v m' h e := by cases e; exact (put_tr s c v).parLo.trans h
  bump s c h := (bump_tr s c).parLo.trans h
  derefCell s a b m' h e := by cases e; exact (derefCell_frozen s a b).2.2.trans h
  row s t h := (row_tr s t).parLo.trans h
  gNote s k h := (gNote_tr s k).parLo.trans h
  gGrow s k h := (gGrow_tr s k).parLo.trans h
  gPow s k h := (gPow_tr s k).parLo.trans h
  gLogBelow s x b h := (gLogBelow_tr s x b).parLo.trans h

/-- **Every segment operation keeps the trace.** -/
theorem trace_preserves : Preserves (M := SegMem T) Trace where
  ensure s c h := (ensure_tr s c).trace h
  written s c h := by
    show Trace (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2
    have := (observe_tr s c).trace h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show Trace (match s.observe c with | (x, s) => (x.word, s)).2
    have := (observe_tr s c).trace h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := (read_tr s c).trace h
  put s c v m' h e := by cases e; exact (put_tr s c v).trace h
  bump s c h := (bump_tr s c).trace h
  derefCell s a b m' h e := by cases e; exact derefCell_trace s a b h
  row s t h := (row_tr s t).trace h
  gNote s k h := (gNote_tr s k).trace h
  gGrow s k h := (gGrow_tr s k).trace h
  gPow s k h := (gPow_tr s k).trace h
  gLogBelow s x b h := (gLogBelow_tr s x b).trace h

end SegMem

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- A predicate every segment operation keeps holds at a walk's end. -/
theorem segWalk_pres {P : SegMem T → Prop} (hP : Preserves (M := SegMem T) P) {plan : Plan}
    {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) (hx : P (toSegMem x)) :
    P (toSegMem y) := by
  generalize hr : (Except.ok (b, y) : Except Execute.ExecError (Bool × (WalkState T × SegOut))) = r
    at h
  induction h with
  | halt => cases hr; exact hx
  | fault => cases hr
  | stopped => cases hr; exact hx
  | fail => cases hr
  | next _ _ hst _ ih =>
    obtain ⟨y', hw, hz, -⟩ := segStep_eq hst
    exact ih (hz ▸ walkStepM_pres hP hx hw) hr

/-- **A segment's walk keeps the trace.** -/
theorem segWalk_trace {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) (hx : (toSegMem x).Trace) :
    (toSegMem y).Trace :=
  segWalk_pres SegMem.trace_preserves h hx

omit [GPowTable T] [SharedGPowTable T] in
/-- A segment starts with the trace: it entered nothing and has no events. -/
theorem segInit_trace (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) :
    (toSegMem (segInit s p bs c)).Trace :=
  .inr ⟨fun _ h ↦ (by cases h), fun _ _ h ↦ (by cases h)⟩

/-! ## A segment's links -/

namespace SegMem

variable {T : Type}

/-- **A segment's links are symmetric and leave only linked cells**, the segment clean. -/
def LinkSym (s : SegMem T) : Prop :=
  s.Clean ∧ (∀ k, s.seg.links k ≠ [] → (s.view k).state = .linked) ∧
    ∀ x y, y ∈ s.seg.links x → x ∈ s.seg.links y

/-- The links and the cells' states are the same. -/
def SameLinks (s t : SegMem T) : Prop :=
  t.seg.links = s.seg.links ∧ ∀ k, (t.view k).state = (s.view k).state

theorem SameLinks.refl (s : SegMem T) : SameLinks s s := ⟨rfl, fun _ ↦ rfl⟩

theorem SameLinks.trans {s t u : SegMem T} (h : SameLinks s t) (h' : SameLinks t u) :
    SameLinks s u := ⟨h'.1.trans h.1, fun k ↦ (h'.2 k).trans (h.2 k)⟩

theorem SameLinks.sym {s t : SegMem T} (h : SameLinks s t) (hc : t.Clean) (hs : s.LinkSym) :
    t.LinkSym :=
  ⟨hc, fun k hk ↦ by rw [h.2 k]; exact hs.2.1 k (h.1 ▸ hk),
    fun x y hy ↦ by rw [h.1] at hy ⊢; exact hs.2.2 x y hy⟩

theorem slot_same (s : SegMem T) (c : Nat) : SameLinks s (s.slot c).2 :=
  ⟨slot_links s c, fun k ↦ by rw [slot_view]⟩

theorem observe_same (s : SegMem T) (c : Nat) : SameLinks s (s.observe c).2 := by
  unfold observe
  have h1 := slot_same s c
  generalize s.slot c = pp at h1 ⊢
  obtain ⟨x, s1⟩ := pp
  refine h1.trans ?_
  dsimp only
  split <;> (try split) <;> exact ⟨rfl, fun _ ↦ rfl⟩

theorem bump_same (s : SegMem T) (c : Nat) : SameLinks s (s.bump c).2 := by
  unfold bump
  dsimp only
  have h0 : SameLinks s (s.ensure c) := ⟨rfl, fun _ ↦ rfl⟩
  refine h0.trans ?_
  generalize s.ensure c = s1
  have h1 := slot_same s1 c
  have he := slot_entered s1 c
  have hf := slot_fst s1 c
  have hv := slot_view s1 c
  generalize s1.slot c = pp at h1 he hf hv ⊢
  obtain ⟨x, s2⟩ := pp
  dsimp only at h1 he hf hv ⊢
  have h2 : SameLinks s2 (s2.setSlot c { x with count := x.count + 1 }) := by
    refine ⟨setSlot_links _ _, fun k ↦ ?_⟩
    rw [setSlot_view _ he]
    unfold setAt; split
    · subst_vars; rw [hv]
    · rfl
  refine h1.trans (h2.trans ?_)
  split <;> exact ⟨rfl, fun _ ↦ rfl⟩

theorem read_same (s : SegMem T) (c : Nat) : SameLinks s (s.read c).2.2 := by
  unfold read
  dsimp only
  have h0 : SameLinks s (s.ensure c) := ⟨rfl, fun _ ↦ rfl⟩
  refine h0.trans ?_
  generalize s.ensure c = s1
  have h1 := slot_same s1 c
  generalize s1.slot c = pp at h1 ⊢
  obtain ⟨x, s2⟩ := pp
  dsimp only at h1 ⊢
  refine h1.trans ?_
  have h2 : SameLinks s2 (if x.state ≠ .written then s2.abandon else s2) := by
    split
    · exact ⟨rfl, fun _ ↦ rfl⟩
    · exact SameLinks.refl _
  exact h2.trans (bump_same _ _)

/-- A spread's invariant with the stack `todo`: a cell with links is linked or on the stack, and
a link is returned or leaves a cell on the stack. -/
def SpreadInv (todo : List Nat) (s : SegMem T) : Prop :=
  (∀ k, s.seg.links k ≠ [] → (s.view k).state = .linked ∨ k ∈ todo) ∧
    ∀ x y, y ∈ s.seg.links x → x ∈ s.seg.links y ∨ x ∈ todo

/-- A store changes one cell's state, to written unless the store conflicts, keeps the links,
and returns whether the cell was linked. -/
theorem store_state (s : SegMem T) (c : Nat) (v : E) :
    (s.store c v).2.seg.links = s.seg.links ∧
    (∀ k, k ≠ c → ((s.store c v).2.view k).state = (s.view k).state) ∧
    (((s.store c v).2.view c).state = (s.view c).state ∨
      ((s.store c v).2.view c).state = .written) ∧
    ((s.store c v).1 = true ↔ (s.view c).state = .linked) := by
  obtain ⟨x, hx, hxs, -⟩ := store_view s c v
  refine ⟨store_links s c v, fun k hk ↦ ?_, ?_, ?_⟩
  · rw [hx]; simp [setAt, hk]
  · rw [hx]; simp only [setAt, ↓reduceIte]
    rcases hxs with rfl | h
    · exact .inl rfl
    · exact .inr h
  · rw [store_eq]
    split
    · rename_i h
      simp only [Bool.false_eq_true, false_iff]
      intro hl; rw [hl] at h; exact absurd h.1 (by nofun)
    · simp

/-- One pass of the spread keeps its invariant, with the popped cell's former links pending. -/
theorem spreadTo_inv (v : E) (c : Nat) : ∀ (ps todo : List Nat) (s : SegMem T),
    s.seg.links c = [] →
    (∀ k, s.seg.links k ≠ [] → (s.view k).state = .linked ∨ k ∈ todo) →
    (∀ x y, y ∈ s.seg.links x → x ∈ s.seg.links y ∨ x ∈ todo ∨ (y = c ∧ x ∈ ps)) →
    SpreadInv (spreadTo v ps (todo, s)).1 (spreadTo v ps (todo, s)).2
  | [], todo, s, _, h1, h2 => ⟨h1, fun x y hy ↦ by
      rcases h2 x y hy with h | h | ⟨-, h⟩
      · exact .inl h
      · exact .inr h
      · cases h⟩
  | p :: ps, todo, s, hc, h1, h2 => by
    rw [spreadTo_cons]
    obtain ⟨hl, hk, hp, hb⟩ := store_state s p v
    -- `p` has links only if it was linked, so pushed, or on the stack.
    have hpush : s.seg.links p ≠ [] →
        p ∈ (if (s.store p v).1 then p :: todo else todo) := by
      intro hne
      rcases h1 p hne with h | h
      · rw [(hb.2 h)]; exact List.mem_cons_self
      · split
        · exact List.mem_cons_of_mem _ h
        · exact h
    have hsub : ∀ q, q ∈ todo → q ∈ (if (s.store p v).1 then p :: todo else todo) := by
      intro q hq; split
      · exact List.mem_cons_of_mem _ hq
      · exact hq
    refine spreadTo_inv v c ps _ _ (by rw [hl]; exact hc) (fun k hk' ↦ ?_) (fun x y hy ↦ ?_)
    · rw [hl] at hk'
      by_cases hkp : k = p
      · subst hkp; exact .inr (hpush hk')
      · rw [hk k hkp]
        exact (h1 k hk').imp_right (hsub k)
    · rw [hl] at hy ⊢
      rcases h2 x y hy with h | h | ⟨rfl, h⟩
      · exact .inl h
      · exact .inr (.inl (hsub x h))
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (.inl (hpush (List.ne_nil_of_mem hy)))
        · exact .inr (.inr ⟨rfl, h⟩)

/-- **The unbounded spread keeps the invariant, and ends with an empty stack.** -/
theorem SpreadsTo.inv {v : E} {todo : List Nat} {s r : SegMem T} (h : SpreadsTo v todo s r)
    (hi : SpreadInv todo s) : SpreadInv [] r := by
  induction h with
  | done => exact hi
  | @step c todo s r _ ih =>
    refine ih (spreadTo_inv v c _ _ _ (by simp [clearLinks, setAt]) (fun k hk ↦ ?_)
      (fun x y hy ↦ ?_))
    · have hkc : k ≠ c := by rintro rfl; simp [clearLinks, setAt] at hk
      have hk' : s.seg.links k ≠ [] := by simpa [clearLinks, setAt, hkc] using hk
      rcases hi.1 k hk' with h | h
      · exact .inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd rfl hkc
        · exact .inr h
    · have hxc : x ≠ c := by rintro rfl; simp [clearLinks, setAt] at hy
      have hy' : y ∈ s.seg.links x := by simpa [clearLinks, setAt, hxc] using hy
      rcases hi.2 x y hy' with h | h
      · by_cases hyc : y = c
        · subst hyc; exact .inr (.inr ⟨rfl, h⟩)
        · left; simpa [clearLinks, setAt, hyc] using h
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd rfl hxc
        · exact .inr (.inl h)

theorem SpreadInv.linkSym {s : SegMem T} (h : SpreadInv [] s) (hc : s.Clean) : s.LinkSym :=
  ⟨hc, fun k hk ↦ (h.1 k hk).resolve_right (List.not_mem_nil), fun x y hy ↦
    (h.2 x y hy).resolve_right (List.not_mem_nil)⟩

theorem put_sym (s : SegMem T) (c : Nat) (v : E) (h : s.LinkSym) : (s.put c v).LinkSym := by
  have hc := h.1.put c v
  have he : (s.ensure c).LinkSym :=
    SameLinks.sym (s := s) (t := s.ensure c) ⟨rfl, fun _ ↦ rfl⟩ (h.1.ensure c) h
  have hcl : ((s.ensure c).store c v).2.Clean := (h.1.ensure c).store
    (show c < (s.ensure c).seg.used from by show c < max s.seg.used (c + 1); omega) v
  obtain ⟨hl, hk, hp, hb⟩ := store_state (s.ensure c) c v
  unfold put
  dsimp only
  split
  · rename_i hlk
    have hs := hcl.spread_spreadsTo c v
    refine (hs.inv ⟨fun k hk' ↦ ?_, fun x y hy ↦ ?_⟩).linkSym (hcl.spread c v)
    · rw [hl] at hk'
      by_cases hkc : k = c
      · exact .inr (by rw [hkc]; exact List.mem_cons_self)
      · exact .inl (by rw [hk k hkc]; exact he.2.1 k hk')
    · rw [hl] at hy ⊢; exact .inl (he.2.2 x y hy)
  · rename_i hlk
    have hlk' : ((s.ensure c).view c).state ≠ .linked := fun h' ↦ hlk (hb.2 h')
    refine ⟨hcl, fun k hk' ↦ ?_, fun x y hy ↦ ?_⟩
    · rw [hl] at hk'
      by_cases hkc : k = c
      · subst hkc; exact absurd (he.2.1 k hk') hlk'
      · rw [hk k hkc]; exact he.2.1 k hk'
    · rw [hl] at hy ⊢; exact he.2.2 x y hy

/-- `linkTo x` on a cell not written: it is linked after, and gets the link. -/
theorem linkTo_state (s : SegMem T) (x y : Nat) (hx : (s.view x).state ≠ .written) :
    (s.linkTo x y).seg.links = setAt s.seg.links x (s.seg.links x ++ [y]) ∧
      ((s.linkTo x y).view x).state = .linked ∧
      ∀ k, k ≠ x → ((s.linkTo x y).view k).state = (s.view k).state := by
  refine ⟨linkTo_links s x y, ?_, ?_⟩
  · unfold linkTo
    dsimp only
    have hf := slot_fst (s.ensure x) x
    have hv := slot_view (s.ensure x) x
    have he := slot_entered (s.ensure x) x
    generalize (s.ensure x).slot x = pp at hf hv he ⊢
    obtain ⟨cx, s2⟩ := pp
    dsimp only at hf hv he ⊢
    split
    · show ((s2.setSlot x { cx with state := .linked }).view x).state = _
      rw [setSlot_view _ he]; simp [setAt]
    · rename_i hu
      show (s2.view x).state = _
      rw [hv, view_ensure]
      rw [hf, view_ensure] at hu
      cases h : (s.view x).state <;> simp_all
  · intro k hk
    obtain ⟨z, hz⟩ := linkTo_view s x y
    rw [hz]; simp only [setAt, hk, ↓reduceIte]

theorem link_sym (s : SegMem T) (a b : Nat) (ha : (s.view a).state ≠ .written)
    (hb : (s.view b).state ≠ .written) (h : s.LinkSym) : (s.link a b).LinkSym := by
  obtain ⟨l1, v1, o1⟩ := linkTo_state s a b ha
  have hb' : ((s.linkTo a b).view b).state ≠ .written := by
    by_cases hab : b = a
    · subst hab; rw [v1]; nofun
    · rw [o1 b hab]; exact hb
  obtain ⟨l2, v2, o2⟩ := linkTo_state (s.linkTo a b) b a hb'
  have hv : ∀ k, ((s.link a b).view k).state =
      if k = a ∨ k = b then .linked else (s.view k).state := by
    intro k
    show ((((s.linkTo a b).linkTo b a)).view k).state = _
    by_cases hkb : k = b
    · subst hkb; simp [v2]
    · rw [o2 k hkb]
      by_cases hka : k = a
      · subst hka; simp [v1]
      · rw [o1 k hka]; simp [hka, hkb]
  have hmem : ∀ x y, y ∈ (s.link a b).seg.links x ↔
      y ∈ s.seg.links x ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y
    show y ∈ ((s.linkTo a b).linkTo b a).seg.links x ↔ _
    rw [l2, l1]
    simp only [setAt]
    by_cases hxb : x = b
    · subst hxb
      by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte, List.mem_append, List.mem_singleton]
        constructor
        · rintro ((h | h) | h) <;> simp_all
        · rintro (h | ⟨-, h⟩ | ⟨-, h⟩) <;> simp_all
      · simp only [↓reduceIte, hxa, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | h)
          · exact .inl h
          · exact .inr (.inr ⟨trivial, h⟩)
        · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
          · exact .inl h
          · exact h.elim
          · exact .inr h
    · by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte, hxb, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | h)
          · exact .inl h
          · exact .inr (.inl ⟨trivial, h⟩)
        · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
          · exact .inl h
          · exact .inr h
          · exact h.elim
      · simp only [hxb, hxa, ↓reduceIte, false_and, or_false]
  refine ⟨h.1.link a b, fun k hk ↦ ?_, fun x y hy ↦ ?_⟩
  · rw [hv k]
    split
    · rfl
    · rename_i hka
      refine h.2.1 k fun he ↦ hk ?_
      rw [List.eq_nil_iff_forall_not_mem]
      intro y hy
      rcases (hmem k y).1 hy with hy | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [he] at hy; cases hy
      · exact hka (.inl rfl)
      · exact hka (.inr rfl)
  · rw [hmem]
    rcases (hmem x y).1 hy with hy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (h.2.2 x y hy)
    · exact .inr (.inr ⟨rfl, rfl⟩)
    · exact .inr (.inl ⟨rfl, rfl⟩)

theorem derefCell_sym (s : SegMem T) (a b : Nat) (h : s.LinkSym) : (s.derefCell a b).LinkSym := by
  rw [derefCell_eq]
  generalize hs0 : (if !(s.own a && s.own b) then s.event (.link a b) else s) = s0
  have h0 : s0.LinkSym := by
    rw [← hs0]; split
    · exact SameLinks.sym (s := s) ⟨rfl, fun _ ↦ rfl⟩ (h.1.event _) h
    · exact h
  beta_reduce
  have h1 := SameLinks.sym (slot_same s0 a) (h0.1.slot a) h0
  have hf1 := slot_fst s0 a
  have hv1 := slot_view s0 a
  generalize s0.slot a = p1 at h1 hf1 hv1 ⊢
  obtain ⟨c2, s1⟩ := p1
  dsimp only at h1 hf1 hv1 ⊢
  have h2 := SameLinks.sym (slot_same s1 b) (h1.1.slot b) h1
  have hf2 := slot_fst s1 b
  have hv2 := slot_view s1 b
  generalize s1.slot b = p2 at h2 hf2 hv2 ⊢
  obtain ⟨c3, s2⟩ := p2
  dsimp only at h2 hf2 hv2 ⊢
  split
  · exact put_sym _ _ _ h2
  · split
    · exact put_sym _ _ _ h2
    · rename_i ha hb
      refine link_sym _ _ _ ?_ ?_ h2
      · rw [hv2, hv1, ← hf1]; exact ha
      · rw [hv2, ← hf2]; exact hb

/-- **Every segment operation keeps `LinkSym`.** -/
theorem linkSym_preserves [GPowTable T] [SharedGPowTable T] :
    Preserves (M := SegMem T) LinkSym where
  ensure s c h := SameLinks.sym (s := s) ⟨rfl, fun _ ↦ rfl⟩ (h.1.ensure c) h
  written s c h := by
    show LinkSym (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2
    have := SameLinks.sym (observe_same s c) (h.1.observe c) h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show LinkSym (match s.observe c with | (x, s) => (x.word, s)).2
    have := SameLinks.sym (observe_same s c) (h.1.observe c) h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := SameLinks.sym (read_same s c) (h.1.read c) h
  put s c v m' h e := by cases e; exact put_sym s c v h
  bump s c h := SameLinks.sym (bump_same s c) (h.1.bump c) h
  derefCell s a b m' h e := by cases e; exact derefCell_sym s a b h
  row s t h := SameLinks.sym (s := s) ⟨rfl, fun _ ↦ rfl⟩ (h.1.row t) h
  gNote s k h := by
    refine SameLinks.sym (s := s) (t := s.gNote k) ?_ (h.1.gNote k) h
    unfold gNote; split
    · exact ⟨rfl, fun _ ↦ rfl⟩
    · exact ⟨rfl, fun _ ↦ rfl⟩
  gGrow s k h := by
    refine SameLinks.sym (s := s) (t := s.gGrow k) ?_ (h.1.gGrow k) h
    unfold gGrow; split
    · exact SameLinks.refl _
    · exact ⟨rfl, fun _ ↦ rfl⟩
  gPow s k h := by
    refine SameLinks.sym (s := s) (t := (s.gPow k).2) ?_ (h.1.gPow k) h
    unfold gPow; split
    · exact SameLinks.refl _
    · exact ⟨rfl, fun _ ↦ rfl⟩
  gLogBelow s x b h := by
    refine SameLinks.sym (s := s) (t := (s.gLogBelow x b).2) ?_ (h.1.gLogBelow x b) h
    unfold gLogBelow
    split
    · exact SameLinks.refl _
    · split
      · exact SameLinks.refl _
      · exact ⟨rfl, fun _ ↦ rfl⟩

end SegMem

/-- **A segment's links at its walk's end** (E2c's `hl`, `hr` for the own links): from a clean
start, a cell with links is linked, and every link goes both ways. -/
theorem segWalk_linkSym {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) (hx : (toSegMem x).LinkSym) :
    (toSegMem y).LinkSym :=
  segWalk_pres SegMem.linkSym_preserves h hx

omit [GPowTable T] [SharedGPowTable T] in
/-- A clean segment start has `LinkSym`: it has no links. -/
theorem segInit_linkSym {s : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat}
    (hc : (toSegMem (segInit s p bs c)).Clean) : (toSegMem (segInit s p bs c)).LinkSym :=
  ⟨hc, fun _ h ↦ absurd rfl h, fun _ _ h ↦ by cases h⟩

/-! ## The cells a segment reaches -/

section Reach

variable [LawfulGPowTable T] {plan : Plan} {threads : Nat} {s v si si' : WalkState T}
  {p : Prediction Arg} {n c : Nat} {g : SegOut}

omit [LawfulGPowTable T] in
/-- What a segment that walked to its stop without giving up reached: its own ranges are
segment `c`'s, its next frame and `parLo` are its start's, and it has the trace. -/
theorem segEnd_facts
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hab : g.2.1.abandoned = false) :
    g.2.1.own = segOwn p (bounds n (segmentCount n threads)) c ∧
      g.2.1.next = (segInit si p (bounds n (segmentCount n threads)) c).2.2.1.next ∧
      g.2.1.parLo = parLo p (bounds n (segmentCount n threads)) ∧
      (∀ k, (g.2.1.overlay k).isSome → (toSegMem (si', g)).foreign k = false) ∧
      ∀ a b, Event.link a b ∈ g.2.1.events.toList →
        (toSegMem (si', g)).LinkEnd a ∧ (toSegMem (si', g)).LinkEnd b := by
  have hk := segWalk_frame hw
  have hf := segWalk_fixed hw
  have hp := segWalk_pres (SegMem.parLo_preserves _) hw rfl
  have ht := segWalk_trace hw (segInit_trace _ _ _ _)
  refine ⟨hk.1, congrArg Prod.snd hf, hp, ?_⟩
  rcases ht with h | h
  · simp only [toSegMem] at h; rw [hab] at h; cases h
  · exact h

variable (hq : prep (execDriver plan) threads s (.ready p n v))
include hq

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- A later segment's cell lies at or above `low` and `parLo`, and is no cell of segment `c`'s. -/
theorem later_facts {k : Nat} (h : Later p (bounds n (segmentCount n threads)) (c + 1) k) :
    low ≤ k ∧ parLo p (bounds n (segmentCount n threads)) ≤ k ∧ c + 1 < segmentCount n threads := by
  obtain ⟨j, hj, hj', hk⟩ := h
  rw [bounds_length] at hj'
  have hown := segCells_owns hq (by omega) hk
  exact ⟨owns_low hown, parLo_le (by omega) hown, by omega⟩

omit [LawfulGPowTable T] in
/-- **`hovG`**: a cell the segment entered is no later segment's, or the next segment's first
frame, which the merge skips. -/
theorem overlay_not_later
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hab : g.2.1.abandoned = false) {k : Nat}
    (hk : (g.2.1.overlay k).isSome) :
    ¬ Later p (bounds n (segmentCount n threads)) (c + 1) k ∨
      mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = true := by
  obtain ⟨-, hnext, hpar, hfor, -⟩ := segEnd_facts hw hab
  have hf := hfor k hk
  have hpar' : (toSegMem (si', g)).seg.parLo = parLo p (bounds n (segmentCount n threads)) := hpar
  unfold SegMem.foreign at hf
  rw [hpar'] at hf
  by_cases hL : Later p (bounds n (segmentCount n threads)) (c + 1) k
  · obtain ⟨hl, hp, hc1⟩ := later_facts hq hL
    have hb1 : Nat.ble low k = true := Nat.ble_eq.mpr hl
    have hb2 : Nat.ble (parLo p (bounds n (segmentCount n threads))) k = true := Nat.ble_eq.mpr hp
    rw [hb1, hb2, Bool.and_true, Bool.and_true, Bool.not_eq_false'] at hf
    right
    have hlast : Nat.beq (c + 1) (segmentCount n threads) = false := by
      cases h : Nat.beq (c + 1) (segmentCount n threads)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
    simp only [mergeSkip, hlast, Bool.false_eq_true, ↓reduceIte]
    exact hf
  · exact .inl hL

/-- **`hlinkG`**: an end of a `link` event is no later segment's cell, or a cell of the next
segment's first frame predicted written. -/
theorem linkEnd_not_later (Ar : Arms T)
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hab : g.2.1.abandoned = false) (hc : c < segmentCount n threads) {m m' : WalkState T}
    (hm : segMerge m g p ((bounds n (segmentCount n threads)).getD (c + 1) 0)
      (Nat.beq (c + 1) (segmentCount n threads)) = some m') {a b : Nat}
    (he : Event.link a b ∈ g.2.1.events.toList) :
    ∀ e ∈ [a, b], ¬ Later p (bounds n (segmentCount n threads)) (c + 1) e ∨
      (mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) e = true ∧
        (predCell p ((bounds n (segmentCount n threads)).getD (c + 1) 0) e).state = .written) := by
  obtain ⟨hown, hnext, hpar, hfor, hlk⟩ := segEnd_facts hw hab
  obtain ⟨-, -, -, -, -, hnx, -, -⟩ := segMerge_some hm
  intro e hmem
  have hend : (toSegMem (si', g)).LinkEnd e := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact (hlk e b he).1
    · exact (hlk a e he).2
  rcases hend with ho | ⟨hk, hv⟩
  · left
    refine ownIn_not_later Ar hq hc e ?_
    have : ownIn g.2.1.own e = true := ho
    rwa [hown] at this
  · rcases overlay_not_later hq hw hab hk with h | h
    · exact .inl h
    · right
      refine ⟨h, ?_⟩
      have hlast : Nat.beq (c + 1) (segmentCount n threads) = false := by
        cases hl : Nat.beq (c + 1) (segmentCount n threads)
        · rfl
        · simp only [mergeSkip, hl, ↓reduceIte, inRange] at h
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
          omega
      have hin : inRange g.2.1.next e = true := by
        simpa [mergeSkip, hlast] using h
      have hcr : e ∈ cellRange g.2.1.next.1 g.2.1.next.2 := by
        simp only [inRange, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hin
        simp only [cellRange, List.mem_range']
        exact ⟨e - g.2.1.next.1, by omega, by omega⟩
      have hpe := hnx hlast e hcr
      have hno : (toSegMem (si', g)).own e = false := by
        have hin' : p.InNext (bound n (segmentCount n threads) (c + 1)) e := by
          rw [hnext] at hin
          simp only [segInit] at hin
          rw [bounds_getD (Nat.succ_le_of_lt hc)] at hin
          simpa [inRange, Prediction.InNext] using hin
        cases hoe : (toSegMem (si', g)).own e
        · rfl
        · have : ownIn g.2.1.own e = true := hoe
          rw [hown] at this
          exact (next_not_owns Ar hq hc le_rfl hin' ((ownIn_segOwn hc).1 this)).elim
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hk
      replace ho : g.2.1.overlay e = some o := ho
      have hvo : (toSegMem (si', g)).view e = o.cell := by
        simp only [SegMem.view, hno, Bool.false_eq_true, ↓reduceIte]
        show ((g.2.1.overlay e).map (·.cell)).getD _ = _
        rw [ho]; rfl
      rw [ho] at hpe
      have hpc : predCell p ((bounds n (segmentCount n threads)).getD (c + 1) 0) e = o.cell :=
        hpe.symm
      have hnl := predCell_not_linked hq ((bounds n (segmentCount n threads)).getD (c + 1) 0) e
      rw [hpc] at hnl ⊢
      rw [← hvo] at hnl ⊢
      revert hv hnl
      cases ((toSegMem (si', g)).view e).state <;> simp

end Reach

/-! ## Segment `c + 1`'s predicted cells -/

namespace SegMem

variable {T : Type}

/-- **A predicate `EscGrows` keeps is kept by every segment operation.** -/
theorem escGrows_preserves [GPowTable T] [SharedGPowTable T] {P : SegMem T → Prop}
    (hP : ∀ s t, s.EscGrows t → P s → P t) : Preserves (M := SegMem T) P where
  ensure s c h := hP _ _ (ensure_escGrows s c) h
  written s c h := by
    show P (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2
    have := hP _ _ (observe_escGrows s c) h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show P (match s.observe c with | (x, s) => (x.word, s)).2
    have := hP _ _ (observe_escGrows s c) h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := hP _ _ (read_escGrows s c) h
  put s c v m' h e := by cases e; exact hP _ _ (put_escGrows s c v) h
  bump s c h := hP _ _ (bump_escGrows s c) h
  derefCell s a b m' h e := by cases e; exact hP _ _ (derefCell_escGrows s a b) h
  row s t h := hP _ _ (row_escGrows s t) h
  gNote s k h := hP _ _ (gNote_escGrows s k) h
  gGrow s k h := hP _ _ (gGrow_escGrows s k) h
  gPow s k h := hP _ _ (gPow_escGrows s k) h
  gLogBelow s x b h := hP _ _ (gLogBelow_escGrows s x b) h

end SegMem

section Held

variable [LawfulGPowTable T] {plan : Plan} {threads : Nat} {s v s' m t si si' : WalkState T}
  {p : Prediction Arg} {n c : Nat} {g : SegOut} {gs : List SegOut}

/-- **`hheldM`** (`mergeRel_of_merge`'s, without its unused premise): a cell of the next
segment's first frame predicted written is written in the merged memory with the predicted word:
segment `c + 1` started with it there, its own cell, and kept it. -/
theorem held_merged (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs)))
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g)))) {k : Nat}
    (hk : mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = true)
    (hP : (predCell p ((bounds n (segmentCount n threads)).getD (c + 1) 0) k).state = .written) :
    (m.1.cells k).state = .written ∧
      (m.1.cells k).word =
        (predCell p ((bounds n (segmentCount n threads)).getD (c + 1) 0) k).word := by
  set segs := segmentCount n threads with hsegs
  set bs := bounds n segs with hbs
  obtain ⟨hc1, hin⟩ := mergeSkip_next hc hw hk
  have hb : bs.getD (c + 1) 0 = bound n segs (c + 1) := bounds_getD (by omega)
  have h2 : 2 ≤ bound n segs (c + 1) := by
    have := firstIter_le_bound n segs (c + 1)
    simp only [firstIter] at this
    omega
  have hown1 : p.Owns (bound n segs (c + 1)) (bound n segs (c + 1 + 1)) k :=
    Prediction.next_owned p h2 (bound_lt_succ (segmentCount_le n threads) hc1) hin
  -- The predicted argument at `k`.
  have hfind : ∃ x ∈ predArgs p (bs.getD (c + 1) 0), x.1 = k ∧
      predCell p (bs.getD (c + 1) 0) k = x.2 := by
    unfold predCell at hP ⊢
    rcases hf : (predArgs p (bs.getD (c + 1) 0)).find? (·.1 == k) with _ | x
    · rw [hf] at hP; cases hP
    · exact ⟨x, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, by rw [hf]; rfl⟩
  obtain ⟨x, hx, hxk, hpx⟩ := hfind
  rw [hpx]
  -- Memory's cell is segment `c + 1`'s at its end.
  have hlen : gs.length = segs := by
    have := RunSegs.length hr
    rw [hbs, bounds_length] at this
    omega
  obtain ⟨g1, hg1⟩ : ∃ g1, gs[c + 1]? = some g1 :=
    ⟨gs[c + 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨-, -, hget⟩ := runSegs_get hr
  obtain ⟨si1, si1', hw1, -, -, -, -, hoff1, -⟩ := hget (c + 1) g1 hg1
  simp only [Nat.zero_add] at hw1 hoff1
  have hlater : Later p bs c k := ⟨c + 1, Nat.le_succ c, by rw [hbs, bounds_length]; omega,
    .inl ((ownIn_segOwn hc1).2 hown1)⟩
  have hm : m.1.cells k = si1'.1.cells k := by
    rw [hrel.cellsLater k hlater]
    refine hoff1.1 k ?_
    rintro ⟨j, hj, hj', hkj⟩
    have hjs : j < segs := by rw [hbs, bounds_length] at hj'; omega
    have := owns_unique Ar hq hjs hc1 (segCells_owns hq hjs hkj) hown1
    omega
  rw [hm]
  -- Segment `c + 1` started with the argument there and kept it, written.
  have hnd : ((predArgs p (bs.getD (c + 1) 0)).map (·.1)).Nodup := by
    have heq : (predArgs p (bs.getD (c + 1) 0)).map (·.1) =
        (p.args.map (·.1)).map ((p.start (bs.getD (c + 1) 0)).fp + ·) := by
      simp [predArgs, Function.comp_def]
    rw [heq]
    exact (prep_args_nodup hq).map fun _ _ h ↦ Nat.add_left_cancel h
  have hlow : low ≤ x.1 := by rw [hxk]; unfold Prediction.InNext at hin; omega
  have hstart : (segInit si1 p bs (c + 1)).1.1.cells k = x.2 := by
    simp only [segInit, Nat.add_one_ne_zero, ↓reduceIte]
    rw [← hxk]
    exact foldl_setArgs_mem _ _ hnd x hx hlow
  have hxw : x.2.state = .written := by rw [← hpx]; exact hP
  have hkeep := segWalk_pres (P := fun y ↦ (y.mem.cells k).state = .written ∧
      (y.mem.cells k).word = x.2.word)
    (SegMem.escGrows_preserves fun _ _ h hp ↦
      ⟨(h.cells k hp.1).1, (h.cells k hp.1).2.trans hp.2⟩) hw1
    (show ((segInit si1 p bs (c + 1)).1.1.cells k).state = .written ∧
        ((segInit si1 p bs (c + 1)).1.1.cells k).word = x.2.word from
      by rw [hstart]; exact ⟨hxw, rfl⟩)
  exact hkeep

end Held

/-! ## In `mergeRel_of_merge`'s form -/

section Forms

variable [LawfulGPowTable T] {plan : Plan} {threads : Nat} {s v si si' : WalkState T}
  {p : Prediction Arg} {n c : Nat} {g : SegOut}

omit [LawfulGPowTable T] in
/-- `mergeRel_of_merge`'s `hovG`. -/
theorem hovG_of (hq : prep (execDriver plan) threads s (.ready p n v))
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hab : g.2.1.abandoned = false) :
    ∀ k o, g.2.1.overlay k = some o →
      ¬ Later p (bounds n (segmentCount n threads)) (c + 1) k ∨
        mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = true :=
  fun _ _ ho ↦ overlay_not_later hq hw hab (by rw [ho]; rfl)

/-- `mergeRel_of_merge`'s `hlinkG`. -/
theorem hlinkG_of (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hab : g.2.1.abandoned = false) (hc : c < segmentCount n threads) {m m' : WalkState T}
    (hm : segMerge m g p ((bounds n (segmentCount n threads)).getD (c + 1) 0)
      (Nat.beq (c + 1) (segmentCount n threads)) = some m') :
    ∀ a b, Event.link a b ∈ g.2.1.events.toList →
      (¬ Later p (bounds n (segmentCount n threads)) (c + 1) a ∨
        (mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) a = true ∧
          (predCell p ((bounds n (segmentCount n threads)).getD (c + 1) 0) a).state =
            .written)) ∧
      (¬ Later p (bounds n (segmentCount n threads)) (c + 1) b ∨
        (mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) b = true ∧
          (predCell p ((bounds n (segmentCount n threads)).getD (c + 1) 0) b).state =
            .written)) :=
  fun a b he ↦ ⟨linkEnd_not_later hq Ar hw hab hc hm he a (by simp),
    linkEnd_not_later hq Ar hw hab hc hm he b (by simp)⟩

end Forms

/-! ## E2c's own links -/

omit [GPowTable T] [SharedGPowTable T] in
/-- **E2c's `hl` and `hr` for the own links**: at a segment's end with `LinkSym`, an own cell with
a link to an own cell is linked, so is the other, and the link goes back. -/
theorem ownLinks_of_linkSym {y : SegMem T} (h : y.LinkSym) {x z : Nat}
    (hx : y.own x = true) (hz : y.own z = true) (hxz : z ∈ y.seg.links x) :
    (y.mem.cells x).state = .linked ∧ (y.mem.cells z).state = .linked ∧ x ∈ y.seg.links z := by
  have hzx := h.2.2 x z hxz
  have h1 := h.2.1 x (List.ne_nil_of_mem hxz)
  have h2 := h.2.1 z (List.ne_nil_of_mem hzx)
  simp only [SegMem.view, hx, hz, ↓reduceIte] at h1 h2
  exact ⟨h1, h2, hzx⟩

end

end ProverAsm.Model.Segments
