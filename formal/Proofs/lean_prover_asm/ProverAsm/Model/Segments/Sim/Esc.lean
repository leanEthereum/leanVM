module

public import ProverAsm.Model.Segments.SegSim
public import ProverAsm.Model.Execute.Machine
public import ProverAsm.Model.Segments.Preserve

/-!
# C0: the simulation's escape is kept by every segment operation

A segment operation never lowers `abandoned`, only appends events, never changes a written own
cell (a store of another word gives up), and drops a link between own cells only in a spread,
which writes both cells with one word. So a machine that gave up, whose events are not a prefix of
the final ones, or that holds an own cell it does not end with, stays so.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Cell CellState GPowTable)

@[expose] public section

variable {T : Type}

/-- `t` is `s` after more operations: it abandoned if `s` did, its events extend `s`'s, its own
cells are the same and keep what they held written, and an own-cell escape of `s` is one of `t`
or `t` gave up. -/
structure SegMem.EscGrows (s t : SegMem T) : Prop where
  ab : s.seg.abandoned = true → t.seg.abandoned = true
  ev : s.seg.events.toList <+: t.seg.events.toList
  own : t.seg.own = s.seg.own
  cells : ∀ k, (s.mem.cells k).state = .written →
    (t.mem.cells k).state = .written ∧ (t.mem.cells k).word = (s.mem.cells k).word
  esc : ∀ ctx : SegCtx T, OwnOff ctx s → t.seg.abandoned = true ∨ OwnOff ctx t

namespace SegMem.EscGrows

theorem refl (s : SegMem T) : s.EscGrows s := ⟨id, List.prefix_refl _, rfl, fun _ h ↦ ⟨h, rfl⟩,
  fun _ h ↦ .inr h⟩

theorem trans {s t u : SegMem T} (h : s.EscGrows t) (h' : t.EscGrows u) : s.EscGrows u where
  ab := h'.ab ∘ h.ab
  ev := h.ev.trans h'.ev
  own := h'.own.trans h.own
  cells k hk := by
    obtain ⟨a, b⟩ := h.cells k hk
    obtain ⟨c, d⟩ := h'.cells k a
    exact ⟨c, d.trans b⟩
  esc ctx ho := by
    rcases h.esc ctx ho with hab | ho'
    · exact .inl (h'.ab hab)
    · exact h'.esc ctx ho'

theorem own_eq {s t : SegMem T} (h : s.EscGrows t) (c : Nat) : t.own c = s.own c := by
  simp [SegMem.own, h.own]

/-- Growth from facts about the fields, links only added. -/
theorem mk' {s t : SegMem T} (hab : s.seg.abandoned = true → t.seg.abandoned = true)
    (hev : s.seg.events.toList <+: t.seg.events.toList) (hown : t.seg.own = s.seg.own)
    (hcells : ∀ k, (s.mem.cells k).state = .written →
      (t.mem.cells k).state = .written ∧ (t.mem.cells k).word = (s.mem.cells k).word)
    (hlinks : ∀ k j, j ∈ s.seg.links k → j ∈ t.seg.links k) : s.EscGrows t where
  ab := hab
  ev := hev
  own := hown
  cells := hcells
  esc ctx h := by
    right
    have ho : ∀ k, t.own k = s.own k := by intro k; simp [SegMem.own, hown]
    rcases h with ⟨k, hk, hw, hne⟩ | ⟨k, j, hk, hj, hl, hnl, hne⟩
    · refine .inl ⟨k, (ho k).trans hk, (hcells k hw).1, ?_⟩
      rintro ⟨h1, h2⟩
      exact hne ⟨h1, h2.trans (hcells k hw).2⟩
    · exact .inr ⟨k, j, (ho k).trans hk, (ho j).trans hj, hlinks k j hl, hnl, hne⟩

/-- Growth where memory and links are the same. -/
theorem of_eq {s t : SegMem T} (h1 : t.seg.abandoned = s.seg.abandoned)
    (h2 : t.seg.events = s.seg.events) (h3 : t.seg.own = s.seg.own) (h4 : t.mem = s.mem)
    (h5 : t.seg.links = s.seg.links) : s.EscGrows t :=
  mk' (fun h ↦ h1 ▸ h) (by rw [h2]) h3 (fun k h ↦ by rw [h4]; exact ⟨h, rfl⟩)
    (fun k j h ↦ by rw [h5]; exact h)

theorem esc' {ctx : SegCtx T} {s t : SegMem T} (h : s.EscGrows t) (hs : SegEsc ctx s) :
    SegEsc ctx t := by
  rcases hs with hs | hs | hs
  · exact .inl (h.ab hs)
  · exact .inr (.inl fun ht ↦ hs (h.ev.trans ht))
  · rcases h.esc ctx hs with h | h
    · exact .inl h
    · exact .inr (.inr h)

end SegMem.EscGrows

namespace SegMem

open EscGrows

theorem abandon_escGrows (s : SegMem T) : s.EscGrows s.abandon :=
  mk' (fun _ ↦ rfl) (List.prefix_refl _) rfl (fun _ h ↦ ⟨h, rfl⟩) (fun _ _ h ↦ h)

theorem event_escGrows (s : SegMem T) (e : Event) : s.EscGrows (s.event e) :=
  mk' id (by simp [event]) rfl (fun _ h ↦ ⟨h, rfl⟩) (fun _ _ h ↦ h)

theorem over_escGrows (s : SegMem T) (c : Nat) : s.EscGrows (s.over c).2 := by
  unfold over
  split
  · refine (abandon_escGrows s).trans ?_
    dsimp only
    split <;> exact of_eq rfl rfl rfl rfl rfl
  · dsimp only
    split <;> exact of_eq rfl rfl rfl rfl rfl

theorem slot_escGrows (s : SegMem T) (c : Nat) : s.EscGrows (s.slot c).2 := by
  unfold slot; split
  · exact refl s
  · exact over_escGrows s c

theorem slot_ownEq {s : SegMem T} {c : Nat} (h : s.own c = true) :
    (s.slot c).1 = s.mem.cells c ∧ (s.slot c).2 = s := by
  simp [slot, h]

theorem setSlot_escGrows (s : SegMem T) (c : Nat) (x : Cell)
    (h : s.own c = true → (s.mem.cells c).state = .written →
      x.state = .written ∧ x.word = (s.mem.cells c).word) : s.EscGrows (s.setSlot c x) := by
  unfold setSlot; split
  · rename_i ho
    refine mk' id (List.prefix_refl _) rfl (fun k hk ↦ ?_) (fun _ _ h ↦ h)
    by_cases e : k = c
    · subst e; simpa using h ho hk
    · simpa [e] using hk
  · exact of_eq rfl rfl rfl rfl rfl

theorem setSlot_cell (s : SegMem T) (c : Nat) (x : Cell) (h : s.own c = true) :
    (s.setSlot c x).mem.cells c = x := by
  simp [setSlot, h]

/-- `slot` then `setSlot` of a function of the cell, which keeps a written own cell. -/
theorem slot_set_escGrows (s : SegMem T) (c : Nat) (f : Cell → Cell)
    (hf : s.own c = true → (s.mem.cells c).state = .written →
      (f (s.mem.cells c)).state = .written ∧ (f (s.mem.cells c)).word = (s.mem.cells c).word) :
    s.EscGrows ((s.slot c).2.setSlot c (f (s.slot c).1)) := by
  by_cases ho : s.own c = true
  · rw [(slot_ownEq ho).1, (slot_ownEq ho).2]
    exact setSlot_escGrows s c _ (hf)
  · refine (slot_escGrows s c).trans (setSlot_escGrows _ _ _ fun h ↦ ?_)
    rw [(slot_escGrows s c).own_eq] at h
    exact absurd h ho

theorem ensure_escGrows (s : SegMem T) (c : Nat) : s.EscGrows (s.ensure c) :=
  of_eq rfl rfl rfl rfl rfl

theorem observe_escGrows (s : SegMem T) (c : Nat) : s.EscGrows (s.observe c).2 := by
  unfold observe
  have h1 := slot_escGrows s c
  generalize s.slot c = pp at h1 ⊢
  obtain ⟨x, s'⟩ := pp
  refine h1.trans ?_
  dsimp only
  split <;> first
    | exact refl _
    | (split <;> first | exact abandon_escGrows _ | exact event_escGrows _ _)
    | exact abandon_escGrows _
    | exact event_escGrows _ _

/-- A store keeps the escape's facts and, unless it gave up, leaves an own cell written. -/
theorem store_spec (s : SegMem T) (c : Nat) (v : E) :
    s.EscGrows (s.store c v).2 ∧ ((s.store c v).2.seg.abandoned = true ∨
      (s.own c = true → ((s.store c v).2.mem.cells c).state = .written ∧
        ((s.store c v).2.mem.cells c).word = v)) := by
  unfold store
  have h1 := slot_escGrows s c
  have h2 := slot_set_escGrows s c (fun x ↦ { x with word := v, state := .written })
  generalize hp : s.slot c = pp at h1 h2 ⊢
  obtain ⟨x, s'⟩ := pp
  dsimp only at h1 h2 ⊢
  split
  · rename_i hc
    exact ⟨h1.trans (abandon_escGrows _), .inl rfl⟩
  · rename_i hc
    have hf : s.own c = true → (s.mem.cells c).state = .written →
        ({ x with word := v, state := .written } : Cell).state = .written ∧
        ({ x with word := v, state := .written } : Cell).word = (s.mem.cells c).word := by
      intro ho hw
      have hx := (slot_ownEq ho).1
      rw [hp] at hx
      dsimp only at hx
      subst hx
      refine ⟨rfl, ?_⟩
      by_contra hne
      exact hc ⟨hw, fun e ↦ hne e.symm⟩
    have h3 := h2 hf
    have hso : s.own c = true → s' = s := fun ho ↦ by
      have := (slot_ownEq ho).2; rw [hp] at this; exact this
    refine ⟨?_, ?_⟩
    · split
      · exact h3.trans (event_escGrows _ _)
      · exact h3
    · right
      intro ho
      have := setSlot_cell s' c { x with word := v, state := .written } (by rw [hso ho]; exact ho)
      split <;> exact ⟨congrArg Cell.state this, congrArg Cell.word this⟩

theorem store_escGrows (s : SegMem T) (c : Nat) (v : E) : s.EscGrows (s.store c v).2 :=
  (store_spec s c v).1

theorem spreadTo_spec (v : E) (ps : List Nat) : ∀ (acc : List Nat × SegMem T),
    acc.2.EscGrows (spreadTo v ps acc).2 ∧
    (∀ q ∈ (spreadTo v ps acc).1, q ∈ acc.1 ∨ q ∈ ps) ∧
    ((spreadTo v ps acc).2.seg.abandoned = true ∨ ∀ p ∈ ps, acc.2.own p = true →
      ((spreadTo v ps acc).2.mem.cells p).state = .written ∧
      ((spreadTo v ps acc).2.mem.cells p).word = v) := by
  induction ps with
  | nil =>
    intro acc
    exact ⟨EscGrows.refl _, fun q hq ↦ .inl hq, .inr fun p hp ↦ absurd hp (by simp)⟩
  | cons p ps ih =>
    intro acc
    unfold spreadTo
    have hs := store_spec acc.2 p v
    generalize hr : acc.2.store p v = r at hs
    obtain ⟨l, s'⟩ := r
    dsimp only at hs ⊢
    obtain ⟨hg, hab⟩ := hs
    obtain ⟨i1, i2, i3⟩ := ih (if l = true then p :: acc.1 else acc.1, s')
    refine ⟨hg.trans i1, ?_, ?_⟩
    · intro q hq
      rcases i2 q hq with h | h
      · split at h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr (List.mem_cons_self ..)
          · exact .inl h
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
    · by_cases hend : (spreadTo v ps (if l = true then p :: acc.1 else acc.1, s')).2.seg.abandoned
        = true
      · exact .inl hend
      · right
        intro q hq ho
        rcases List.mem_cons.1 hq with rfl | hq
        · rcases hab with hab | hab
          · exact absurd (i1.ab hab) hend
          · have := i1.cells q (hab ho).1
            exact ⟨this.1, this.2.trans (hab ho).2⟩
        · rcases i3 with h | h
          · exact absurd h hend
          · exact h q hq (by rw [hg.own_eq]; exact ho)

theorem spreadLoop_escGrows (v : E) : ∀ (n : Nat) (l : List Nat) (s : SegMem T),
    (s.seg.abandoned = true ∨ ∀ c ∈ l, s.own c = true →
      (s.mem.cells c).state = .written ∧ (s.mem.cells c).word = v) →
    s.EscGrows (spreadLoop v n l s)
  | 0, _, s, _ => refl s
  | _ + 1, [], s, _ => refl s
  | n + 1, c :: todo, s, hinv => by
    unfold spreadLoop
    obtain ⟨g1, g2, g3⟩ := spreadTo_spec v (s.seg.links c)
      (todo, { s with seg.links := setAt s.seg.links c [] })
    generalize spreadTo v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] })
      = r at g1 g2 g3 ⊢
    obtain ⟨todo', s''⟩ := r
    dsimp only at g1 g2 g3 ⊢
    have hss : s.EscGrows s'' := by
      refine ⟨g1.ab, g1.ev, g1.own, g1.cells, ?_⟩
      intro ctx hoff
      by_cases hab : s''.seg.abandoned = true
      · exact .inl hab
      · have hs : s.seg.abandoned ≠ true := fun h ↦ hab (g1.ab h)
        have hinv' : ∀ c' ∈ c :: todo, s.own c' = true →
            (s.mem.cells c').state = .written ∧ (s.mem.cells c').word = v := by
          rcases hinv with h | h
          · exact absurd h hs
          · exact h
        rcases hoff with hd1 | ⟨k, j, hk, hj, hl, hnl, hne⟩
        · exact g1.esc ctx (.inl hd1)
        · by_cases hkc : k = c
          · subst hkc
            have hcv := hinv' k (List.mem_cons_self ..) hk
            have hjv : (s''.mem.cells j).state = .written ∧ (s''.mem.cells j).word = v := by
              rcases g3 with h | h
              · exact absurd h hab
              · exact h j hl hj
            have hkv := g1.cells k hcv.1
            have hk'' : s''.own k = true := by rw [g1.own_eq]; exact hk
            have hj'' : s''.own j = true := by rw [g1.own_eq]; exact hj
            right
            by_cases e1 : (ctx.ownEnd k).state = .written ∧ (ctx.ownEnd k).word = v
            · by_cases e2 : (ctx.ownEnd j).state = .written ∧ (ctx.ownEnd j).word = v
              · exact absurd ⟨e1.1, e2.1, e1.2.trans e2.2.symm⟩ hne
              · refine .inl ⟨j, hj'', hjv.1, fun ⟨a, b⟩ ↦ e2 ⟨a, b.trans hjv.2⟩⟩
            · refine .inl ⟨k, hk'', hkv.1, fun ⟨a, b⟩ ↦ e1 ⟨a, b.trans (hkv.2.trans hcv.2)⟩⟩
          · exact g1.esc ctx (.inr ⟨k, j, hk, hj, by simpa [setAt, hkc] using hl, hnl, hne⟩)
    refine hss.trans (spreadLoop_escGrows v n todo' s'' ?_)
    by_cases hab : s''.seg.abandoned = true
    · exact .inl hab
    · right
      intro q hq ho
      have hs : s.seg.abandoned ≠ true := fun h ↦ hab (g1.ab h)
      have ho' : s.own q = true := by
        have := g1.own_eq q; rw [this] at ho; exact ho
      rcases g2 q hq with h | h
      · have h5 := hinv.resolve_left hs q (List.mem_cons_of_mem _ h) ho'
        have h6 := g1.cells q h5.1
        exact ⟨h6.1, h6.2.trans h5.2⟩
      · rcases g3 with h' | h'
        · exact absurd h' hab
        · exact h' q h ho'

theorem spread_escGrows (s : SegMem T) (c : Nat) (v : E)
    (h : s.seg.abandoned = true ∨ (s.own c = true →
      (s.mem.cells c).state = .written ∧ (s.mem.cells c).word = v)) : s.EscGrows (s.spread c v) := by
  refine spreadLoop_escGrows _ _ _ _ ?_
  rcases h with h | h
  · exact .inl h
  · exact .inr fun q hq ho ↦ by rw [List.mem_singleton.1 hq] at ho ⊢; exact h ho

theorem linkTo_escGrows (s : SegMem T) (x y : Nat) : s.EscGrows (s.linkTo x y) := by
  unfold linkTo
  dsimp only
  refine (ensure_escGrows s x).trans ?_
  generalize s.ensure x = s1
  have h1 := slot_escGrows s1 x
  generalize hp : s1.slot x = pp at h1 ⊢
  obtain ⟨c, s2⟩ := pp
  dsimp only at h1 ⊢
  refine h1.trans ?_
  have : s2.EscGrows (if c.state = .unwritten then s2.setSlot x { c with state := .linked } else s2) := by
    split
    · rename_i hu
      refine setSlot_escGrows _ _ _ fun ho hw ↦ ?_
      have ho1 : s1.own x = true := by rw [← h1.own_eq]; exact ho
      have hc := (slot_ownEq ho1).1
      have hs := (slot_ownEq ho1).2
      rw [hp] at hc hs
      dsimp only at hc hs
      subst hs
      rw [hc] at hu
      exact absurd hw (by simp [hu])
    · exact refl _
  refine this.trans ?_
  generalize (if c.state = .unwritten then s2.setSlot x { c with state := .linked } else s2) = s3
  refine mk' id (List.prefix_refl _) rfl (fun _ h ↦ ⟨h, rfl⟩) fun k j h ↦ ?_
  simp only [setAt]
  split_ifs with hk
  · subst hk; simp [h]
  · exact h

theorem link_escGrows (s : SegMem T) (a b : Nat) : s.EscGrows (s.link a b) :=
  (linkTo_escGrows s a b).trans (linkTo_escGrows _ b a)

theorem put_escGrows (s : SegMem T) (c : Nat) (v : E) : s.EscGrows (s.put c v) := by
  unfold put
  dsimp only
  refine (ensure_escGrows s c).trans ?_
  have hs := store_spec (s.ensure c) c v
  generalize hr : (s.ensure c).store c v = r at hs
  obtain ⟨l, s2⟩ := r
  dsimp only at hs ⊢
  refine hs.1.trans ?_
  split
  · refine spread_escGrows _ _ _ ?_
    rcases hs.2 with h | h
    · exact .inl h
    · exact .inr fun ho ↦ h (by rw [hs.1.own_eq] at ho; exact ho)
  · exact refl _

theorem bump_escGrows (s : SegMem T) (c : Nat) : s.EscGrows (s.bump c).2 := by
  unfold bump
  dsimp only
  refine (ensure_escGrows s c).trans ?_
  generalize s.ensure c = s1
  have h1 := slot_set_escGrows s1 c (fun x ↦ { x with count := x.count + 1 }) (fun _ h ↦ ⟨h, rfl⟩)
  generalize s1.slot c = pp at h1 ⊢
  obtain ⟨x, s2⟩ := pp
  dsimp only at h1 ⊢
  refine h1.trans ?_
  split <;> exact of_eq rfl rfl rfl rfl rfl

theorem read_escGrows (s : SegMem T) (c : Nat) : s.EscGrows (s.read c).2.2 := by
  unfold read
  dsimp only
  refine (ensure_escGrows s c).trans ?_
  generalize s.ensure c = s1
  have h1 := slot_escGrows s1 c
  generalize s1.slot c = pp at h1 ⊢
  obtain ⟨x, s2⟩ := pp
  dsimp only at h1 ⊢
  refine h1.trans ?_
  have : s2.EscGrows (if x.state ≠ .written then s2.abandon else s2) := by
    split
    · exact abandon_escGrows _
    · exact refl _
  exact this.trans (bump_escGrows _ _)

theorem derefCell_escGrows (s : SegMem T) (a b : Nat) : s.EscGrows (s.derefCell a b) := by
  unfold derefCell
  dsimp only
  have h0 : s.EscGrows (if !(s.own a && s.own b) then s.event (.link a b) else s) := by
    split
    · exact event_escGrows _ _
    · exact refl _
  refine h0.trans ?_
  generalize (if !(s.own a && s.own b) then s.event (.link a b) else s) = s1
  have h2 := slot_escGrows s1 a
  generalize s1.slot a = pp at h2 ⊢
  obtain ⟨c2, s2⟩ := pp
  dsimp only at h2 ⊢
  refine h2.trans ?_
  have h3 := slot_escGrows s2 b
  generalize s2.slot b = pp at h3 ⊢
  obtain ⟨c3, s3⟩ := pp
  dsimp only at h3 ⊢
  refine h3.trans ?_
  split
  · exact put_escGrows _ _ _
  · split
    · exact put_escGrows _ _ _
    · exact link_escGrows _ _ _

theorem row_escGrows (s : SegMem T) (t : Nat) : s.EscGrows (s.row t) := of_eq rfl rfl rfl rfl rfl

variable [GPowTable T] [SharedGPowTable T]

theorem gNote_escGrows (s : SegMem T) (k : Nat) : s.EscGrows (s.gNote k) := by
  unfold gNote; split
  · exact of_eq rfl rfl rfl rfl rfl
  · exact abandon_escGrows _

omit [GPowTable T] in
theorem gGrow_escGrows (s : SegMem T) (k : Nat) : s.EscGrows (s.gGrow k) := by
  unfold gGrow; split
  · exact refl _
  · exact abandon_escGrows _

theorem gPow_escGrows (s : SegMem T) (k : Nat) : s.EscGrows (s.gPow k).2 := by
  unfold gPow; split
  · exact refl _
  · exact abandon_escGrows _

omit [GPowTable T] in
theorem gLogBelow_escGrows (s : SegMem T) (x : K) (b : Nat) : s.EscGrows (s.gLogBelow x b).2 := by
  unfold gLogBelow
  split
  · exact refl _
  · split
    · exact refl _
    · split <;> exact of_eq rfl rfl rfl rfl rfl

end SegMem

/-- **C0.** Every segment operation keeps the escape: `abandoned` only rises, events only grow,
and an own cell it does not end with stays so. -/
theorem segEsc_preserves (ctx : SegCtx T) [GPowTable T] [SharedGPowTable T] :
    Execute.Preserves (SegEsc (T := T) ctx) where
  ensure m c h := (SegMem.ensure_escGrows m c).esc' h
  written m c h := (SegMem.observe_escGrows m c).esc' h
  get m c h := (SegMem.observe_escGrows m c).esc' h
  read m c h := (SegMem.read_escGrows m c).esc' h
  put m c v m' h hp := by
    cases hp; exact (SegMem.put_escGrows m c v).esc' h
  bump m c h := (SegMem.bump_escGrows m c).esc' h
  derefCell m a b m' h hp := by
    cases hp; exact (SegMem.derefCell_escGrows m a b).esc' h
  row m t h := (SegMem.row_escGrows m t).esc' h
  gNote m k h := (SegMem.gNote_escGrows m k).esc' h
  gGrow m k h := (SegMem.gGrow_escGrows m k).esc' h
  gPow m k h := (SegMem.gPow_escGrows m k).esc' h
  gLogBelow m x b h := (SegMem.gLogBelow_escGrows m x b).esc' h

end

end ProverAsm.Model.Segments
