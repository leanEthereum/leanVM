module

public import ProverAsm.Model.Segments.SegHist
public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.Link

/-!
# Every operation keeps where the serial links come from and go (`segHist_keeps`)

A serial link is `t`'s, one between own cells the segment holds, or a `link` event's
(`SegHist.serialLinks`); each of those stays a serial link or ends with both cells written with
one word (`tLinks`, `ownLinks`, `evLinks`).

- An operation adds a serial link only in `deref_cell`, when the serial memory holds both cells
  unwritten; the segment then sees both unwritten too (`SegSim`), so it links them (two own
  cells) or has recorded the `link` event. Events only grow (`EscGrows`).
- A segment drops a link only in a `put`'s spread, from an own cell it then holds written
  (`LinksKept`), unless it gave up; serially that cell is written, and a written cell has no links
  (`MemRel.links`), so the serial link is gone as well.
- Serially, a written cell keeps its word, and a link disappears only in a spread, which writes
  both its cells with the stored word (`CellKeep`). After a whole `deref_cell` its two cells are
  linked or written with one word (`derefCell_keep`), which covers the link it adds, its event,
  and its segment link.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState GPowTable LawfulGPowTable MemRel Machine)

@[expose] public section

namespace HistSim

variable {T : Type}

/-! ### The segment drops a link only from an own cell it holds written -/

/-- `t` is `s` after more operations, and each link from an own cell of `s` is still `t`'s, or `t`
gave up, or holds the cell written. -/
structure LinksKept (s t : SegMem T) : Prop where
  own : t.seg.own = s.seg.own
  ab : s.seg.abandoned = true → t.seg.abandoned = true
  cells : ∀ k, (s.mem.cells k).state = .written → (t.mem.cells k).state = .written
  keep : ∀ k j, s.own k = true → j ∈ s.seg.links k →
    j ∈ t.seg.links k ∨ t.seg.abandoned = true ∨ (t.mem.cells k).state = .written

namespace LinksKept

theorem own_eq {s t : SegMem T} (h : LinksKept s t) (k : Nat) : t.own k = s.own k := by
  simp [SegMem.own, h.own]

theorem of_links {s t : SegMem T} (hg : s.EscGrows t)
    (hl : ∀ k j, j ∈ s.seg.links k → j ∈ t.seg.links k) : LinksKept s t :=
  ⟨hg.own, hg.ab, fun k h ↦ (hg.cells k h).1, fun k j _ hj ↦ .inl (hl k j hj)⟩

theorem refl (s : SegMem T) : LinksKept s s := of_links (.refl s) fun _ _ ↦ id

theorem trans {s t u : SegMem T} (h : LinksKept s t) (h' : LinksKept t u) : LinksKept s u := by
  refine ⟨h'.own.trans h.own, h'.ab ∘ h.ab, fun k hk ↦ h'.cells k (h.cells k hk),
    fun k j hk hj ↦ ?_⟩
  rcases h.keep k j hk hj with hj | ha | hw
  · exact h'.keep k j (by rw [h.own_eq]; exact hk) hj
  · exact .inr (.inl (h'.ab ha))
  · exact .inr (.inr (h'.cells k hw))

end LinksKept

open SegMem SegMem.EscGrows

theorem observe_links (s : SegMem T) (c : Nat) :
    (s.observe c).2.seg.links = s.seg.links ∧
      ∃ X, (s.observe c).2.seg.events.toList = s.seg.events.toList ++ X ∧
        ∀ a b, Event.link a b ∉ X := by
  unfold SegMem.observe
  have h1 := slot_links s c
  have h2 := SegMem.slot_events s c
  generalize s.slot c = pp at h1 h2 ⊢
  obtain ⟨x, s'⟩ := pp
  dsimp only at h1 h2 ⊢
  have hu : ∃ X, (s'.event (.unwritten c)).seg.events.toList = s.seg.events.toList ++ X ∧
      ∀ a b, Event.link a b ∉ X := ⟨[.unwritten c], by simp [SegMem.event, h2], by simp⟩
  have h0 : ∃ X, s'.seg.events.toList = s.seg.events.toList ++ X ∧ ∀ a b, Event.link a b ∉ X :=
    ⟨[], by simp [h2], by simp⟩
  split <;> (try split) <;> first
    | exact ⟨h1, h0⟩
    | exact ⟨h1, hu⟩

theorem bump_links (s : SegMem T) (c : Nat) :
    (s.bump c).2.seg.links = s.seg.links ∧ (s.bump c).2.seg.events = s.seg.events := by
  unfold SegMem.bump
  dsimp only
  have h1 := slot_links (s.ensure c) c
  have h2 := SegMem.slot_events (s.ensure c) c
  generalize (s.ensure c).slot c = pp at h1 h2 ⊢
  obtain ⟨x, s2⟩ := pp
  dsimp only at h1 h2 ⊢
  have h3 := setSlot_links (s := s2) c { x with count := x.count + 1 }
  have h4 : (s2.setSlot c { x with count := x.count + 1 }).seg.events = s2.seg.events := by
    unfold SegMem.setSlot; split <;> rfl
  split <;> exact ⟨h3.trans h1, h4.trans h2⟩

theorem read_links (s : SegMem T) (c : Nat) :
    (s.read c).2.2.seg.links = s.seg.links ∧ (s.read c).2.2.seg.events = s.seg.events := by
  unfold SegMem.read
  dsimp only
  have h1 := slot_links (s.ensure c) c
  have h2 := SegMem.slot_events (s.ensure c) c
  generalize (s.ensure c).slot c = pp at h1 h2 ⊢
  obtain ⟨x, s2⟩ := pp
  dsimp only at h1 h2 ⊢
  have h3 : (if x.state ≠ .written then s2.abandon else s2).seg.links = s2.seg.links ∧
      (if x.state ≠ .written then s2.abandon else s2).seg.events = s2.seg.events := by
    split <;> exact ⟨rfl, rfl⟩
  have h4 := bump_links (if x.state ≠ .written then s2.abandon else s2) c
  generalize (if x.state ≠ .written then s2.abandon else s2).bump c = pp at h4 ⊢
  obtain ⟨n, s3⟩ := pp
  exact ⟨h4.1.trans (h3.1.trans h1), h4.2.trans (h3.2.trans h2)⟩

/-- A spread drops only the links of the cells on its stack, which it writes. -/
theorem spreadLoop_kept (v : E) : ∀ (n : Nat) (l : List Nat) (s : SegMem T),
    (s.seg.abandoned = true ∨ ∀ c ∈ l, s.own c = true →
      (s.mem.cells c).state = .written ∧ (s.mem.cells c).word = v) →
    LinksKept s (spreadLoop v n l s)
  | 0, _, s, _ => .refl s
  | _ + 1, [], s, _ => .refl s
  | n + 1, c :: todo, s, hinv => by
    unfold SegMem.spreadLoop
    obtain ⟨g1, g2, g3⟩ := spreadTo_spec v (s.seg.links c)
      (todo, { s with seg.links := setAt s.seg.links c [] })
    have hfr := (spreadTo_frame v (s.seg.links c) todo
      ({ s with seg.links := setAt s.seg.links c [] } : SegMem T)).2.2
    generalize spreadTo v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] })
      = r at g1 g2 g3 hfr ⊢
    obtain ⟨todo', s''⟩ := r
    dsimp only at g1 g2 g3 hfr ⊢
    have hk1 : LinksKept s s'' := by
      refine ⟨g1.own, g1.ab, fun k h ↦ (g1.cells k h).1, fun k j hk hj ↦ ?_⟩
      by_cases hkc : k = c
      · subst hkc
        rcases hinv with h | h
        · exact .inr (.inl (g1.ab h))
        · exact .inr (.inr (g1.cells k (h k (List.mem_cons_self ..) hk).1).1)
      · left
        rw [hfr]
        simpa [setAt, hkc] using hj
    refine hk1.trans (spreadLoop_kept v n todo' s'' ?_)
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

theorem put_kept (s : SegMem T) (c : Nat) (v : E) : LinksKept s (s.put c v) := by
  unfold SegMem.put
  dsimp only
  have h0 : LinksKept s (s.ensure c) := .of_links (ensure_escGrows s c) fun _ _ ↦ id
  refine h0.trans ?_
  have hs := store_spec (s.ensure c) c v
  have hl := store_links (s.ensure c) c v
  generalize (s.ensure c).store c v = r at hs hl
  obtain ⟨l, s2⟩ := r
  dsimp only at hs hl ⊢
  refine (LinksKept.of_links hs.1 fun k j hj ↦ by rw [hl]; exact hj).trans ?_
  split
  · refine spreadLoop_kept v _ _ _ ?_
    rcases hs.2 with h | h
    · exact .inl h
    · exact .inr fun q hq ho ↦ by
        rw [List.mem_singleton.1 hq] at ho ⊢
        exact h (by rw [hs.1.own_eq] at ho; exact ho)
  · exact .refl _

theorem pre_links (s : SegMem T) (a b : Nat) :
    (LinkSim.pre s a b).seg.links = s.seg.links := by
  unfold LinkSim.pre
  rw [slot_links, slot_links]
  split <;> rfl

theorem pre_escGrows (s : SegMem T) (a b : Nat) : s.EscGrows (LinkSim.pre s a b) := by
  unfold LinkSim.pre
  have h0 : s.EscGrows (if (!(s.own a && s.own b)) = true then s.event (.link a b) else s) := by
    split
    · exact event_escGrows _ _
    · exact .refl _
  exact (h0.trans (slot_escGrows _ a)).trans (slot_escGrows _ b)

theorem derefCell_kept (s : SegMem T) (a b : Nat) : LinksKept s (s.derefCell a b) := by
  rw [LinkSim.derefCell_eq]
  have hpre : LinksKept s (LinkSim.pre s a b) :=
    .of_links (pre_escGrows s a b) fun k j hj ↦ by rw [pre_links]; exact hj
  refine hpre.trans ?_
  split
  · exact put_kept _ _ _
  · split
    · exact put_kept _ _ _
    · exact .of_links (link_escGrows _ a b) fun k j hj ↦ LinkSim.mem_link_links.2 (.inl hj)

/-- A `deref_cell`'s segment links: the old ones, or the two it links. -/
theorem pre_clean {s : SegMem T} (h : s.Clean) (a b : Nat) : (LinkSim.pre s a b).Clean := by
  unfold LinkSim.pre
  refine SegMem.Clean.slot (SegMem.Clean.slot ?_ a) b
  split
  · exact h.event _
  · exact h

theorem derefCell_links {s : SegMem T} (hc : s.Clean) (a b : Nat) {k j : Nat}
    (h : j ∈ (s.derefCell a b).seg.links k) :
    j ∈ s.seg.links k ∨ (k = a ∧ j = b) ∨ (k = b ∧ j = a) := by
  rw [LinkSim.derefCell_eq] at h
  have hput : ∀ c v, j ∈ ((LinkSim.pre s a b).put c v).seg.links k → j ∈ s.seg.links k := by
    intro c v hj
    have := (SegMem.wrote_put (LinkSim.pre s a b) (pre_clean hc a b) c v).1.links k j hj
    change j ∈ (LinkSim.pre s a b).seg.links k at this
    rwa [pre_links] at this
  split at h
  · exact .inl (hput _ _ h)
  · split at h
    · exact .inl (hput _ _ h)
    · rcases LinkSim.mem_link_links.1 h with h | h
      · rw [pre_links] at h; exact .inl h
      · exact .inr h

/-- A `deref_cell`'s link events: the old ones, or its own. -/
theorem derefCell_events {s : SegMem T} (hc : s.Clean) (a b : Nat) {x z : Nat}
    (h : Event.link x z ∈ (s.derefCell a b).seg.events.toList) :
    Event.link x z ∈ s.seg.events.toList ∨ (x = a ∧ z = b) := by
  have hpre : Event.link x z ∈ (LinkSim.pre s a b).seg.events.toList →
      Event.link x z ∈ s.seg.events.toList ∨ (x = a ∧ z = b) := by
    unfold LinkSim.pre
    rw [SegMem.slot_events, SegMem.slot_events]
    split
    · simp only [SegMem.event, Array.toList_push, List.mem_append, List.mem_singleton,
        Event.link.injEq]
      exact id
    · exact .inl
  rw [LinkSim.derefCell_eq] at h
  have hput : ∀ c v, Event.link x z ∈ ((LinkSim.pre s a b).put c v).seg.events.toList →
      Event.link x z ∈ (LinkSim.pre s a b).seg.events.toList := by
    intro c v hm
    obtain ⟨X, hX, hXp⟩ := (SegMem.wrote_put (LinkSim.pre s a b) (pre_clean hc a b) c v).1.events
    rw [hX, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hm
    · obtain ⟨p, -, e⟩ := hXp _ hm
      cases e
  split at h
  · exact hpre (hput _ _ h)
  · split at h
    · exact hpre (hput _ _ h)
    · rw [(LinkSim.link_events _ a b).1] at h
      exact hpre h

/-! ### The serial side -/

/-- What a serial step keeps: `used`, a written cell with its word, and each link, or both its
cells written with one word. -/
structure CellKeep (m m' : Mem T) : Prop where
  used : m.used ≤ m'.used
  cells : ∀ k, (m.cells k).state = .written →
    (m'.cells k).state = .written ∧ (m'.cells k).word = (m.cells k).word
  links : ∀ a b, b ∈ m.links a → b ∈ m'.links a ∨ ((m'.cells a).state = .written ∧
    (m'.cells b).state = .written ∧ (m'.cells a).word = (m'.cells b).word)

namespace CellKeep

theorem of_eq {m m' : Mem T} (hu : m.used ≤ m'.used)
    (hc : ∀ k, (m.cells k).state = .written → m'.cells k = m.cells k)
    (hl : m'.links = m.links) : CellKeep m m' :=
  ⟨hu, fun k hk ↦ by rw [hc k hk]; exact ⟨hk, rfl⟩, fun a b h ↦ .inl (by rw [hl]; exact h)⟩

theorem refl (m : Mem T) : CellKeep m m := of_eq le_rfl (fun _ _ ↦ rfl) rfl

theorem trans {m m' m'' : Mem T} (h : CellKeep m m') (h' : CellKeep m' m'') : CellKeep m m'' := by
  refine ⟨h.used.trans h'.used, fun k hk ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h.cells k hk
    obtain ⟨h3, h4⟩ := h'.cells k h1
    exact ⟨h3, h4.trans h2⟩
  · rcases h.links a b hab with hab | ⟨ha, hb, hw⟩
    · exact h'.links a b hab
    · obtain ⟨h1, h2⟩ := h'.cells a ha
      obtain ⟨h3, h4⟩ := h'.cells b hb
      exact .inr ⟨h1, h3, h2.trans (hw.trans h4.symm)⟩

end CellKeep

theorem store_keep {m m' : Mem T} {c : Nat} {v : E} {l : Bool} (h : m.store c v = .ok (l, m')) :
    CellKeep m m' ∧ (m'.cells c).state = .written ∧ (m'.cells c).word = v ∧
      m'.links = m.links := by
  rw [Execute.store_eq] at h
  split at h
  · cases h
  · rename_i hn
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hu : m.used ≤ (m.ensure c).used := by rw [Mem.used_ensure]; omega
    refine ⟨⟨by simpa using hu, fun k hk ↦ ?_, fun a b hab ↦ .inl (by simpa using hab)⟩,
      by simp, by simp, by simp⟩
    by_cases hkc : k = c
    · subst hkc
      have hw : (m.cells k).word = v := by
        by_contra hne; exact hn ⟨hk, hne⟩
      simp [hw]
    · simp [hkc, hk]

theorem spreadTo_keep {v : E} : ∀ {ps todo : List Nat} {m : Mem T} {q : List Nat × Mem T},
    Mem.spreadTo v ps (todo, m) = .ok q →
    CellKeep m q.2 ∧ q.2.links = m.links ∧
      (∀ p ∈ ps, (q.2.cells p).state = .written ∧ (q.2.cells p).word = v) ∧
      ∀ x ∈ q.1, x ∈ todo ∨ x ∈ ps
  | [], todo, m, q, h => by
    cases h
    exact ⟨.refl m, rfl, fun _ h ↦ absurd h (by simp), fun x hx ↦ .inl hx⟩
  | p :: ps, todo, m, q, h => by
    simp only [Mem.spreadTo, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      obtain ⟨l, m1⟩ := r
      obtain ⟨k1, w1, w2, l1⟩ := store_keep hr
      obtain ⟨k2, l2, w3, t2⟩ := spreadTo_keep h
      refine ⟨k1.trans k2, l2.trans l1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨a1, a2⟩ := k2.cells x w1
          exact ⟨a1, a2.trans w2⟩
        · exact w3 x hx
      · rcases t2 x hx with hx | hx
        · split at hx
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact .inr List.mem_cons_self
            · exact .inl hx
          · exact .inl hx
        · exact .inr (List.mem_cons_of_mem _ hx)

theorem spreadLoop_keep {v : E} : ∀ {n : Nat} {todo : List Nat} {m m' : Mem T},
    Mem.spreadLoop v n todo m = .ok m' →
    (∀ x ∈ todo, (m.cells x).state = .written ∧ (m.cells x).word = v) → CellKeep m m'
  | 0, _, _, _, h, _ => by cases h; exact .refl _
  | _ + 1, [], _, _, h, _ => by cases h; exact .refl _
  | n + 1, c :: todo, m, m', h, hinv => by
    simp only [Mem.spreadLoop, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      obtain ⟨todo', m2⟩ := r
      obtain ⟨k1, l1, w1, t1⟩ := spreadTo_keep hr
      have k1' : CellKeep m m2 := ⟨k1.used, k1.cells, fun a b hab ↦ ?_⟩
      · have k2 := spreadLoop_keep h fun x hx ↦ by
          rcases t1 x hx with hx | hx
          · obtain ⟨a1, a2⟩ := hinv x (List.mem_cons_of_mem _ hx)
            obtain ⟨b1, b2⟩ := k1.cells x a1
            exact ⟨b1, b2.trans a2⟩
          · exact w1 x hx
        exact k1'.trans k2
      · by_cases hac : a = c
        · subst hac
          obtain ⟨a1, a2⟩ := hinv a List.mem_cons_self
          obtain ⟨b1, b2⟩ := k1.cells a a1
          obtain ⟨c1, c2⟩ := w1 b hab
          exact .inr ⟨b1, c1, (b2.trans a2).trans c2.symm⟩
        · left
          rw [l1]
          simpa [Mem.links_setLinks, hac] using hab

theorem put_keep {m m' : Mem T} {c : Nat} {v : E} (h : m.put c v = .ok m') :
    CellKeep m m' ∧ (m'.cells c).state = .written ∧ (m'.cells c).word = v := by
  simp only [Mem.put, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨l, m1⟩ := r
    obtain ⟨k1, w1, w2, -⟩ := store_keep hr
    split at h
    · have k2 := spreadLoop_keep h fun x hx ↦ by
        rw [List.mem_singleton.1 hx]; exact ⟨w1, w2⟩
      obtain ⟨a1, a2⟩ := k2.cells c w1
      exact ⟨k1.trans k2, a1, a2.trans w2⟩
    · cases h
      exact ⟨k1, w1, w2⟩

theorem read_keep (m : Mem T) (c : Nat) : CellKeep m (m.read c).2.2 := by
  refine ⟨by simp [Mem.used_ensure], fun k hk ↦ ?_,
    fun a b h ↦ .inl (by rw [Execute.read_links]; exact h)⟩
  rw [Execute.read_cells]
  by_cases hkc : k = c
  · subst hkc; simp
  · simp [hkc, hk]

theorem bump_keep (m : Mem T) (c : Nat) : CellKeep m (m.bump c).2 := by
  refine ⟨by simp [Mem.used_ensure], fun k hk ↦ ?_,
    fun a b h ↦ .inl (by rw [Execute.bump_links]; exact h)⟩
  rw [Execute.bump_cells]
  by_cases hkc : k = c
  · subst hkc; simp [hk]
  · simp [hkc, hk]

/-- Two cells linked, or written with one word, in the cells. -/
def LinkedCell (m : Mem T) (a b : Nat) : Prop :=
  b ∈ m.links a ∨ ((m.cells a).state = .written ∧ (m.cells b).state = .written ∧
    (m.cells a).word = (m.cells b).word)

theorem link_keep (m : Mem T) (a b : Nat) : CellKeep m (m.link a b) := by
  refine ⟨?_, fun k hk ↦ ?_, fun x z hxz ↦ .inl (Execute.Mem.mem_link_links.2 (.inl hxz))⟩
  · unfold Mem.link
    simp only [Execute.Mem.linkTo_used, Mem.used_ensure]
    omega
  · refine ⟨?_, Execute.Mem.link_word⟩
    rw [Execute.Mem.link_state, hk]
    simp

/-- After a whole serial `deref_cell`, its two cells are linked or written with one word. -/
theorem derefCell_keep {m m' : Mem T} {a b : Nat} (h : m.derefCell a b = .ok m') :
    CellKeep m m' ∧ LinkedCell m' a b ∧ LinkedCell m' b a := by
  unfold Mem.derefCell at h
  split at h
  · rename_i ha
    obtain ⟨k, w1, w2⟩ := put_keep h
    obtain ⟨a1, a2⟩ := k.cells a (LinkSim.state_of_isWritten ha)
    have e : (m'.cells a).word = (m'.cells b).word := by
      rw [a2, w2, LinkSim.word_of_isWritten ha]
    exact ⟨k, .inr ⟨a1, w1, e⟩, .inr ⟨w1, a1, e.symm⟩⟩
  · split at h
    · rename_i hb
      obtain ⟨k, w1, w2⟩ := put_keep h
      obtain ⟨a1, a2⟩ := k.cells b (LinkSim.state_of_isWritten hb)
      have e : (m'.cells a).word = (m'.cells b).word := by
        rw [a2, w2, LinkSim.word_of_isWritten hb]
      exact ⟨k, .inr ⟨w1, a1, e⟩, .inr ⟨a1, w1, e.symm⟩⟩
    · cases h
      exact ⟨link_keep m a b, .inl (Execute.Mem.mem_link_links.2 (.inr (.inl ⟨rfl, rfl⟩))),
        .inl (Execute.Mem.mem_link_links.2 (.inr (.inr ⟨rfl, rfl⟩)))⟩

theorem isWritten_of_state {m : Mem T} (hc : m.Clean) {k : Nat}
    (h : (m.cells k).state = .written) : m.isWritten k = true ∧ m.word k = (m.cells k).word := by
  have hk : k < m.used := by
    by_contra hn
    rw [hc k (Nat.le_of_not_lt hn)] at h
    cases h
  simp [Mem.isWritten, Mem.word, Mem.covered, hk, h]

theorem linkedOrEq_of_cell [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] {m : Mem T}
    (hc : m.Clean) {a b : Nat} (h : LinkedCell m a b) : LinkedOrEq m a b := by
  rcases h with h | ⟨ha, hb, hw⟩
  · exact .inl h
  · obtain ⟨a1, a2⟩ := isWritten_of_state hc ha
    obtain ⟨b1, b2⟩ := isWritten_of_state hc hb
    exact .inr ⟨a1, b1, by rw [a2, b2, hw]⟩

theorem linkedOrEq_keep [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] {m m' : Mem T}
    (hk : CellKeep m m') (hc : m'.Clean) {a b : Nat} (h : LinkedOrEq m a b) :
    LinkedOrEq m' a b := by
  rcases h with h | ⟨ha, hb, hw⟩
  · exact linkedOrEq_of_cell hc (hk.links a b h)
  · obtain ⟨a1, a2⟩ := hk.cells a (LinkSim.state_of_isWritten ha)
    obtain ⟨b1, b2⟩ := hk.cells b (LinkSim.state_of_isWritten hb)
    refine linkedOrEq_of_cell hc (.inr ⟨a1, b1, ?_⟩)
    rw [a2, b2, ← LinkSim.word_of_isWritten ha, ← LinkSim.word_of_isWritten hb, hw]

/-- A cell with a serial link is in a class without a value: unwritten, as is its partner. -/
theorem unwritten_of_link {u : Mem T} {σ : Exec.Mem} (hσ : MemRel u σ) {a b : Nat}
    (h : b ∈ u.links a) : u.isWritten a = false ∧ u.isWritten b = false := by
  obtain ⟨⟨k, hk, hv⟩, hc⟩ := hσ.links a b h
  have ha : σ.get a = none := by rw [Exec.Mem.get_of_clsOf hk]; exact hv
  have hb : σ.get b = none := by rw [Exec.Mem.get_of_clsOf (hc.trans hk)]; exact hv
  rw [hσ.isWritten_eq, hσ.isWritten_eq, Exec.Mem.written_eq, Exec.Mem.written_eq, ha, hb]
  exact ⟨rfl, rfl⟩

/-- The serial `deref_cell` adds a link only between two cells it holds unwritten. -/
theorem links_derefCell {m m' : Mem T} {a b : Nat} (h : m.derefCell a b = .ok m') {j k : Nat}
    (hk : k ∈ m'.links j) : k ∈ m.links j ∨ (m.isWritten a = false ∧ m.isWritten b = false ∧
      ((j = a ∧ k = b) ∨ (j = b ∧ k = a))) := by
  unfold Mem.derefCell at h
  split at h
  · exact .inl ((Store.counts_put h).2.2 j k hk)
  · split at h
    · exact .inl ((Store.counts_put h).2.2 j k hk)
    · rename_i ha hb
      cases h
      rcases Execute.Mem.mem_link_links.1 hk with hk | hk
      · exact .inl hk
      · exact .inr ⟨by simpa using ha, by simpa using hb, hk⟩

end HistSim

section Keep

open HistSim SegMem.EscGrows

variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] {ctx : SegCtx T}

/-- A step that keeps `SegHist`: serially it keeps the cells (`CellKeep`) and adds links only
accounted for (`hnew`), and the segment grows (`hg`), adding segment links and link events only
whose cells end linked or written alike, and keeping each own link of a serial link (`hown`). -/
theorem SegHist.step {u u' : Mem T} {y y' : SegMem T} (h : SegHist ctx u y)
    (hk : CellKeep u u') (hc : u'.Clean) (hg : y.EscGrows y')
    (hnew : ∀ a b, b ∈ u'.links a → b ∉ u.links a → b ∈ ctx.t.links a ∨
      (y'.own a = true ∧ y'.own b = true ∧ (b ∈ y'.seg.links a ∨ a ∈ y'.seg.links b)) ∨
      Event.link a b ∈ y'.seg.events.toList ∨ Event.link b a ∈ y'.seg.events.toList)
    (hown : ∀ a b, b ∈ u'.links a → b ∈ u.links a → y.own a = true → y.own b = true →
      (b ∈ y.seg.links a ∨ a ∈ y.seg.links b) → b ∈ y'.seg.links a ∨ a ∈ y'.seg.links b)
    (hsl : ∀ a b, y.own a = true → y.own b = true → b ∈ y'.seg.links a →
      b ∈ y.seg.links a ∨ LinkedOrEq u' a b)
    (hev : ∀ a b, Event.link a b ∈ y'.seg.events.toList →
      Event.link a b ∈ y.seg.events.toList ∨ LinkedOrEq u' a b) :
    SegHist ctx u' y' where
  serialLinks a b hab := by
    by_cases hold : b ∈ u.links a
    · rcases h.serialLinks a b hold with ht | ⟨ha, hb, hy⟩ | he | he
      · exact .inl ht
      · exact .inr (.inl ⟨by rw [hg.own_eq]; exact ha, by rw [hg.own_eq]; exact hb,
          hown a b hab hold ha hb hy⟩)
      · exact .inr (.inr (.inl (hg.ev.subset he)))
      · exact .inr (.inr (.inr (hg.ev.subset he)))
    · exact hnew a b hab hold
  tLinks a b hab := linkedOrEq_keep hk hc (h.tLinks a b hab)
  ownLinks a b ha hb hab := by
    rw [hg.own_eq] at ha hb
    rcases hsl a b ha hb hab with hab | hab
    · exact linkedOrEq_keep hk hc (h.ownLinks a b ha hb hab)
    · exact hab
  evLinks a b he := by
    rcases hev a b he with he | he
    · exact linkedOrEq_keep hk hc (h.evLinks a b he)
    · exact he

/-- `SegHist` after a step that keeps the serial cells and links, and adds no segment link or
link event. -/
theorem SegHist.same {u u' : Mem T} {y y' : SegMem T} (h : SegHist ctx u y)
    (hk : CellKeep u u') (hl : u'.links = u.links) (hc : u'.Clean) (hg : y.EscGrows y')
    (hy : y'.seg.links = y.seg.links)
    (hev : ∀ a b, Event.link a b ∈ y'.seg.events.toList → Event.link a b ∈ y.seg.events.toList) :
    SegHist ctx u' y' :=
  h.step hk hc hg (fun a b hab hn ↦ absurd (hl ▸ hab) hn)
    (fun _ _ _ _ _ _ h ↦ by rw [hy]; exact h) (fun _ _ _ _ h ↦ .inl (hy ▸ h))
    fun a b he ↦ .inl (hev a b he)

omit [SharedGPowTable T] in
/-- A link from an own cell the segment dropped is gone serially too, unless the segment gave
up. -/
theorem kept_link {u : Mem T} {y y' : SegMem T} (hk : LinksKept y y') (hesc : ¬ SegEsc ctx y')
    (hR : SegSim ctx u y') {a b : Nat} (hab : b ∈ u.links a) (ha : y.own a = true)
    (hb : y.own b = true) (hy : b ∈ y.seg.links a ∨ a ∈ y.seg.links b) :
    b ∈ y'.seg.links a ∨ a ∈ y'.seg.links b := by
  obtain ⟨σ, -, hσ, -⟩ := hR.spec
  obtain ⟨hua, hub⟩ := unwritten_of_link hσ hab
  have hnw : ∀ k, y.own k = true → u.isWritten k = false →
      (y'.mem.cells k).state ≠ .written := by
    intro k hk' hu hw
    have hk'' : y'.own k = true := by rw [hk.own_eq]; exact hk'
    have := (LinkSim.written_of_view hR (by rw [LinkSim.view_own hk'']; exact hw)).1
    rw [hu] at this
    cases this
  have habd : y'.seg.abandoned ≠ true := fun e ↦ hesc (.inl e)
  rcases hy with hy | hy
  · rcases hk.keep a b ha hy with h | h | h
    · exact .inl h
    · exact absurd h habd
    · exact absurd h (hnw a ha hua)
  · rcases hk.keep b a hb hy with h | h | h
    · exact .inr h
    · exact absurd h habd
    · exact absurd h (hnw b hb hub)

omit [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] in
/-- A `deref_cell` not between two own cells records its `link` event. -/
theorem derefCell_event (s : SegMem T) (a b : Nat) (h : (!(s.own a && s.own b)) = true) :
    Event.link a b ∈ (s.derefCell a b).seg.events.toList := by
  have hp : Event.link a b ∈ (LinkSim.pre s a b).seg.events.toList := by
    unfold LinkSim.pre
    rw [SegMem.slot_events, SegMem.slot_events]
    simp [h, SegMem.event]
  rw [LinkSim.derefCell_eq]
  split
  · exact (SegMem.put_escGrows _ _ _).ev.subset hp
  · split
    · exact (SegMem.put_escGrows _ _ _).ev.subset hp
    · exact (SegMem.link_escGrows _ _ _).ev.subset hp

end Keep

open HistSim in
/-- **Every segment operation keeps where the serial links come from and go.** -/
theorem segHist_keeps {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
    (ctx : SegCtx T) : Execute.KeepsWith (SegEsc ctx) (SegSim ctx) (SegHist ctx) where
  ensure m n c _ hH _ hR' := hH.same
    (.of_eq (by simp [Mem.used_ensure]) (fun _ _ ↦ by simp) (by simp))
    (by simp) hR'.cleanU (SegMem.ensure_escGrows n c) rfl fun _ _ ↦ id
  written m n c _ hH _ hR' := by
    have hg := SegMem.observe_escGrows n c
    obtain ⟨hl, X, hX, hXl⟩ := HistSim.observe_links n c
    change SegHist ctx m (match n.observe c with | (x, s) => (x.state == CellState.written, s)).2
    change SegSim ctx m
      (match n.observe c with | (x, s) => (x.state == CellState.written, s)).2 at hR'
    rcases hob : n.observe c with ⟨x, s1⟩
    rw [hob] at hg hl hX hR'
    exact hH.same (.refl m) rfl hR'.cleanU hg hl fun a b he ↦ by
      rw [hX, List.mem_append] at he
      exact he.resolve_right (hXl a b)
  get m n c _ hH _ hR' := by
    have hg := SegMem.observe_escGrows n c
    obtain ⟨hl, X, hX, hXl⟩ := HistSim.observe_links n c
    change SegHist ctx m (match n.observe c with | (x, s) => (x.word, s)).2
    change SegSim ctx m (match n.observe c with | (x, s) => (x.word, s)).2 at hR'
    rcases hob : n.observe c with ⟨x, s1⟩
    rw [hob] at hg hl hX hR'
    exact hH.same (.refl m) rfl hR'.cleanU hg hl fun a b he ↦ by
      rw [hX, List.mem_append] at he
      exact he.resolve_right (hXl a b)
  read m n c _ hH _ hR' := by
    obtain ⟨hl, he⟩ := HistSim.read_links n c
    exact hH.same (read_keep m c) Execute.read_links hR'.cleanU (SegMem.read_escGrows n c) hl
      fun a b h ↦ by
        change Event.link a b ∈ (n.read c).2.2.seg.events.toList at h
        rwa [he] at h
  put m n c v m' n' hR hH hn hm hesc hR' := by
    have e : n' = n.put c v := by cases hn; rfl
    subst e
    change m.put c v = .ok m' at hm
    have hkk := HistSim.put_kept n c v
    have hg := SegMem.put_escGrows n c v
    have hw := (SegMem.wrote_put n hR.cleanY c v).1
    refine hH.step (put_keep hm).1 hR'.cleanU hg
      (fun a b hab hn ↦ absurd ((Store.counts_put hm).2.2 a b hab) hn)
      (fun a b hab _ ha hb hy ↦ kept_link hkk hesc hR' hab ha hb hy)
      (fun a b _ _ hab ↦ .inl (hw.links a b hab)) fun a b he ↦ .inl ?_
    obtain ⟨X, hX, hXp⟩ := hw.events
    rw [hX, List.mem_append] at he
    rcases he with he | he
    · exact he
    · obtain ⟨p, -, e⟩ := hXp _ he
      cases e
  bump m n c _ hH _ hR' := by
    obtain ⟨hl, he⟩ := HistSim.bump_links n c
    exact hH.same (bump_keep m c) Execute.bump_links hR'.cleanU (SegMem.bump_escGrows n c) hl
      fun a b h ↦ by
        change Event.link a b ∈ (n.bump c).2.seg.events.toList at h
        rwa [he] at h
  derefCell m n a b m' n' hR hH hn hm hesc hR' := by
    have e : n' = n.derefCell a b := by cases hn; rfl
    subst e
    change m.derefCell a b = .ok m' at hm
    have hkk := HistSim.derefCell_kept n a b
    have hg := SegMem.derefCell_escGrows n a b
    obtain ⟨hck, hlab, hlba⟩ := derefCell_keep hm
    have hc := hR'.cleanU
    refine hH.step hck hc hg (fun x z hxz hn ↦ ?_)
      (fun x z hxz hold ha hb hy ↦ kept_link hkk hesc hR' hxz ha hb hy)
      (fun x z _ _ hxz ↦ ?_) fun x z he ↦ ?_
    · -- A new serial link: both cells serially unwritten.
      rcases HistSim.links_derefCell hm hxz with hold | ⟨hua, hub, hnew⟩
      · exact absurd hold hn
      have hown : ∀ k, (n.derefCell a b).own k = n.own k := fun k ↦ hg.own_eq k
      by_cases hboth : (!(n.own a && n.own b)) = true
      · have hev := derefCell_event n a b hboth
        rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inr (.inl hev))
        · exact .inr (.inr (.inr hev))
      · simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hboth
        have hnw : ∀ k, m.isWritten k = false → (n.view k).state ≠ .written := by
          intro k hk' hw
          have := (LinkSim.written_of_view hR hw).1
          rw [hk'] at this
          cases this
        have hl : n.derefCell a b = (LinkSim.pre n a b).link a b := by
          rw [LinkSim.derefCell_eq]
          simp [hnw a hua, hnw b hub]
        have hab : b ∈ (n.derefCell a b).seg.links a := by
          rw [hl]; exact LinkSim.mem_link_links.2 (.inr (.inl ⟨rfl, rfl⟩))
        have hba : a ∈ (n.derefCell a b).seg.links b := by
          rw [hl]; exact LinkSim.mem_link_links.2 (.inr (.inr ⟨rfl, rfl⟩))
        rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨by rw [hown]; exact hboth.1, by rw [hown]; exact hboth.2, .inl hab⟩)
        · exact .inr (.inl ⟨by rw [hown]; exact hboth.2, by rw [hown]; exact hboth.1, .inl hba⟩)
    · rcases HistSim.derefCell_links hR.cleanY a b hxz with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl h
      · exact .inr (linkedOrEq_of_cell hc hlab)
      · exact .inr (linkedOrEq_of_cell hc hlba)
    · rcases HistSim.derefCell_events hR.cleanY a b he with h | ⟨rfl, rfl⟩
      · exact .inl h
      · exact .inr (linkedOrEq_of_cell hc hlab)
  row m n t _ hH _ hR' :=
    hH.same (.refl m) rfl hR'.cleanU (SegMem.row_escGrows n t) rfl fun _ _ ↦ id
  gNote m n k _ hH _ hR' := by
    have hg := SegMem.gNote_escGrows n k
    change SegHist ctx (m.gNote k) (n.gNote k)
    change SegSim ctx (m.gNote k) (n.gNote k) at hR'
    have h1 : (n.gNote k).seg.links = n.seg.links ∧ (n.gNote k).seg.events = n.seg.events := by
      unfold SegMem.gNote; split <;> exact ⟨rfl, rfl⟩
    exact hH.same (.of_eq le_rfl (fun _ _ ↦ rfl) rfl) rfl hR'.cleanU hg h1.1
      fun a b he ↦ by rwa [h1.2] at he
  gGrow m n k _ hH _ hR' := by
    have hg := SegMem.gGrow_escGrows n k
    change SegHist ctx (m.gGrow k) (n.gGrow k)
    change SegSim ctx (m.gGrow k) (n.gGrow k) at hR'
    have h1 : (n.gGrow k).seg.links = n.seg.links ∧ (n.gGrow k).seg.events = n.seg.events := by
      unfold SegMem.gGrow; split <;> exact ⟨rfl, rfl⟩
    exact hH.same (.of_eq le_rfl (fun _ _ ↦ rfl) rfl) rfl hR'.cleanU hg h1.1
      fun a b he ↦ by rwa [h1.2] at he
  gNotePow m n k _ hH _ hR' := by
    have hg := (SegMem.gNote_escGrows n k).trans (SegMem.gPow_escGrows (n.gNote k) k)
    change SegHist ctx (m.gNote k) ((n.gNote k).gPow k).2
    change SegSim ctx (m.gNote k) ((n.gNote k).gPow k).2 at hR'
    have h1 : ((n.gNote k).gPow k).2.seg.links = n.seg.links ∧
        ((n.gNote k).gPow k).2.seg.events = n.seg.events := by
      unfold SegMem.gPow SegMem.gNote; split <;> (try split) <;> exact ⟨rfl, rfl⟩
    exact hH.same (.of_eq le_rfl (fun _ _ ↦ rfl) rfl) rfl hR'.cleanU hg h1.1
      fun a b he ↦ by rwa [h1.2] at he
  gGrowPow m n k _ hH _ hR' := by
    have hg := (SegMem.gGrow_escGrows n k).trans (SegMem.gPow_escGrows (n.gGrow k) k)
    change SegHist ctx (m.gGrow k) ((n.gGrow k).gPow k).2
    change SegSim ctx (m.gGrow k) ((n.gGrow k).gPow k).2 at hR'
    have h1 : ((n.gGrow k).gPow k).2.seg.links = n.seg.links ∧
        ((n.gGrow k).gPow k).2.seg.events = n.seg.events := by
      unfold SegMem.gPow SegMem.gGrow; split <;> (try split) <;> exact ⟨rfl, rfl⟩
    exact hH.same (.of_eq le_rfl (fun _ _ ↦ rfl) rfl) rfl hR'.cleanU hg h1.1
      fun a b he ↦ by rwa [h1.2] at he
  gLogBelow m n x b _ _ hH _ hR' := by
    have hg := SegMem.gLogBelow_escGrows n x b
    change SegHist ctx (m.gLogBelow x b).2 (n.gLogBelow x b).2
    change SegSim ctx (m.gLogBelow x b).2 (n.gLogBelow x b).2 at hR'
    have h1 : (n.gLogBelow x b).2.seg.links = n.seg.links ∧
        (n.gLogBelow x b).2.seg.events = n.seg.events := by
      unfold SegMem.gLogBelow
      split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
    have h2 : (m.gLogBelow x b).2.cells = m.cells ∧ (m.gLogBelow x b).2.links = m.links ∧
        (m.gLogBelow x b).2.used = m.used := by
      unfold Mem.gLogBelow
      rcases GPowTable.logBelow m.g x b with ⟨k, g⟩
      exact ⟨rfl, rfl, rfl⟩
    exact hH.same (.of_eq h2.2.2.ge (fun k _ ↦ by rw [h2.1]) h2.2.1) h2.2.1 hR'.cleanU hg h1.1
      fun a b he ↦ by rwa [h1.2] at he

end

end ProverAsm.Model.Segments
