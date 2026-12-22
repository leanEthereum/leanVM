module

public import ProverAsm.Model.Segments.SegSim

/-!
# C2: `observe` in lockstep (`sim_written`, `sim_get`)

`Machine.written` and `Machine.get` on a segment are `Segment::observe` (`segments.rs:572`): the
cell as the segment sees it (`SegMem.view`), entered in the overlay if not its own. On the serial
memory they read the cell and change nothing. Against `SegSim`:

- an own cell not held linked is the serial one (`SegSim.ownEq`); an own linked cell gives up;
- a cell not its own that the segment sees written is written serially with its word
  (`overWritten`, `freshWritten`), and entering it in the overlay keeps the relation
  (`SegSim.over`);
- a cell not its own that the segment sees unwritten (or linked, outside the next segment's first
  frame) appends an `unwritten` event. While the events stay a prefix of the final ones, the merge
  saw the cell unwritten (`MergeView.unwritten`), and the serial record is below the merge's
  (`Sub`), so the cell is unwritten serially (`isWritten_false_of_event`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState GPowTable LawfulGPowTable MemRel Machine)
open Reorder

@[expose] public section

variable {T : Type} {u : Mem T} {y : SegMem T}

/-! ### The serial memory -/

/-- On a clean memory a hint's read is the cell's word. -/
theorem word_eq_of_clean (hu : u.Clean) (c : Nat) : u.word c = (u.cells c).word := by
  by_cases hc : c < u.used
  · simp [Mem.word, Mem.covered, hc]
  · simp [Mem.word, Mem.covered, hc, hu c (Nat.le_of_not_lt hc), Cell.unwritten]

/-- On a clean memory a cell is written when its state is. -/
theorem isWritten_eq_of_clean (hu : u.Clean) (c : Nat) :
    u.isWritten c = ((u.cells c).state == .written) := by
  by_cases hc : c < u.used
  · simp [Mem.isWritten, Mem.covered, hc]
  · simp [Mem.isWritten, Mem.covered, hc, hu c (Nat.le_of_not_lt hc), Cell.unwritten]

variable [GPowTable T] [LawfulGPowTable T] (ctx : SegCtx T)

/-- A cell unwritten serially reads as zero. -/
theorem SegSim.word_of_not_written (h : SegSim ctx u y) {c : Nat} (hc : u.isWritten c = false) :
    u.word c = 0 := by
  obtain ⟨σ, -, hR, -⟩ := h.spec
  rw [hR.isWritten_eq] at hc
  have hn : σ.get c = none := by simpa [Exec.Mem.written] using hc
  rw [hR.word_eq, Exec.Mem.peek, hn]
  rfl

/-- A cell an `unwritten` event saw outside the next segment's first frame, the events still a
prefix of the final ones, is unwritten serially: the merge saw it unwritten, and the serial record
is below the merge's. -/
theorem SegSim.isWritten_false_of_event (h : SegSim ctx u y) {c : Nat}
    (hp : y.seg.events.toList ++ [.unwritten c] <+: ctx.E) (hh : inRange ctx.held c = false) :
    u.isWritten c = false := by
  obtain ⟨σ, s, hR, hM, hS, -⟩ := h.spec
  rw [hR.isWritten_eq]
  rcases hw : σ.get c with _ | v
  · simp [Exec.Mem.written, hw]
  · exact absurd (hS.1 c v ((hM.get c v).1 hw)) (ctx.view.unwritten _ c hp hh v)

/-! ### The segment's steps -/

omit [GPowTable T] [LawfulGPowTable T] in
theorem event_events (y : SegMem T) (e : Event) :
    (y.event e).seg.events.toList = y.seg.events.toList ++ [e] := by
  simp [SegMem.event]

/-- An `unwritten` event the merge replays keeps the relation. -/
theorem SegSim.event_unwritten (h : SegSim ctx u y) {c : Nat}
    (hp : y.seg.events.toList ++ [.unwritten c] <+: ctx.E) :
    SegSim ctx u (y.event (.unwritten c)) := by
  have hrec : ctx.view.record (y.event (.unwritten c)).seg.events.toList =
      ctx.view.record y.seg.events.toList := by
    show ctx.view.record (y.seg.events.push _).toList = _
    rw [Array.toList_push, ctx.view.step _ _ hp]
    rfl
  have hmem : ∀ e, e ∈ (y.event (.unwritten c)).seg.events.toList → e ≠ .unwritten c →
      e ∈ y.seg.events.toList := fun e he hne ↦ by
    rw [event_events, List.mem_append, List.mem_singleton] at he
    exact he.resolve_right hne
  obtain ⟨σ, s, hR, hM, hS, hL, hσ, hput, hlink⟩ := h.spec
  exact { h with
    spec := ⟨σ, s, hR, hM, by rw [hrec]; exact hS, hL, hσ,
      fun c' v he ↦ hput c' v (hmem _ he (by simp)),
      fun a b he ↦ hlink a b (hmem _ he (by simp))⟩
    cleanY := h.cleanY.event _ }

omit [GPowTable T] [LawfulGPowTable T] in
/-- An escaped segment stays escaped past an event. -/
theorem segEsc_event {ctx : SegCtx T} (e : Event) (h : SegEsc ctx y) : SegEsc ctx (y.event e) := by
  rcases h with h | h | h
  · exact .inl h
  · refine .inr (.inl fun hp ↦ h ((List.prefix_append _ [e]).trans ?_))
    simpa [SegMem.event, Array.toList_push] using hp
  · exact .inr (.inr h)

omit [GPowTable T] [LawfulGPowTable T] in
/-- Entering a cell in the overlay adds a zero to `overMax`'s list. -/
theorem overMax_enter (t : Mem T) (y : SegMem T) {c : Nat} (ho : y.seg.overlay c = none)
    (x : Cell) :
    overMax t { y with seg.overlay := setAt y.seg.overlay c (some ⟨x, x.count, 0⟩)
                       seg.overlayKeys := y.seg.overlayKeys ++ [c] } = overMax t y := by
  unfold overMax
  simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
    List.foldl_nil, setAt, ↓reduceIte, ne_eq, not_true_eq_false, Nat.max_zero]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  by_cases hk : k = c
  · subst hk; simp [ho]
  · simp [hk]

/-- Entering a cell not its own and not another segment's in the overlay keeps the relation. -/
theorem SegSim.over (h : SegSim ctx u y) {c : Nat} (hc : y.own c = false)
    (hf : y.foreign c = false) : SegSim ctx u (y.over c).2 := by
  have hcl : (y.over c).2.Clean := by simpa [SegMem.slot, hc] using h.cleanY.slot c
  have hvw : (y.over c).2.view = y.view := SegMem.over_view y c
  revert hcl hvw
  rw [SegMem.over_eq, hf]
  rcases ho : y.seg.overlay c with _ | o
  · intro hcl hvw
    simp only [Bool.false_eq_true, ↓reduceIte] at hcl hvw ⊢
    -- The entered cell is the one `fresh` gives, which `freshWritten` and `freshCount` describe.
    have hnew : ∀ k o', k = c →
        setAt y.seg.overlay c (some ⟨y.fresh c, (y.fresh c).count, 0⟩) k = some o' →
        o' = ⟨y.fresh k, (y.fresh k).count, 0⟩ := by
      rintro k o' rfl hk
      simpa [setAt] using hk.symm
    have hold : ∀ k, k ≠ c →
        setAt y.seg.overlay c (some ⟨y.fresh c, (y.fresh c).count, 0⟩) k = y.seg.overlay k :=
      fun k hk ↦ by simp [setAt, hk]
    have hne : ∀ k, setAt y.seg.overlay c (some ⟨y.fresh c, (y.fresh c).count, 0⟩) k = none →
        k ≠ c := by
      rintro k hk rfl
      simp [setAt] at hk
    exact {
      ownEq := h.ownEq
      ownCount := h.ownCount
      overWritten := fun k o' hk hko hs ↦ by
        by_cases hkc : k = c
        · obtain rfl := hnew k o' hkc hko
          exact h.freshWritten k hk (hkc ▸ ho) hs
        · exact h.overWritten k o' hk (hold k hkc ▸ hko) hs
      overCount := fun k o' hk hko ↦ by
        by_cases hkc : k = c
        · obtain rfl := hnew k o' hkc hko
          rw [h.freshCount k hk (hkc ▸ ho)]
        · exact h.overCount k o' hk (hold k hkc ▸ hko)
      freshCount := fun k hk hkn ↦ h.freshCount k hk (hold k (hne k hkn) ▸ hkn)
      freshWritten := fun k hk hkn ↦ h.freshWritten k hk (hold k (hne k hkn) ▸ hkn)
      unwrittenZero := fun k hk hs ↦ by
        rw [congrFun hvw k] at hs ⊢
        exact h.unwrittenZero k hk hs
      heldUnwritten := fun k hh hk hs ↦ by
        rw [congrFun hvw k] at hs
        exact h.heldUnwritten k hh hk hs
      heldLinks := fun k j hh hk hs ↦ by
        rw [congrFun hvw k] at hs
        exact h.heldLinks k j hh hk hs
      overOwn := fun k o' hko ↦ by
        by_cases hkc : k = c
        · exact hkc ▸ hc
        · exact h.overOwn k o' (hold k hkc ▸ hko)
      overUsed := fun k o' hko hne ↦ by
        by_cases hkc : k = c
        · obtain rfl := hnew k o' hkc hko
          exact absurd rfl hne
        · exact h.overUsed k o' (hold k hkc ▸ hko) hne
      heldNext := h.heldNext
      untouched := fun k hk hkn ↦ h.untouched k hk (hold k (hne k hkn) ▸ hkn)
      overMono := fun k o' hko ↦ by
        by_cases hkc : k = c
        · obtain rfl := hnew k o' hkc hko
          exact le_refl _
        · exact h.overMono k o' (hold k hkc ▸ hko)
      overKeys := fun k o' hko ↦ by
        by_cases hkc : k = c
        · exact List.mem_append_right _ (by simp [hkc])
        · exact List.mem_append_left _ (h.overKeys k o' (hold k hkc ▸ hko))
      used := h.used
      counts := by
        have := overMax_enter ctx.t y ho (y.fresh c)
        rw [h.counts]
        exact congrArg (max _ <| max _ ·) this.symm
      reads := h.reads
      spec := h.spec
      own := h.own
      cleanU := h.cleanU
      cleanY := hcl
      tableU := h.tableU
      shared := h.shared
      sharedInv := h.sharedInv
      cache := h.cache }
  · intro _ _
    simpa using h

omit [GPowTable T] [LawfulGPowTable T] in
/-- `observe` returns the cell as the segment sees it. -/
theorem observe_fst (y : SegMem T) (c : Nat) : (y.observe c).1 = y.view c := by
  rw [← SegMem.slot_fst]
  unfold SegMem.observe
  generalize y.slot c = p
  rcases p with ⟨x, s⟩
  dsimp only
  split <;> (try split) <;> rfl


/-- An `unwritten` event: escape, or the cell is unwritten serially and the relation holds. In
the next segment's first frame, which the merge skips, `hheld` says it is unwritten serially. -/
theorem SegSim.event_or (h : SegSim ctx u y) (c : Nat)
    (hheld : inRange ctx.held c = true → u.isWritten c = false) :
    SegEsc ctx (y.event (.unwritten c)) ∨
      u.isWritten c = false ∧ SegSim ctx u (y.event (.unwritten c)) := by
  by_cases hp : y.seg.events.toList ++ [.unwritten c] <+: ctx.E
  · refine .inr ⟨?_, h.event_unwritten ctx hp⟩
    cases hh : inRange ctx.held c
    · exact h.isWritten_false_of_event ctx hp hh
    · exact hheld hh
  · exact .inl (.inr (.inl (by rwa [event_events])))

/-- `slot` on a cell not its own: another segment's cell gives up, any other enters the overlay
in lockstep. -/
theorem SegSim.slot (h : SegSim ctx u y) {c : Nat} (hc : y.own c = false) :
    SegEsc ctx (y.slot c).2 ∨ SegSim ctx u (y.slot c).2 := by
  have hslot : (y.slot c).2 = (y.over c).2 := by simp [SegMem.slot, hc]
  rw [hslot]
  cases hf : y.foreign c
  · exact .inr (h.over ctx hc hf)
  · left; left
    rw [SegMem.over_eq, hf]
    cases y.seg.overlay c <;> rfl

/-- A cell not its own that the segment sees written is written serially, with its word. -/
theorem SegSim.view_written (h : SegSim ctx u y) {c : Nat} (hc : y.own c = false)
    (hst : (y.view c).state = .written) : u.isWritten c = true ∧ u.word c = (y.view c).word := by
  have hv : y.view c = ((y.seg.overlay c).map (·.cell)).getD (y.fresh c) := by
    simp [SegMem.view, hc]
  rw [hv] at hst ⊢
  rcases ho : y.seg.overlay c with _ | o
  · simp only [ho, Option.map_none, Option.getD_none] at hst ⊢
    exact h.freshWritten c hc ho hst
  · simp only [ho, Option.map_some, Option.getD_some] at hst ⊢
    exact h.overWritten c o hc ho hst

/-- An own cell the segment does not hold linked is the serial one. -/
theorem SegSim.own_view (h : SegSim ctx u y) {c : Nat} (hc : y.own c = true)
    (hst : (y.view c).state ≠ .linked) :
    u.isWritten c = ((y.view c).state == .written) ∧ u.word c = (y.view c).word := by
  have hview : y.view c = y.mem.cells c := by simp [SegMem.view, hc]
  rw [hview] at hst ⊢
  have he := h.ownEq c hc hst
  rw [isWritten_eq_of_clean h.cleanU, word_eq_of_clean h.cleanU, he.1, he.2]
  exact ⟨rfl, rfl⟩

/-- An `unwritten` event after `slot` on a cell not its own, which the segment sees unwritten if
it lies in the next segment's first frame. -/
theorem SegSim.slot_event (h : SegSim ctx u y) {c : Nat} (hc : y.own c = false)
    (hheld : inRange ctx.held c = true → (y.view c).state = .unwritten) :
    SegEsc ctx ((y.slot c).2.event (.unwritten c)) ∨
      u.isWritten c = false ∧ SegSim ctx u ((y.slot c).2.event (.unwritten c)) := by
  rcases h.slot ctx hc with he | h1
  · exact .inl (segEsc_event _ he)
  · refine h1.event_or ctx c fun hh ↦ h1.heldUnwritten c hh ?_ ?_
    · rw [SegMem.slot_own]; exact hc
    · rw [SegMem.slot_view]; exact hheld hh

omit [GPowTable T] [LawfulGPowTable T] in
theorem slot_next (y : SegMem T) (c : Nat) : (y.slot c).2.seg.next = y.seg.next := by
  unfold SegMem.slot
  split
  · rfl
  · rw [SegMem.over_eq]; cases y.foreign c <;> cases y.seg.overlay c <;> rfl

/-- **`observe` in lockstep**: the serial memory finds the cell written as the segment does, and
with the segment's word where the segment sees it written or owns it. -/
theorem sim_observe (h : SegSim ctx u y) (c : Nat) :
    SegEsc ctx (y.observe c).2 ∨
      (u.isWritten c = ((y.view c).state == .written) ∧
        ((y.view c).state = .written ∨ y.own c = true → u.word c = (y.view c).word)) ∧
      SegSim ctx u (y.observe c).2 := by
  have hfst := SegMem.slot_fst y c
  unfold SegMem.observe
  generalize hp : y.slot c = p at hfst ⊢
  rcases p with ⟨x, s⟩
  dsimp only at hfst ⊢
  subst hfst
  obtain rfl : s = (y.slot c).2 := by rw [hp]
  clear hp
  rcases hst : (y.view c).state <;> cases hown : y.own c <;> dsimp only
  · -- Not its own, seen unwritten: an `unwritten` event.
    rcases h.slot_event ctx hown fun _ ↦ hst with he | ⟨hw, he⟩
    · exact .inl he
    · exact .inr ⟨⟨by simp [hw], by simp⟩, he⟩
  · -- Its own, unwritten: the serial cell.
    have he := h.own_view ctx hown (by simp [hst])
    rw [hst] at he
    rw [show (y.slot c).2 = y by simp [SegMem.slot, hown]]
    exact .inr ⟨⟨he.1, fun _ ↦ he.2⟩, h⟩
  · -- Not its own, seen linked: in the next segment's first frame it gives up, else an
    -- `unwritten` event.
    split
    · exact .inl (.inl rfl)
    · rename_i hnext
      -- The next segment's first frame lies in the segment's `next`, where it gave up.
      have hn : inRange y.seg.next c = false := by rw [← slot_next]; simpa using hnext
      have hheld : inRange ctx.held c = true → (y.view c).state = .unwritten := fun hh ↦
        absurd (h.heldNext c hh) (by simp [hn])
      rcases h.slot_event ctx hown hheld with he | ⟨hw, he⟩
      · exact .inl he
      · exact .inr ⟨⟨by simp [hw], by simp⟩, he⟩
  · -- Its own, held linked: gives up.
    exact .inl (.inl rfl)
  · -- Not its own, seen written: written serially with its word.
    rcases h.slot ctx hown with he | h1
    · exact .inl he
    · have hw := h.view_written ctx hown hst
      exact .inr ⟨⟨by simp [hw.1], fun _ ↦ hw.2⟩, h1⟩
  · -- Its own, written: the serial cell.
    have he := h.own_view ctx hown (by simp [hst])
    rw [hst] at he
    rw [show (y.slot c).2 = y by simp [SegMem.slot, hown]]
    exact .inr ⟨⟨he.1, fun _ ↦ he.2⟩, h⟩

variable [SharedGPowTable T]

omit [LawfulGPowTable T] in
/-- `Machine.written` on a segment is `observe`'s cell's state. -/
theorem written_seg (y : SegMem T) (c : Nat) :
    Machine.written y c = ((y.view c).state == .written, (y.observe c).2) := by
  rw [← observe_fst]
  show (match y.observe c with | (x, s) => (x.state == CellState.written, s)) = _
  generalize y.observe c = p
  rcases p with ⟨x, s⟩
  rfl

omit [LawfulGPowTable T] in
/-- `Machine.get` on a segment is `observe`'s cell's word. -/
theorem get_seg (y : SegMem T) (c : Nat) :
    Machine.get y c = ((y.view c).word, (y.observe c).2) := by
  rw [← observe_fst]
  show (match y.observe c with | (x, s) => (x.word, s)) = _
  generalize y.observe c = p
  rcases p with ⟨x, s⟩
  rfl

/-- **C2, `written` in lockstep** (`observe`, `segments.rs:572`). -/
theorem sim_written (h : SegSim ctx u y) (c : Nat) :
    SegEsc ctx (Machine.written y c).2 ∨
      (Machine.written u c).1 = (Machine.written y c).1 ∧
        SegSim ctx (Machine.written u c).2 (Machine.written y c).2 := by
  rw [written_seg]
  rcases sim_observe ctx h c with he | ⟨⟨hw, -⟩, hS⟩
  · exact .inl he
  · exact .inr ⟨hw, hS⟩

/-- **C2, `get` in lockstep** (`observe`, `segments.rs:572`): a cell not its own that the segment
sees unwritten reads as zero on both sides (`SegSim.unwrittenZero`). -/
theorem sim_get (h : SegSim ctx u y) (c : Nat) :
    SegEsc ctx (Machine.get y c).2 ∨
      (Machine.get u c).1 = (Machine.get y c).1 ∧
        SegSim ctx (Machine.get u c).2 (Machine.get y c).2 := by
  rw [get_seg]
  rcases sim_observe ctx h c with he | ⟨⟨hw, hword⟩, hS⟩
  · exact .inl he
  · refine .inr ⟨?_, hS⟩
    show u.word c = (y.view c).word
    by_cases hst : (y.view c).state = .written
    · exact hword (.inl hst)
    cases hown : y.own c
    · rw [h.word_of_not_written ctx (by rw [hw, beq_eq_false_iff_ne]; exact hst),
        h.unwrittenZero c hown hst]
    · exact hword (.inr hown)

end

end ProverAsm.Model.Segments
