module

public import ProverAsm.Model.Segments.SegSim
import ProverAsm.Model.Execute.MemFacts

/-!
# The lockstep of a store (C3)

`sim_put`: a segment's `put` (`segments.rs:651`: `store`, then `spread` through its links) is
matched by the serial `put`, unless the segment escapes (`SegEsc`).

- **The segment's side.** A run of stores of one value `v` changes a segment only as `Wrote S v`
  says: the cells it sees change only in `S`, each to written with `v` where it did not hold another
  word; an overlay cell keeps its entry's count, a new one enters at the count it had; the links
  only shrink; the events only grow. Each store keeps it (`wrote_store`), so does `spread`'s loop
  (`wrote_spreadsTo`), with `S` the cells the segment's links reach from the stored cell.
- **The serial side.** The serial memory is read through a statement's memory `σ` that models a
  record `s` (`Reorder.Models`). The serial `put` succeeds when `s` with the store added gives no
  cell two values, which holds because that record is below the merge's after the segment's events
  (`Sub`), which gives none (`MergeView.ok`): the stored cell is given `v` there by the event of
  the store, by the cell's word before it, or, for an own cell, by its word at the segment's end
  (`MergeView.ownEnd`, through `SegEsc`'s `OwnOff`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover Relation
open ProverAsm.Model.Execute (Mem Cell CellState GPowTable LawfulGPowTable MemRel sstate
  sstate_eq_written sstate_of_get_none sstate_of_get_some)
open Reorder Reorder.Abs

@[expose] public section

/-! ## The segment's side -/

namespace SegMem

variable {T : Type}

theorem view_of_own {y : SegMem T} {k : Nat} (hk : y.own k = true) : y.view k = y.mem.cells k := by
  simp [view, hk]

theorem view_of_over {y : SegMem T} {k : Nat} {o : Over} (hk : y.own k = false)
    (ho : y.seg.overlay k = some o) : y.view k = o.cell := by
  simp [view, hk, ho]

theorem view_of_none {y : SegMem T} {k : Nat} (hk : y.own k = false)
    (ho : y.seg.overlay k = none) : y.view k = y.fresh k := by
  simp [view, hk, ho]

/-- What stores of `v` change in a segment, from `y` to `y'`: only cells in `S` that it sees, each
written with `v` where it did not hold another word; the overlay cells as they are seen, entered at
the count they had; the links only shrink, the events only grow, and nothing else changes. -/
structure Wrote (S : Nat → Prop) (v : E) (y y' : SegMem T) : Prop where
  own : y'.own = y.own
  used : y'.seg.used = y.seg.used
  g : y'.mem.g = y.mem.g
  cache : y'.seg.cache = y.seg.cache
  counts : y'.seg.counts = y.seg.counts
  next : y'.seg.next = y.seg.next
  fresh : ∀ k, y.own k = false → y'.fresh k = y.fresh k
  links : ∀ k j, j ∈ y'.seg.links k → j ∈ y.seg.links k
  events : ∃ X, y'.seg.events.toList = y.seg.events.toList ++ X ∧
    ∀ e ∈ X, ∃ p, S p ∧ e = .put p v
  aband : y.seg.abandoned = true → y'.seg.abandoned = true
  view : ∀ i, y'.view i = y.view i ∨ (S i ∧ ¬ ((y.view i).state = .written ∧ (y.view i).word ≠ v) ∧
    y'.view i = { y.view i with word := v, state := .written })
  ownOver : ∀ k, y.own k = true → y'.seg.overlay k = y.seg.overlay k
  oldOver : ∀ k o, y.own k = false → y.seg.overlay k = some o →
    y'.seg.overlay k = some { o with cell := y'.view k }
  newOver : ∀ k o', y.own k = false → y.seg.overlay k = none → y'.seg.overlay k = some o' →
    o' = ⟨y'.view k, (y.view k).count, 0⟩ ∧ k ∈ y'.seg.overlayKeys
  noneOver : ∀ k, y.own k = false → y.seg.overlay k = none → y'.seg.overlay k = none →
    y'.view k = y.view k
  keysOld : ∀ k ∈ y.seg.overlayKeys, k ∈ y'.seg.overlayKeys
  keysNew : ∀ k ∈ y'.seg.overlayKeys, k ∈ y.seg.overlayKeys ∨ y.seg.overlay k = none

namespace Wrote

variable {S : Nat → Prop} {v : E} {y y1 y2 : SegMem T}

/-- A cell's count does not change. -/
theorem count (h : Wrote S v y y1) (i : Nat) : (y1.view i).count = (y.view i).count := by
  rcases h.view i with e | ⟨-, -, e⟩ <;> rw [e]

/-- A step that changes no cell, no overlay entry and no `used`. -/
theorem of_same (hown : y1.own = y.own) (hu : y1.seg.used = y.seg.used) (hg : y1.mem.g = y.mem.g)
    (hc : y1.seg.cache = y.seg.cache) (hn : y1.seg.counts = y.seg.counts)
    (hf : ∀ k, y.own k = false → y1.fresh k = y.fresh k)
    (hl : ∀ k j, j ∈ y1.seg.links k → j ∈ y.seg.links k)
    (he : ∃ X, y1.seg.events.toList = y.seg.events.toList ++ X ∧
      ∀ e ∈ X, ∃ p, S p ∧ e = .put p v)
    (ha : y.seg.abandoned = true → y1.seg.abandoned = true) (hv : y1.view = y.view)
    (ho : y1.seg.overlay = y.seg.overlay) (hk : y1.seg.overlayKeys = y.seg.overlayKeys)
    (hnx : y1.seg.next = y.seg.next) : Wrote S v y y1 where
  own := hown
  used := hu
  g := hg
  cache := hc
  counts := hn
  next := hnx
  fresh := hf
  links := hl
  events := he
  aband := ha
  view i := .inl (congrFun hv i)
  ownOver k _ := congrFun ho k
  oldOver k o hk' hov := by rw [congrFun ho k, hov, hv, view_of_over hk' hov]
  newOver k o' _ hn' h1 := by rw [congrFun ho k, hn'] at h1; cases h1
  noneOver k _ _ _ := congrFun hv k
  keysOld k hk' := hk ▸ hk'
  keysNew k hk' := .inl (hk ▸ hk')

theorem refl (y : SegMem T) : Wrote S v y y :=
  of_same rfl rfl rfl rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ id) ⟨[], by simp, by simp⟩ id rfl rfl rfl
    rfl

theorem trans (h1 : Wrote S v y y1) (h2 : Wrote S v y1 y2) : Wrote S v y y2 where
  own := h2.own.trans h1.own
  used := h2.used.trans h1.used
  g := h2.g.trans h1.g
  cache := h2.cache.trans h1.cache
  counts := h2.counts.trans h1.counts
  next := h2.next.trans h1.next
  fresh k hk := (h2.fresh k (by rw [h1.own]; exact hk)).trans (h1.fresh k hk)
  links k j hj := h1.links k j (h2.links k j hj)
  events := by
    obtain ⟨X1, e1, p1⟩ := h1.events
    obtain ⟨X2, e2, p2⟩ := h2.events
    refine ⟨X1 ++ X2, by rw [e2, e1, List.append_assoc], fun e he ↦ ?_⟩
    rcases List.mem_append.1 he with he | he
    · exact p1 e he
    · exact p2 e he
  aband ha := h2.aband (h1.aband ha)
  view i := by
    rcases h2.view i with e2 | ⟨hs2, hc2, e2⟩ <;> rcases h1.view i with e1 | ⟨hs1, hc1, e1⟩
    · exact .inl (e2.trans e1)
    · exact .inr ⟨hs1, hc1, e2.trans e1⟩
    · rw [e1] at hc2
      exact .inr ⟨hs2, hc2, by rw [e2, e1]⟩
    · exact .inr ⟨hs1, hc1, by rw [e2, e1]⟩
  ownOver k hk := (h2.ownOver k (by rw [h1.own]; exact hk)).trans (h1.ownOver k hk)
  oldOver k o hk ho := by
    rw [h2.oldOver k _ (by rw [h1.own]; exact hk) (h1.oldOver k o hk ho)]
  newOver k o' hk hn h2o := by
    have hk1 : y1.own k = false := by rw [h1.own]; exact hk
    cases h1o : y1.seg.overlay k with
    | none =>
      obtain ⟨e, hkey⟩ := h2.newOver k o' hk1 h1o h2o
      rw [h1.noneOver k hk hn h1o] at e
      exact ⟨e, hkey⟩
    | some o1 =>
      obtain ⟨e1, hkey1⟩ := h1.newOver k o1 hk hn h1o
      have h3 := h2.oldOver k o1 hk1 h1o
      rw [h2o, e1] at h3
      exact ⟨Option.some.inj h3, h2.keysOld k hkey1⟩
  noneOver k hk hn h2n := by
    have hk1 : y1.own k = false := by rw [h1.own]; exact hk
    cases h1o : y1.seg.overlay k with
    | none => rw [h2.noneOver k hk1 h1o h2n, h1.noneOver k hk hn h1o]
    | some o1 => rw [h2.oldOver k o1 hk1 h1o] at h2n; cases h2n
  keysOld k hk := h2.keysOld k (h1.keysOld k hk)
  keysNew k hk := by
    rcases h2.keysNew k hk with h | h
    · exact h1.keysNew k h
    · refine .inr ?_
      cases h0 : y.seg.overlay k with
      | none => rfl
      | some o =>
        cases hown : y.own k
        · rw [h1.oldOver k o hown h0] at h; cases h
        · rw [h1.ownOver k hown, h0] at h; cases h

end Wrote

/-! ### One store -/

theorem over_overlay (y : SegMem T) (p : Nat) :
    ((y.over p).2.seg.overlay = y.seg.overlay ∧
      (y.over p).2.seg.overlayKeys = y.seg.overlayKeys) ∨
    (y.seg.overlay p = none ∧
      (y.over p).2.seg.overlay = setAt y.seg.overlay p (some ⟨y.fresh p, (y.fresh p).count, 0⟩) ∧
      (y.over p).2.seg.overlayKeys = y.seg.overlayKeys ++ [p]) := by
  rw [over_eq]
  cases y.foreign p <;> cases y.seg.overlay p <;> simp [abandon]

theorem over_rest (y : SegMem T) (p : Nat) :
    (y.over p).2.seg.cache = y.seg.cache ∧ (y.over p).2.seg.counts = y.seg.counts ∧
      (y.over p).2.seg.events = y.seg.events ∧ (y.over p).2.seg.next = y.seg.next ∧
      (y.seg.abandoned = true → (y.over p).2.seg.abandoned = true) := by
  rw [over_eq]
  cases y.foreign p <;> cases y.seg.overlay p <;> simp [abandon]

/-- Entering a cell in the overlay changes nothing the segment sees. -/
theorem wrote_over {S : Nat → Prop} {v : E} (y : SegMem T) {p : Nat} (hp : y.own p = false) :
    Wrote S v y (y.over p).2 := by
  obtain ⟨hc, hn, he, hnx, ha⟩ := over_rest y p
  have hown := over_own y p
  have hview := over_view y p
  refine {
    own := hown
    used := over_seg_used y p
    g := congrArg Mem.g (over_mem y p)
    cache := hc
    counts := hn
    next := hnx
    fresh := fun k _ ↦ fresh_over y p k
    links := fun k j hj ↦ by rwa [over_links] at hj
    events := ⟨[], by rw [he]; simp, by simp⟩
    aband := ha
    view := fun i ↦ .inl (congrFun hview i)
    ownOver := ?_, oldOver := ?_, newOver := ?_
    noneOver := fun k _ _ _ ↦ congrFun hview k
    keysOld := ?_, keysNew := ?_ }
  all_goals rcases over_overlay y p with ⟨ho, hk⟩ | ⟨hp0, ho, hk⟩
  · intro k _; rw [ho]
  · intro k hk'
    have hkp : k ≠ p := by rintro rfl; rw [hp] at hk'; cases hk'
    rw [ho]; simp [setAt, hkp]
  · intro k o hk' hov
    rw [ho, hov, hview, view_of_over hk' hov]
  · intro k o hk' hov
    have hkp : k ≠ p := by rintro rfl; rw [hp0] at hov; cases hov
    rw [ho, hview, view_of_over hk' hov]; simp [setAt, hkp, hov]
  · intro k o' _ hn' h1; rw [ho, hn'] at h1; cases h1
  · intro k o' hk' hn' h1
    rw [ho] at h1
    unfold setAt at h1
    split at h1
    · subst_vars
      cases h1
      rw [hview, view_of_none hk' hn', hk]
      exact ⟨rfl, by simp⟩
    · rw [hn'] at h1; cases h1
  · intro k hk'; rwa [hk]
  · intro k hk'; rw [hk]; exact List.mem_append_left _ hk'
  · intro k hk'; exact .inl (by rwa [hk] at hk')
  · intro k hk'
    rw [hk, List.mem_append, List.mem_singleton] at hk'
    rcases hk' with hk' | rfl
    · exact .inl hk'
    · exact .inr hp0

theorem wrote_slot {S : Nat → Prop} {v : E} (y : SegMem T) (p : Nat) : Wrote S v y (y.slot p).2 := by
  unfold slot
  split
  · exact Wrote.refl y
  · exact wrote_over y (Bool.eq_false_iff.2 ‹_›)

theorem setSlot_rest (y : SegMem T) (p : Nat) (x : Cell) :
    (y.setSlot p x).mem.g = y.mem.g ∧ (y.setSlot p x).seg.cache = y.seg.cache ∧
      (y.setSlot p x).seg.counts = y.seg.counts ∧ (y.setSlot p x).seg.events = y.seg.events ∧
      (y.setSlot p x).seg.abandoned = y.seg.abandoned ∧
      (y.setSlot p x).seg.overlayKeys = y.seg.overlayKeys ∧
      (y.setSlot p x).seg.next = y.seg.next := by
  unfold setSlot; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A write of `v` through `slot`'s reference to a cell of `S`. -/
theorem wrote_setSlot {S : Nat → Prop} {v : E} (y : SegMem T) {p : Nat} (hS : S p)
    (hc : ¬ ((y.view p).state = .written ∧ (y.view p).word ≠ v))
    (he : y.own p = true ∨ (y.seg.overlay p).isSome) :
    Wrote S v y (y.setSlot p { y.view p with word := v, state := .written }) := by
  set x : Cell := { y.view p with word := v, state := .written }
  obtain ⟨hg, hca, hn, hev, ha, hk, hnx⟩ := setSlot_rest y p x
  have hview := setSlot_view x he
  have hown : (y.setSlot p x).own = y.own := setSlot_own p x
  have hvi : ∀ i, i ≠ p → (y.setSlot p x).view i = y.view i := fun i hi ↦ by
    rw [hview]; simp [setAt, hi]
  -- The overlay: an own cell's write leaves it; another's writes its entry.
  have hov : (y.own p = true ∧ (y.setSlot p x).seg.overlay = y.seg.overlay) ∨
      (y.own p = false ∧ (y.setSlot p x).seg.overlay =
        setAt y.seg.overlay p ((y.seg.overlay p).map ({ · with cell := x }))) := by
    unfold setSlot
    cases h : y.own p
    · exact .inr ⟨rfl, by simp⟩
    · exact .inl ⟨rfl, by simp⟩
  refine {
    own := hown
    used := setSlot_seg_used p x
    g := hg
    cache := hca
    counts := hn
    next := hnx
    fresh := ?_
    links := fun k j hj ↦ by rwa [setSlot_links] at hj
    events := ⟨[], by rw [hev]; simp, by simp⟩
    aband := fun h ↦ ha.trans h
    view := ?_, ownOver := ?_, oldOver := ?_, newOver := ?_, noneOver := ?_
    keysOld := fun k h ↦ hk ▸ h
    keysNew := fun k h ↦ .inl (hk ▸ h) }
  · intro k hk'
    unfold setSlot
    split
    · have hkp : k ≠ p := by rintro rfl; rw [hk'] at *; simp_all
      simp [fresh, foreign, hkp]
    · rfl
  · intro i
    by_cases hi : i = p
    · subst hi
      exact .inr ⟨hS, hc, by rw [hview]; simp [setAt, x]⟩
    · exact .inl (hvi i hi)
  · intro k hk'
    rcases hov with ⟨_, ho⟩ | ⟨hp, ho⟩
    · rw [ho]
    · have hkp : k ≠ p := by rintro rfl; rw [hp] at hk'; cases hk'
      rw [ho]; simp [setAt, hkp]
  · intro k o hk' hko
    rcases hov with ⟨hp, ho⟩ | ⟨hp, ho⟩
    · have hkp : k ≠ p := by rintro rfl; rw [hp] at hk'; cases hk'
      rw [ho, hko, hvi k hkp, view_of_over hk' hko]
    · rw [ho]
      by_cases hkp : k = p
      · subst hkp
        rw [hview]; simp [setAt, hko]
      · rw [hvi k hkp, view_of_over hk' hko]; simp [setAt, hkp, hko]
  · intro k o' _ hn' h1
    rcases hov with ⟨_, ho⟩ | ⟨_, ho⟩
    · rw [ho, hn'] at h1; cases h1
    · rw [ho] at h1
      unfold setAt at h1
      split at h1
      · subst_vars; rw [hn'] at h1; cases h1
      · rw [hn'] at h1; cases h1
  · intro k hk' hn' _
    by_cases hkp : k = p
    · subst hkp
      rcases he with he | he
      · rw [he] at hk'; cases hk'
      · rw [hn'] at he; cases he
    · exact hvi k hkp

theorem slot_events (y : SegMem T) (p : Nat) : (y.slot p).2.seg.events = y.seg.events := by
  unfold slot; split
  · rfl
  · exact (over_rest y p).2.2.1

/-- **A store of `v`** on a cell of `S`. -/
theorem wrote_store {S : Nat → Prop} {v : E} (y : SegMem T) {p : Nat} (hS : S p) :
    Wrote S v y (y.store p v).2 := by
  have h1 : Wrote S v y (y.slot p).2 := wrote_slot y p
  rw [store_eq]
  split
  · exact h1.trans (Wrote.of_same rfl rfl rfl rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ id)
      ⟨[], by simp [abandon], by simp⟩ (fun _ ↦ rfl) rfl rfl rfl rfl)
  · rename_i hc
    have h2 := wrote_setSlot (S := S) (v := v) (y.slot p).2 hS (by rwa [slot_view])
      (slot_entered y p)
    rw [slot_view] at h2
    have h12 := h1.trans h2
    dsimp only
    split
    · exact h12.trans (Wrote.of_same rfl rfl rfl rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ id)
        ⟨[.put p v], by simp [event], fun e he ↦ ⟨p, hS, List.mem_singleton.1 he⟩⟩ id rfl rfl rfl
        rfl)
    · exact h12

/-- The store on the cell itself: it gives up, or it writes `v` there, after an event when the cell
is not its own and was not written. -/
theorem store_self (y : SegMem T) (c : Nat) (v : E) :
    (y.store c v).2.seg.abandoned = true ∨
      (¬ ((y.view c).state = .written ∧ (y.view c).word ≠ v) ∧
        (y.store c v).2.view c = { y.view c with word := v, state := .written } ∧
        (y.own c = false → (y.view c).state ≠ .written →
          (y.store c v).2.seg.events = y.seg.events.push (.put c v)) ∧
        (y.own c = false → ((y.store c v).2.seg.overlay c).isSome)) := by
  rw [store_eq]
  split
  · exact .inl rfl
  · rename_i hc
    have hov : y.own c = false → (((y.slot c).2.setSlot c
        { y.view c with word := v, state := .written }).seg.overlay c).isSome := by
      intro hown
      have hown1 : (y.slot c).2.own c = false := by rw [slot_own]; exact hown
      have he := (slot_entered y c).resolve_left (by rw [hown1]; exact Bool.false_ne_true)
      unfold setSlot
      simp only [hown1, Bool.false_eq_true, ↓reduceIte, setAt]
      simpa using he
    have hv : ((y.slot c).2.setSlot c { y.view c with word := v, state := .written }).view c =
        { y.view c with word := v, state := .written } := by
      rw [setSlot_view _ (slot_entered y c)]; simp [setAt]
    have hev : ((y.slot c).2.setSlot c { y.view c with word := v, state := .written }).seg.events =
        y.seg.events := by
      rw [(setSlot_rest _ _ _).2.2.2.1, slot_events]
    refine .inr ⟨hc, ?_, fun hown hw ↦ ?_, fun hown ↦ ?_⟩
    · dsimp only; split
      · exact hv
      · exact hv
    · dsimp only
      split
      · show (_ : SegMem T).seg.events.push _ = _
        rw [hev]
      · rename_i hn
        simp [hown, hw] at hn
    · dsimp only; split
      · exact hov hown
      · exact hov hown

/-! ### `spread` -/

theorem wrote_spreadTo {S : Nat → Prop} {v : E} {y : SegMem T} :
    ∀ (ps todo : List Nat) (s : SegMem T), Wrote S v y s → (∀ p ∈ ps, S p) →
      Wrote S v y (spreadTo v ps (todo, s)).2 ∧
        ∀ q ∈ (spreadTo v ps (todo, s)).1, q ∈ todo ∨ q ∈ ps
  | [], _, _, h, _ => ⟨h, fun _ hq ↦ .inl hq⟩
  | p :: ps, todo, s, h, hps => by
    rw [spreadTo_cons]
    obtain ⟨h1, h2⟩ := wrote_spreadTo ps (if (s.store p v).1 then p :: todo else todo)
      (s.store p v).2 (h.trans (wrote_store s (hps p (List.mem_cons_self ..))))
      fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)
    refine ⟨h1, fun q hq ↦ ?_⟩
    rcases h2 q hq with hq | hq
    · split at hq
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact .inr List.mem_cons_self
        · exact .inl hq
      · exact .inl hq
    · exact .inr (List.mem_cons_of_mem _ hq)

/-- **`spread`'s loop** writes only cells its links reach from its stack. -/
theorem wrote_spreadsTo {S : Nat → Prop} {v : E} {y : SegMem T}
    (hcl : ∀ q p, S q → p ∈ y.seg.links q → S p) {todo : List Nat} {s r : SegMem T}
    (h : SpreadsTo v todo s r) : Wrote S v y s → (∀ q ∈ todo, S q) → Wrote S v y r := by
  induction h with
  | done => exact fun hw _ ↦ hw
  | @step c todo s r _ ih =>
    intro hw ht
    have hc : S c := ht c List.mem_cons_self
    have h1 : Wrote S v y (s.clearLinks c) := hw.trans (Wrote.of_same rfl rfl rfl rfl rfl
      (fun _ _ ↦ rfl) (fun k j hj ↦ by
        change j ∈ setAt s.seg.links c [] k at hj
        unfold setAt at hj
        split at hj
        · cases hj
        · exact hj) ⟨[], by simp [clearLinks], by simp⟩ id rfl rfl rfl rfl)
    obtain ⟨h2, h3⟩ := wrote_spreadTo (s.seg.links c) todo (s.clearLinks c) h1
      fun p hp ↦ hcl c p hc (hw.links c p hp)
    refine ih h2 fun q hq ↦ ?_
    rcases h3 q hq with hq | hq
    · exact ht q (List.mem_cons_of_mem _ hq)
    · exact hcl c q hc (hw.links c q hq)

/-- **A segment's `put`**: only cells its links reach from the stored one are written, with
`v`, and the stored one is, unless it gives up; a cell not its own and not written is first an
event. -/
theorem wrote_put (y : SegMem T) (hy : y.Clean) (c : Nat) (v : E) :
    Wrote (fun i ↦ ReflTransGen (fun a b ↦ b ∈ y.seg.links a) c i) v (y.ensure c) (y.put c v) ∧
      ((y.put c v).seg.abandoned = true ∨
        (¬ ((y.view c).state = .written ∧ (y.view c).word ≠ v) ∧
          ((y.put c v).view c).state = .written ∧ ((y.put c v).view c).word = v ∧
          (y.own c = false → (y.view c).state ≠ .written →
            ∃ X, (y.put c v).seg.events.toList = y.seg.events.toList ++ .put c v :: X) ∧
          (y.own c = false → (y.put c v).seg.overlay c ≠ none))) := by
  set S : Nat → Prop := fun i ↦ ReflTransGen (fun a b ↦ b ∈ y.seg.links a) c i
  set y1 := y.ensure c
  set y2 := (y1.store c v).2
  have hS : S c := .refl
  have h12 : Wrote S v y1 y2 := wrote_store y1 hS
  have hput : y.put c v = if (y1.store c v).1 then y2.spread c v else y2 := rfl
  have h2 : Wrote S v y2 (y.put c v) := by
    rw [hput]
    split
    · have hcl : ∀ q p, S q → p ∈ y2.seg.links q → S p := fun q p hq hp ↦
        hq.tail (by rwa [store_links] at hp)
      have hc2 : y2.Clean := (hy.ensure c).store (show c < max y.seg.used (c + 1) by omega) v
      exact wrote_spreadsTo hcl (hc2.spread_spreadsTo c v) (Wrote.refl y2)
        fun q hq ↦ by rw [List.mem_singleton.1 hq]
    · exact Wrote.refl y2
  refine ⟨h12.trans h2, ?_⟩
  rcases store_self y1 c v with ha | ⟨hc, hv, hev, hovc⟩
  · exact .inl (h2.aband ha)
  · refine .inr ⟨hc, ?_, ?_, fun hown hw ↦ ?_, fun hown ↦ ?_⟩
    · rcases h2.view c with e | ⟨-, -, e⟩
      · rw [e, hv]
      · rw [e]
    · rcases h2.view c with e | ⟨-, -, e⟩
      · rw [e, hv]
      · rw [e]
    · obtain ⟨X, hX, -⟩ := h2.events
      refine ⟨X, ?_⟩
      rw [hX, hev hown hw]
      simp [y1, ensure]
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hovc hown)
      have hown2 : y2.own c = false := by rw [h12.own]; exact hown
      rw [h2.oldOver c o hown2 ho]
      exact Option.some_ne_none _

end SegMem

/-! ## The serial side -/

namespace Store

variable {T : Type}

theorem get_of_cell {u : Mem T} {σ : Exec.Mem} (hr : MemRel u σ) {k : Nat}
    (hs : (u.cells k).state = .written) : σ.get k = some (u.cells k).word := by
  rw [hr.state, sstate_eq_written] at hs
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
  rw [hr.word, Exec.Mem.peek_eq, hw]; rfl

theorem get_of_isWritten {u : Mem T} {σ : Exec.Mem} (hr : MemRel u σ) {k : Nat}
    (h1 : u.isWritten k = true) : σ.get k = some (u.word k) := by
  rw [MemRel.isWritten_eq hr, Exec.Mem.written_eq] at h1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h1
  rw [MemRel.word_eq hr, Exec.Mem.peek_eq, hw]; rfl

theorem isWritten_of_get {u : Mem T} {σ : Exec.Mem} (hr : MemRel u σ) {k : Nat} {w : E}
    (h : σ.get k = some w) : u.isWritten k = true ∧ u.word k = w := by
  rw [MemRel.isWritten_eq hr, Exec.Mem.written_eq, MemRel.word_eq hr, Exec.Mem.peek_eq, h]
  exact ⟨rfl, rfl⟩

variable {σ σ' : Exec.Mem} {s : Abs} {c : Nat} {v : E}

theorem get_put_of_get (h : Models σ s) (h' : Models σ' (s.add (.put c v))) {k : Nat} {w : E}
    (hk : σ.get k = some w) : σ'.get k = some w :=
  (h'.get k w).2 (add_put_has.2 (.inl ((h.get k w).1 hk)))

theorem get_put_of_conn (h' : Models σ' (s.add (.put c v))) {k : Nat} (hk : s.Conn k c) :
    σ'.get k = some v :=
  (h'.get k v).2 (add_put_has.2 (.inr ⟨hk, rfl⟩))

/-- A free cell but the stored one stays free. -/
theorem free_put (h : Models σ s) (h' : Models σ' (s.add (.put c v))) {k : Nat}
    (hg : σ.get k = none) (hc : σ.clsOf k = none) (hkc : k ≠ c) :
    σ'.get k = none ∧ σ'.clsOf k = none := by
  have hnt : ¬ s.Touched k := fun ht ↦ by
    obtain ⟨j, hj, -⟩ := (h.cls k k hg).2 ⟨Conn.rfl', ht⟩
    rw [hc] at hj; cases hj
  have hg' : σ'.get k = none := h'.none_iff.2 fun w hw ↦ by
    rcases add_put_has.1 hw with hw | ⟨hcn, -⟩
    · exact h.none_iff.1 hg w hw
    · rcases conn_eq_or hcn with e | ⟨ht, -⟩
      · exact hkc e
      · exact hnt ht
  refine ⟨hg', ?_⟩
  rcases hj : σ'.clsOf k with _ | j
  · rfl
  · exact absurd ((h'.cls k k hg').1 ⟨j, hj, hj⟩).2 hnt

/-- A serial cell not linked keeps its word and state, but the stored one when free. -/
theorem cell_put {u u' : Mem T} (hr : MemRel u σ) (hr' : MemRel u' σ') (h : Models σ s)
    (h' : Models σ' (s.add (.put c v))) {k : Nat} (hl : (u.cells k).state ≠ .linked)
    (hkc : (u.cells k).state = .unwritten → k ≠ c) :
    (u'.cells k).word = (u.cells k).word ∧ (u'.cells k).state = (u.cells k).state := by
  cases hs : (u.cells k).state with
  | linked => exact absurd hs hl
  | written =>
    obtain ⟨h1, h2⟩ := hr'.state_of_get_some (get_put_of_get h h' (get_of_cell hr hs))
    exact ⟨h2, h1⟩
  | unwritten =>
    have hst := hs
    rw [hr.state] at hst
    have hg : σ.get k = none := by
      rcases hgk : σ.get k with _ | w
      · rfl
      · rw [sstate_of_get_some hgk] at hst; cases hst
    have hc : σ.clsOf k = none := by
      rw [sstate_of_get_none hg] at hst
      rcases hck : σ.clsOf k with _ | j
      · rfl
      · rw [hck] at hst; cases hst
    obtain ⟨hg', hc'⟩ := free_put h h' hg hc (hkc hs)
    refine ⟨?_, ?_⟩
    · rw [hr'.word, hr.word, Exec.Mem.peek_eq, Exec.Mem.peek_eq, hg, hg']
    · rw [hr'.state, sstate_of_get_none hg', hc']; rfl

theorem cell_eq {a b : Cell} (hw : a.word = b.word) (hc : a.count = b.count)
    (hs : a.state = b.state) : a = b := by
  cases a; cases b; simp_all

theorem counts_ensure (m : Mem T) (c : Nat) : (m.ensure c).counts = m.counts := by
  unfold Mem.ensure Mem.grow Mem.reserve; split <;> rfl

/-- What the serial `put` keeps: every cell's count and the highest count, and no link is added. -/
def Counts (m m' : Mem T) : Prop :=
  (∀ i, (m'.cells i).count = (m.cells i).count) ∧ m'.counts = m.counts ∧
    ∀ j x, x ∈ m'.links j → x ∈ m.links j

theorem Counts.refl (m : Mem T) : Counts m m := ⟨fun _ ↦ rfl, rfl, fun _ _ ↦ id⟩

theorem Counts.trans {m1 m2 m3 : Mem T} (h1 : Counts m1 m2) (h2 : Counts m2 m3) : Counts m1 m3 :=
  ⟨fun i ↦ (h2.1 i).trans (h1.1 i), h2.2.1.trans h1.2.1, fun j x hx ↦ h1.2.2 j x (h2.2.2 j x hx)⟩

theorem counts_store {m m' : Mem T} {p : Nat} {b : Bool} (h : m.store p v = .ok (b, m')) :
    Counts m m' := by
  rw [Execute.store_eq] at h
  split at h
  · cases h
  · cases h
    refine ⟨fun i ↦ ?_, counts_ensure m p, fun j x hx ↦ by simpa using hx⟩
    simp only [Mem.cells_setCell, Mem.cells_ensure]
    split <;> simp_all

theorem counts_spreadTo : ∀ {ps todo todo' : List Nat} {m m' : Mem T},
    Mem.spreadTo v ps (todo, m) = .ok (todo', m') → Counts m m'
  | [], _, _, _, _, h => by cases h; exact Counts.refl _
  | p :: ps, todo, todo', m, m', h => by
    rw [Mem.spreadTo_cons] at h
    split at h
    · cases h
    · rename_i b m1 hst
      exact (counts_store hst).trans (counts_spreadTo h)

theorem counts_spreadLoop : ∀ (n : Nat) {todo : List Nat} {m m' : Mem T},
    Mem.spreadLoop v n todo m = .ok m' → Counts m m'
  | 0, _, _, _, h => by cases h; exact Counts.refl _
  | n + 1, todo, m, m', h => by
    rcases todo with _ | ⟨q, todo⟩
    · rw [Mem.spreadLoop_nil] at h; cases h; exact Counts.refl _
    · rw [Mem.spreadLoop_cons] at h
      split at h
      · cases h
      · rename_i todo1 m1 hst
        have hq : Counts m (m.setLinks q []) := ⟨fun _ ↦ rfl, rfl, fun j x hx ↦ by
          rw [Mem.links_setLinks] at hx
          split at hx
          · cases hx
          · exact hx⟩
        exact hq.trans
          ((counts_spreadTo hst).trans (counts_spreadLoop n h))

theorem counts_put {m m' : Mem T} (h : m.put c v = .ok m') : Counts m m' := by
  rw [Execute.put_eq] at h
  split at h
  · cases h
  · rename_i b m1 hst
    have h1 := counts_store hst
    split at h
    · exact h1.trans (counts_spreadLoop _ h)
    · cases h; exact h1

end Store

/-! ## The records -/

/-- The merge's record only grows along its events. -/
theorem MergeView.record_le {E : List Event} {own : Nat → Bool} {ownEnd : Nat → Cell}
    {ownLinks : Nat → List Nat} {held : Nat × Nat} (V : MergeView E own ownEnd ownLinks held) :
    ∀ (X evs : List Event), evs ++ X <+: E → (V.record evs).Le (V.record (evs ++ X))
  | [], evs, _ => by rw [List.append_nil]; exact ⟨fun _ _ ↦ id, fun _ _ ↦ id⟩
  | e :: X, evs, h => by
    have h1 : evs ++ [e] <+: E := List.IsPrefix.trans ⟨X, by simp⟩ h
    have hle : (V.record evs).Le (V.record (evs ++ [e])) := by
      rw [V.step evs e h1]
      cases e.op? with
      | none => exact ⟨fun _ _ ↦ id, fun _ _ ↦ id⟩
      | some o => exact le_add _ o
    have h2 := V.record_le X (evs ++ [e]) (by simpa using h)
    rw [List.append_assoc, List.singleton_append] at h2
    exact hle.trans h2

theorem Reorder.Abs.Le.conn {s t : Abs} (h : s.Le t) {x y : Nat} (hc : s.Conn x y) :
    t.Conn x y :=
  EqvGen.mono (fun a b e ↦ h.1 a b e) x y hc

/-! ## `overMax` -/

/-- An overlay cell's term of `overMax`. -/
def overTerm {T : Type} (t : Mem T) (y : SegMem T) (k : Nat) : Nat :=
  match y.seg.overlay k with
  | some o => if o.cell.count ≠ o.init then (t.cells k).count + (o.cell.count - o.init) else 0
  | none => 0

theorem foldl_max_le {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a b : Nat), (l.map f).foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ l, f x ≤ b
  | [], a, b => by simp
  | x :: l, a, b => by
    rw [List.map_cons, List.foldl_cons, foldl_max_le f l]
    simp only [List.mem_cons, forall_eq_or_imp, max_le_iff]
    tauto

theorem overMax_le {T : Type} (t : Mem T) (y : SegMem T) (b : Nat) :
    overMax t y ≤ b ↔ ∀ k ∈ y.seg.overlayKeys, overTerm t y k ≤ b := by
  rw [show overMax t y = (y.seg.overlayKeys.map (overTerm t y)).foldl max 0 from rfl,
    foldl_max_le]
  simp

theorem SegMem.Wrote.overMax_eq {T : Type} {S : Nat → Prop} {v : E} {y y' : SegMem T}
    (h : SegMem.Wrote S v y y') (t : Mem T) : overMax t y' = overMax t y := by
  have hA : ∀ k, y.seg.overlay k = none → overTerm t y' k = 0 := by
    intro k hn
    cases hown : y.own k
    · cases ho : y'.seg.overlay k with
      | none => simp [overTerm, ho]
      | some o' =>
        obtain ⟨e, -⟩ := h.newOver k o' hown hn ho
        subst e
        simp [overTerm, ho, h.count]
    · simp [overTerm, h.ownOver k hown, hn]
  have hB : ∀ k o, y.seg.overlay k = some o → overTerm t y' k = overTerm t y k := by
    intro k o ho
    cases hown : y.own k
    · simp [overTerm, h.oldOver k o hown ho, ho, h.count, SegMem.view_of_over hown ho]
    · simp [overTerm, h.ownOver k hown]
  have hle : overMax t y ≤ overMax t y := le_rfl
  have hle' : overMax t y' ≤ overMax t y' := le_rfl
  rw [overMax_le] at hle hle'
  refine Nat.le_antisymm ((overMax_le _ _ _).2 fun k hk ↦ ?_) ((overMax_le _ _ _).2 fun k hk ↦ ?_)
  · cases ho : y.seg.overlay k with
    | none => rw [hA k ho]; exact Nat.zero_le _
    | some o =>
      rw [hB k o ho]
      rcases h.keysNew k hk with hk | hk
      · exact hle k hk
      · rw [ho] at hk; cases hk
  · cases ho : y.seg.overlay k with
    | none => simp [overTerm, ho]
    | some o => rw [← hB k o ho]; exact hle' k (h.keysOld k hk)

/-! ## The lockstep -/

variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] (ctx : SegCtx T)

omit [SharedGPowTable T] in
/-- A cell the segment sees written is written serially with its word. -/
theorem SegSim.get_of_view {u : Mem T} {y : SegMem T} {σ : Exec.Mem} (h : SegSim ctx u y)
    (hr : MemRel u σ) {k : Nat} (hk : (y.view k).state = .written) :
    σ.get k = some (y.view k).word := by
  cases hown : y.own k
  · cases ho : y.seg.overlay k with
    | none =>
      rw [SegMem.view_of_none hown ho] at hk ⊢
      obtain ⟨h1, h2⟩ := h.freshWritten k hown ho hk
      rw [Store.get_of_isWritten hr h1, h2]
    | some o =>
      rw [SegMem.view_of_over hown ho] at hk ⊢
      obtain ⟨h1, h2⟩ := h.overWritten k o hown ho hk
      rw [Store.get_of_isWritten hr h1, h2]
  · rw [SegMem.view_of_own hown] at hk ⊢
    obtain ⟨hw, hs⟩ := h.ownEq k hown (by rw [hk]; exact fun e ↦ by cases e)
    rw [Store.get_of_cell hr (hs.trans hk), hw]

/-- **The lockstep of `put`** (C3): the segment's store is the serial one, unless it escapes. -/
theorem sim_put {u : Mem T} {y y' : SegMem T} {c : Nat} {v : E} (h : SegSim ctx u y)
    (hy : Execute.Machine.put y c v = .ok y') :
    SegEsc ctx y' ∨ ∃ u', Execute.Machine.put u c v = .ok u' ∧ SegSim ctx u' y' := by
  have hy' : y' = y.put c v := by
    change Except.ok (y.put c v) = .ok y' at hy
    cases hy; rfl
  subst hy'
  by_cases hesc : SegEsc ctx (y.put c v)
  · exact .inl hesc
  refine .inr ?_
  simp only [SegEsc, not_or, Bool.not_eq_true, not_not] at hesc
  obtain ⟨hab, hpre, hoff⟩ := hesc
  obtain ⟨σ, s, hrel, hmod, hsub, hlinks, hmsub, hputs, hlev⟩ := h.spec
  obtain ⟨hW, hfacts⟩ := SegMem.wrote_put y h.cleanY c v
  obtain ⟨hnc, hvcs, hvcw, hev, hovc⟩ :=
    hfacts.resolve_left (by rw [hab]; exact Bool.false_ne_true)
  set y' := y.put c v with hy'
  obtain ⟨Xe, hXe, hXp⟩ := hW.events
  change y'.seg.events.toList = y.seg.events.toList ++ Xe at hXe
  -- The cells the segment's links reach from `c` are one class with it.
  have hconnS : ∀ i, ReflTransGen (fun a b ↦ b ∈ y.seg.links a) c i → s.Conn c i := by
    intro i hi
    induction hi with
    | refl => exact Conn.rfl'
    | tail _ hab ih => exact ih.trans' (hlinks _ _ hab)
  have hown' : y'.own = y.own := hW.own
  -- The merge's records before and after.
  set R := ctx.view.record y.seg.events.toList
  set R' := ctx.view.record y'.seg.events.toList
  have hle : R.Le R' := by
    rw [hXe] at hpre
    change R.Le (ctx.view.record y'.seg.events.toList)
    rw [hXe]
    exact ctx.view.record_le Xe _ hpre
  have hok : R'.Ok := ctx.view.ok _ hpre
  -- The merge gives `c` the value `v`.
  have hRc : R'.Has c v := by
    by_cases hw : (y.view c).state = .written
    · have hwv : (y.view c).word = v := by
        by_contra hne; exact hnc ⟨hw, hne⟩
      have hg := h.get_of_view ctx hrel hw
      rw [hwv] at hg
      exact hle.has (hsub.1 c v ((hmod.get c v).1 hg))
    · cases hown : y.own c
      · obtain ⟨X, hX⟩ := hev hown hw
        have hpre' : (y.seg.events.toList ++ [.put c v]) ++ X <+: ctx.E := by
          rw [List.append_assoc, List.singleton_append, ← hX]; exact hpre
        have hl := ctx.view.record_le X _ hpre'
        have hstep := ctx.view.step _ _ (List.IsPrefix.trans (List.prefix_append _ _) hpre')
        change (ctx.view.record y'.seg.events.toList).Has c v
        rw [hX, ← List.singleton_append, ← List.append_assoc]
        refine hl.has ?_
        rw [hstep]
        exact add_put_has.2 (.inr ⟨Conn.rfl', rfl⟩)
      · have hown1 : y'.own c = true := by rw [hown']; exact hown
        have hcell : y'.mem.cells c = y'.view c := (SegMem.view_of_own hown1).symm
        have hend : (ctx.ownEnd c).state = .written ∧ (ctx.ownEnd c).word = v := by
          by_contra hne
          refine hoff (.inl ⟨c, hown1, by rw [hcell]; exact hvcs, ?_⟩)
          rwa [hcell, hvcw]
        rw [← hend.2]
        exact ctx.view.ownEnd _ c hpre (by rw [← h.own]; exact hown) hend.1
  -- The serial record with the store, below the merge's.
  have hsub' : Sub (s.add (.put c v)) R' := by
    refine ⟨fun x w hx ↦ ?_, fun x z hc ht ↦ ?_⟩
    · rcases add_put_has.1 hx with hx | ⟨hxc, rfl⟩
      · exact hle.has (hsub.1 x w hx)
      · rcases conn_eq_or hxc with rfl | ⟨htx, -⟩
        · exact hRc
        · rcases hsub.2 x c hxc htx with hc | ⟨w', h1, h2⟩
          · exact hRc.of_conn (Reorder.Abs.Le.conn hle hc)
          · rw [← hok c w' w (hle.has h2) hRc]; exact hle.has h1
    · rcases hsub.2 x z hc ht with hc | ⟨w', h1, h2⟩
      · exact .inl (Reorder.Abs.Le.conn hle hc)
      · exact .inr ⟨w', hle.has h1, hle.has h2⟩
  have hok' : (s.add (.put c v)).Ok := fun x w w' h1 h2 ↦ hok x w w' (hsub'.1 x w h1) (hsub'.1 x w' h2)
  -- The serial store succeeds.
  have ht := hmod.put c v
  rcases hσ : σ.put c v with e | σ'
  · rw [hσ] at ht; exact absurd hok' ht
  rw [hσ] at ht
  change Models σ' (s.add (.put c v)) at ht
  have hrs := Execute.put_rel hrel c v
  rw [hσ] at hrs
  obtain ⟨u', hu', hrel', hg'⟩ := hrs
  refine ⟨u', hu', ?_⟩
  have hcnt := Store.counts_put hu'
  -- A cell the segment sees written after the store is written serially with its word.
  have hG : ∀ k, (y'.view k).state = .written → σ'.get k = some (y'.view k).word := by
    intro k hk
    rcases hW.view k with e | ⟨hSk, -, e⟩
    · rw [e] at hk ⊢; exact Store.get_put_of_get hmod ht (h.get_of_view ctx hrel hk)
    · rw [e]; exact Store.get_put_of_conn ht (hconnS k hSk).symm'
  have hownk : ∀ k, y'.own k = y.own k := fun k ↦ congrFun hown' k
  -- The overlay after the store.
  have hfreshNone : ∀ k, y.own k = false → y'.seg.overlay k = none → y.seg.overlay k = none := by
    intro k hk ho
    cases hyo : y.seg.overlay k with
    | none => rfl
    | some o => rw [hW.oldOver k o hk hyo] at ho; cases ho
  have hu'used : u'.used = max u.used (c + 1) := by
    rw [hrel'.used, ht.used]
    show max s.used (c + 1) = _
    rw [← hmod.used, ← hrel.used]
  have hles : s.Le (s.add (.put c v)) := le_add s _
  have husedle : y.seg.used ≤ y'.seg.used := by
    rw [hW.used]; show y.seg.used ≤ max y.seg.used (c + 1); omega
  -- A cell the segment sees unchanged and unwritten.
  have hunch : ∀ k, (y'.view k).state = .unwritten → y'.view k = y.view k := by
    intro k hk
    rcases hW.view k with e | ⟨-, -, e⟩
    · exact e
    · rw [e] at hk; cases hk
  exact {
    ownEq := fun k hk hnl ↦ by
      rw [hownk] at hk
      have hv' := SegMem.view_of_own (y := y') (by rw [hownk]; exact hk)
      rw [← hv'] at hnl ⊢
      rcases hW.view k with e | ⟨hSk, -, e⟩
      · change y'.view k = y.view k at e
        rw [e] at hnl ⊢
        rw [SegMem.view_of_own hk] at hnl ⊢
        obtain ⟨hw0, hs0⟩ := h.ownEq k hk hnl
        obtain ⟨hw1, hs1⟩ := Store.cell_put hrel hrel' hmod ht (k := k) (by rw [hs0]; exact hnl)
          (fun hun hkc ↦ by
            subst hkc
            rw [hs0, ← SegMem.view_of_own hk, ← e, hvcs] at hun
            cases hun)
        exact ⟨hw1.trans hw0, hs1.trans hs0⟩
      · obtain ⟨h1, h2⟩ := hrel'.state_of_get_some (Store.get_put_of_conn ht (hconnS k hSk).symm')
        rw [e]; exact ⟨h2, h1⟩
    ownCount := fun k hk ↦ by
      rw [hownk] at hk
      rw [← SegMem.view_of_own (y := y') (by rw [hownk]; exact hk), hW.count, hcnt.1]
      change _ = (y.view k).count
      rw [SegMem.view_of_own hk]
      exact h.ownCount k hk
    overWritten := fun k o' hk ho' hw ↦ by
      rw [hownk] at hk
      have hv := SegMem.view_of_over (y := y') (by rw [hownk]; exact hk) ho'
      rw [← hv] at hw ⊢
      exact Store.isWritten_of_get hrel' (hG k hw)
    overCount := fun k o' hk ho' ↦ by
      rw [hownk] at hk
      rw [hcnt.1]
      cases hyo : y.seg.overlay k with
      | some o =>
        rw [hW.oldOver k o hk hyo] at ho'
        cases ho'
        have := h.overCount k o hk hyo
        simp only
        rw [hW.count]
        change _ = _ + (y.view k).count
        rw [SegMem.view_of_over hk hyo]
        exact this
      | none =>
        obtain ⟨e, -⟩ := hW.newOver k o' hk hyo ho'
        subst e
        simp only
        rw [hW.count, h.freshCount k hk hyo]
    freshCount := fun k hk ho' ↦ by
      rw [hownk] at hk
      rw [hcnt.1]
      exact h.freshCount k hk (hfreshNone k hk ho')
    freshWritten := fun k hk ho' hw ↦ by
      rw [hownk] at hk
      have hn := hfreshNone k hk ho'
      rw [hW.fresh k hk] at hw ⊢
      change (y.fresh k).state = .written at hw
      change _ ∧ _ = (y.fresh k).word
      obtain ⟨h1, h2⟩ := h.freshWritten k hk hn hw
      rw [← h2]
      exact Store.isWritten_of_get hrel'
        (Store.get_put_of_get hmod ht (Store.get_of_isWritten hrel h1))
    unwrittenZero := fun k hk hnw ↦ by
      rw [hownk] at hk
      rcases hW.view k with e | ⟨-, -, e⟩
      · change y'.view k = y.view k at e
        rw [e] at hnw ⊢
        exact h.unwrittenZero k hk hnw
      · rw [e] at hnw; exact absurd rfl hnw
    heldUnwritten := fun k hh hk hun ↦ by
      rw [hownk] at hk
      have e := hunch k hun
      rw [e] at hun
      have h0 := h.heldUnwritten k hh hk hun
      have hkc : k ≠ c := by
        rintro rfl
        rw [e, hun] at hvcs
        cases hvcs
      have hg : σ.get k = none := by
        rw [MemRel.isWritten_eq hrel, Exec.Mem.written_eq] at h0
        rcases hgk : σ.get k with _ | w
        · rfl
        · rw [hgk] at h0; cases h0
      -- No serial link leads to `k`, so `c`'s class does not hold it.
      have hncn : ¬ s.Conn k c := by
        intro hcn
        rcases (hmod.conn_iff hg).1 hcn with e' | ⟨j, hj1, hj2⟩
        · exact hkc e'
        · have hv : (σ.vals[j]?).join = none := by rw [← Exec.Mem.get_of_clsOf hj1, hg]
          rcases Relation.ReflTransGen.cases_tail (hrel.conn c k j hj2 hj1 hv) with
            e' | ⟨b, -, hb⟩
          · exact hkc e'
          · exact h.heldLinks k b hh hk hun hb
      have hg' : σ'.get k = none := ht.none_iff.2 fun w hw ↦ by
        rcases add_put_has.1 hw with hw | ⟨hcn, -⟩
        · exact hmod.none_iff.1 hg w hw
        · exact hncn hcn
      rw [MemRel.isWritten_eq hrel', Exec.Mem.written_eq, hg']; rfl
    heldLinks := fun k j hh hk hun hkl ↦ by
      rw [hownk] at hk
      rw [hunch k hun] at hun
      exact h.heldLinks k j hh hk hun (hcnt.2.2 j k hkl)
    overOwn := fun k o ho ↦ by
      rw [hownk]
      cases hk : y.own k
      · rfl
      · rw [hW.ownOver k hk] at ho
        have := h.overOwn k o ho
        rw [hk] at this
        cases this
    overUsed := fun k o' ho' hne ↦ by
      cases hk : y.own k
      · cases hyo : y.seg.overlay k with
        | some o =>
          rw [hW.oldOver k o hk hyo] at ho'
          cases ho'
          simp only at hne
          rw [hW.count] at hne
          change (y.view k).count ≠ _ at hne
          rw [SegMem.view_of_over hk hyo] at hne
          exact lt_of_lt_of_le (h.overUsed k o hyo hne) husedle
        | none =>
          obtain ⟨e, -⟩ := hW.newOver k o' hk hyo ho'
          subst e
          simp only at hne
          rw [hW.count] at hne
          exact absurd rfl hne
      · rw [hW.ownOver k hk] at ho'
        exact lt_of_lt_of_le (h.overUsed k o' ho' hne) husedle
    heldNext := fun k hk ↦ by
      show inRange y'.seg.next k = true
      rw [hW.next]
      exact h.heldNext k hk
    untouched := fun k hk ho' hts htl htl' ↦ by
      rw [hownk] at hk
      have hu0 := h.untouched k hk (hfreshNone k hk ho') hts htl htl'
      have hkc : k ≠ c := by rintro rfl; exact hovc hk ho'
      have hst : (u.cells k).state = .unwritten := by rw [hu0]; exact hts
      obtain ⟨hw1, hs1⟩ := Store.cell_put hrel hrel' hmod ht (k := k)
        (by rw [hst]; exact fun e ↦ by cases e) (fun _ ↦ hkc)
      rw [← hu0]
      exact Store.cell_eq hw1 (hcnt.1 k) hs1
    overMono := fun k o' ho' ↦ by
      cases hk : y.own k
      · cases hyo : y.seg.overlay k with
        | some o =>
          rw [hW.oldOver k o hk hyo] at ho'
          cases ho'
          simp only
          rw [hW.count]
          change o.init ≤ (y.view k).count
          rw [SegMem.view_of_over hk hyo]
          exact h.overMono k o hyo
        | none =>
          obtain ⟨e, -⟩ := hW.newOver k o' hk hyo ho'
          subst e
          simp only
          rw [hW.count]
      · rw [hW.ownOver k hk] at ho'
        exact h.overMono k o' ho'
    overKeys := fun k o' ho' ↦ by
      cases hk : y.own k
      · cases hyo : y.seg.overlay k with
        | some o => exact hW.keysOld k (h.overKeys k o hyo)
        | none => exact (hW.newOver k o' hk hyo ho').2
      · rw [hW.ownOver k hk] at ho'
        exact hW.keysOld k (h.overKeys k o' ho')
    used := by
      rw [hu'used, hW.used, h.used]
      change _ = max _ (max y.seg.used (c + 1))
      omega
    counts := by
      rw [hcnt.2.1, hW.counts, hW.overMax_eq]
      exact h.counts
    reads := hrel'.reads.trans (hrel.reads.symm.trans h.reads)
    spec := ⟨σ', s.add (.put c v), hrel', ht, hsub', fun k j hj ↦ hlinks k j (hW.links k j hj),
      ⟨fun x w hx ↦ hles.has (hmsub.1 x w hx), fun x z hc htc ↦
        (hmsub.2 x z hc htc).imp (Reorder.Abs.Le.conn hles)
          fun ⟨w, h1, h2⟩ ↦ ⟨w, hles.has h1, hles.has h2⟩⟩,
      fun p w hp ↦ by
        rw [hXe, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hles.has (hputs p w hp)
        · obtain ⟨q, hq, he⟩ := hXp _ hp
          cases he
          exact add_put_has.2 (.inr ⟨(hconnS _ hq).symm', rfl⟩),
      fun a b hp ↦ by
        rw [hXe, List.mem_append] at hp
        rcases hp with hp | hp
        · rcases hlev a b hp with hc | ⟨w, hw⟩ | ⟨w, hw⟩
          · exact .inl hc
          · exact .inr (.inl ⟨w, hles.has hw⟩)
          · exact .inr (.inr ⟨w, hles.has hw⟩)
        · obtain ⟨q, -, he⟩ := hXp _ hp
          cases he⟩
    own := hown'.trans h.own
    cleanU := h.cleanU.put hu'
    cleanY := h.cleanY.put c v
    tableU := hg' ▸ h.tableU
    shared := hW.g.trans h.shared
    sharedInv := h.sharedInv
    cache := fun x k hx ↦ h.cache x k (by rw [hW.cache] at hx; exact hx) }

end

end ProverAsm.Model.Segments
