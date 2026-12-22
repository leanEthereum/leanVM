module

public import ProverAsm.Model.Segments.Sim.Store
import ProverAsm.Model.Execute.Link

/-!
# The lockstep of `DEREF`'s cell mode (C5)

`Machine::deref_cell` for a segment (`segments.rs:674`) records a `link` event unless both cells
are its own, enters both cells (`slot`), and then carries a written side to the other (`put`) or
links two sides it sees unwritten (`link`). The serial `deref_cell` decides on its own memory,
which may hold a side written by another iteration.

- Where the segment sees a side written, the serial memory holds it written with that word
  (`LinkSim.written_of_view`), and the segment's `put` is C3's (`sim_put`). Where the segment sees
  only the second side written and the serial memory both, the serial `put` of the first side
  succeeds (C3), so both hold one word and both `put`s leave the serial memory as it is.
- Where the segment sees both sides unwritten, it links them, and the serial `deref_cell` links or
  writes them. As classes it adds the link either way: the statement's memory after it models the
  record with the link added (`Models.link`), which stays below the merge's record because that
  record connects the two cells or gives them one value: the `link` event, or for two own cells
  the own cells' links or words at the segment's end (`OwnOff`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState GPowTable LawfulGPowTable MemRel Machine sstate
  specDerefCell)
open Reorder Reorder.Abs

@[expose] public section

namespace LinkSim

variable {T : Type}

/-! ### The merge's record -/

/-- Two cells a record holds alike: connected, or given one value. -/
def RLink (t : Abs) (x y : Nat) : Prop := t.Conn x y ∨ ∃ v, t.Has x v ∧ t.Has y v

variable {s t t' : Abs} {a b x y z : Nat}

theorem RLink.refl (t : Abs) (x : Nat) : RLink t x x := .inl Conn.rfl'

theorem RLink.symm (h : RLink t x y) : RLink t y x :=
  h.imp Conn.symm' fun ⟨v, h1, h2⟩ ↦ ⟨v, h2, h1⟩

theorem RLink.has (ht : t.Ok) (h : RLink t x y) {v : E} (hy : t.Has y v) : t.Has x v := by
  rcases h with h | ⟨w, hx, hw⟩
  · exact Has.of_conn h hy
  · rwa [ht y v w hy hw]

theorem RLink.trans (ht : t.Ok) (h : RLink t x y) (h' : RLink t y z) : RLink t x z := by
  rcases h' with h' | ⟨w, hy, hz⟩
  · rcases h with h | ⟨w, hx, hy⟩
    · exact .inl (h.trans' h')
    · exact .inr ⟨w, hx, Has.of_conn h'.symm' hy⟩
  · exact .inr ⟨w, h.has ht hy, hz⟩

/-- `Sub`'s second half holds of every connection, touched or not. -/
theorem sub_rlink (h : Sub s t) (hc : s.Conn x y) : RLink t x y := by
  rcases conn_eq_or hc with rfl | ⟨hx, -⟩
  · exact .refl t x
  · exact h.2 x y hc hx

theorem sub_mono (h : Sub s t) (hle : t.Le t') : Sub s t' := by
  refine ⟨fun x v hx ↦ hle.has (h.1 x v hx), fun x y hc hx ↦ ?_⟩
  rcases h.2 x y hc hx with h | ⟨v, h1, h2⟩
  · exact .inl (hle.conn h)
  · exact .inr ⟨v, hle.has h1, hle.has h2⟩

/-- A link the merge's record holds alike stays below it. -/
theorem sub_add_link (h : Sub s t) (ht : t.Ok) (hab : RLink t a b) :
    Sub (s.add (.link a b)) t := by
  refine ⟨fun x w hx ↦ ?_, fun x y hc _ ↦ ?_⟩
  · rcases add_link_has.1 hx with hx | ⟨hxa, hb⟩ | ⟨hxb, ha⟩
    · exact h.1 x w hx
    · exact ((sub_rlink h hxa).trans ht hab).has ht (h.1 b w hb)
    · exact ((sub_rlink h hxb).trans ht hab.symm).has ht (h.1 a w ha)
  · rcases add_link_conn.1 hc with hc | ⟨hxa, hby⟩ | ⟨hxb, hay⟩
    · exact sub_rlink h hc
    · exact ((sub_rlink h hxa).trans ht hab).trans ht (sub_rlink h hby)
    · exact ((sub_rlink h hxb).trans ht hab.symm).trans ht (sub_rlink h hay)

theorem ok_of_sub (h : Sub s t) (ht : t.Ok) : s.Ok :=
  fun x v w hv hw ↦ ht x v w (h.1 x v hv) (h.1 x w hw)

/-! ### The serial side -/

theorem counts_linkTo (m : Mem T) (x y : Nat) : Store.Counts m (m.linkTo x y) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [Mem.linkTo_cells]; split <;> simp_all
  · unfold Mem.linkTo; dsimp only; split <;> exact Store.counts_ensure m x

theorem counts_derefCell {m m' : Mem T} {a b : Nat} (h : m.derefCell a b = .ok m') :
    Store.Counts m m' := by
  unfold Mem.derefCell at h
  split at h
  · exact Store.counts_put h
  · split at h
    · exact Store.counts_put h
    · cases h
      exact (counts_linkTo m a b).trans (counts_linkTo _ b a)

theorem reads_derefCell {m m' : Mem T} {a b : Nat} (h : m.derefCell a b = .ok m') :
    m'.unwrittenReads = m.unwrittenReads := by
  unfold Mem.derefCell at h
  split at h
  · exact Mem.reads_put h
  · split at h
    · exact Mem.reads_put h
    · cases h; simp [Mem.link]

theorem lt_of_isWritten {m : Mem T} {c : Nat} (h : m.isWritten c = true) : c < m.used := by
  by_contra hn
  simp [Mem.isWritten, Mem.covered, hn] at h

theorem state_of_isWritten {m : Mem T} {c : Nat} (h : m.isWritten c = true) :
    (m.cells c).state = .written := by
  have hc := lt_of_isWritten h
  simpa [Mem.isWritten, Mem.covered, hc] using h

theorem word_of_isWritten {m : Mem T} {c : Nat} (h : m.isWritten c = true) :
    m.word c = (m.cells c).word := by
  have hc := lt_of_isWritten h
  simp [Mem.word, Mem.covered, hc]

/-- `put` of a cell's own word on a written cell leaves memory as it is. -/
theorem put_self {m : Mem T} {c : Nat} (hw : m.isWritten c = true) :
    m.put c (m.word c) = .ok m := by
  have hst := state_of_isWritten hw
  have hx : { m.cells c with word := (m.cells c).word, state := .written } = m.cells c := by
    rcases hc : m.cells c with ⟨w, n, st⟩
    rw [hc] at hst
    cases hst
    rfl
  rw [word_of_isWritten hw, Execute.put_eq, Execute.store_eq]
  simp [Mem.ensure_of_lt (lt_of_isWritten hw), hx, Execute.Spread.setCell_self, hst]

/-- A `put` on a written cell that succeeds writes its word. -/
theorem put_word {m m' : Mem T} {c : Nat} {v : E} (hw : m.isWritten c = true)
    (h : m.put c v = .ok m') : v = m.word c := by
  by_contra hne
  have hc : (m.cells c).state = .written ∧ (m.cells c).word ≠ v :=
    ⟨state_of_isWritten hw, fun e ↦ hne (by rw [word_of_isWritten hw, e])⟩
  rw [Execute.put_eq, Execute.store_eq] at h
  simp [hc.1, hc.2] at h

section Spec

variable {u u' : Mem T} {σ σ' : Exec.Mem} {k : Nat} {w : E}

theorem get_link (hs : Models σ s) (hs' : Models σ' (s.add (.link a b))) (hk : σ.get k = some w) :
    σ'.get k = some w :=
  (hs'.get k w).2 (add_link_has.2 (.inl ((hs.get k w).1 hk)))

/-- A cell the serial memory holds written stays written, with its word. -/
theorem written_link (hσ : MemRel u σ) (hσ' : MemRel u' σ') (hs : Models σ s)
    (hs' : Models σ' (s.add (.link a b))) (hk : u.isWritten k = true) :
    u'.isWritten k = true ∧ u'.word k = u.word k := by
  rw [hσ.isWritten_eq] at hk
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hk
  have hw' := get_link hs hs' hw
  refine ⟨?_, ?_⟩
  · rw [hσ'.isWritten_eq]; simp [Exec.Mem.written, hw']
  · rw [hσ'.word_eq, hσ.word_eq]; simp [Exec.Mem.peek, hw, hw']

/-- A cell the serial memory holds unwritten or written, not one of the two, stays as it is. -/
theorem cell_link (hσ : MemRel u σ) (hσ' : MemRel u' σ') (hs : Models σ s)
    (hs' : Models σ' (s.add (.link a b))) (hka : k ≠ a) (hkb : k ≠ b)
    (hk : (u.cells k).state ≠ .linked) :
    (u'.cells k).state = (u.cells k).state ∧ (u'.cells k).word = (u.cells k).word := by
  rcases hg : σ.get k with _ | w
  · have hcls : σ.clsOf k = none := by
      rw [hσ.state, Execute.sstate_of_get_none hg] at hk
      cases hc : σ.clsOf k with
      | none => rfl
      | some i => simp [hc] at hk
    have hnt : ¬ s.Touched k := fun ht ↦ by
      obtain ⟨i, hi, -⟩ := (hs.cls k k hg).2 ⟨Conn.rfl', ht⟩
      rw [hcls] at hi
      cases hi
    have hg' : σ'.get k = none := by
      rcases hg' : σ'.get k with _ | w
      · rfl
      exfalso
      rcases add_link_has.1 ((hs'.get k w).1 hg') with h | ⟨h, -⟩ | ⟨h, -⟩
      · rw [(hs.get k w).2 h] at hg
        cases hg
      · rcases conn_eq_or h with rfl | ⟨ht, -⟩
        · exact hka rfl
        · exact hnt ht
      · rcases conn_eq_or h with rfl | ⟨ht, -⟩
        · exact hkb rfl
        · exact hnt ht
    have hcls' : σ'.clsOf k = none := by
      rcases hc : σ'.clsOf k with _ | i
      · rfl
      exfalso
      obtain ⟨-, ht⟩ := (hs'.cls k k hg').1 ⟨i, hc, hc⟩
      rcases add_link_touched.1 ht with ht | rfl | rfl
      · exact hnt ht
      · exact hka rfl
      · exact hkb rfl
    rw [hσ'.state, hσ'.word, hσ.state, hσ.word, Execute.sstate_of_get_none hg,
      Execute.sstate_of_get_none hg', hcls, hcls']
    simp [Exec.Mem.peek, hg, hg']
  · obtain ⟨h1, h2⟩ := hσ.state_of_get_some hg
    obtain ⟨h1', h2'⟩ := hσ'.state_of_get_some (get_link hs hs' hg)
    exact ⟨h1'.trans h1.symm, h2'.trans h2.symm⟩

/-- **The serial `deref_cell`, as classes**: it succeeds and adds the link, if the record with the
link is below one that gives no cell two values. -/
theorem serial_derefCell (hσ : MemRel u σ) (hs : Models σ s) (hsub : Sub (s.add (.link a b)) t)
    (ht : t.Ok) : ∃ u' σ', u.derefCell a b = .ok u' ∧ MemRel u' σ' ∧ u'.g = u.g ∧
      Models σ' (s.add (.link a b)) := by
  have htr := hs.link a b
  have hsim := hσ.derefCell_rel a b
  rcases he : specDerefCell σ a b with e | σ'
  · rw [he] at htr
    exact absurd (ok_of_sub hsub ht) htr
  · rw [he] at htr hsim
    obtain ⟨u', hu', hrel, hg⟩ := hsim
    exact ⟨u', σ', hu', hrel, hg, htr⟩

/-- A cell no serial link leads to, unwritten, is in no class with another cell, so the link
leaves it unwritten. -/
theorem held_link (hσ : MemRel u σ) (hσ' : MemRel u' σ') (hs : Models σ s)
    (hs' : Models σ' (s.add (.link a b))) (hka : k ≠ a) (hkb : k ≠ b)
    (hw : u.isWritten k = false) (hl : ∀ j, k ∉ u.links j) : u'.isWritten k = false := by
  have hg : σ.get k = none := by
    rw [hσ.isWritten_eq, Exec.Mem.written_eq] at hw
    simpa using hw
  have hconn : ∀ x, x ≠ k → ¬ s.Conn k x := by
    intro x hx hc
    rcases conn_eq_or hc with e | ⟨ht, -⟩
    · exact hx e.symm
    obtain ⟨i, hi, hxi⟩ := (hs.cls k x hg).2 ⟨hc, ht⟩
    have hv : (σ.vals[i]?).join = none := by rw [← Exec.Mem.get_of_clsOf hi]; exact hg
    rcases Relation.ReflTransGen.cases_tail (hσ.conn x k i hxi hi hv) with e | ⟨j, -, hj⟩
    · exact hx e.symm
    · exact hl j hj
  rw [hσ'.isWritten_eq, Exec.Mem.written_eq]
  rcases hg' : σ'.get k with _ | w
  · rfl
  exfalso
  rcases add_link_has.1 ((hs'.get k w).1 hg') with h | ⟨h, -⟩ | ⟨h, -⟩
  · rw [(hs.get k w).2 h] at hg
    cases hg
  · exact hconn a (Ne.symm hka) h
  · exact hconn b (Ne.symm hkb) h

end Spec

theorem links_store {m : Mem T} {c : Nat} {v : E} {p : Bool × Mem T} (h : m.store c v = .ok p) :
    p.2.links = m.links := by
  rw [Execute.store_eq] at h
  split at h
  · cases h
  · cases h
    simp

theorem links_spreadTo {v : E} : ∀ {ps : List Nat} {p q : List Nat × Mem T},
    Mem.spreadTo v ps p = .ok q → ∀ j k, k ∈ q.2.links j → k ∈ p.2.links j
  | [], p, q, h => by cases h; exact fun _ _ ↦ id
  | c :: ps, (todo, m), q, h => by
    simp only [Mem.spreadTo, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      intro j k hk
      have := links_spreadTo h j k hk
      rwa [links_store hr] at this

theorem links_spreadLoop {v : E} : ∀ {n : Nat} {todo : List Nat} {m m' : Mem T},
    Mem.spreadLoop v n todo m = .ok m' → ∀ j k, k ∈ m'.links j → k ∈ m.links j
  | 0, _, _, _, h => by cases h; exact fun _ _ ↦ id
  | _ + 1, [], _, _, h => by cases h; exact fun _ _ ↦ id
  | n + 1, c :: todo, m, m', h => by
    simp only [Mem.spreadLoop, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      intro j k hk
      have := links_spreadTo hr j k (links_spreadLoop h j k hk)
      simp only [Mem.links_setLinks] at this
      split at this
      · cases this
      · exact this

theorem links_put {m m' : Mem T} {c : Nat} {v : E} (h : m.put c v = .ok m') :
    ∀ j k, k ∈ m'.links j → k ∈ m.links j := by
  simp only [Mem.put, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i q hq
    intro j k hk
    split at h
    · have := links_spreadLoop h j k hk
      rwa [links_store hq] at this
    · cases h
      rwa [links_store hq] at hk

/-- The serial `deref_cell` adds at most its own link. -/
theorem links_derefCell {m m' : Mem T} {a b : Nat} (h : m.derefCell a b = .ok m') {j k : Nat}
    (hk : k ∈ m'.links j) : k ∈ m.links j ∨ (j = a ∧ k = b) ∨ (j = b ∧ k = a) := by
  unfold Mem.derefCell at h
  split at h
  · exact .inl (links_put h j k hk)
  · split at h
    · exact .inl (links_put h j k hk)
    · cases h
      exact Execute.Mem.mem_link_links.1 hk

theorem cell_eq {x y : Cell} (hw : x.word = y.word) (hc : x.count = y.count)
    (hs : x.state = y.state) : x = y := by
  cases x; cases y; simp_all

/-! ### The segment's side -/

/-- A cell `link` marks: linked, if it was unwritten. -/
def lk (x : Cell) : Cell := if x.state = .unwritten then { x with state := .linked } else x

@[simp] theorem lk_word (x : Cell) : (lk x).word = x.word := by unfold lk; split <;> rfl
@[simp] theorem lk_count (x : Cell) : (lk x).count = x.count := by unfold lk; split <;> rfl

theorem lk_lk (x : Cell) : lk (lk x) = lk x := by
  unfold lk; split <;> simp_all

theorem lk_written_iff (x : Cell) : (lk x).state = .written ↔ x.state = .written := by
  unfold lk; split <;> simp_all

theorem lk_linked {x : Cell} (h : x.state ≠ .written) : (lk x).state = .linked := by
  unfold lk
  split
  · rfl
  · rename_i hu
    cases hx : x.state <;> simp_all

theorem view_own {s : SegMem T} {k : Nat} (h : s.own k = true) : s.view k = s.mem.cells k := by
  simp [SegMem.view, h]

theorem view_over {s : SegMem T} {k : Nat} {o : Over} (h : s.own k = false)
    (ho : s.seg.overlay k = some o) : s.view k = o.cell := by
  simp [SegMem.view, h, ho]

/-- A cell the segment holds: its own, or in the overlay and not another segment's. -/
def Entered (s : SegMem T) (x : Nat) : Prop :=
  s.own x = true ∨ (s.foreign x = false ∧ (s.seg.overlay x).isSome)

theorem slot_entered_eq {s : SegMem T} {x : Nat} (h : Entered s x) : s.slot x = (s.view x, s) := by
  unfold SegMem.slot
  by_cases hown : s.own x = true
  · simp [hown, SegMem.view]
  · have hf := (h.resolve_left hown).1
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h.resolve_left hown).2
    simp only [hown, Bool.false_eq_true, ↓reduceIte]
    rw [SegMem.over_eq]
    simp [hf, ho, SegMem.view, hown]

/-- What `link` does to the cells `P`: it marks them (`lk`), and changes nothing else the relation
reads but the links and `used`. -/
structure LkFacts (s s' : SegMem T) (P : Nat → Prop) [DecidablePred P] : Prop where
  own : s'.own = s.own
  view : ∀ k, s'.view k = if P k then lk (s.view k) else s.view k
  overNon : ∀ k, s.own k = false → s'.seg.overlay k =
    (s.seg.overlay k).map fun o ↦ if P k then { o with cell := lk o.cell } else o
  overOwn : ∀ k, s.own k = true → s'.seg.overlay k = s.seg.overlay k
  keys : s'.seg.overlayKeys = s.seg.overlayKeys
  fresh : ∀ k, s.own k = false → s'.fresh k = s.fresh k
  foreign : s'.foreign = s.foreign
  counts : s'.seg.counts = s.seg.counts
  next : s'.seg.next = s.seg.next
  abandoned : s'.seg.abandoned = s.seg.abandoned
  cache : s'.seg.cache = s.seg.cache
  g : s'.mem.g = s.mem.g

theorem setSlot_of_own {s : SegMem T} {c : Nat} (x : Cell) (h : s.own c = true) :
    s.setSlot c x = { s with mem := s.mem.setCell c x } := by
  simp [SegMem.setSlot, h]

theorem setSlot_of_non {s : SegMem T} {c : Nat} (x : Cell) (h : s.own c = false) :
    s.setSlot c x =
      { s with seg.overlay :=
        (setAt s.seg.overlay c ((s.seg.overlay c).map ({ · with cell := x }))) } := by
  simp [SegMem.setSlot, h]

theorem LkFacts.setLinks {s s' : SegMem T} {P : Nat → Prop} [DecidablePred P]
    (F : LkFacts s s' P) (L : Nat → List Nat) :
    LkFacts s ({ s' with seg.links := L } : SegMem T) P :=
  ⟨F.own, F.view, F.overNon, F.overOwn, F.keys, F.fresh, F.foreign, F.counts, F.next, F.abandoned,
    F.cache, F.g⟩

theorem LkFacts.of_ensure {s s' : SegMem T} {x : Nat} {P : Nat → Prop} [DecidablePred P]
    (F : LkFacts (s.ensure x) s' P) : LkFacts s s' P :=
  ⟨F.own, F.view, F.overNon, F.overOwn, F.keys, F.fresh, F.foreign, F.counts, F.next, F.abandoned,
    F.cache, F.g⟩

theorem lkFacts_ensure {s : SegMem T} {x : Nat} (hx : lk (s.view x) = s.view x)
    (hov : s.own x = false → ∀ o, s.seg.overlay x = some o → lk o.cell = o.cell) :
    LkFacts s (s.ensure x) (· = x) := by
  refine ⟨rfl, fun k ↦ ?_, fun k _ ↦ ?_, fun k _ ↦ rfl, rfl, fun k _ ↦ rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  · by_cases hk : k = x
    · subst hk; simp only [↓reduceIte, hx]; rfl
    · simp only [hk, ↓reduceIte]; rfl
  · rename_i hk0
    by_cases hk : k = x
    · subst hk
      rcases ho : s.seg.overlay k with _ | o
      · simp [SegMem.ensure, ho]
      · simp [hov hk0 o ho, SegMem.ensure, ho]
    · simp [hk, SegMem.ensure]

theorem lkFacts_setSlot {s : SegMem T} {x : Nat} (h : Entered s x) :
    LkFacts s (s.setSlot x (lk (s.view x))) (· = x) := by
  have he : s.own x = true ∨ (s.seg.overlay x).isSome := h.imp_right fun h ↦ h.2
  have hv := SegMem.setSlot_view (s := s) (lk (s.view x)) he
  by_cases hox : s.own x = true
  · rw [setSlot_of_own _ hox] at hv ⊢
    refine ⟨rfl, fun k ↦ ?_, fun k hk ↦ ?_, fun k _ ↦ rfl, rfl, fun k hk ↦ ?_, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
    · rw [hv]; unfold setAt; split <;> simp_all
    · have hk' : k ≠ x := fun e ↦ by subst e; simp_all
      simp [hk']
    · have hk' : k ≠ x := fun e ↦ by subst e; simp_all
      simp [SegMem.fresh, SegMem.foreign, hk']
  · have hox' : s.own x = false := by simpa using hox
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h.resolve_left hox).2
    have hvx : s.view x = o.cell := view_over hox' ho
    rw [setSlot_of_non _ hox'] at hv ⊢
    refine ⟨rfl, fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, rfl, fun k hk ↦ rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
    · rw [hv]; unfold setAt; split <;> simp_all
    · by_cases hk' : k = x
      · subst hk'; simp [setAt, ho, hvx]
      · simp [setAt, hk']
    · have hk' : k ≠ x := fun e ↦ by subst e; simp_all
      simp [setAt, hk']

theorem linkTo_lk {s : SegMem T} {x : Nat} (y : Nat) (h : Entered s x) :
    LkFacts s (s.linkTo x y) (· = x) := by
  have he : Entered (s.ensure x) x := h
  have hs : s.linkTo x y =
      let s1 := if (s.view x).state = .unwritten then
        (s.ensure x).setSlot x { s.view x with state := .linked } else s.ensure x
      { s1 with seg.links := setAt s1.seg.links x (s1.seg.links x ++ [y]) } := by
    unfold SegMem.linkTo
    dsimp only
    rw [slot_entered_eq he]
    rfl
  rw [hs]
  dsimp only
  split
  · rename_i hu
    have hlk : lk (s.view x) = { s.view x with state := .linked } := by simp [lk, hu]
    rw [← hlk]
    exact ((lkFacts_setSlot (s := s.ensure x) he).setLinks _).of_ensure
  · rename_i hu
    refine (lkFacts_ensure (by simp [lk, hu]) fun hox o ho ↦ ?_).setLinks _
    rw [← view_over hox ho]
    simp [lk, hu]

theorem LkFacts.trans {s s1 s2 : SegMem T} {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    (h : LkFacts s s1 P) (h' : LkFacts s1 s2 Q) : LkFacts s s2 (fun k ↦ P k ∨ Q k) := by
  have hown : ∀ k, s.own k = false → s1.own k = false := fun k hk ↦ by rw [h.own]; exact hk
  refine ⟨h'.own.trans h.own, fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, h'.keys.trans h.keys,
    fun k hk ↦ (h'.fresh k (hown k hk)).trans (h.fresh k hk), h'.foreign.trans h.foreign,
    h'.counts.trans h.counts, h'.next.trans h.next, h'.abandoned.trans h.abandoned,
    h'.cache.trans h.cache, h'.g.trans h.g⟩
  · rw [h'.view, h.view]
    by_cases hP : P k <;> by_cases hQ : Q k <;> simp [hP, hQ, lk_lk]
  · rw [h'.overNon k (hown k hk), h.overNon k hk]
    rcases s.seg.overlay k with _ | o
    · rfl
    · by_cases hP : P k <;> by_cases hQ : Q k <;> simp [hP, hQ, lk_lk]
  · rw [h'.overOwn k (by rw [h.own]; exact hk), h.overOwn k hk]

theorem LkFacts.entered {s s' : SegMem T} {P : Nat → Prop} [DecidablePred P] (F : LkFacts s s' P)
    {x : Nat} (h : Entered s x) : Entered s' x := by
  by_cases hown : s.own x = true
  · exact .inl (by rw [F.own]; exact hown)
  · have hf := h.resolve_left hown
    refine .inr ⟨by rw [F.foreign]; exact hf.1, ?_⟩
    rw [F.overNon x (by simpa using hown), Option.isSome_map]
    exact hf.2

theorem link_lk {s : SegMem T} {a b : Nat} (ha : Entered s a) (hb : Entered s b) :
    LkFacts s (s.link a b) (fun k ↦ k = a ∨ k = b) :=
  (linkTo_lk b ha).trans (linkTo_lk a ((linkTo_lk b ha).entered hb))

theorem LkFacts.over_map {s s' : SegMem T} {P : Nat → Prop} [DecidablePred P] (F : LkFacts s s' P)
    (k : Nat) : (s'.seg.overlay k).map (fun o ↦ (o.init, o.cell.count)) =
      (s.seg.overlay k).map (fun o ↦ (o.init, o.cell.count)) := by
  cases hown : s.own k
  · rw [F.overNon k hown]
    rcases s.seg.overlay k with _ | o
    · rfl
    · by_cases hP : P k <;> simp [hP]
  · rw [F.overOwn k hown]

theorem mem_link_links {s : SegMem T} {a b k j : Nat} :
    j ∈ (s.link a b).seg.links k ↔ j ∈ s.seg.links k ∨ (k = a ∧ j = b) ∨ (k = b ∧ j = a) := by
  unfold SegMem.link
  rw [SegMem.linkTo_links, SegMem.linkTo_links]
  simp only [setAt]
  by_cases hkb : k = b <;> by_cases hka : k = a <;> simp_all

theorem link_seg_used (s : SegMem T) (a b : Nat) :
    (s.link a b).seg.used = max (max s.seg.used (a + 1)) (b + 1) := by
  unfold SegMem.link; rw [SegMem.linkTo_seg_used, SegMem.linkTo_seg_used]

theorem overMax_congr {t : Mem T} {y y' : SegMem T} (hk : y'.seg.overlayKeys = y.seg.overlayKeys)
    (ho : ∀ k, (y'.seg.overlay k).map (fun o ↦ (o.init, o.cell.count)) =
      (y.seg.overlay k).map (fun o ↦ (o.init, o.cell.count))) : overMax t y' = overMax t y := by
  have he : overTerm t y' = overTerm t y := by
    funext k
    have := ho k
    unfold overTerm
    rcases h1 : y'.seg.overlay k with _ | o1 <;> rcases h2 : y.seg.overlay k with _ | o2 <;>
      simp_all
  rw [show overMax t y' = (y'.seg.overlayKeys.map (overTerm t y')).foldl max 0 from rfl,
    show overMax t y = (y.seg.overlayKeys.map (overTerm t y)).foldl max 0 from rfl, he, hk]

theorem linkTo_events (s : SegMem T) (x y : Nat) :
    (s.linkTo x y).seg.events = s.seg.events ∧
      (s.seg.abandoned = true → (s.linkTo x y).seg.abandoned = true) := by
  have hev := SegMem.slot_events (s.ensure x) x
  have hab := (SegMem.wrote_slot (S := fun _ ↦ False) (v := 0) (s.ensure x) x).aband
  have hss : ∀ (t : SegMem T) (v : Cell), (t.setSlot x v).seg.events = t.seg.events ∧
      (t.setSlot x v).seg.abandoned = t.seg.abandoned := fun t v ↦ by
    unfold SegMem.setSlot; split <;> exact ⟨rfl, rfl⟩
  unfold SegMem.linkTo
  dsimp only
  rcases hsl : (s.ensure x).slot x with ⟨c, s1⟩
  rw [hsl] at hev hab
  dsimp only at hev hab ⊢
  split
  · exact ⟨(hss _ _).1.trans hev, fun h ↦ (hss _ _).2.trans (hab h)⟩
  · exact ⟨hev, hab⟩

theorem link_events (s : SegMem T) (a b : Nat) :
    (s.link a b).seg.events = s.seg.events ∧
      (s.seg.abandoned = true → (s.link a b).seg.abandoned = true) := by
  obtain ⟨h1, h2⟩ := linkTo_events s a b
  obtain ⟨h3, h4⟩ := linkTo_events (s.linkTo a b) b a
  exact ⟨h3.trans h1, fun h ↦ h4 (h2 h)⟩

theorem slot_foreign (s : SegMem T) (c : Nat) : (s.slot c).2.foreign = s.foreign := by
  unfold SegMem.slot
  split
  · rfl
  · rw [SegMem.over_eq]
    cases s.foreign c <;> cases s.seg.overlay c <;> rfl

theorem slot_abandoned (s : SegMem T) (c : Nat) :
    s.seg.abandoned = true → (s.slot c).2.seg.abandoned = true :=
  (SegMem.wrote_slot (S := fun _ ↦ False) (v := 0) s c).aband

/-- A cell `slot` entered, unless it gave up. -/
theorem entered_slot (s : SegMem T) (c : Nat) (hab : (s.slot c).2.seg.abandoned = false) :
    Entered (s.slot c).2 c := by
  by_cases hown : s.own c = true
  · exact .inl (by rw [SegMem.slot_own]; exact hown)
  · have hown' : s.own c = false := by simpa using hown
    refine .inr ⟨?_, ?_⟩
    · rw [slot_foreign]
      by_contra hf
      have hf' : s.foreign c = true := by simpa using hf
      apply absurd hab
      unfold SegMem.slot
      simp only [hown', Bool.false_eq_true, ↓reduceIte]
      rw [SegMem.over_eq]
      cases s.seg.overlay c <;> simp [hf', SegMem.abandon]
    · have := SegMem.slot_entered s c
      rw [SegMem.slot_own] at this
      exact this.resolve_left hown
  
/-- `slot` keeps another cell entered. -/
theorem entered_slot_other (s : SegMem T) (c : Nat) {x : Nat} (h : Entered s x) :
    Entered (s.slot c).2 x := by
  by_cases hown : s.own x = true
  · exact .inl (by rw [SegMem.slot_own]; exact hown)
  · have hown' : s.own x = false := by simpa using hown
    obtain ⟨hf, ho⟩ := h.resolve_left hown
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ho
    refine .inr ⟨by rw [slot_foreign]; exact hf, ?_⟩
    rw [(SegMem.wrote_slot (S := fun _ ↦ False) (v := 0) s c).oldOver x o hown' ho]
    rfl

/-- `deref_cell`'s state before it carries or links: the event, and both cells entered. -/
def pre (y : SegMem T) (a b : Nat) : SegMem T :=
  (((if (!(y.own a && y.own b)) = true then y.event (.link a b) else y).slot a).2.slot b).2

theorem derefCell_eq (y : SegMem T) (a b : Nat) : y.derefCell a b =
    if (y.view a).state = .written then (pre y a b).put b (y.view a).word
    else if (y.view b).state = .written then (pre y a b).put a (y.view b).word
    else (pre y a b).link a b := by
  have hv0 : (if (!(y.own a && y.own b)) = true then y.event (.link a b) else y).view = y.view := by
    split <;> rfl
  unfold SegMem.derefCell pre
  dsimp only
  generalize (if (!(y.own a && y.own b)) = true then y.event (.link a b) else y) = y0 at hv0 ⊢
  have e1 := SegMem.slot_fst y0 a
  have v1 := SegMem.slot_view y0 a
  rcases h1 : y0.slot a with ⟨c2, y1⟩
  rw [h1] at e1 v1
  have e2 := SegMem.slot_fst y1 b
  rcases h2 : y1.slot b with ⟨c3, z⟩
  rw [h2] at e2
  dsimp only at e1 v1 e2 ⊢
  rw [e1, e2, v1, hv0]

theorem slot_event (s : SegMem T) (e : Event) (c : Nat) :
    (s.event e).slot c = ((s.slot c).1, (s.slot c).2.event e) := by
  have hf : (s.event e).foreign c = s.foreign c := rfl
  have ho : (s.event e).seg.overlay c = s.seg.overlay c := rfl
  have hfr : (s.event e).fresh c = s.fresh c := rfl
  unfold SegMem.slot
  rw [show (s.event e).own c = s.own c from rfl]
  by_cases hc : s.own c = true
  · simp only [hc, ↓reduceIte]
    rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [SegMem.over_eq, SegMem.over_eq, hf, ho, hfr]
    cases s.foreign c <;> cases s.seg.overlay c <;> rfl

theorem slot_next (s : SegMem T) (c : Nat) : (s.slot c).2.seg.next = s.seg.next := by
  unfold SegMem.slot
  split
  · rfl
  · rw [SegMem.over_eq]
    cases s.foreign c <;> cases s.seg.overlay c <;> rfl

theorem LkFacts.of_event {s s' : SegMem T} {e : Event} {P : Nat → Prop} [DecidablePred P]
    (F : LkFacts (s.event e) s' P) : LkFacts s s' P :=
  ⟨F.own, F.view, F.overNon, F.overOwn, F.keys, F.fresh, F.foreign, F.counts, F.next, F.abandoned,
    F.cache, F.g⟩

section Sim

variable [GPowTable T] [LawfulGPowTable T] {ctx : SegCtx T} {u : Mem T}

/-- A cell the segment sees written is written serially, with its word. -/
theorem written_of_view {y : SegMem T} (h : SegSim ctx u y) {k : Nat}
    (hw : (y.view k).state = .written) : u.isWritten k = true ∧ u.word k = (y.view k).word := by
  obtain ⟨σ, -, hσ, -⟩ := h.spec
  exact Store.isWritten_of_get hσ (h.get_of_view ctx hσ hw)

/-- **Two cells the segment sees unwritten, linked**: the serial `deref_cell` links or writes them,
and keeps the relation. The segment `w` is `z0` with the two cells linked (`LkFacts`), and with
the `link` event or not. -/
theorem sim_link {z0 w : SegMem T} {a b : Nat} (h : SegSim ctx u z0)
    (F : LkFacts z0 w (fun k ↦ k = a ∨ k = b))
    (hev : w.seg.events.toList = z0.seg.events.toList ∨
      w.seg.events.toList = z0.seg.events.toList ++ [.link a b])
    (hlk : ∀ k j, j ∈ w.seg.links k ↔ j ∈ z0.seg.links k ∨ (k = a ∧ j = b) ∨ (k = b ∧ j = a))
    (hused : w.seg.used = max (max z0.seg.used (a + 1)) (b + 1)) (hcl : w.Clean)
    (ha : Entered z0 a) (hb : Entered z0 b)
    (hwa : (z0.view a).state ≠ .written) (hwb : (z0.view b).state ≠ .written)
    (hpre : w.seg.events.toList <+: ctx.E)
    (hab : RLink (ctx.view.record w.seg.events.toList) a b) :
    ∃ u', u.derefCell a b = .ok u' ∧ SegSim ctx u' w := by
  obtain ⟨σ, s, hσ, hs, hsub, hl, hmem, hput, hlev⟩ := h.spec
  have hR : (ctx.view.record w.seg.events.toList).Ok := ctx.view.ok _ hpre
  have hsubw : Sub s (ctx.view.record w.seg.events.toList) := by
    rcases hev with e | e
    · rw [e]; exact hsub
    · rw [e] at hpre ⊢
      exact sub_mono hsub (ctx.view.record_le [.link a b] z0.seg.events.toList hpre)
  have hsub' := sub_add_link hsubw hR hab
  obtain ⟨u', σ', hu', hσ', hg, hs'⟩ := serial_derefCell hσ hs hsub' hR
  have hle : s.Le (s.add (.link a b)) := le_add s _
  have hck := counts_derefCell hu'
  have hnw : ∀ k, (k = a ∨ k = b) → (z0.view k).state ≠ .written := by
    rintro k (rfl | rfl)
    · exact hwa
    · exact hwb
  have hown : ∀ k, w.own k = z0.own k := fun k ↦ by rw [F.own]
  -- An overlay cell after the link is not an own cell, and comes from one before.
  have hoverOwn : ∀ k o, w.seg.overlay k = some o → z0.own k = false := by
    intro k o ho
    cases hk : z0.own k
    · rfl
    · rw [F.overOwn k hk] at ho
      rw [← hk]; exact h.overOwn k o ho
  have hover : ∀ k o, w.seg.overlay k = some o →
      ∃ o0, z0.seg.overlay k = some o0 ∧ o.init = o0.init ∧ o.cell.count = o0.cell.count ∧
        (o.cell.state = .written → ¬ (k = a ∨ k = b) ∧ o = o0) := by
    intro k o ho
    have hk := hoverOwn k o ho
    rw [F.overNon k hk] at ho
    obtain ⟨o0, ho0, e⟩ := Option.map_eq_some_iff.1 ho
    refine ⟨o0, ho0, ?_, ?_, fun hw ↦ ?_⟩ <;> subst e
    · split <;> rfl
    · split <;> simp
    · split at hw
      · rename_i hP
        rw [lk_written_iff, ← view_over hk ho0] at hw
        exact absurd hw (hnw k hP)
      · rename_i hP
        exact ⟨hP, by simp [hP]⟩
  -- A cell the segment sees unwritten after the link is neither of the two.
  have hunw : ∀ k, (w.view k).state = .unwritten → ¬ (k = a ∨ k = b) ∧
      (z0.view k).state = .unwritten := by
    intro k hk
    rw [F.view k] at hk
    split at hk
    · rename_i hP
      rw [lk_linked (hnw k hP)] at hk
      cases hk
    · exact ⟨‹_›, hk⟩
  have hentered : ∀ k, z0.own k = false → z0.seg.overlay k = none → ¬ (k = a ∨ k = b) := by
    rintro k hk ho (rfl | rfl)
    · rcases ha with ha | ⟨-, ha⟩
      · rw [hk] at ha; cases ha
      · rw [ho] at ha; cases ha
    · rcases hb with hb | ⟨-, hb⟩
      · rw [hk] at hb; cases hb
      · rw [ho] at hb; cases hb
  refine ⟨u', hu', {
    ownEq := fun k hk hne ↦ ?_
    ownCount := fun k hk ↦ ?_
    overWritten := fun k o hk ho hw ↦ ?_
    overCount := fun k o hk ho ↦ ?_
    freshCount := fun k hk ho ↦ ?_
    freshWritten := fun k hk ho hw ↦ ?_
    unwrittenZero := fun k hk hw ↦ ?_
    heldUnwritten := fun k hh hk hv ↦ ?_
    heldLinks := fun k j hh hk hv ↦ ?_
    overMono := fun k o ho ↦ ?_
    overKeys := fun k o ho ↦ ?_
    overOwn := fun k o ho ↦ by rw [hown]; exact hoverOwn k o ho
    overUsed := fun k o ho hne ↦ ?_
    heldNext := fun k hk ↦ by rw [F.next]; exact h.heldNext k hk
    untouched := fun k hk ho ht hl1 hl2 ↦ ?_
    used := ?_
    counts := ?_
    reads := by rw [reads_derefCell hu']; exact h.reads
    spec := ⟨σ', s.add (.link a b), hσ', hs', hsub', fun k j hj ↦ ?_, sub_mono hmem hle,
      fun c v hc ↦ ?_, fun x y hxy ↦ ?_⟩
    own := by rw [F.own]; exact h.own
    cleanU := h.cleanU.derefCell hu'
    cleanY := hcl
    tableU := by rw [hg]; exact h.tableU
    shared := by rw [F.g]; exact h.shared
    sharedInv := h.sharedInv
    cache := by rw [F.cache]; exact h.cache }⟩
  · rw [hown] at hk
    have hv := F.view k
    rw [view_own (by rw [hown]; exact hk), view_own hk] at hv
    rw [hv] at hne ⊢
    split at hne
    · rename_i hP
      exact absurd (lk_linked (by rw [← view_own hk]; exact hnw k hP)) hne
    · rename_i hP
      simp only [hP, ↓reduceIte]
      obtain ⟨h1, h2⟩ := h.ownEq k hk hne
      have hka : k ≠ a := fun e ↦ hP (.inl e)
      have hkb : k ≠ b := fun e ↦ hP (.inr e)
      obtain ⟨c1, c2⟩ := cell_link hσ hσ' hs hs' hka hkb (by rw [h2]; exact hne)
      exact ⟨c2.trans h1, c1.trans h2⟩
  · rw [hown] at hk
    have hv := F.view k
    rw [view_own (by rw [hown]; exact hk), view_own hk] at hv
    rw [hv, hck.1 k, h.ownCount k hk]
    split <;> simp
  · rw [hown] at hk
    obtain ⟨o0, ho0, -, -, hw0⟩ := hover k o ho
    obtain ⟨-, rfl⟩ := hw0 hw
    obtain ⟨h1, h2⟩ := h.overWritten k o hk ho0 hw
    obtain ⟨h3, h4⟩ := written_link hσ hσ' hs hs' h1
    exact ⟨h3, h4.trans h2⟩
  · rw [hown] at hk
    obtain ⟨o0, ho0, hi, hc, -⟩ := hover k o ho
    rw [hck.1 k, hi, hc]
    exact h.overCount k o0 hk ho0
  · rw [hown] at hk
    rw [F.overNon k hk, Option.map_eq_none_iff] at ho
    rw [hck.1 k]
    exact h.freshCount k hk ho
  · rw [hown] at hk
    rw [F.overNon k hk, Option.map_eq_none_iff] at ho
    rw [F.fresh k hk] at hw ⊢
    obtain ⟨h1, h2⟩ := h.freshWritten k hk ho hw
    obtain ⟨h3, h4⟩ := written_link hσ hσ' hs hs' h1
    exact ⟨h3, h4.trans h2⟩
  · rw [hown] at hk
    rw [F.view k] at hw ⊢
    split at hw
    · simp only [*, ↓reduceIte, lk_word]
      exact h.unwrittenZero k hk fun e ↦ hw ((lk_written_iff _).2 e)
    · simp only [*, ↓reduceIte]
      exact h.unwrittenZero k hk hw
  · rw [hown] at hk
    obtain ⟨hP, hv0⟩ := hunw k hv
    exact held_link hσ hσ' hs hs' (fun e ↦ hP (.inl e)) (fun e ↦ hP (.inr e))
      (h.heldUnwritten k hh hk hv0) (fun j ↦ h.heldLinks k j hh hk hv0)
  · rw [hown] at hk
    obtain ⟨hP, hv0⟩ := hunw k hv
    intro hj
    rcases links_derefCell hu' hj with hj | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact h.heldLinks k j hh hk hv0 hj
    · exact hP (.inr rfl)
    · exact hP (.inl rfl)
  · obtain ⟨o0, ho0, hi, hc, -⟩ := hover k o ho
    rw [hi, hc]
    exact h.overMono k o0 ho0
  · obtain ⟨o0, ho0, -, -, -⟩ := hover k o ho
    rw [F.keys]; exact h.overKeys k o0 ho0
  · obtain ⟨o0, ho0, hi, hc, -⟩ := hover k o ho
    rw [hi, hc] at hne
    have := h.overUsed k o0 ho0 hne
    rw [hused]
    omega
  · rw [hown] at hk
    rw [F.overNon k hk, Option.map_eq_none_iff] at ho
    have hP := hentered k hk ho
    have hu := h.untouched k hk ho ht hl1 hl2
    have hst : (u.cells k).state ≠ .linked := by rw [hu, ht]; exact fun e ↦ by cases e
    obtain ⟨c1, c2⟩ := cell_link hσ hσ' hs hs' (fun e ↦ hP (.inl e)) (fun e ↦ hP (.inr e)) hst
    rw [← hu]
    exact cell_eq c2 (hck.1 k) c1
  · rw [hσ'.used, hs'.used, hused]
    have h1 := hσ.used
    have h2 := hs.used
    have h3 := h.used
    simp only [Abs.add]
    omega
  · rw [hck.2, h.counts, F.counts, overMax_congr F.keys F.over_map]
  · rcases (hlk k j).1 hj with hj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact add_link_conn.2 (.inl (hl k j hj))
    · exact add_link_conn.2 (.inr (.inl ⟨Conn.rfl', Conn.rfl'⟩))
    · exact add_link_conn.2 (.inr (.inr ⟨Conn.rfl', Conn.rfl'⟩))
  · have hc' : Event.put c v ∈ z0.seg.events.toList := by
      rcases hev with e | e <;> rw [e] at hc
      · exact hc
      · simpa using hc
    exact hle.has (hput c v hc')
  · have hxy' : Event.link x y ∈ z0.seg.events.toList ∨ (x = a ∧ y = b) := by
      rcases hev with e | e <;> rw [e] at hxy
      · exact .inl hxy
      · simpa using hxy
    rcases hxy' with hxy | ⟨rfl, rfl⟩
    · rcases hlev x y hxy with hc | ⟨v, hv⟩ | ⟨v, hv⟩
      · exact .inl (hle.conn hc)
      · exact .inr (.inl ⟨v, hle.has hv⟩)
      · exact .inr (.inr ⟨v, hle.has hv⟩)
    · exact .inl (add_link_conn.2 (.inr (.inl ⟨Conn.rfl', Conn.rfl'⟩)))

/-- Recording a link one of whose cells the serial memory holds written keeps the relation:
serially the link is a store. -/
theorem segSim_linkEvent {y : SegMem T} (h : SegSim ctx u y) (a b : Nat)
    (hp : y.seg.events.toList ++ [.link a b] <+: ctx.E)
    (hw : u.isWritten a = true ∨ u.isWritten b = true) : SegSim ctx u (y.event (.link a b)) := by
  obtain ⟨σ, s, hσ, hs, hsub, hl, hmem, hput, hlev⟩ := h.spec
  have he : (y.event (.link a b)).seg.events.toList = y.seg.events.toList ++ [.link a b] := by
    simp [SegMem.event]
  refine { h with
    spec := ⟨σ, s, hσ, hs, by
      rw [he]; exact sub_mono hsub (ctx.view.record_le [.link a b] y.seg.events.toList hp), hl,
      hmem, fun c v hc ↦ hput c v (by rw [he] at hc; simpa using hc), fun x z hxz ↦ ?_⟩
    cleanY := h.cleanY.event _ }
  rw [he, List.mem_append, List.mem_singleton] at hxz
  rcases hxz with hxz | hxz
  · exact hlev x z hxz
  · cases hxz
    rcases hw with hw | hw
    · exact .inr (.inl ⟨_, (hs.get _ _).1 (Store.get_of_isWritten hσ hw)⟩)
    · exact .inr (.inr ⟨_, (hs.get _ _).1 (Store.get_of_isWritten hσ hw)⟩)

/-- Entering a cell keeps the relation. -/
theorem segSim_slot {y : SegMem T} (h : SegSim ctx u y) (c : Nat) :
    SegSim ctx u (y.slot c).2 := by
  by_cases hco : y.own c = true
  · have : y.slot c = (y.mem.cells c, y) := by simp [SegMem.slot, hco]
    rw [this]; exact h
  have hco' : y.own c = false := by simpa using hco
  obtain ⟨σ, s, hσ, hs, hsub, hl, hmem0, hput, hlev⟩ := h.spec
  have hown := SegMem.slot_own y c
  have hmem := SegMem.slot_mem y c
  have hview := SegMem.slot_view y c
  have hslot : y.slot c = y.over c := by simp [SegMem.slot, hco']
  have hfresh : ∀ k, (y.slot c).2.fresh k = y.fresh k := by
    intro k; rw [hslot]; exact SegMem.fresh_over y c k
  obtain ⟨hcache, hcounts, hev, -⟩ := SegMem.over_rest y c
  rw [← hslot] at hcache hcounts hev
  have hov := SegMem.over_overlay y c
  rw [← hslot] at hov
  have hcl := h.cleanY.slot c
  have hlinks := SegMem.slot_links y c
  have hused := SegMem.slot_seg_used y c
  have hnext := slot_next y c
  have hspec : ∃ σ s, MemRel u σ ∧ Models σ s ∧
      Sub s (ctx.view.record (y.slot c).2.seg.events.toList) ∧
      (∀ k j, j ∈ (y.slot c).2.seg.links k → s.Conn k j) ∧ Sub (memAbs ctx.σ) s ∧
      (∀ c' v, Event.put c' v ∈ (y.slot c).2.seg.events.toList → s.Has c' v) ∧
      ∀ a b, Event.link a b ∈ (y.slot c).2.seg.events.toList →
        s.Conn a b ∨ (∃ v, s.Has a v) ∨ ∃ v, s.Has b v := by
    rw [hev, hlinks]; exact ⟨σ, s, hσ, hs, hsub, hl, hmem0, hput, hlev⟩
  rcases hov with ⟨ho, hk⟩ | ⟨hc0, ho, hk⟩
  · have hmax : overMax ctx.t (y.slot c).2 = overMax ctx.t y :=
      overMax_congr hk fun k ↦ by rw [ho]
    exact {
      ownEq := fun k hk' hne ↦ by rw [hown] at hk'; rw [hmem] at hne ⊢; exact h.ownEq k hk' hne
      ownCount := fun k hk' ↦ by rw [hown] at hk'; rw [hmem]; exact h.ownCount k hk'
      overWritten := fun k o hk' ho' hw ↦ by
        rw [hown] at hk'; rw [ho] at ho'; exact h.overWritten k o hk' ho' hw
      overCount := fun k o hk' ho' ↦ by
        rw [hown] at hk'; rw [ho] at ho'; exact h.overCount k o hk' ho'
      freshCount := fun k hk' ho' ↦ by
        rw [hown] at hk'; rw [ho] at ho'; exact h.freshCount k hk' ho'
      freshWritten := fun k hk' ho' hw ↦ by
        rw [hown] at hk'; rw [ho] at ho'; rw [hfresh] at hw ⊢; exact h.freshWritten k hk' ho' hw
      unwrittenZero := fun k hk' hw ↦ by
        rw [hown] at hk'; rw [hview] at hw ⊢; exact h.unwrittenZero k hk' hw
      heldUnwritten := fun k hh hk' hv ↦ by
        rw [hown] at hk'; rw [hview] at hv; exact h.heldUnwritten k hh hk' hv
      heldLinks := fun k j hh hk' hv ↦ by
        rw [hown] at hk'; rw [hview] at hv; exact h.heldLinks k j hh hk' hv
      overMono := fun k o ho' ↦ by rw [ho] at ho'; exact h.overMono k o ho'
      overKeys := fun k o ho' ↦ by rw [ho] at ho'; rw [hk]; exact h.overKeys k o ho'
      overOwn := fun k o ho' ↦ by rw [ho] at ho'; rw [hown]; exact h.overOwn k o ho'
      overUsed := fun k o ho' hne ↦ by rw [ho] at ho'; rw [hused]; exact h.overUsed k o ho' hne
      heldNext := fun k hk' ↦ by rw [hnext]; exact h.heldNext k hk'
      untouched := fun k hk' ho' ↦ by
        rw [hown] at hk'; rw [ho] at ho'; exact h.untouched k hk' ho'
      used := by rw [hused]; exact h.used
      counts := by rw [hcounts, hmax]; exact h.counts
      reads := h.reads
      spec := hspec
      own := by rw [hown]; exact h.own
      cleanU := h.cleanU
      cleanY := hcl
      tableU := h.tableU
      shared := by rw [hmem]; exact h.shared
      sharedInv := h.sharedInv
      cache := by rw [hcache]; exact h.cache }
  · have hterm : ∀ k, overTerm ctx.t (y.slot c).2 k = overTerm ctx.t y k := by
      intro k
      by_cases hkc : k = c
      · subst hkc; simp [overTerm, ho, hc0, setAt]
      · simp [overTerm, ho, setAt, hkc]
    have hmax : overMax ctx.t (y.slot c).2 = overMax ctx.t y := by
      rw [show overMax ctx.t (y.slot c).2 =
          ((y.slot c).2.seg.overlayKeys.map (overTerm ctx.t (y.slot c).2)).foldl max 0 from rfl,
        show overMax ctx.t y = (y.seg.overlayKeys.map (overTerm ctx.t y)).foldl max 0 from rfl,
        funext hterm, hk]
      simp [overTerm, hc0]
    -- The entered cell is `c`, as `fresh` gives it; every other overlay entry is as before.
    have hnew : ∀ k o, (y.slot c).2.seg.overlay k = some o →
        (k = c ∧ o = ⟨y.fresh c, (y.fresh c).count, 0⟩) ∨ (k ≠ c ∧ y.seg.overlay k = some o) := by
      intro k o ho'
      rw [ho] at ho'
      by_cases hkc : k = c
      · subst hkc
        simp only [setAt, ↓reduceIte, Option.some.injEq] at ho'
        exact .inl ⟨rfl, ho'.symm⟩
      · simp only [setAt, hkc, ↓reduceIte] at ho'
        exact .inr ⟨hkc, ho'⟩
    have hnone : ∀ k, (y.slot c).2.seg.overlay k = none → y.seg.overlay k = none := by
      intro k ho'
      rw [ho] at ho'
      have hkc : k ≠ c := by rintro rfl; simp [setAt] at ho'
      simpa [setAt, hkc] using ho'
    exact {
      ownEq := fun k hk' hne ↦ by rw [hown] at hk'; rw [hmem] at hne ⊢; exact h.ownEq k hk' hne
      ownCount := fun k hk' ↦ by rw [hown] at hk'; rw [hmem]; exact h.ownCount k hk'
      overWritten := fun k o hk' ho' hw ↦ by
        rw [hown] at hk'
        rcases hnew k o ho' with ⟨rfl, rfl⟩ | ⟨-, ho'⟩
        · exact h.freshWritten k hk' hc0 hw
        · exact h.overWritten k o hk' ho' hw
      overCount := fun k o hk' ho' ↦ by
        rw [hown] at hk'
        rcases hnew k o ho' with ⟨rfl, rfl⟩ | ⟨-, ho'⟩
        · have := h.freshCount k hk' hc0
          simp only
          omega
        · exact h.overCount k o hk' ho'
      freshCount := fun k hk' ho' ↦ by
        rw [hown] at hk'; exact h.freshCount k hk' (hnone k ho')
      freshWritten := fun k hk' ho' hw ↦ by
        rw [hown] at hk'
        rw [hfresh] at hw ⊢
        exact h.freshWritten k hk' (hnone k ho') hw
      unwrittenZero := fun k hk' hw ↦ by
        rw [hown] at hk'; rw [hview] at hw ⊢; exact h.unwrittenZero k hk' hw
      heldUnwritten := fun k hh hk' hv ↦ by
        rw [hown] at hk'; rw [hview] at hv; exact h.heldUnwritten k hh hk' hv
      heldLinks := fun k j hh hk' hv ↦ by
        rw [hown] at hk'; rw [hview] at hv; exact h.heldLinks k j hh hk' hv
      overMono := fun k o ho' ↦ by
        rcases hnew k o ho' with ⟨rfl, rfl⟩ | ⟨-, ho'⟩
        · exact le_rfl
        · exact h.overMono k o ho'
      overKeys := fun k o ho' ↦ by
        rw [hk]
        rcases hnew k o ho' with ⟨rfl, rfl⟩ | ⟨-, ho'⟩
        · simp
        · exact List.mem_append_left _ (h.overKeys k o ho')
      overOwn := fun k o ho' ↦ by
        rw [hown]
        rcases hnew k o ho' with ⟨rfl, rfl⟩ | ⟨-, ho'⟩
        · exact hco'
        · exact h.overOwn k o ho'
      overUsed := fun k o ho' hne ↦ by
        rw [hused]
        rcases hnew k o ho' with ⟨rfl, rfl⟩ | ⟨-, ho'⟩
        · exact absurd rfl hne
        · exact h.overUsed k o ho' hne
      heldNext := fun k hk' ↦ by rw [hnext]; exact h.heldNext k hk'
      untouched := fun k hk' ho' ↦ by
        rw [hown] at hk'; exact h.untouched k hk' (hnone k ho')
      used := by rw [hused]; exact h.used
      counts := by rw [hcounts, hmax]; exact h.counts
      reads := h.reads
      spec := hspec
      own := by rw [hown]; exact h.own
      cleanU := h.cleanU
      cleanY := hcl
      tableU := h.tableU
      shared := by rw [hmem]; exact h.shared
      sharedInv := h.sharedInv
      cache := by rw [hcache]; exact h.cache }

end Sim

end LinkSim

open LinkSim in
/-- **C5.** `DEREF`'s cell mode keeps the lockstep relation. -/
theorem sim_derefCell {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
    (ctx : SegCtx T) {u : Mem T} {y y' : SegMem T} {a b : Nat} (h : SegSim ctx u y)
    (hy : Machine.derefCell y a b = .ok y') :
    SegEsc ctx y' ∨ ∃ u', Machine.derefCell u a b = .ok u' ∧ SegSim ctx u' y' := by
  have hy' : y' = y.derefCell a b := by
    change Except.ok (y.derefCell a b) = .ok y' at hy
    cases hy; rfl
  subst hy'
  change SegEsc ctx (y.derefCell a b) ∨ ∃ u', u.derefCell a b = .ok u' ∧ SegSim ctx u' _
  -- Both cells entered, and the `link` event, which comes first, recorded after them.
  set y1 := (y.slot a).2 with hy1
  set z0 := (y1.slot b).2 with hz0def
  have hz0 : SegSim ctx u z0 := segSim_slot (segSim_slot h a) b
  have hz0v : z0.view = y.view := by rw [hz0def, SegMem.slot_view, hy1, SegMem.slot_view]
  have hz0own : z0.own = y.own := by rw [hz0def, SegMem.slot_own, hy1, SegMem.slot_own]
  have hpre : pre y a b =
      if (!(y.own a && y.own b)) = true then z0.event (.link a b) else z0 := by
    unfold pre
    split
    · rw [slot_event, slot_event]
    · rfl
  generalize hzdef : pre y a b = z at hpre
  have hzv : z.view = y.view := by rw [hpre, ← hz0v]; split <;> rfl
  have hcl : z.Clean := by
    rw [hpre]
    split
    · exact (hz0.cleanY).event _
    · exact hz0.cleanY
  rw [derefCell_eq, hzdef]
  -- A segment whose events left the final ones escapes, whatever it does next.
  by_cases hp : z.seg.events.toList <+: ctx.E
  swap
  · refine .inl (.inr (.inl fun hp' ↦ hp ?_))
    split at hp'
    · obtain ⟨X, hX⟩ := (SegMem.wrote_put z hcl b _).1.events
      exact List.IsPrefix.trans ⟨X, hX.symm⟩ hp'
    · split at hp'
      · obtain ⟨X, hX⟩ := (SegMem.wrote_put z hcl a _).1.events
        exact List.IsPrefix.trans ⟨X, hX.symm⟩ hp'
      · rwa [(link_events z a b).1] at hp'
  have hev : (!(y.own a && y.own b)) = true →
      z.seg.events.toList = z0.seg.events.toList ++ [.link a b] := by
    intro hb
    rw [hpre]
    simp [hb, SegMem.event]
  -- Where one side is serially written, the relation holds at `z`, the event recorded.
  have hzs : u.isWritten a = true ∨ u.isWritten b = true → SegSim ctx u z := by
    intro hw
    have hp' := hp
    rw [hpre] at hp' ⊢
    split
    · rename_i hb
      simp only [hb, ↓reduceIte] at hp' 
      exact segSim_linkEvent hz0 a b (by simpa [SegMem.event] using hp') hw
    · exact hz0
  split
  · -- The segment carries `a`'s word to `b`; so does the serial run.
    rename_i hwa
    obtain ⟨hwu, hwd⟩ := written_of_view hz0 (by rw [hz0v]; exact hwa)
    rw [hz0v] at hwd
    rcases sim_put ctx (hzs (.inl hwu)) (c := b) (v := (y.view a).word) rfl with
      he | ⟨u', hu', hs'⟩
    · exact .inl he
    · refine .inr ⟨u', ?_, hs'⟩
      unfold Mem.derefCell
      simp only [hwu, ↓reduceIte, hwd]
      exact hu'
  · split
    · -- The segment carries `b`'s word to `a`.
      rename_i hwa hwb
      obtain ⟨hwu, hwd⟩ := written_of_view hz0 (by rw [hz0v]; exact hwb)
      rw [hz0v] at hwd
      rcases sim_put ctx (hzs (.inr hwu)) (c := a) (v := (y.view b).word) rfl with
        he | ⟨u', hu', hs'⟩
      · exact .inl he
      · refine .inr ⟨u', ?_, hs'⟩
        change u.put a (y.view b).word = .ok u' at hu'
        unfold Mem.derefCell
        by_cases hwa' : u.isWritten a = true
        · -- Serially `a` is written too, with `b`'s word: both `put`s keep the memory.
          have hva := put_word hwa' hu'
          have hu'u : u' = u := by
            rw [hva, put_self hwa'] at hu'
            cases hu'; rfl
          subst hu'u
          simp only [hwa', ↓reduceIte]
          rw [← hva, ← hwd]
          exact put_self hwu
        · simp only [hwa', hwu, Bool.false_eq_true, ↓reduceIte, hwd]
          exact hu'
    · -- The segment links two cells it sees unwritten.
      rename_i hwa hwb
      rw [← hz0v] at hwa hwb
      have hzab : z.seg.abandoned = z0.seg.abandoned := by rw [hpre]; split <;> rfl
      by_cases hab : z.seg.abandoned = true
      · exact .inl (.inl ((link_events z a b).2 hab))
      have hab' : z0.seg.abandoned = false := by rw [← hzab]; simpa using hab
      have hy1ab : y1.seg.abandoned = false := by
        by_contra h1
        exact hab (by rw [hzab, hz0def]; exact slot_abandoned y1 b (by simpa using h1))
      have hea : Entered z0 a := entered_slot_other y1 b (entered_slot y a hy1ab)
      have heb : Entered z0 b := entered_slot y1 b hab'
      -- `z` is `z0` but for the event, so the link's facts transfer.
      have hzF : LkFacts z0 (z.link a b) (fun k ↦ k = a ∨ k = b) ∧
          (∀ k j, j ∈ (z.link a b).seg.links k ↔
            j ∈ z0.seg.links k ∨ (k = a ∧ j = b) ∨ (k = b ∧ j = a)) ∧
          (z.link a b).seg.used = max (max z0.seg.used (a + 1)) (b + 1) := by
        rw [hpre]
        split
        · exact ⟨(link_lk (s := z0.event _) hea heb).of_event, fun k j ↦ mem_link_links,
            link_seg_used _ a b⟩
        · exact ⟨link_lk hea heb, fun k j ↦ mem_link_links, link_seg_used _ a b⟩
      have hevw : (z.link a b).seg.events.toList = z0.seg.events.toList ∨
          (z.link a b).seg.events.toList = z0.seg.events.toList ++ [.link a b] := by
        rw [(link_events z a b).1]
        by_cases hb : (!(y.own a && y.own b)) = true
        · exact .inr (hev hb)
        · left; rw [hpre]; simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hpw : (z.link a b).seg.events.toList <+: ctx.E := by
        rwa [(link_events z a b).1]
      have hR : RLink (ctx.view.record (z.link a b).seg.events.toList) a b ∨
          SegEsc ctx (z.link a b) := by
        rw [(link_events z a b).1]
        by_cases hboth : (y.own a && y.own b) = true
        · -- Two own cells: the merge holds them linked or written alike, unless `OwnOff`.
          by_cases hesc : SegEsc ctx (z.link a b)
          · exact .inr hesc
          refine .inl ?_
          simp only [Bool.and_eq_true] at hboth
          have hca : ctx.own a = true := by rw [← h.own]; exact hboth.1
          have hcb : ctx.own b = true := by rw [← h.own]; exact hboth.2
          have hmem : b ∈ (z.link a b).seg.links a := (hzF.2.1 a b).2 (.inr (.inl ⟨rfl, rfl⟩))
          have hlo : (z.link a b).own = y.own := hzF.1.own.trans hz0own
          by_cases hin : b ∈ ctx.ownLinks a
          · exact .inl (ctx.view.ownLinks _ a b hp hca hcb hin)
          · have : (ctx.ownEnd a).state = .written ∧ (ctx.ownEnd b).state = .written ∧
                (ctx.ownEnd a).word = (ctx.ownEnd b).word := by
              by_contra hne
              exact hesc (.inr (.inr (.inr ⟨a, b, by rw [hlo]; exact hboth.1,
                by rw [hlo]; exact hboth.2, hmem, hin, hne⟩)))
            obtain ⟨h1, h2, h3⟩ := this
            refine .inr ⟨(ctx.ownEnd a).word, ctx.view.ownEnd _ a hp hca h1, ?_⟩
            rw [h3]; exact ctx.view.ownEnd _ b hp hcb h2
        · -- Otherwise the segment recorded the link, which the merge replays.
          refine .inl (.inl ?_)
          have he := hev (by simp [hboth])
          rw [he] at hp ⊢
          rw [ctx.view.step _ _ hp]
          exact add_link_conn.2 (.inr (.inl ⟨Conn.rfl', Conn.rfl'⟩))
      rcases hR with hR | hesc
      · obtain ⟨u', hu', hs'⟩ := sim_link hz0 hzF.1 hevw hzF.2.1 hzF.2.2 (hcl.link a b) hea heb
          hwa hwb hpw hR
        exact .inr ⟨u', hu', hs'⟩
      · exact .inl hesc

end

end ProverAsm.Model.Segments
