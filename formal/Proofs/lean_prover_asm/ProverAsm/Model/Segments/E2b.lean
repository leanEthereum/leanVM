module

public import ProverAsm.Model.Segments.MergeMem
public import ProverAsm.Model.Segments.SegSim
import ProverAsm.Model.Execute.MemFacts

/-!
# E2b: the merge's replay against the record without one-way links

The merge replays a segment's events on `mergeMem0`, where an own cell's link to a cell not its
own is installed from the own side only. The record the statement's view of the merge follows
(`mergeRecord`) starts from `mergeMem0'`, without those links, and adds each event's operation.
The replay from `mergeMem0'` itself can fail where the one from `mergeMem0` succeeds: a one-way
link carries a write ahead of its `link` event, and a `link` into the next segment's first frame
needs that write. What holds is that the replay from `mergeMem0` writes every value the record
gives, at every prefix of the events (`mergeReplay_has`), and joins the record's unwritten
components by its links both ways (`mergeReplay_links`); at the end, the record holds every word
it wrote and every link it holds, given a `link` event for each one-way link
(`mergeReplay_written`); links leave only linked cells (`mergeReplay_linked`); and on the cells
`X` the replay may change, its result is the record's, and off them `m`'s (`mergeReplay_recRel`).

The merged memory `m` is clean only on `X` (the later segments' cells, written in place, may lie
past `used`), so the replay is followed on `X` (`XInv`, `MergeHyps`): every store and link that
changes memory is on `X`, and every link leaves `X` for `X` or a written cell, so `spread` writes
only cells of `X`.

The proof follows the replay with an invariant (`Inv`): every value the record gives a cell is
written there, the two ends of a record's link are written alike or both unwritten, and the two
ends of a link between unwritten cells reach each other along the memory's links through linked
cells, which is what `spread` follows. A store writes, through `spread`, every cell its links
reach from a linked cell (`put_facts`), so it keeps the invariant (`inv_put`). The other way
(`RInv`), a store writes only cells its links reach (`put_reach`), and the memory's links are the
record's.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover Relation
open ProverAsm.Model.Execute (Mem Cell CellState)
open Reorder

variable {T : Type}

/-! ## The record -/

/-- The record of a memory: its links as edges, its written cells' words as values, its
`used`. -/
@[expose] public def absOf (rm : Mem T) : Abs :=
  ⟨fun x y ↦ y ∈ rm.links x, fun x v ↦ rm.isWritten x = true ∧ rm.word x = v, rm.used⟩

/-- The operations the events `evs` replay, in order. -/
@[expose] public def eventOps (evs : List Event) : List MemOp := evs.filterMap Event.op?

/-- **The record of the merge** after the events `evs`: `mergeMem0'`'s record, with the events'
operations. -/
@[expose] public def mergeRecord (m : Mem T) (seg : Segment) (evs : List Event) : Abs :=
  (absOf (mergeMem0' m seg)).addAll (eventOps evs)

/-! ## Writes and links of the memory -/

namespace E2b

/-- Cell `x` of `n` is written. -/
def Wr (n : Mem T) (x : Nat) : Prop := (n.cells x).state = .written

/-- Cell `x` of `n` written with `v`. -/
def wv (n : Mem T) (v : E) (x : Nat) : Cell := { n.cells x with word := v, state := .written }

/-- A link `spread` follows: from a linked cell to an unwritten one. -/
def Step (n : Mem T) (p q : Nat) : Prop :=
  (n.cells p).state = .linked ∧ q ∈ n.links p ∧ ¬ Wr n q

/-- `n'` is `n` with some unwritten cells written with `v`. -/
def Grow (v : E) (n n' : Mem T) : Prop :=
  ∀ x, n'.cells x = n.cells x ∨ (¬ Wr n x ∧ n'.cells x = wv n v x)

variable {n n' n1 : Mem T} {v : E} {x : Nat}

theorem Grow.keep (h : Grow v n n') (hx : Wr n x) : n'.cells x = n.cells x :=
  (h x).resolve_right fun h ↦ h.1 hx

theorem Grow.wr (h : Grow v n n') (hx : Wr n x) : Wr n' x := by
  unfold Wr; rw [h.keep hx]; exact hx

theorem Grow.trans (h : Grow v n n1) (h' : Grow v n1 n') : Grow v n n' := fun x ↦ by
  rcases h x with h1 | ⟨hn, h1⟩
  · rcases h' x with h2 | ⟨hn', h2⟩
    · exact .inl (h2.trans h1)
    · refine .inr ⟨fun hw ↦ hn' (by unfold Wr; rw [h1]; exact hw), ?_⟩
      rw [h2]; unfold wv; rw [h1]
  · have hw : Wr n1 x := by unfold Wr; rw [h1]; rfl
    exact .inr ⟨hn, (h'.keep hw).trans h1⟩

theorem isWritten_eq : n.isWritten x = true ↔ x < n.used ∧ Wr n x := by
  unfold Mem.isWritten Mem.covered Wr
  by_cases hx : x < n.used <;> simp [hx]

theorem wr_of_isWritten (h : n.isWritten x = true) : Wr n x := (isWritten_eq.1 h).2

theorem word_of_isWritten (h : n.isWritten x = true) : n.word x = (n.cells x).word := by
  unfold Mem.word Mem.covered
  simp [(isWritten_eq.1 h).1]

theorem memCell_of_isWritten (h : n.isWritten x = true) : memCell n x = n.cells x := by
  unfold memCell Mem.covered
  simp [(isWritten_eq.1 h).1]

/-- **Nothing past `used` on `X`**: the cells of `X` past `used` are unwritten, and every link
leaves a cell of `X` for a cell of `X` or a written cell. -/
structure XInv (X : Nat → Prop) (n : Mem T) : Prop where
  above : ∀ k, n.used ≤ k → X k → (n.cells k).state = .unwritten
  links : ∀ x y, y ∈ n.links x → X x ∧ (X y ∨ Wr n y)

theorem XInv.lt_of_ne {X : Nat → Prop} (hn : XInv X n) (hx : X x)
    (h : (n.cells x).state ≠ .unwritten) : x < n.used := by
  by_contra hlt
  exact h (hn.above x (by omega) hx)

theorem XInv.isWritten {X : Nat → Prop} (hn : XInv X n) (hx : X x) (h : Wr n x) :
    n.isWritten x = true :=
  isWritten_eq.2 ⟨hn.lt_of_ne hx (fun h' ↦ by unfold Wr at h; rw [h'] at h; cases h), h⟩

/-- A store writes its cell, and only it, with its word, which a written cell already holds. -/
theorem store_ok {c : Nat} {b : Bool} (h : n.store c v = .ok (b, n1)) :
    b = ((n.cells c).state == .linked) ∧ n1.links = n.links ∧
      (∀ x, n1.cells x = if x = c then wv n v c else n.cells x) ∧
      (Wr n c → wv n v c = n.cells c) := by
  rw [Execute.store_eq] at h
  split at h
  · cases h
  · rename_i hc
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, by simp, fun x ↦ by simp [wv], fun hw ↦ ?_⟩
    have hv : (n.cells c).word = v := by
      by_contra hne
      exact hc ⟨hw, hne⟩
    unfold wv
    rw [← hv, ← hw]

theorem store_grow {c : Nat} {b : Bool} (h : n.store c v = .ok (b, n1)) : Grow v n n1 := fun x ↦ by
  obtain ⟨-, -, hc, hw⟩ := store_ok h
  rw [hc x]
  split
  · subst x
    by_cases hx : Wr n c
    · exact .inl (hw hx)
    · exact .inr ⟨hx, rfl⟩
  · exact .inl rfl

/-- A pass of `spread`'s inner loop writes `v` in the cells `ps`, pushes the linked cells it
writes, and changes no link. -/
theorem spreadTo_facts : ∀ {ps todo todo' : List Nat} {m m1 : Mem T},
    Execute.Mem.spreadTo v ps (todo, m) = .ok (todo', m1) →
    (∀ p ∈ todo, p ∈ todo') ∧ (∀ p ∈ todo', p ∈ todo ∨ Wr m1 p) ∧ m1.links = m.links ∧
      (∀ q ∈ ps, Wr m1 q ∧ (m1.cells q).word = v) ∧
      ∀ x, m1.cells x = m.cells x ∨
        (¬ Wr m x ∧ m1.cells x = wv m v x ∧ ((m.cells x).state = .linked → x ∈ todo'))
  | [], todo, todo', m, m1, h => by
    simp only [Execute.Mem.spreadTo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h ↦ h, fun _ h ↦ .inl h, rfl, by simp, fun _ ↦ .inl rfl⟩
  | p :: ps, todo, todo', m, m1, h => by
    rw [Execute.Mem.spreadTo_cons] at h
    split at h
    · cases h
    · rename_i b m2 hst
      obtain ⟨hb, hl2, hc2, hw2⟩ := store_ok hst
      obtain ⟨h1, h2, h3, h4, h5⟩ := spreadTo_facts h
      have hp2 : Wr m2 p := by unfold Wr; rw [hc2]; simp [wv]
      have keep : ∀ x, Wr m2 x → m1.cells x = m2.cells x := fun x hx ↦
        (h5 x).resolve_right fun h ↦ h.1 hx
      refine ⟨fun q hq ↦ h1 q (by split <;> simp [hq]), fun q hq ↦ ?_, by rw [h3, hl2], ?_,
        fun x ↦ ?_⟩
      · rcases h2 q hq with h | h
        · split at h
          · rcases List.mem_cons.1 h with rfl | h
            · exact .inr (by unfold Wr; rw [keep _ hp2]; exact hp2)
            · exact .inl h
          · exact .inl h
        · exact .inr h
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · unfold Wr; rw [keep _ hp2]; exact ⟨hp2, by rw [hc2]; simp [wv]⟩
        · exact h4 q hq
      · by_cases hx : x = p
        · subst hx
          rw [keep _ hp2, hc2]; simp only [↓reduceIte]
          by_cases hw : Wr m x
          · exact .inl (hw2 hw)
          · refine .inr ⟨hw, trivial, fun hl ↦ h1 _ ?_⟩
            rw [hb]
            simp [hl]
        · rcases h5 x with h | ⟨hn, he, hl⟩
          · left; rw [h, hc2]; simp [hx]
          · simp only [Wr, wv, hc2, hx, ↓reduceIte] at hn he hl
            exact .inr ⟨hn, he, hl⟩

/-- **`spread`'s loop**, from written cells: it writes `v` in unwritten cells only, changes only
the links of cells it writes, and writes every cell a link reaches from the stack or from a linked
cell it writes. -/
theorem spreadsTo_facts {todo : List Nat} {m : Mem T} {r : Except Execute.Fault (Mem T)}
    (h : Execute.Mem.SpreadsTo v todo m r) : ∀ {m'}, r = .ok m' → (∀ p ∈ todo, Wr m p) →
    Grow v m m' ∧ (∀ x, m'.links x = m.links x ∨ Wr m' x) ∧
      ∀ p, (p ∈ todo ∨ ((m.cells p).state = .linked ∧ Wr m' p)) →
        ∀ q ∈ m.links p, Wr m' q ∧ (m'.cells q).word = v := by
  induction h with
  | done m =>
    intro m' hr _
    cases hr
    refine ⟨fun _ ↦ .inl rfl, fun _ ↦ .inl rfl, fun p hp ↦ ?_⟩
    rcases hp with hp | ⟨hl, hw⟩
    · cases hp
    · unfold Wr at hw; rw [hl] at hw; cases hw
  | fail _ => intro m' hr; cases hr
  | @step c todo todo' m m1 r hs _ ih =>
    intro m' hr hT
    obtain ⟨h1, h2, h3, h4, h5⟩ := spreadTo_facts hs
    have h5' : ∀ x, m1.cells x = m.cells x ∨
        (¬ Wr m x ∧ m1.cells x = wv m v x ∧ ((m.cells x).state = .linked → x ∈ todo')) := h5
    have hg1 : Grow v m m1 := fun x ↦ (h5' x).imp_right fun h ↦ ⟨h.1, h.2.1⟩
    have hT' : ∀ p ∈ todo', Wr m1 p := fun p hp ↦
      (h2 p hp).elim (fun hp ↦ hg1.wr (hT p (List.mem_cons_of_mem _ hp))) id
    obtain ⟨i1, i2, i3⟩ := ih hr hT'
    have hc : Wr m c := hT c List.mem_cons_self
    have hl1 : ∀ x, x ≠ c → m1.links x = m.links x := fun x hx ↦ by
      rw [h3]; simp [hx]
    refine ⟨hg1.trans i1, fun x ↦ ?_, fun p hp q hq ↦ ?_⟩
    · rcases i2 x with h | h
      · by_cases hx : x = c
        · subst hx; exact .inr (i1.wr (hg1.wr hc))
        · exact .inl (h.trans (hl1 x hx))
      · exact .inr h
    · by_cases hpc : p = c
      · subst hpc
        obtain ⟨hw, hv⟩ := h4 q hq
        exact ⟨i1.wr hw, by rw [i1.keep hw]; exact hv⟩
      · rw [← hl1 p hpc] at hq
        rcases hp with hp | ⟨hl, hw⟩
        · exact i3 p (.inl (h1 p ((List.mem_cons.1 hp).resolve_left hpc))) q hq
        · rcases h5' p with he | ⟨-, -, hp⟩
          · exact i3 p (.inr ⟨by rw [he]; exact hl, hw⟩) q hq
          · exact i3 p (.inl (hp hl)) q hq

theorem store_used {c : Nat} {b : Bool} (h : n.store c v = .ok (b, n1)) :
    n1.used = max n.used (c + 1) := by
  rw [Execute.store_eq] at h
  split at h
  · cases h
  · cases h
    simp [Execute.Mem.used_ensure]

theorem store_xinv {X : Nat → Prop} {c : Nat} {b : Bool} (hn : XInv X n)
    (h : n.store c v = .ok (b, n1)) : XInv X n1 := by
  obtain ⟨-, hl1, hc1, -⟩ := store_ok h
  have hu := store_used h
  refine ⟨fun k hk hX ↦ ?_, fun x y hy ↦ ?_⟩
  · have hkc : k ≠ c := by omega
    rw [hc1]
    simp only [hkc, ↓reduceIte]
    exact hn.above k (by omega) hX
  · rw [hl1] at hy
    obtain ⟨h1, h2⟩ := hn.links x y hy
    exact ⟨h1, h2.imp_right (store_grow h).wr⟩

theorem XInv.setLinks {X : Nat → Prop} (hn : XInv X n) (c : Nat) : XInv X (n.setLinks c []) :=
  ⟨hn.above, fun x y hy ↦ by
    simp only [Execute.Mem.links_setLinks] at hy
    split at hy
    · cases hy
    · exact hn.links x y hy⟩

theorem spreadTo_xinv {X : Nat → Prop} : ∀ {ps todo todo' : List Nat} {m m1 : Mem T}, XInv X m →
    Execute.Mem.spreadTo v ps (todo, m) = .ok (todo', m1) → XInv X m1
  | [], _, _, _, _, hm, h => by
    simp only [Execute.Mem.spreadTo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hm
  | p :: ps, todo, todo', m, m1, hm, h => by
    rw [Execute.Mem.spreadTo_cons] at h
    split at h
    · cases h
    · rename_i b m2 hst
      exact spreadTo_xinv (store_xinv hm hst) h

theorem spreadsTo_xinv {X : Nat → Prop} {todo : List Nat} {m : Mem T}
    {r : Except Execute.Fault (Mem T)} (h : Execute.Mem.SpreadsTo v todo m r) :
    ∀ {m'}, r = .ok m' → XInv X m → XInv X m' := by
  induction h with
  | done m => intro m' hr hm; cases hr; exact hm
  | fail _ => intro m' hr; cases hr
  | step hs _ ih => intro m' hr hm; exact ih hr (spreadTo_xinv (hm.setLinks _) hs)

/-- `f` on the cells of `X`, unwritten elsewhere: what `spread`'s loop counts. -/
noncomputable def onX (X : Nat → Prop) (f : Nat → Cell) : Nat → Cell :=
  fun c ↦ @ite _ (X c) (Classical.propDecidable _) (f c) Cell.unwritten

theorem onX_linked {X : Nat → Prop} {f : Nat → Cell} {c : Nat} :
    (onX X f c).state = .linked ↔ X c ∧ (f c).state = .linked := by
  unfold onX
  split <;> simp_all [Cell.unwritten]

/-- A pass of `spread`'s inner loop on targets of `X` or written: it links no cell, pushes only
cells of `X`, and the stack's length plus the linked cells of `X` below `u` does not grow. -/
theorem spreadTo_countX {X : Nat → Prop} {u : Nat} :
    ∀ {ps todo todo' : List Nat} {m m' : Mem T},
    (∀ c, X c → (m.cells c).state = .linked → c < u) → (∀ p ∈ ps, X p ∨ Wr m p) →
    Execute.Mem.spreadTo v ps (todo, m) = .ok (todo', m') →
    (∀ c, (m'.cells c).state = .linked → (m.cells c).state = .linked) ∧
      (∀ p ∈ todo', p ∈ todo ∨ X p) ∧
      todo'.length + Execute.linkedCount (onX X m'.cells) u ≤
        todo.length + Execute.linkedCount (onX X m.cells) u
  | [], _, _, _, _, _, _, hs => by
    simp only [Execute.Mem.spreadTo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨fun _ h ↦ h, fun _ h ↦ .inl h, le_rfl⟩
  | p :: ps, todo, todo', m, m', hl, hps, hs => by
    rw [Execute.Mem.spreadTo_cons] at hs
    split at hs
    · cases hs
    · rename_i b m1 hst
      obtain ⟨hb, -, hc1, -⟩ := store_ok hst
      have hg := store_grow hst
      have hcell : ∀ i, (m1.cells i).state = .linked → (m.cells i).state = .linked := by
        intro i hi
        rw [hc1] at hi
        split at hi
        · simp [wv] at hi
        · exact hi
      have hcellX : ∀ i, (onX X m1.cells i).state = .linked →
          (onX X m.cells i).state = .linked := fun i hi ↦ by
        rw [onX_linked] at hi ⊢; exact ⟨hi.1, hcell i hi.2⟩
      obtain ⟨hsub, hpush, hcount⟩ := spreadTo_countX (fun c hX hc ↦ hl c hX (hcell c hc))
        (fun q hq ↦ (hps q (List.mem_cons_of_mem _ hq)).imp_right hg.wr) hs
      -- The cell stored: linked, so unwritten, so of `X`.
      have hXp : (m.cells p).state = .linked → X p := fun hlp ↦
        (hps p List.mem_cons_self).resolve_right fun hw ↦ by
          unfold Wr at hw; rw [hw] at hlp; cases hlp
      refine ⟨fun c hc ↦ hcell c (hsub c hc), fun q hq ↦ ?_, ?_⟩
      · rcases hpush q hq with h | h
        · split at h
          · rename_i hlk
            rcases List.mem_cons.1 h with rfl | h
            · rw [hb] at hlk
              exact .inr (hXp (beq_iff_eq.1 hlk))
            · exact .inl h
          · exact .inl h
        · exact .inr h
      · by_cases hlp : (m.cells p).state = .linked
        · rw [hb] at hcount
          simp only [hlp, beq_self_eq_true, ↓reduceIte, List.length_cons] at hcount
          have := Execute.linkedCount_lt (u := u) hcellX (onX_linked.2 ⟨hXp hlp, hlp⟩)
            (fun h ↦ by rw [onX_linked, hc1] at h; simp [wv] at h) (hl p (hXp hlp) hlp)
          omega
        · rw [hb] at hcount
          simp only [(Bool.eq_false_iff.2 fun h ↦ hlp (beq_iff_eq.1 h) :
            ((m.cells p).state == .linked) = false), Bool.false_eq_true, ↓reduceIte] at hcount
          have := Execute.linkedCount_le (u := u) hcellX
          omega

/-- With the stack on `X`, links from `X` to `X` or written cells, and the linked cells of `X`
below `u`, the loop with at least the stack's length plus those cells passes is the loop
without a bound. -/
theorem spreadLoop_spreadsToX {X : Nat → Prop} {u : Nat} :
    ∀ (k : Nat) {todo : List Nat} {m : Mem T},
    (∀ c, X c → (m.cells c).state = .linked → c < u) → (∀ c ∈ todo, X c) →
    (∀ x y, y ∈ m.links x → X x ∧ (X y ∨ Wr m y)) →
    todo.length + Execute.linkedCount (onX X m.cells) u ≤ k →
    Execute.Mem.SpreadsTo v todo m (Execute.Mem.spreadLoop v k todo m)
  | k, [], m, _, _, _, _ => by rw [Execute.Mem.spreadLoop_nil]; exact .done m
  | 0, _ :: _, _, _, _, _, hk => by simp only [List.length_cons] at hk; omega
  | k + 1, c :: todo, m, hl, hT, hL, hk => by
    rw [Execute.Mem.spreadLoop_cons]
    split
    · rename_i e hs
      exact .fail hs
    · rename_i todo' m' hs
      obtain ⟨hsub, hpush, hcount⟩ := spreadTo_countX (m := m.setLinks c []) hl
        (fun p hp ↦ (hL c p hp).2) hs
      obtain ⟨-, -, h3, -, h5⟩ := spreadTo_facts hs
      have hwr : ∀ y, Wr m y → Wr m' y := fun y hy ↦ by
        rcases h5 y with he | ⟨hn, -⟩
        · unfold Wr at hy ⊢; rw [he]; exact hy
        · exact absurd hy hn
      rw [Execute.Mem.cells_setLinks] at hcount
      simp only [List.length_cons] at hk
      refine .step hs (spreadLoop_spreadsToX k (fun c' hX h ↦ hl c' hX (hsub c' h))
        (fun p hp ↦ (hpush p hp).elim (fun h ↦ hT p (List.mem_cons_of_mem _ h)) id)
        (fun x y hy ↦ ?_) (by omega))
      rw [h3] at hy
      simp only [Execute.Mem.links_setLinks] at hy
      split at hy
      · cases hy
      · obtain ⟨h1, h2⟩ := hL x y hy
        exact ⟨h1, h2.imp_right (hwr y)⟩

/-- **`spread` from a cell of `X` is its loop without a bound.** -/
theorem XInv.spread_spreadsTo {X : Nat → Prop} (hn : XInv X n) {c : Nat} (hc : X c) (w : E) :
    Execute.Mem.SpreadsTo w [c] n (n.spread c w) :=
  spreadLoop_spreadsToX (u := n.used) _ (fun _ hX h ↦ hn.lt_of_ne hX fun h' ↦ by rw [h'] at h; cases h)
    (fun _ h ↦ (List.mem_singleton.1 h) ▸ hc) hn.links (by
      simp only [List.length_singleton]
      have := Execute.linkedCount_le_self (onX X n.cells) n.used
      omega)

/-- **A store through `put`** writes its cell with `v`, writes `v` in unwritten cells only,
changes only the links of cells it writes, and writes every cell a link reaches from a linked cell
it writes. -/
theorem put_facts {X : Nat → Prop} {c : Nat} (hn : XInv X n) (hcX : X c)
    (h : n.put c v = .ok n') :
    XInv X n' ∧ (Wr n' c ∧ (n'.cells c).word = v) ∧ Grow v n n' ∧
      (∀ x, n'.links x = n.links x ∨ Wr n' x) ∧
      ∀ p, (n.cells p).state = .linked → Wr n' p → ∀ q ∈ n.links p,
        Wr n' q ∧ (n'.cells q).word = v := by
  rw [Execute.put_eq] at h
  split at h
  · cases h
  · rename_i b n1 hst
    have hx1 := store_xinv hn hst
    obtain ⟨hb, hl1, hc1, -⟩ := store_ok hst
    have hg1 := store_grow hst
    have hw1 : Wr n1 c ∧ (n1.cells c).word = v := by
      simp only [Wr, hc1, ↓reduceIte, wv]; exact ⟨trivial, trivial⟩
    have hother : ∀ p, p ≠ c → n1.cells p = n.cells p := fun p hp ↦ by simp [hc1, hp]
    split at h
    · rename_i hb'
      have hs := hx1.spread_spreadsTo hcX v
      rw [h] at hs
      obtain ⟨i1, i2, i3⟩ := spreadsTo_facts hs rfl (by simpa using hw1.1)
      refine ⟨spreadsTo_xinv hs rfl hx1, ⟨i1.wr hw1.1, by rw [i1.keep hw1.1]; exact hw1.2⟩, hg1.trans i1,
        fun x ↦ by rw [← hl1]; exact i2 x, fun p hl hw q hq ↦ ?_⟩
      rw [← hl1] at hq
      by_cases hpc : p = c
      · subst hpc; exact i3 p (.inl List.mem_cons_self) q hq
      · exact i3 p (.inr ⟨by rw [hother p hpc]; exact hl, hw⟩) q hq
    · rename_i hb'
      cases h
      refine ⟨hx1, hw1, hg1, fun x ↦ by rw [hl1]; exact .inl rfl, fun p hl hw ↦ ?_⟩
      by_cases hpc : p = c
      · subst hpc
        rw [hb, hl] at hb'
        exact absurd rfl hb'
      · unfold Wr at hw; rw [hother p hpc, hl] at hw; cases hw

/-- A pass of `spread`'s inner loop pushes and writes only cells of `ps`. -/
theorem spreadTo_new : ∀ {ps todo todo' : List Nat} {m m1 : Mem T},
    Execute.Mem.spreadTo v ps (todo, m) = .ok (todo', m1) →
    (∀ p ∈ todo', p ∈ todo ∨ p ∈ ps) ∧ ∀ x, ¬ Wr m x → Wr m1 x → x ∈ ps
  | [], todo, todo', m, m1, h => by
    simp only [Execute.Mem.spreadTo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h ↦ .inl h, fun _ h h' ↦ absurd h' h⟩
  | p :: ps, todo, todo', m, m1, h => by
    rw [Execute.Mem.spreadTo_cons] at h
    split at h
    · cases h
    · rename_i b m2 hst
      obtain ⟨-, -, hc2, -⟩ := store_ok hst
      obtain ⟨g1, g2⟩ := spreadTo_new h
      refine ⟨fun q hq ↦ ?_, fun x hx hx1 ↦ ?_⟩
      · rcases g1 q hq with h | h
        · split at h
          · rcases List.mem_cons.1 h with rfl | h
            · exact .inr List.mem_cons_self
            · exact .inl h
          · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · by_cases hxp : x = p
        · subst hxp; exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ (g2 x (fun h ↦ hx ?_) hx1)
          unfold Wr at h ⊢; rw [hc2] at h; simpa [hxp] using h

/-- **`spread`'s loop** only clears links, and writes only cells its links reach from the
stack. -/
theorem spreadsTo_reach {todo : List Nat} {m : Mem T} {r : Except Execute.Fault (Mem T)}
    (h : Execute.Mem.SpreadsTo v todo m r) : ∀ {m'}, r = .ok m' →
    (∀ x, m'.links x ⊆ m.links x) ∧
      ∀ x, ¬ Wr m x → Wr m' x → ∃ p ∈ todo, ReflTransGen (fun a b ↦ b ∈ m.links a) p x := by
  induction h with
  | done m =>
    intro m' hr
    cases hr
    exact ⟨fun _ ↦ List.Subset.refl _, fun _ h h' ↦ absurd h' h⟩
  | fail _ => intro m' hr; cases hr
  | @step c todo todo' m m1 r hs _ ih =>
    intro m' hr
    obtain ⟨-, -, h3, -, -⟩ := spreadTo_facts hs
    obtain ⟨g1, g2⟩ := spreadTo_new hs
    obtain ⟨i1, i2⟩ := ih hr
    have hl1 : ∀ x, m1.links x ⊆ m.links x := fun x y hy ↦ by
      rw [h3] at hy
      simp only [Execute.Mem.links_setLinks] at hy
      split at hy
      · cases hy
      · exact hy
    refine ⟨fun x y hy ↦ hl1 x (i1 x hy), fun x hx hx' ↦ ?_⟩
    by_cases hx1 : Wr m1 x
    · exact ⟨c, List.mem_cons_self, .single (g2 x hx hx1)⟩
    · obtain ⟨p, hp, hpx⟩ := i2 x hx1 hx'
      have hpx' : ReflTransGen (fun a b ↦ b ∈ m.links a) p x :=
        hpx.lift id fun a b h ↦ hl1 a h
      rcases g1 p hp with hp | hp
      · exact ⟨p, List.mem_cons_of_mem _ hp, hpx'⟩
      · exact ⟨c, List.mem_cons_self, hpx'.head hp⟩

/-- **A store through `put`** only clears links, and writes only cells its links reach from its
cell. -/
theorem put_reach {X : Nat → Prop} {c : Nat} (hn : XInv X n) (hcX : X c)
    (h : n.put c v = .ok n') :
    (∀ x, n'.links x ⊆ n.links x) ∧
      ∀ x, ¬ Wr n x → Wr n' x → ReflTransGen (fun a b ↦ b ∈ n.links a) c x := by
  rw [Execute.put_eq] at h
  split at h
  · cases h
  · rename_i b n1 hst
    obtain ⟨-, hl1, hc1, -⟩ := store_ok hst
    have hother : ∀ x, x ≠ c → ¬ Wr n x → ¬ Wr n1 x := fun x hx hw h ↦ by
      unfold Wr at h hw; rw [hc1] at h; simp [hx] at h; exact hw h
    split at h
    · have hs := (store_xinv hn hst).spread_spreadsTo hcX v
      rw [h] at hs
      obtain ⟨i1, i2⟩ := spreadsTo_reach hs rfl
      refine ⟨fun x ↦ by rw [← hl1]; exact i1 x, fun x hx hx' ↦ ?_⟩
      by_cases hxc : x = c
      · subst hxc; exact .refl
      · obtain ⟨p, hp, hpx⟩ := i2 x (hother x hxc hx) hx'
        rw [List.mem_singleton.1 hp, hl1] at hpx
        exact hpx
    · cases h
      refine ⟨fun x ↦ by rw [hl1], fun x hx hx' ↦ ?_⟩
      by_cases hxc : x = c
      · subst hxc; exact .refl
      · exact absurd hx' (hother x hxc hx)

/-- A write along a path of `spread`'s links from a cell a store wrote reaches its end. -/
theorem reach_wr (hg : Grow v n n')
    (hP : ∀ p, (n.cells p).state = .linked → Wr n' p → ∀ q ∈ n.links p,
      Wr n' q ∧ (n'.cells q).word = v)
    {x y : Nat} (hxy : ReflTransGen (Step n) x y) :
    Wr n' x → ¬ Wr n x → Wr n' y ∧ (n'.cells y).word = (n'.cells x).word := by
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hx _ ↦ ⟨hx, rfl⟩
  | head hs _ ih =>
    intro hx hnx
    obtain ⟨hl, hq, hnz⟩ := hs
    obtain ⟨hz, hzv⟩ := hP _ hl hx _ hq
    obtain ⟨hy, hyz⟩ := ih hz hnz
    refine ⟨hy, hyz.trans (hzv.trans ?_)⟩
    rcases hg _ with he | ⟨-, he⟩
    · exact absurd (by unfold Wr; rw [← he]; exact hx) hnx
    · rw [he]; rfl

/-- A path of `spread`'s links to a cell a store left unwritten is one after the store. -/
theorem path_keep (hg : Grow v n n')
    (hP : ∀ p, (n.cells p).state = .linked → Wr n' p → ∀ q ∈ n.links p,
      Wr n' q ∧ (n'.cells q).word = v)
    (hl : ∀ x, n'.links x = n.links x ∨ Wr n' x) {x y : Nat}
    (hxy : ReflTransGen (Step n) x y) : ¬ Wr n' y → ReflTransGen (Step n') x y := by
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ ↦ .refl
  | @head a z hs hzy ih =>
    intro hy
    have hna : ¬ Wr n a := fun h ↦ by unfold Wr at h; rw [hs.1] at h; cases h
    have hna' : ¬ Wr n' a := fun h ↦ hy (reach_wr hg hP (hzy.head hs) h hna).1
    have hnz' : ¬ Wr n' z := fun h ↦ hy (reach_wr hg hP hzy h hs.2.2).1
    refine (ih hy).head ⟨?_, ?_, hnz'⟩
    · rcases hg a with he | ⟨-, he⟩
      · rw [he]; exact hs.1
      · exact absurd (by unfold Wr; rw [he]; rfl) hna'
    · rcases hl a with he | he
      · rw [he]; exact hs.2.1
      · exact absurd he hna'

/-- What `link` keeps: written cells and words, linked cells, and links. -/
structure LinkGrow (n n' : Mem T) : Prop where
  wr : ∀ x, Wr n' x ↔ Wr n x
  word : ∀ x, (n'.cells x).word = (n.cells x).word
  linked : ∀ x, (n.cells x).state = .linked → (n'.cells x).state = .linked
  links : ∀ x, n.links x ⊆ n'.links x

theorem LinkGrow.trans (h : LinkGrow n n1) (h' : LinkGrow n1 n') : LinkGrow n n' where
  wr x := (h'.wr x).trans (h.wr x)
  word x := (h'.word x).trans (h.word x)
  linked x hx := h'.linked x (h.linked x hx)
  links x _ hy := h'.links x (h.links x hy)

theorem linkTo_links (m : Mem T) (a b i : Nat) :
    (m.linkTo a b).links i = if i = a then m.links a ++ [b] else m.links i := by
  unfold Mem.linkTo
  dsimp only
  split <;> simp [Mem.setLinks, Mem.setCell]

/-- `link`'s links are the memory's and the two it adds. -/
theorem link_links {m : Mem T} {a b x y : Nat} (h : y ∈ (m.link a b).links x) :
    y ∈ m.links x ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  unfold Mem.link at h
  rw [linkTo_links] at h
  split at h
  · rename_i hx
    subst hx
    rcases List.mem_append.1 h with h | h
    · rw [linkTo_links] at h
      split at h
      · rename_i hab
        rcases List.mem_append.1 h with h | h
        · exact .inl (hab ▸ h)
        · exact .inr (.inl ⟨hab, List.mem_singleton.1 h⟩)
      · exact .inl h
    · exact .inr (.inr ⟨rfl, List.mem_singleton.1 h⟩)
  · rename_i hx
    rw [linkTo_links] at h
    split at h
    · rename_i hxa
      subst hxa
      rcases List.mem_append.1 h with h | h
      · exact .inl h
      · exact .inr (.inl ⟨rfl, List.mem_singleton.1 h⟩)
    · exact .inl h

theorem linkTo_facts (m : Mem T) (a b : Nat) :
    LinkGrow m (m.linkTo a b) ∧ (¬ Wr m a → ((m.linkTo a b).cells a).state = .linked) ∧
      b ∈ (m.linkTo a b).links a := by
  have hc : ∀ i, (m.linkTo a b).cells i =
      if i = a ∧ (m.cells a).state = .unwritten then { m.cells a with state := .linked }
      else m.cells i := fun i ↦ by
    unfold Mem.linkTo
    dsimp only
    split <;> simp_all [Mem.setLinks, Mem.setCell]
  have hl := linkTo_links m a b
  refine ⟨⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩, fun ha ↦ ?_, ?_⟩
  · unfold Wr; rw [hc]; split_ifs with h
    · rw [h.1, h.2]; simp
    · rfl
  · rw [hc]; split_ifs with h
    · rw [h.1]
    · rfl
  · rw [hc]; split_ifs with h
    · rfl
    · exact hx
  · rw [hl]; split_ifs with h
    · subst h; exact List.subset_append_left _ _
    · exact List.Subset.refl _
  · rw [hc]; split_ifs with h
    · rfl
    · unfold Wr at ha
      cases hs : (m.cells a).state
      · exact absurd ⟨rfl, hs⟩ h
      · rfl
      · exact absurd hs ha
  · simp

/-! ## The invariant -/

/-- **The invariant of the replay**: memory `n` against the record `A`. -/
structure Inv (A : Abs) (n : Mem T) : Prop where
  /-- Every value the record gives a cell is written there. -/
  val : ∀ y v, A.val y v → Wr n y ∧ (n.cells y).word = v
  /-- A link's ends are written alike, or both unwritten. -/
  edge : ∀ a b, A.edge a b → (Wr n a ↔ Wr n b) ∧ (Wr n a → (n.cells a).word = (n.cells b).word)
  /-- A link's unwritten ends reach each other along `spread`'s links. -/
  path : ∀ a b, A.edge a b → ¬ Wr n a → ReflTransGen (Step n) a b ∧ ReflTransGen (Step n) b a

variable {A : Abs}

/-- The ends of a path of the record's links are written alike, or both unwritten. -/
theorem Inv.conn (hI : Inv A n) {x y : Nat} (hxy : A.Conn x y) :
    (Wr n x ↔ Wr n y) ∧ (Wr n x → (n.cells x).word = (n.cells y).word) := by
  unfold Abs.Conn at hxy
  induction hxy with
  | rel a b h => exact hI.edge a b h
  | refl => exact ⟨Iff.rfl, fun _ ↦ rfl⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun h ↦ (ih.2 (ih.1.2 h)).symm⟩
  | trans a b c _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, fun h ↦ (ih1.2 h).trans (ih2.2 (ih1.1.1 h))⟩

/-- The record's unwritten components are joined both ways by the memory's links. -/
theorem Inv.links (hI : Inv A n) {x y : Nat} (hxy : A.Conn x y) (hx : ¬ Wr n x) :
    ReflTransGen (fun a b ↦ b ∈ n.links a) x y ∧ ReflTransGen (fun a b ↦ b ∈ n.links a) y x := by
  have lift : ∀ {a b}, ReflTransGen (Step n) a b → ReflTransGen (fun a b ↦ b ∈ n.links a) a b :=
    fun h ↦ h.lift id fun _ _ h ↦ h.2.1
  unfold Abs.Conn at hxy
  induction hxy with
  | rel a b h => exact (hI.path a b h hx).imp lift lift
  | refl => exact ⟨.refl, .refl⟩
  | symm a b hab ih =>
    exact (ih fun h ↦ hx ((hI.conn hab).1.1 h)).symm
  | trans a b c hab _ ih1 ih2 =>
    obtain ⟨p1, q1⟩ := ih1 hx
    obtain ⟨p2, q2⟩ := ih2 fun h ↦ hx ((hI.conn hab).1.2 h)
    exact ⟨p1.trans p2, q2.trans q1⟩

/-- Every value the record gives a cell, through its links, is written there. -/
theorem Inv.has (hI : Inv A n) {x : Nat} {v : E} (h : A.Has x v) :
    Wr n x ∧ (n.cells x).word = v := by
  obtain ⟨y, hxy, hv⟩ := h
  obtain ⟨hy, hyv⟩ := hI.val y v hv
  have key := hI.conn hxy
  exact ⟨key.1.2 hy, (key.2 (key.1.2 hy)).trans hyv⟩

/-- A store keeps the invariant and writes its cell. -/
theorem inv_put {X : Nat → Prop} {c : Nat} (hn : XInv X n) (hcX : X c) (hI : Inv A n)
    (h : n.put c v = .ok n') :
    Inv A n' ∧ (Wr n' c ∧ (n'.cells c).word = v) ∧ Grow v n n' := by
  obtain ⟨-, hc, hg, hl, hP⟩ := put_facts hn hcX h
  have hedge : ∀ a b, A.edge a b → (Wr n' a ↔ Wr n' b) ∧
      (Wr n' a → (n'.cells a).word = (n'.cells b).word) := fun a b hab ↦ by
    by_cases ha : Wr n a
    · obtain ⟨hiff, hw⟩ := hI.edge a b hab
      have hb := hiff.1 ha
      exact ⟨iff_of_true (hg.wr ha) (hg.wr hb), fun _ ↦ by rw [hg.keep ha, hg.keep hb]; exact hw ha⟩
    · have hb : ¬ Wr n b := fun h ↦ ha ((hI.edge a b hab).1.2 h)
      obtain ⟨p1, p2⟩ := hI.path a b hab ha
      exact ⟨⟨fun h ↦ (reach_wr hg hP p1 h ha).1, fun h ↦ (reach_wr hg hP p2 h hb).1⟩,
        fun h ↦ (reach_wr hg hP p1 h ha).2.symm⟩
  refine ⟨⟨fun y w hy ↦ ?_, hedge, fun a b hab ha' ↦ ?_⟩, hc, hg⟩
  · obtain ⟨hw, hwv⟩ := hI.val y w hy
    exact ⟨hg.wr hw, by rw [hg.keep hw]; exact hwv⟩
  · have ha : ¬ Wr n a := fun h ↦ ha' (hg.wr h)
    have hb' : ¬ Wr n' b := fun h ↦ ha' ((hedge a b hab).1.2 h)
    obtain ⟨p1, p2⟩ := hI.path a b hab ha
    exact ⟨path_keep hg hP hl p1 hb', path_keep hg hP hl p2 ha'⟩

/-- A value the memory holds keeps the invariant. -/
theorem inv_add_put {c : Nat} (hI : Inv A n) (hc : Wr n c) (hv : (n.cells c).word = v) :
    Inv (A.add (.put c v)) n where
  val y w hy := by
    rcases hy with hy | ⟨rfl, rfl⟩
    · exact hI.val y w hy
    · exact ⟨hc, hv⟩
  edge := hI.edge
  path := hI.path

/-- A link between cells written alike keeps the invariant. -/
theorem inv_add_link_written {a b : Nat} (hI : Inv A n) (ha : Wr n a) (hb : Wr n b)
    (hw : (n.cells a).word = (n.cells b).word) : Inv (A.add (.link a b)) n where
  val := hI.val
  edge x y hxy := by
    rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hI.edge x y hxy
    · exact ⟨iff_of_true ha hb, fun _ ↦ hw⟩
    · exact ⟨iff_of_true hb ha, fun _ ↦ hw.symm⟩
  path x y hxy hx := by
    rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hI.path x y hxy hx
    · exact absurd ha hx
    · exact absurd hb hx

/-- A link between unwritten cells keeps the invariant. -/
theorem inv_link {a b : Nat} (hI : Inv A n) (ha : ¬ Wr n a) (hb : ¬ Wr n b) :
    Inv (A.add (.link a b)) (n.link a b) ∧ LinkGrow n (n.link a b) := by
  obtain ⟨g1, la1, lb1⟩ := linkTo_facts n a b
  obtain ⟨g2, lb2, la2⟩ := linkTo_facts (n.linkTo a b) b a
  have hg : LinkGrow n (n.link a b) := g1.trans g2
  have hla : ((n.link a b).cells a).state = .linked := g2.linked a (la1 ha)
  have hlb : ((n.link a b).cells b).state = .linked := lb2 fun h ↦ hb ((g1.wr b).1 h)
  have hba : b ∈ (n.link a b).links a := g2.links a lb1
  have hab : a ∈ (n.link a b).links b := la2
  have hna : ¬ Wr (n.link a b) a := fun h ↦ ha ((hg.wr a).1 h)
  have hnb : ¬ Wr (n.link a b) b := fun h ↦ hb ((hg.wr b).1 h)
  have hstep : ∀ p q, Step n p q → Step (n.link a b) p q := fun p q ⟨h1, h2, h3⟩ ↦
    ⟨hg.linked p h1, hg.links p h2, fun h ↦ h3 ((hg.wr q).1 h)⟩
  refine ⟨⟨fun y w hy ↦ ?_, fun x y hxy ↦ ?_, fun x y hxy hx ↦ ?_⟩, hg⟩
  · obtain ⟨hw, hwv⟩ := hI.val y w hy
    exact ⟨(hg.wr y).2 hw, (hg.word y).trans hwv⟩
  · rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hiff, hw⟩ := hI.edge x y hxy
      exact ⟨(hg.wr x).trans (hiff.trans (hg.wr y).symm), fun h ↦ by
        rw [hg.word x, hg.word y]; exact hw ((hg.wr x).1 h)⟩
    · exact ⟨iff_of_false hna hnb, fun h ↦ absurd h hna⟩
    · exact ⟨iff_of_false hnb hna, fun h ↦ absurd h hnb⟩
  · rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨p1, p2⟩ := hI.path x y hxy fun h ↦ hx ((hg.wr x).2 h)
      exact ⟨p1.lift id hstep, p2.lift id hstep⟩
    · exact ⟨.single ⟨hla, hba, hnb⟩, .single ⟨hlb, hab, hna⟩⟩
    · exact ⟨.single ⟨hlb, hab, hna⟩, .single ⟨hla, hba, hnb⟩⟩

theorem toOption_eq_some {α ε : Type} {e : Except ε α} {a : α} (h : e.toOption = some a) :
    e = .ok a := by
  cases e <;> simp_all [Except.toOption]

theorem eventOps_cons (e : Event) (evs : List Event) :
    eventOps (e :: evs) = eventOps [e] ++ eventOps evs := by
  simp only [eventOps, List.filterMap_cons, List.filterMap_nil]
  cases e.op? <;> rfl

theorem linkTo_cells_ne (m : Mem T) {a i : Nat} (b : Nat) (hi : i ≠ a) :
    (m.linkTo a b).cells i = m.cells i := by
  unfold Mem.linkTo
  dsimp only
  split <;> simp [Mem.setLinks, Mem.setCell, hi]

theorem linkTo_used_eq (m : Mem T) (a b : Nat) : (m.linkTo a b).used = max m.used (a + 1) := by
  unfold Mem.linkTo
  dsimp only
  split <;> simp [Execute.Mem.used_ensure]

theorem link_xinv {X : Nat → Prop} {a b : Nat} (hn : XInv X n) (ha : X a) (hb : X b) :
    XInv X (n.link a b) := by
  have step : ∀ {m : Mem T} {x y : Nat}, XInv X m → X x → X y → XInv X (m.linkTo x y) := by
    intro m x y hm hx hy
    obtain ⟨hg, -, -⟩ := linkTo_facts m x y
    refine ⟨fun k hk hX ↦ ?_, fun p q hq ↦ ?_⟩
    · rw [linkTo_used_eq] at hk
      rw [linkTo_cells_ne m y (show k ≠ x by omega)]
      exact hm.above k (by omega) hX
    · rw [linkTo_links] at hq
      split at hq
      · rename_i hpx
        subst hpx
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨h1, h2⟩ := hm.links p q hq
          exact ⟨h1, h2.imp_right fun h ↦ (hg.wr q).2 h⟩
        · rw [List.mem_singleton.1 hq]; exact ⟨hx, .inl hy⟩
      · obtain ⟨h1, h2⟩ := hm.links p q hq
        exact ⟨h1, h2.imp_right fun h ↦ (hg.wr q).2 h⟩
  exact step (step hn ha hb) hb ha

/-- An event's cells on `X`: a store outside the skipped cells, and a `link` between cells not
skipped. -/
def EvX (X : Nat → Prop) (skip : Nat → Bool) (e : Event) : Prop :=
  (∀ c v, e = .put c v → skip c = false → X c) ∧
    ∀ a b, e = .link a b → skip a = false → skip b = false → X a ∧ X b

theorem replay_xinv {X : Nat → Prop} {skip : Nat → Bool} {e : Event} (hn : XInv X n)
    (he : EvX X skip e) (h : replay skip n e = some n') : XInv X n' := by
  cases e with
  | put c v =>
    simp only [replay] at h
    split at h
    · cases h; exact hn
    · rename_i hsk
      exact (put_facts hn (he.1 c v rfl (by simpa using hsk)) (toOption_eq_some h)).1
  | link a b =>
    cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
    · obtain ⟨hXa, hXb⟩ := he.2 a b rfl ha hb
      replace h := toOption_eq_some h
      unfold Mem.derefCell at h
      split_ifs at h
      · exact (put_facts hn hXb h).1
      · exact (put_facts hn hXa h).1
      · cases h; exact link_xinv hn hXa hXb
    all_goals first
      | (split at h
         · cases h; exact hn
         · cases h)
      | cases h
  | unwritten c =>
    simp only [replay] at h
    split at h
    · cases h; exact hn
    · cases h

theorem evX_cons {X : Nat → Prop} {skip : Nat → Bool} {e : Event} {evs : List Event}
    (h : ∀ e' ∈ e :: evs, EvX X skip e') : EvX X skip e ∧ ∀ e' ∈ evs, EvX X skip e' :=
  ⟨h e List.mem_cons_self, fun e' he ↦ h e' (List.mem_cons_of_mem _ he)⟩

/-- **One event's replay** keeps the invariant, with the event's operation added, and every
written cell. -/
theorem inv_replay {X : Nat → Prop} {skip : Nat → Bool} {e : Event} (hn : XInv X n)
    (he : EvX X skip e) (hI : Inv A n)
    (hs : ∀ c v, e = .put c v → skip c = true → Wr n c ∧ (n.cells c).word = v)
    (h : replay skip n e = some n') :
    Inv (A.addAll (eventOps [e])) n' ∧ ∀ x, Wr n x → Wr n' x ∧ (n'.cells x).word = (n.cells x).word := by
  cases e with
  | put c v =>
    show Inv (A.add (.put c v)) n' ∧ _
    simp only [replay] at h
    split at h
    · rename_i hsk
      cases h
      exact ⟨inv_add_put hI (hs c v rfl hsk).1 (hs c v rfl hsk).2, fun _ hx ↦ ⟨hx, rfl⟩⟩
    · rename_i hsk
      obtain ⟨hI', ⟨hw, hv⟩, hg⟩ := inv_put hn (he.1 c v rfl (by simpa using hsk)) hI
        (toOption_eq_some h)
      exact ⟨inv_add_put hI' hw hv, fun x hx ↦ ⟨hg.wr hx, by rw [hg.keep hx]⟩⟩
  | link a b =>
    show Inv (A.add (.link a b)) n' ∧ _
    have written : Inv A n' → Wr n' a → Wr n' b → (n'.cells a).word = (n'.cells b).word →
        Inv (A.add (.link a b)) n' := inv_add_link_written
    have oneSkip : (if n.isWritten a && n.isWritten b && (memCell n a).word == (memCell n b).word
        then some n else none) = some n' →
        Inv (A.add (.link a b)) n' ∧ ∀ x, Wr n x → Wr n' x ∧ (n'.cells x).word = (n.cells x).word := by
      intro h
      split at h
      · rename_i hw
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        obtain ⟨⟨h1, h2⟩, h3⟩ := hw
        have hwa := wr_of_isWritten h1
        have hwb := wr_of_isWritten h2
        refine ⟨inv_add_link_written hI hwa hwb ?_, fun _ hx ↦ ⟨hx, rfl⟩⟩
        rwa [memCell_of_isWritten h1, memCell_of_isWritten h2] at h3
      · cases h
    cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
    · obtain ⟨hXa, hXb⟩ := he.2 a b rfl ha hb
      replace h := toOption_eq_some h
      unfold Mem.derefCell at h
      split_ifs at h with h1 h2
      · have hwa := wr_of_isWritten h1
        obtain ⟨hI', ⟨hw, hv⟩, hg⟩ := inv_put hn hXb hI h
        refine ⟨written hI' (hg.wr hwa) hw ?_, fun x hx ↦ ⟨hg.wr hx, by rw [hg.keep hx]⟩⟩
        rw [hv, hg.keep hwa, word_of_isWritten h1]
      · have hwb := wr_of_isWritten h2
        obtain ⟨hI', ⟨hw, hv⟩, hg⟩ := inv_put hn hXa hI h
        refine ⟨written hI' hw (hg.wr hwb) ?_, fun x hx ↦ ⟨hg.wr hx, by rw [hg.keep hx]⟩⟩
        rw [hv, hg.keep hwb, word_of_isWritten h2]
      · cases h
        have hna : ¬ Wr n a := fun h ↦ h1 (hn.isWritten hXa h)
        have hnb : ¬ Wr n b := fun h ↦ h2 (hn.isWritten hXb h)
        obtain ⟨hI', hg⟩ := inv_link hI hna hnb
        exact ⟨hI', fun x hx ↦ ⟨(hg.wr x).2 hx, hg.word x⟩⟩
    · exact oneSkip h
    · exact oneSkip h
    · cases h
  | unwritten c =>
    simp only [replay] at h
    split at h
    · cases h
      exact ⟨hI, fun _ hx ↦ ⟨hx, rfl⟩⟩
    · cases h

/-- **The replay of events** keeps the invariant, with their operations added. -/
theorem inv_fold {X : Nat → Prop} {skip : Nat → Bool} :
    ∀ {evs : List Event} {A : Abs} {n n' : Mem T}, XInv X n → (∀ e ∈ evs, EvX X skip e) →
    Inv A n → (∀ c v, Event.put c v ∈ evs → skip c = true → Wr n c ∧ (n.cells c).word = v) →
    evs.foldlM (replay skip) n = some n' → Inv (A.addAll (eventOps evs)) n'
  | [], A, n, n', _, _, hI, _, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact hI
  | e :: evs, A, n, n', hn, hE, hI, hs, h => by
    rw [List.foldlM_cons] at h
    cases h1 : replay skip n e with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      obtain ⟨he, hE'⟩ := evX_cons hE
      obtain ⟨hI1, hmono⟩ := inv_replay hn he hI
        (fun c v he hc ↦ hs c v (he ▸ List.mem_cons_self) hc) h1
      have := inv_fold (replay_xinv hn he h1) hE' hI1 (fun c v hm hc ↦ by
        obtain ⟨hw, hwd⟩ := hs c v (List.mem_cons_of_mem _ hm) hc
        obtain ⟨hw', hwd'⟩ := hmono c hw
        exact ⟨hw', hwd'.trans hwd⟩) h
      rwa [eventOps_cons, Abs.addAll, List.foldl_append]

theorem mergeUsed_cells (m : Mem T) (seg : Segment) : (mergeUsed m seg).cells = m.cells := by
  unfold mergeUsed; split <;> simp

theorem mergeUsed_used (m : Mem T) (seg : Segment) :
    (mergeUsed m seg).used = max m.used seg.used := by
  unfold mergeUsed
  split
  · rw [Execute.Mem.used_ensure]; omega
  · omega

/-- **`mergeMem0` is clean on `X`** when `m` is, and its links leave cells of `X` for cells of `X`
or written cells. -/
theorem mergeMem0_xinv {X : Nat → Prop} {m : Mem T} {seg : Segment}
    (hcX : ∀ k, max m.used seg.used ≤ k → X k → (m.cells k).state = .unwritten)
    (hX0 : ∀ x y, y ∈ (mergeMem0 m seg).links x → X x ∧ (X y ∨ (m.cells y).state = .written)) :
    XInv X (mergeMem0 m seg) := by
  have hcells : (mergeMem0 m seg).cells = m.cells := mergeUsed_cells m seg
  have hused : (mergeMem0 m seg).used = max m.used seg.used := mergeUsed_used m seg
  refine ⟨fun k hk hX ↦ ?_, fun x y hy ↦ ?_⟩
  · rw [hcells]; exact hcX k (by omega) hX
  · obtain ⟨h1, h2⟩ := hX0 x y hy
    exact ⟨h1, h2.imp_right fun h ↦ by unfold Wr; rw [hcells]; exact h⟩

/-- The invariant holds before the events. -/
theorem inv_init {m : Mem T} {seg : Segment}
    (hl : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      (m.cells x).state = .linked ∧ (m.cells y).state = .linked)
    (hr : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      ReflTransGen (fun a b ↦ b ∈ (mergeMem0' m seg).links a) y x) :
    Inv (absOf (mergeMem0' m seg)) (mergeMem0 m seg) := by
  have hcells : (mergeMem0 m seg).cells = m.cells := mergeUsed_cells m seg
  have hcells' : (mergeMem0' m seg).cells = m.cells := mergeUsed_cells m seg
  have hsub : ∀ x y, y ∈ (mergeMem0' m seg).links x → y ∈ (mergeMem0 m seg).links x := by
    intro x y hy
    simp only [mergeMem0, mergeMem0'] at hy ⊢
    split_ifs at hy ⊢
    · rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_of_mem_filter hy)
    · exact hy
  have hnw : ∀ x, (m.cells x).state = .linked → ¬ Wr (mergeMem0 m seg) x := fun x hx h ↦ by
    unfold Wr at h; rw [hcells, hx] at h; cases h
  have hstep : ∀ p q, q ∈ (mergeMem0' m seg).links p → Step (mergeMem0 m seg) p q :=
    fun p q hq ↦ ⟨by rw [hcells]; exact (hl p q hq).1, hsub p q hq, hnw q (hl p q hq).2⟩
  refine ⟨fun y w ⟨hy, hw⟩ ↦ ?_, fun a b hab ↦ ?_, fun a b hab _ ↦ ?_⟩
  · have hy' := wr_of_isWritten hy
    rw [word_of_isWritten hy] at hw
    unfold Wr at hy' ⊢
    rw [hcells' ] at hy' hw
    rw [hcells]
    exact ⟨hy', hw⟩
  · exact ⟨iff_of_false (hnw a (hl a b hab).1) (hnw b (hl a b hab).2),
      fun h ↦ absurd h (hnw a (hl a b hab).1)⟩
  · exact ⟨.single (hstep a b hab), (hr a b hab).lift id hstep⟩

/-- The invariant after a prefix of the merge's events. -/
theorem inv_merge {X : Nat → Prop} {m : Mem T} {seg : Segment} {skip : Nat → Bool}
    {E : List Event} (hX : XInv X (mergeMem0 m seg)) (hE : ∀ e ∈ E, EvX X skip e)
    (hl : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      (m.cells x).state = .linked ∧ (m.cells y).state = .linked)
    (hr : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      ReflTransGen (fun a b ↦ b ∈ (mergeMem0' m seg).links a) y x)
    (hs : ∀ c v, Event.put c v ∈ E → skip c = true →
      (m.cells c).state = .written ∧ (m.cells c).word = v)
    {evs : List Event} (he : evs <+: E) {n : Mem T}
    (h : evs.foldlM (replay skip) (mergeMem0 m seg) = some n) : Inv (mergeRecord m seg evs) n :=
  inv_fold hX (fun e he' ↦ hE e (he.subset he')) (inv_init hl hr) (fun c v hm hk ↦ by
    have := hs c v (he.subset hm) hk
    unfold Wr
    rw [show (mergeMem0 m seg).cells = m.cells from mergeUsed_cells m seg]
    exact this) h

/-! ## The other way: what the replay writes, the record holds -/

/-- A path of links of `s`, each a path of `t`, is a path of `t`. -/
theorem conn_of {s t : Abs} (h : ∀ a b, s.edge a b → t.Conn a b) {x y : Nat} (hxy : s.Conn x y) :
    t.Conn x y := by
  unfold Abs.Conn at hxy
  induction hxy with
  | rel a b hab => exact h a b hab
  | refl => exact Abs.Conn.rfl'
  | symm a b _ ih => exact ih.symm'
  | trans a b c _ _ ih1 ih2 => exact ih1.trans' ih2

theorem le_conn {s t : Abs} (h : s.Le t) {x y : Nat} (hxy : s.Conn x y) : t.Conn x y :=
  conn_of (fun a b hab ↦ EqvGen.rel a b (h.1 a b hab)) hxy

theorem conn_of_path {s : Abs} {r : Nat → Nat → Prop} (h : ∀ a b, r a b → s.Conn a b) {x y : Nat}
    (hxy : ReflTransGen r x y) : s.Conn x y := by
  induction hxy with
  | refl => exact Abs.Conn.rfl'
  | tail _ hbc ih => exact ih.trans' (h _ _ hbc)

/-- **The invariant of the replay, the other way**: every written cell's word, and every link of
the memory, is the record's, on `X`. -/
structure RInv (X : Nat → Prop) (A : Abs) (n : Mem T) : Prop where
  wr : ∀ x, X x → Wr n x → A.Has x (n.cells x).word
  links : ∀ x y, y ∈ n.links x → A.edge x y

theorem RInv.mono {X : Nat → Prop} {A' : Abs} (hR : RInv X A n) (hle : A.Le A') : RInv X A' n :=
  ⟨fun x hX hx ↦ hle.has (hR.wr x hX hx), fun x y hy ↦ hle.1 x y (hR.links x y hy)⟩

/-- A store of a value the record gives its cell keeps the invariant. -/
theorem rinv_put {X : Nat → Prop} {A' : Abs} {c : Nat} (hxn : XInv X n) (hcX : X c)
    (hR : RInv X A n) (hle : A.Le A') (hc : A'.Has c v)
    (h : n.put c v = .ok n') : RInv X A' n' := by
  obtain ⟨-, -, hg, -, -⟩ := put_facts hxn hcX h
  obtain ⟨hl, hreach⟩ := put_reach hxn hcX h
  refine ⟨fun x hX hx ↦ ?_, fun x y hy ↦ hle.1 x y (hR.links x y (hl x hy))⟩
  rcases hg x with he | ⟨hn, he⟩
  · rw [he]
    exact hle.has (hR.wr x hX (by unfold Wr at hx ⊢; rwa [he] at hx))
  · rw [he]
    exact Abs.Has.of_conn (le_conn hle (conn_of_path (fun a b h ↦ EqvGen.rel a b (hR.links a b h))
      (hreach x hn hx))).symm' hc

/-- **One event's replay** keeps the invariant the other way, with the event's operation
added. -/
theorem rinv_replay {X : Nat → Prop} {skip : Nat → Bool} {e : Event} (hxn : XInv X n)
    (he : EvX X skip e) (hR : RInv X A n)
    (h : replay skip n e = some n') : RInv X (A.addAll (eventOps [e])) n' := by
  cases e with
  | put c v =>
    show RInv X (A.add (.put c v)) n'
    simp only [replay] at h
    split at h
    · cases h
      exact hR.mono (Abs.le_add _ _)
    · rename_i hsk
      exact rinv_put hxn (he.1 c v rfl (by simpa using hsk)) hR (Abs.le_add _ _)
        (Abs.add_put_has.2 (.inr ⟨Abs.Conn.rfl', rfl⟩)) (toOption_eq_some h)
  | link a b =>
    show RInv X (A.add (.link a b)) n'
    have hle := Abs.le_add A (.link a b)
    have hab : (A.add (.link a b)).Conn a b := EqvGen.rel a b (.inr (.inl ⟨rfl, rfl⟩))
    cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
    · obtain ⟨hXa, hXb⟩ := he.2 a b rfl ha hb
      replace h := toOption_eq_some h
      unfold Mem.derefCell at h
      split_ifs at h with h1 h2
      · refine rinv_put hxn hXb hR hle (Abs.Has.of_conn hab.symm' ?_) h
        rw [word_of_isWritten h1]
        exact hle.has (hR.wr a hXa (wr_of_isWritten h1))
      · refine rinv_put hxn hXa hR hle (Abs.Has.of_conn hab ?_) h
        rw [word_of_isWritten h2]
        exact hle.has (hR.wr b hXb (wr_of_isWritten h2))
      · cases h
        obtain ⟨hg, -, -⟩ := linkTo_facts n a b
        obtain ⟨hg', -, -⟩ := linkTo_facts (n.linkTo a b) b a
        have hg := hg.trans hg'
        refine ⟨fun x hX hx ↦ ?_, fun x y hy ↦ ?_⟩
        · have hw := hg.word x
          simp only [Mem.link] at hx ⊢
          rw [hw]
          exact hle.has (hR.wr x hX ((hg.wr x).1 hx))
        · rcases link_links hy with hy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hle.1 x y (hR.links x y hy)
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · exact .inr (.inr ⟨rfl, rfl⟩)
    all_goals first
      | (split at h
         · cases h; exact hR.mono hle
         · cases h)
      | cases h
  | unwritten c =>
    simp only [replay] at h
    split at h
    · cases h
      exact hR
    · cases h

/-- **The replay of events** keeps the invariant the other way, with their operations added. -/
theorem rinv_fold {X : Nat → Prop} {skip : Nat → Bool} :
    ∀ {evs : List Event} {A : Abs} {n n' : Mem T}, XInv X n → (∀ e ∈ evs, EvX X skip e) →
    RInv X A n → evs.foldlM (replay skip) n = some n' → RInv X (A.addAll (eventOps evs)) n'
  | [], A, n, n', _, _, hR, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact hR
  | e :: evs, A, n, n', hxn, hE, hR, h => by
    rw [List.foldlM_cons] at h
    cases h1 : replay skip n e with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      obtain ⟨he, hE'⟩ := evX_cons hE
      have := rinv_fold (replay_xinv hxn he h1) hE' (rinv_replay hxn he hR h1) h
      rwa [eventOps_cons, Abs.addAll, List.foldl_append]

/-! ## Links leave only from linked cells -/

/-- **`spread`'s loop** clears the links of its stack and of every linked cell it writes. -/
theorem spreadsTo_clear {todo : List Nat} {m : Mem T} {r : Except Execute.Fault (Mem T)}
    (h : Execute.Mem.SpreadsTo v todo m r) : ∀ {m'}, r = .ok m' →
    ∀ x, (x ∈ todo ∨ ((m.cells x).state = .linked ∧ Wr m' x)) → m'.links x = [] := by
  induction h with
  | done m =>
    intro m' hr x hx
    cases hr
    rcases hx with hx | ⟨hl, hw⟩
    · cases hx
    · unfold Wr at hw; rw [hl] at hw; cases hw
  | fail _ => intro m' hr; cases hr
  | @step c todo todo' m m1 r hs hr' ih =>
    intro m' hr x hx
    obtain ⟨h1, -, h3, -, h5⟩ := spreadTo_facts hs
    have h5' : ∀ x, m1.cells x = m.cells x ∨
        (¬ Wr m x ∧ m1.cells x = wv m v x ∧ ((m.cells x).state = .linked → x ∈ todo')) := h5
    by_cases hxc : x = c
    · subst hxc
      have hsub := (spreadsTo_reach hr' hr).1 x
      rw [h3] at hsub
      simp only [Execute.Mem.links_setLinks, ↓reduceIte] at hsub
      exact List.eq_nil_iff_forall_not_mem.2 fun y hy ↦ by simpa using hsub hy
    · rcases hx with hx | ⟨hl, hw⟩
      · exact ih hr x (.inl (h1 x ((List.mem_cons.1 hx).resolve_left hxc)))
      · rcases h5' x with he | ⟨-, -, hx⟩
        · exact ih hr x (.inr ⟨by rw [he]; exact hl, hw⟩)
        · exact ih hr x (.inl (hx hl))

/-- **A store through `put`** clears the links of every linked cell it writes. -/
theorem put_clear {X : Nat → Prop} {c : Nat} (hn : XInv X n) (hcX : X c)
    (h : n.put c v = .ok n') :
    ∀ x, (n.cells x).state = .linked → Wr n' x → n'.links x = [] := by
  rw [Execute.put_eq] at h
  split at h
  · cases h
  · rename_i b n1 hst
    obtain ⟨hb, -, hc1, -⟩ := store_ok hst
    have hother : ∀ x, x ≠ c → n1.cells x = n.cells x := fun x hx ↦ by simp [hc1, hx]
    split at h
    · have hs := (store_xinv hn hst).spread_spreadsTo hcX v
      rw [h] at hs
      intro x hl hw
      by_cases hxc : x = c
      · subst hxc; exact spreadsTo_clear hs rfl x (.inl List.mem_cons_self)
      · exact spreadsTo_clear hs rfl x (.inr ⟨by rw [hother x hxc]; exact hl, hw⟩)
    · rename_i hb'
      cases h
      intro x hl hw
      by_cases hxc : x = c
      · subst hxc; rw [hb, hl] at hb'; exact absurd rfl hb'
      · unfold Wr at hw; rw [hother x hxc, hl] at hw; cases hw

/-- Links leave only from linked cells. -/
def LInv (n : Mem T) : Prop := ∀ x y, y ∈ n.links x → (n.cells x).state = .linked

theorem linv_put {X : Nat → Prop} {c : Nat} (hn : XInv X n) (hcX : X c) (hL : LInv n)
    (h : n.put c v = .ok n') : LInv n' := by
  obtain ⟨-, -, hg, -, -⟩ := put_facts hn hcX h
  obtain ⟨hl, -⟩ := put_reach hn hcX h
  intro x y hy
  have hlx := hL x y (hl x hy)
  rcases hg x with he | ⟨-, he⟩
  · rw [he]; exact hlx
  · have hw : Wr n' x := by unfold Wr; rw [he]; rfl
    rw [put_clear hn hcX h x hlx hw] at hy
    cases hy

theorem linv_replay {X : Nat → Prop} {skip : Nat → Bool} {e : Event} (hn : XInv X n)
    (he : EvX X skip e) (hL : LInv n) (h : replay skip n e = some n') : LInv n' := by
  cases e with
  | put c v =>
    simp only [replay] at h
    split at h
    · cases h; exact hL
    · rename_i hsk
      exact linv_put hn (he.1 c v rfl (by simpa using hsk)) hL (toOption_eq_some h)
  | link a b =>
    cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
    · obtain ⟨hXa, hXb⟩ := he.2 a b rfl ha hb
      replace h := toOption_eq_some h
      unfold Mem.derefCell at h
      split_ifs at h with h1 h2
      · exact linv_put hn hXb hL h
      · exact linv_put hn hXa hL h
      · cases h
        have hna : ¬ Wr n a := fun h ↦ h1 (hn.isWritten hXa h)
        have hnb : ¬ Wr n b := fun h ↦ h2 (hn.isWritten hXb h)
        obtain ⟨g1, la1, -⟩ := linkTo_facts n a b
        obtain ⟨g2, lb2, -⟩ := linkTo_facts (n.linkTo a b) b a
        have hg := g1.trans g2
        intro x y hy
        rcases link_links hy with hy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hg.linked x (hL x y hy)
        · exact g2.linked x (la1 hna)
        · exact lb2 fun h ↦ hnb ((g1.wr x).1 h)
    all_goals first
      | (split at h
         · cases h; exact hL
         · cases h)
      | cases h
  | unwritten c =>
    simp only [replay] at h
    split at h
    · cases h; exact hL
    · cases h

theorem linv_fold {X : Nat → Prop} {skip : Nat → Bool} : ∀ {evs : List Event} {n n' : Mem T},
    XInv X n → (∀ e ∈ evs, EvX X skip e) → LInv n →
    evs.foldlM (replay skip) n = some n' → LInv n'
  | [], n, n', _, _, hL, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact hL
  | e :: evs, n, n', hn, hE, hL, h => by
    rw [List.foldlM_cons] at h
    cases h1 : replay skip n e with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      obtain ⟨he, hE'⟩ := evX_cons hE
      exact linv_fold (replay_xinv hn he h1) hE' (linv_replay hn he hL h1) h

/-- The operations add each event's link. -/
theorem addAll_edge_of_mem {s : Abs} {a b : Nat} :
    ∀ {ops : List MemOp}, MemOp.link a b ∈ ops → (s.addAll ops).edge a b
  | o :: ops, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact (Abs.le_addAll _ ops).1 a b (.inr (.inl ⟨rfl, rfl⟩))
    · exact addAll_edge_of_mem (s := s.add o) h

/-- The operations add the same links and values to any record. -/
theorem addAll_split {s t : Abs} : ∀ {ops : List MemOp},
    (∀ x y, (s.addAll ops).edge x y → s.edge x y ∨ (t.addAll ops).edge x y) ∧
      ∀ x v, (s.addAll ops).val x v → s.val x v ∨ (t.addAll ops).val x v
  | [] => ⟨fun _ _ h ↦ .inl h, fun _ _ h ↦ .inl h⟩
  | o :: ops => by
    obtain ⟨he, hv⟩ := addAll_split (s := s.add o) (t := t.add o) (ops := ops)
    refine ⟨fun x y h ↦ ?_, fun x w h ↦ ?_⟩
    · rcases he x y h with h | h
      · cases o with
        | put => exact .inl h
        | link a b =>
          rcases h with h | h
          · exact .inl h
          · exact .inr ((Abs.le_addAll _ ops).1 x y (.inr h))
      · exact .inr h
    · rcases hv x w h with h | h
      · cases o with
        | put c v =>
          rcases h with h | h
          · exact .inl h
          · exact .inr ((Abs.le_addAll _ ops).2 x w (.inr h))
        | link => exact .inl h
      · exact .inr h

/-! ## The frame of the replay -/

/-- Linked or written. -/
def LW (n : Mem T) (x : Nat) : Prop := (n.cells x).state = .linked ∨ Wr n x

/-- What the replay keeps of every cell: a write, a link or a write, and the word of a cell it
leaves unwritten. -/
def Mono (n n' : Mem T) : Prop :=
  ∀ x, (Wr n x → Wr n' x) ∧ (LW n x → LW n' x) ∧
    (¬ Wr n' x → (n'.cells x).word = (n.cells x).word)

theorem Mono.rfl' (n : Mem T) : Mono n n := fun _ ↦ ⟨id, id, fun _ ↦ rfl⟩

theorem Mono.trans (h : Mono n n1) (h' : Mono n1 n') : Mono n n' := fun x ↦
  ⟨fun hx ↦ (h' x).1 ((h x).1 hx), fun hx ↦ (h' x).2.1 ((h x).2.1 hx),
    fun hx ↦ ((h' x).2.2 hx).trans ((h x).2.2 fun h1 ↦ hx ((h' x).1 h1))⟩

theorem Grow.mono (h : Grow v n n') : Mono n n' := fun x ↦ by
  refine ⟨h.wr, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases h x with he | ⟨-, he⟩
    · unfold LW Wr at hx ⊢; rw [he]; exact hx
    · exact Or.inr (by unfold Wr; rw [he]; rfl)
  · rcases h x with he | ⟨-, he⟩
    · rw [he]
    · exact absurd (by unfold Wr; rw [he]; rfl) hx

theorem LinkGrow.mono (h : LinkGrow n n') : Mono n n' := fun x ↦
  ⟨(h.wr x).2, fun hx ↦ Or.imp (h.linked x) (h.wr x).2 hx, fun _ ↦ h.word x⟩

theorem replay_mono {X : Nat → Prop} {skip : Nat → Bool} {e : Event} (hn : XInv X n)
    (he : EvX X skip e) (h : replay skip n e = some n') : Mono n n' := by
  cases e with
  | put c v =>
    simp only [replay] at h
    split at h
    · cases h; exact Mono.rfl' n
    · rename_i hsk
      exact (put_facts hn (he.1 c v rfl (by simpa using hsk)) (toOption_eq_some h)).2.2.1.mono
  | link a b =>
    cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
    · obtain ⟨hXa, hXb⟩ := he.2 a b rfl ha hb
      replace h := toOption_eq_some h
      unfold Mem.derefCell at h
      split_ifs at h
      · exact (put_facts hn hXb h).2.2.1.mono
      · exact (put_facts hn hXa h).2.2.1.mono
      · cases h
        exact ((linkTo_facts n a b).1.trans (linkTo_facts (n.linkTo a b) b a).1).mono
    all_goals first
      | (split at h
         · cases h; exact Mono.rfl' n
         · cases h)
      | cases h
  | unwritten c =>
    simp only [replay] at h
    split at h
    · cases h; exact Mono.rfl' n
    · cases h

/-- A `link` event leaves both its ends linked or written. -/
theorem replay_link_lw {X : Nat → Prop} {skip : Nat → Bool} {a b : Nat} (hn : XInv X n)
    (he : EvX X skip (.link a b))
    (h : replay skip n (.link a b) = some n') : LW n' a ∧ LW n' b := by
  cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
  · obtain ⟨hXa, hXb⟩ := he.2 a b rfl ha hb
    replace h := toOption_eq_some h
    unfold Mem.derefCell at h
    split_ifs at h with h1 h2
    · obtain ⟨-, ⟨hw, -⟩, hg, -⟩ := put_facts hn hXb h
      exact ⟨Or.inr (hg.wr (wr_of_isWritten h1)), Or.inr hw⟩
    · obtain ⟨-, ⟨hw, -⟩, hg, -⟩ := put_facts hn hXa h
      exact ⟨Or.inr hw, Or.inr (hg.wr (wr_of_isWritten h2))⟩
    · cases h
      have hna : ¬ Wr n a := fun h ↦ h1 (hn.isWritten hXa h)
      have hnb : ¬ Wr n b := fun h ↦ h2 (hn.isWritten hXb h)
      obtain ⟨g1, la1, -⟩ := linkTo_facts n a b
      obtain ⟨g2, lb2, -⟩ := linkTo_facts (n.linkTo a b) b a
      exact ⟨Or.inl (g2.linked a (la1 hna)), Or.inl (lb2 fun h ↦ hnb ((g1.wr b).1 h))⟩
  all_goals first
    | (split at h
       · rename_i hw
         cases h
         simp only [Bool.and_eq_true, beq_iff_eq] at hw
         exact ⟨Or.inr (wr_of_isWritten hw.1.1), Or.inr (wr_of_isWritten hw.1.2)⟩
       · cases h)
    | cases h

theorem fold_clean_mono {X : Nat → Prop} {skip : Nat → Bool} :
    ∀ {evs : List Event} {n n' : Mem T}, XInv X n → (∀ e ∈ evs, EvX X skip e) →
    evs.foldlM (replay skip) n = some n' → XInv X n' ∧ Mono n n'
  | [], n, n', hn, _, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨hn, Mono.rfl' n⟩
  | e :: evs, n, n', hn, hE, h => by
    rw [List.foldlM_cons] at h
    cases h1 : replay skip n e with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      obtain ⟨he, hE'⟩ := evX_cons hE
      obtain ⟨hc', hm⟩ := fold_clean_mono (replay_xinv hn he h1) hE' h
      exact ⟨hc', (replay_mono hn he h1).trans hm⟩

/-- After the replay, the ends of every `link` event are linked or written. -/
theorem fold_link_lw {X : Nat → Prop} {skip : Nat → Bool} {a b : Nat} :
    ∀ {evs : List Event} {n n' : Mem T}, XInv X n → (∀ e ∈ evs, EvX X skip e) →
    evs.foldlM (replay skip) n = some n' → Event.link a b ∈ evs → LW n' a ∧ LW n' b
  | [], _, _, _, _, _, hm => by cases hm
  | e :: evs, n, n', hn, hE, h, hm => by
    rw [List.foldlM_cons] at h
    cases h1 : replay skip n e with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      obtain ⟨he, hE'⟩ := evX_cons hE
      have hc1 := replay_xinv hn he h1
      rcases List.mem_cons.1 hm with rfl | hm
      · obtain ⟨la, lb⟩ := replay_link_lw hn he h1
        have hmo := (fold_clean_mono hc1 hE' h).2
        exact ⟨(hmo a).2.1 la, (hmo b).2.1 lb⟩
      · exact fold_link_lw hc1 hE' h hm

theorem spreadTo_used : ∀ {ps todo todo' : List Nat} {m m1 : Mem T},
    (∀ p ∈ ps, p < m.used) → Execute.Mem.spreadTo v ps (todo, m) = .ok (todo', m1) →
    m1.used = m.used
  | [], _, _, _, _, _, h => by
    simp only [Execute.Mem.spreadTo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  | p :: ps, todo, todo', m, m1, hp, h => by
    rw [Execute.Mem.spreadTo_cons] at h
    split at h
    · cases h
    · rename_i b m2 hst
      have h2 : m2.used = m.used := by
        rw [store_used hst]
        have := hp p List.mem_cons_self
        omega
      rw [spreadTo_used (fun q hq ↦ h2 ▸ hp q (List.mem_cons_of_mem _ hq)) h, h2]

/-- `spread`'s loop keeps `used` when the links stay below it. -/
theorem spreadsTo_used {todo : List Nat} {m : Mem T} {r : Except Execute.Fault (Mem T)}
    (h : Execute.Mem.SpreadsTo v todo m r) : ∀ {m'}, r = .ok m' →
    (∀ x y, y ∈ m.links x → y < m.used) → m'.used = m.used := by
  induction h with
  | done m => intro m' hr _; cases hr; rfl
  | fail _ => intro m' hr; cases hr
  | @step c todo todo' m m1 r hs _ ih =>
    intro m' hr hl
    obtain ⟨-, -, h3, -, -⟩ := spreadTo_facts hs
    have hu : m1.used = m.used := spreadTo_used (m := m.setLinks c []) (fun p hp ↦ hl c p hp) hs
    have hl1 : ∀ x y, y ∈ m1.links x → y < m1.used := fun x y hy ↦ by
      rw [hu]
      rw [h3] at hy
      simp only [Execute.Mem.links_setLinks] at hy
      split at hy
      · cases hy
      · exact hl x y hy
    rw [ih hr hl1, hu]

/-- A store below `used`, with the links below it, keeps `used`. -/
theorem put_used {X : Nat → Prop} {c : Nat} (hn : XInv X n) (hcX : X c) (hc : c < n.used)
    (hl : ∀ x y, y ∈ n.links x → y < n.used) (h : n.put c v = .ok n') : n'.used = n.used := by
  rw [Execute.put_eq] at h
  split at h
  · cases h
  · rename_i b n1 hst
    obtain ⟨-, hl1, -, -⟩ := store_ok hst
    have hu : n1.used = n.used := by rw [store_used hst]; omega
    split at h
    · have hs := (store_xinv hn hst).spread_spreadsTo hcX v
      rw [h] at hs
      rw [spreadsTo_used hs rfl (fun x y hy ↦ by rw [hu]; rw [hl1] at hy; exact hl x y hy), hu]
    · cases h
      exact hu

theorem linkTo_used (m : Mem T) {a : Nat} (b : Nat) (ha : a < m.used) :
    (m.linkTo a b).used = m.used := by
  unfold Mem.linkTo
  dsimp only
  rw [Execute.Mem.ensure_of_lt ha]
  split <;> simp

/-- The end of a path from an `X` cell is an `X` cell when each step's end is one or has `P`
and the end has not. -/
theorem reach_X {X P : Nat → Prop} {r : Nat → Nat → Prop} (hr : ∀ x y, r x y → X y ∨ P y)
    {c z : Nat} (hc : X c) (hz : ¬ P z) (h : ReflTransGen r c z) : X z := by
  cases h with
  | refl => exact hc
  | tail _ hyz => exact (hr _ _ hyz).resolve_right hz

/-- **The replay's frame**: `used` is `U`, the links join `X` cells below `U`, and the cells
outside `X` are those of `c0`. -/
structure FInv (X : Nat → Prop) (U : Nat) (c0 : Nat → Cell) (n : Mem T) : Prop where
  used : n.used = U
  links : ∀ x y, y ∈ n.links x → y < U
  cells : ∀ k, ¬ X k → n.cells k = c0 k

theorem finv_replay {X : Nat → Prop} {U : Nat} {c0 : Nat → Cell} {skip : Nat → Bool} {e : Event}
    (hn : XInv X n) (hF : FInv X U c0 n)
    (hput : ∀ c v, e = .put c v → skip c = false → X c ∧ c < U)
    (hlink : ∀ a b, e = .link a b → skip a = false → skip b = false →
      X a ∧ X b ∧ a < U ∧ b < U)
    (h : replay skip n e = some n') : FInv X U c0 n' := by
  have hlU : ∀ x y, y ∈ n.links x → y < n.used := fun x y hy ↦ hF.used ▸ hF.links x y hy
  -- A store on an `X` cell below `U` writes only `X` cells.
  have hputF : ∀ {c w n'}, X c → c < U → n.put c w = .ok n' → FInv X U c0 n' := by
    intro c w n' hX hcU h
    obtain ⟨-, -, hg, -, -⟩ := put_facts hn hX h
    obtain ⟨hl, hreach⟩ := put_reach hn hX h
    refine ⟨(put_used hn hX (hF.used ▸ hcU) hlU h).trans hF.used,
      fun x y hy ↦ hF.links x y (hl x hy), fun k hk ↦ ?_⟩
    rcases hg k with he | ⟨hnk, he⟩
    · rw [he]; exact hF.cells k hk
    · have hw : Wr n' k := by unfold Wr; rw [he]; rfl
      exact absurd (reach_X (fun x y hy ↦ (hn.links x y hy).2) hX hnk (hreach k hnk hw)) hk
  cases e with
  | put c v =>
    simp only [replay] at h
    split at h
    · cases h; exact hF
    · rename_i hsk
      obtain ⟨hX, hcU⟩ := hput c v rfl (by simpa using hsk)
      exact hputF hX hcU (toOption_eq_some h)
  | link a b =>
    cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
    · obtain ⟨hXa, hXb, haU, hbU⟩ := hlink a b rfl ha hb
      replace h := toOption_eq_some h
      unfold Mem.derefCell at h
      split_ifs at h
      · exact hputF hXb hbU h
      · exact hputF hXa haU h
      · cases h
        have haU' : a < n.used := hF.used ▸ haU
        have hbU' : b < (n.linkTo a b).used := by
          rw [linkTo_used n b haU']; exact hF.used ▸ hbU
        refine ⟨?_, fun x y hy ↦ ?_, fun k hk ↦ ?_⟩
        · show ((n.linkTo a b).linkTo b a).used = U
          rw [linkTo_used _ a hbU', linkTo_used n b haU', hF.used]
        · rcases link_links hy with hy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hF.links x y hy
          · exact hbU
          · exact haU
        · have hka : k ≠ a := fun h ↦ hk (h ▸ hXa)
          have hkb : k ≠ b := fun h ↦ hk (h ▸ hXb)
          show ((n.linkTo a b).linkTo b a).cells k = c0 k
          rw [linkTo_cells_ne _ a hkb, linkTo_cells_ne n b hka]
          exact hF.cells k hk
    all_goals first
      | (split at h
         · cases h; exact hF
         · cases h)
      | cases h
  | unwritten c =>
    simp only [replay] at h
    split at h
    · cases h; exact hF
    · cases h

theorem finv_fold {X : Nat → Prop} {U : Nat} {c0 : Nat → Cell} {skip : Nat → Bool} :
    ∀ {evs : List Event} {n n' : Mem T}, XInv X n → (∀ e ∈ evs, EvX X skip e) → FInv X U c0 n →
    (∀ c v, Event.put c v ∈ evs → skip c = false → X c ∧ c < U) →
    (∀ a b, Event.link a b ∈ evs → skip a = false → skip b = false →
      X a ∧ X b ∧ a < U ∧ b < U) →
    evs.foldlM (replay skip) n = some n' → FInv X U c0 n'
  | [], n, n', _, _, hF, _, _, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact hF
  | e :: evs, n, n', hn, hE, hF, hp, hl, h => by
    rw [List.foldlM_cons] at h
    cases h1 : replay skip n e with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      obtain ⟨he, hE'⟩ := evX_cons hE
      exact finv_fold (replay_xinv hn he h1) hE'
        (finv_replay hn hF (fun c v he hs ↦ hp c v (he ▸ List.mem_cons_self) hs)
          (fun a b he ha hb ↦ hl a b (he ▸ List.mem_cons_self) ha hb) h1)
        (fun c v hm hs ↦ hp c v (List.mem_cons_of_mem _ hm) hs)
        (fun a b hm ha hb ↦ hl a b (List.mem_cons_of_mem _ hm) ha hb) h

/-- A link of a record with operations added is the record's or one of the operations'. -/
theorem addAll_edge_cases {s : Abs} {x y : Nat} : ∀ {ops : List MemOp}, (s.addAll ops).edge x y →
    s.edge x y ∨ ∃ a b, MemOp.link a b ∈ ops ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
  | [], h => .inl h
  | o :: ops, h => by
    rcases addAll_edge_cases (s := s.add o) h with h | ⟨a, b, hm, hab⟩
    · cases o with
      | put => exact .inl h
      | link a b =>
        rcases h with h | h
        · exact .inl h
        · exact .inr ⟨a, b, List.mem_cons_self, h⟩
    · exact .inr ⟨a, b, List.mem_cons_of_mem _ hm, hab⟩

theorem mem_eventOps_link {a b : Nat} {evs : List Event} (h : MemOp.link a b ∈ eventOps evs) :
    Event.link a b ∈ evs := by
  obtain ⟨e, he, hop⟩ := List.mem_filterMap.1 h
  cases e with
  | put c v => cases hop
  | link a' b' => cases hop; exact he
  | unwritten c => cases hop

end E2b

open E2b

/-- **The hypotheses of E2b** on the merge of the segment `seg` into `m`, with the events `E`
replayed skipping `skip`, for the cells `X` the replay may change:
- `cleanX`: `m` covered to the segment's `used` is clean on `X`;
- `links0`: every link of `mergeMem0` leaves a cell of `X` for a cell of `X` or one written in `m`;
- `own`: the links of `mergeMem0'` join linked cells, and each is reached back along them (the
  links of a statement's memory, `MemRel.links` and `MemRel.conn`);
- `putX`, `linkX`: an event that changes memory is on cells of `X`: a store outside the skipped
  cells, a `link` between cells not skipped;
- `skipPut`: a store of an event into a skipped cell stores the word the cell holds. -/
public structure MergeHyps (m : Mem T) (seg : Segment) (skip : Nat → Bool) (E : List Event)
    (X : Nat → Prop) : Prop where
  cleanX : ∀ k, max m.used seg.used ≤ k → X k → (m.cells k).state = .unwritten
  links0 : ∀ x y, y ∈ (mergeMem0 m seg).links x → X x ∧ (X y ∨ (m.cells y).state = .written)
  ownLinked : ∀ x y, y ∈ (mergeMem0' m seg).links x →
    (m.cells x).state = .linked ∧ (m.cells y).state = .linked
  ownBack : ∀ x y, y ∈ (mergeMem0' m seg).links x →
    ReflTransGen (fun a b ↦ b ∈ (mergeMem0' m seg).links a) y x
  putX : ∀ c v, Event.put c v ∈ E → skip c = false → X c
  linkX : ∀ a b, Event.link a b ∈ E → skip a = false → skip b = false → X a ∧ X b
  skipPut : ∀ c v, Event.put c v ∈ E → skip c = true →
    (m.cells c).state = .written ∧ (m.cells c).word = v

namespace MergeHyps

variable {m : Mem T} {seg : Segment} {skip : Nat → Bool} {E : List Event} {X : Nat → Prop}

theorem xinv (H : MergeHyps m seg skip E X) : XInv X (mergeMem0 m seg) :=
  mergeMem0_xinv H.cleanX H.links0

theorem evX (H : MergeHyps m seg skip E X) : ∀ e ∈ E, EvX X skip e := fun _ he ↦
  ⟨fun c v hc hs ↦ H.putX c v (hc ▸ he) hs, fun a b hab ha hb ↦ H.linkX a b (hab ▸ he) ha hb⟩

theorem inv (H : MergeHyps m seg skip E X) {evs : List Event} (he : evs <+: E) {n : Mem T}
    (h : evs.foldlM (replay skip) (mergeMem0 m seg) = some n) : Inv (mergeRecord m seg evs) n :=
  inv_merge H.xinv H.evX H.ownLinked H.ownBack H.skipPut he h

theorem xinv_fold (H : MergeHyps m seg skip E X) {evs : List Event} (he : evs <+: E) {n : Mem T}
    (h : evs.foldlM (replay skip) (mergeMem0 m seg) = some n) : XInv X n :=
  (fold_clean_mono H.xinv (fun e h' ↦ H.evX e (he.subset h')) h).1

end MergeHyps

/-- **E2b: the merge's replay writes every value of the record.** If the merge's replay of the
events `E` from `mergeMem0` reaches `n` after a prefix `evs`, every value the record
`mergeRecord m seg evs` gives a cell is written there in `n`. -/
public theorem mergeReplay_has {m : Mem T} {seg : Segment} {skip : Nat → Bool} {E : List Event}
    {X : Nat → Prop} (H : MergeHyps m seg skip E X) {evs : List Event} (he : evs <+: E)
    {n : Mem T} (h : evs.foldlM (replay skip) (mergeMem0 m seg) = some n) :
    ∀ x v, (mergeRecord m seg evs).Has x v →
      (n.cells x).state = .written ∧ (n.cells x).word = v :=
  fun _ _ hx ↦ (H.inv he h).has hx

/-- A written cell of `X` after the merge's replay is one `isWritten` sees, with its word. -/
public theorem mergeReplay_isWritten {m : Mem T} {seg : Segment} {skip : Nat → Bool}
    {E : List Event} {X : Nat → Prop} (H : MergeHyps m seg skip E X) {evs : List Event}
    (he : evs <+: E) {n : Mem T} (h : evs.foldlM (replay skip) (mergeMem0 m seg) = some n)
    {x : Nat} (hX : X x) (hw : (n.cells x).state = .written) :
    n.isWritten x = true ∧ n.word x = (n.cells x).word :=
  have hi := (H.xinv_fold he h).isWritten hX hw
  ⟨hi, word_of_isWritten hi⟩

/-- **E2b, the links**: two cells of one component of the record, the first unwritten after the
replay, are joined both ways by its memory's links. -/
public theorem mergeReplay_links {m : Mem T} {seg : Segment} {skip : Nat → Bool} {E : List Event}
    {X : Nat → Prop} (H : MergeHyps m seg skip E X) {evs : List Event} (he : evs <+: E)
    {n : Mem T} (h : evs.foldlM (replay skip) (mergeMem0 m seg) = some n) :
    ∀ x y, (mergeRecord m seg evs).Conn x y → (n.cells x).state ≠ .written →
      ReflTransGen (fun a b ↦ b ∈ n.links a) x y ∧ ReflTransGen (fun a b ↦ b ∈ n.links a) y x :=
  fun _ _ hxy hx ↦ (H.inv he h).links hxy hx

/-- **E2b, linked cells**: if every link of `mergeMem0` leaves a linked cell, every link after the
merge's replay does. -/
public theorem mergeReplay_linked {m : Mem T} {seg : Segment} {skip : Nat → Bool}
    {E : List Event} {X : Nat → Prop} (H : MergeHyps m seg skip E X)
    (hlk : ∀ x y, y ∈ (mergeMem0 m seg).links x → (m.cells x).state = .linked)
    {evs : List Event} (he : evs <+: E) {n : Mem T}
    (h : evs.foldlM (replay skip) (mergeMem0 m seg) = some n) :
    ∀ x y, y ∈ n.links x → (n.cells x).state = .linked :=
  linv_fold (n := mergeMem0 m seg) H.xinv (fun e h' ↦ H.evX e (he.subset h')) (fun x y hy ↦ by
    rw [show (mergeMem0 m seg).cells = m.cells from mergeUsed_cells m seg]
    exact hlk x y hy) h

/-- **E2b, the other way: the record holds what the merge's replay writes.** If the merge's replay
of all the events `E` from `mergeMem0` succeeds, every cell of `X` it wrote has its word in the
record `mergeRecord m seg E`, and every link it holds joins one component of the record. This needs
each link from an own cell to another cell, which `mergeMem0'` leaves out, to come with a `link`
event between its ends. -/
public theorem mergeReplay_written {m : Mem T} {seg : Segment} {skip : Nat → Bool}
    {E : List Event} {X : Nat → Prop} (H : MergeHyps m seg skip E X)
    (hcomp : ∀ k j, seg.ownIn k = true → j ∈ seg.links k → seg.ownIn j = false →
      Event.link k j ∈ E ∨ Event.link j k ∈ E)
    {n : Mem T} (h : E.foldlM (replay skip) (mergeMem0 m seg) = some n) :
    (∀ x, X x → (n.cells x).state = .written → (mergeRecord m seg E).Has x (n.cells x).word) ∧
      ∀ x y, y ∈ n.links x →
        (mergeRecord m seg E).Conn x y ∧ (mergeRecord m seg E).Touched x := by
  set R := mergeRecord m seg E
  have hc0 := H.xinv
  have hR0 : RInv X (absOf (mergeMem0 m seg)) (mergeMem0 m seg) :=
    ⟨fun x hX hx ↦ ⟨x, Abs.Conn.rfl', hc0.isWritten hX hx,
      word_of_isWritten (hc0.isWritten hX hx)⟩, fun x y hy ↦ hy⟩
  have hR := rinv_fold hc0 H.evX hR0 h
  -- The record from `mergeMem0` has `R`'s components and values.
  have hlink : ∀ a b, Event.link a b ∈ E → R.edge a b := fun a b hm ↦
    addAll_edge_of_mem (List.mem_filterMap.2 ⟨_, hm, rfl⟩)
  have hle0 := Abs.le_addAll (absOf (mergeMem0' m seg)) (eventOps E)
  -- A link of `mergeMem0` is one of `R`, one way or the other.
  have hedge0 : ∀ x y, y ∈ (mergeMem0 m seg).links x → R.edge x y ∨ R.edge y x := by
    intro x y hy
    have hin : y ∈ (mergeMem0' m seg).links x → R.edge x y ∨ R.edge y x :=
      fun h ↦ .inl (hle0.1 x y h)
    simp only [mergeMem0] at hy
    split_ifs at hy with hk
    · rcases List.mem_append.1 hy with hy | hy
      · exact hin (by simp only [mergeMem0', hk, ↓reduceIte]; exact List.mem_append_left _ hy)
      · cases hj : seg.ownIn y
        · exact (hcomp x y hk hy hj).imp (hlink x y) (hlink y x)
        · exact hin (by
            simp only [mergeMem0', hk, ↓reduceIte]
            exact List.mem_append_right _ (List.mem_filter.2 ⟨hy, hj⟩))
    · exact hin (by simp only [mergeMem0', hk]; exact hy)
  obtain ⟨he, hv⟩ := addAll_split (s := absOf (mergeMem0 m seg))
    (t := absOf (mergeMem0' m seg)) (ops := eventOps E)
  have hedge : ∀ x y, ((absOf (mergeMem0 m seg)).addAll (eventOps E)).edge x y →
      R.edge x y ∨ R.edge y x := fun a b hab ↦ (he a b hab).elim (hedge0 a b) .inl
  have hconn : ∀ x y, ((absOf (mergeMem0 m seg)).addAll (eventOps E)).Conn x y → R.Conn x y :=
    fun x y ↦ conn_of fun a b hab ↦ (hedge a b hab).elim (EqvGen.rel a b)
      fun h ↦ Abs.Conn.symm' (EqvGen.rel b a h : R.Conn b a)
  refine ⟨fun x hX hw ↦ ?_, fun x y hy ↦ ⟨hconn x y (EqvGen.rel x y (hR.links x y hy)),
    (hedge x y (hR.links x y hy)).elim (fun h ↦ ⟨y, .inl h⟩) fun h ↦ ⟨y, .inr h⟩⟩⟩
  obtain ⟨y, hxy, hy⟩ := hR.wr x hX hw
  refine ⟨y, hconn x y hxy, ?_⟩
  rcases hv y _ hy with hy | hy
  · exact hle0.2 y _ hy
  · exact hy

/-- **E2b, the replay's result against the record**, on the cells `X` the replay may change: a
cell of `X` is written with a word exactly when the record gives it that word; one without a value
is linked exactly when the record touches it, holds the word zero unless written, has links only
within its record's component, and reaches every cell of that component along them. The cells
outside `X` are `m`'s, only cells of `X` have links, and `used` is the larger of `m`'s and the
segment's.

Past `MergeHyps` and `mergeReplay_written`'s `hcomp`: every link of `mergeMem0` leaves a linked
cell and ends below `U := max m.used seg.used`; every event that changes memory is below `U`; an
unwritten cell of `X` in `m` holds zero; and a linked cell of `X` after the replay has a link. -/
public theorem mergeReplay_recRel {m : Mem T} {seg : Segment} {skip : Nat → Bool}
    {E : List Event} {X : Nat → Prop} (H : MergeHyps m seg skip E X)
    (hcomp : ∀ k j, seg.ownIn k = true → j ∈ seg.links k → seg.ownIn j = false →
      Event.link k j ∈ E ∨ Event.link j k ∈ E)
    (hlk : ∀ x y, y ∈ (mergeMem0 m seg).links x → (m.cells x).state = .linked)
    (hU0 : ∀ x y, y ∈ (mergeMem0 m seg).links x → y < max m.used seg.used)
    (hUput : ∀ c v, Event.put c v ∈ E → skip c = false → c < max m.used seg.used)
    (hUlink : ∀ a b, Event.link a b ∈ E → skip a = false → skip b = false →
      a < max m.used seg.used ∧ b < max m.used seg.used)
    (hz : ∀ x, X x → (m.cells x).state ≠ .written → (m.cells x).word = 0)
    {m1 : Mem T} (h : E.foldlM (replay skip) (mergeMem0 m seg) = some m1)
    (hm1Linked : ∀ x, X x → (m1.cells x).state = .linked → ∃ z, z ∈ m1.links x) :
    (∀ x, X x → ∀ v, ((m1.cells x).state = .written ∧ (m1.cells x).word = v) ↔
      (mergeRecord m seg E).Has x v) ∧
    (∀ x, X x → (∀ v, ¬ (mergeRecord m seg E).Has x v) →
      ((m1.cells x).state = .linked ↔ (mergeRecord m seg E).Touched x)) ∧
    (∀ x, X x → (m1.cells x).state ≠ .written → (m1.cells x).word = 0) ∧
    (∀ x y, X x → y ∈ m1.links x → (∀ v, ¬ (mergeRecord m seg E).Has x v) ∧
      (mergeRecord m seg E).Conn x y ∧ (mergeRecord m seg E).Touched x) ∧
    (∀ x y, X x → (∀ v, ¬ (mergeRecord m seg E).Has x v) → (mergeRecord m seg E).Conn x y →
      ReflTransGen (fun a b ↦ b ∈ m1.links a) x y) ∧
    (∀ k, ¬ X k → m1.cells k = m.cells k) ∧ (∀ x y, y ∈ m1.links x → X x) ∧
    m1.used = max m.used seg.used := by
  have hc0 := H.xinv
  have hcells0 : (mergeMem0 m seg).cells = m.cells := mergeUsed_cells m seg
  obtain ⟨hc1, hmono⟩ := fold_clean_mono hc0 H.evX h
  have hhas := mergeReplay_has H (List.prefix_refl E) h
  obtain ⟨hwr, hlinks⟩ := mergeReplay_written H hcomp h
  have hlnk := mergeReplay_links H (List.prefix_refl E) h
  have hlkd := mergeReplay_linked H hlk (List.prefix_refl E) h
  -- A cell of `X` without a value is unwritten.
  have hnw : ∀ x, X x → (∀ v, ¬ (mergeRecord m seg E).Has x v) → ¬ Wr m1 x := fun x hX hx hw ↦
    hx _ (hwr x hX hw)
  have hF : FInv X (max m.used seg.used) m.cells m1 :=
    finv_fold hc0 H.evX ⟨mergeUsed_used m seg, hU0, fun k _ ↦ by rw [hcells0]⟩
      (fun c v hm hs ↦ ⟨H.putX c v hm hs, hUput c v hm hs⟩)
      (fun a b hm ha hb ↦ ⟨(H.linkX a b hm ha hb).1, (H.linkX a b hm ha hb).2,
        hUlink a b hm ha hb⟩) h
  refine ⟨fun x hX v ↦ ⟨fun ⟨hw, hv⟩ ↦ ?_, fun hx ↦ hhas x v hx⟩,
    fun x hX hx ↦ ⟨fun hlx ↦ ?_, fun ht ↦ ?_⟩,
    fun x hXx hx ↦ ?_, fun x y _ hy ↦ ?_, fun x y hX hx hxy ↦ ?_, hF.cells,
    fun x y hy ↦ (hc1.links x y hy).1, hF.used⟩
  · have := hwr x hX hw
    rwa [hv] at this
  · obtain ⟨z, hz⟩ := hm1Linked x hX hlx
    exact (hlinks x z hz).2
  · -- A touched cell is linked from the start or by its `link` event, and stays so unwritten.
    have init : (m.cells x).state = .linked → LW m1 x := fun h0 ↦
      (hmono x).2.1 (Or.inl (by rw [hcells0]; exact h0))
    have hlw : LW m1 x := by
      obtain ⟨y, hxy | hxy⟩ := ht
      · rcases addAll_edge_cases hxy with h0 | ⟨a, b, hm, hab⟩
        · exact init (H.ownLinked x y h0).1
        · have := fold_link_lw hc0 H.evX h (mem_eventOps_link hm)
          rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact this.1
          · exact this.2
      · rcases addAll_edge_cases hxy with h0 | ⟨a, b, hm, hab⟩
        · exact init (H.ownLinked y x h0).2
        · have := fold_link_lw hc0 H.evX h (mem_eventOps_link hm)
          rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact this.2
          · exact this.1
    exact Or.resolve_right hlw (hnw x hX hx)
  · -- An unwritten cell keeps `m`'s word.
    have hnw' : ¬ Wr m1 x := hx
    rw [(hmono x).2.2 hnw', hcells0]
    exact hz x hXx fun h0 ↦ hnw' ((hmono x).1 (by unfold Wr; rw [hcells0]; exact h0))
  · have hl1 := hlkd x y hy
    have hnw1 : ¬ Wr m1 x := fun h ↦ by unfold Wr at h; rw [hl1] at h; cases h
    exact ⟨fun v hv ↦ hnw1 (hhas x v hv).1, hlinks x y hy⟩
  · exact (hlnk x y hxy (hnw x hX hx)).1

end ProverAsm.Model.Segments
