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
(`mergeReplay_written`); and links leave only linked cells (`mergeReplay_linked`).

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

theorem isWritten_iff (hc : n.Clean) : n.isWritten x = true ↔ Wr n x := by
  unfold Mem.isWritten Mem.covered Wr
  by_cases hx : x < n.used
  · simp [hx]
  · simp only [hx, ↓reduceIte, Bool.false_eq_true, false_iff]
    rw [hc x (by omega)]
    simp [Cell.unwritten]

theorem lt_of_wr (hc : n.Clean) (hx : Wr n x) : x < n.used := by
  by_contra hn
  unfold Wr at hx
  rw [hc x (by omega)] at hx
  cases hx

theorem word_eq (hc : n.Clean) (hx : Wr n x) : n.word x = (n.cells x).word := by
  unfold Mem.word Mem.covered
  simp [lt_of_wr hc hx]

theorem memCell_eq (hc : n.Clean) (hx : Wr n x) : memCell n x = n.cells x := by
  unfold memCell Mem.covered
  simp [lt_of_wr hc hx]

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

/-- **A store through `put`** writes its cell with `v`, writes `v` in unwritten cells only,
changes only the links of cells it writes, and writes every cell a link reaches from a linked cell
it writes. -/
theorem put_facts {c : Nat} (hn : n.Clean) (h : n.put c v = .ok n') :
    n'.Clean ∧ (Wr n' c ∧ (n'.cells c).word = v) ∧ Grow v n n' ∧
      (∀ x, n'.links x = n.links x ∨ Wr n' x) ∧
      ∀ p, (n.cells p).state = .linked → Wr n' p → ∀ q ∈ n.links p,
        Wr n' q ∧ (n'.cells q).word = v := by
  have hclean := hn.put h
  rw [Execute.put_eq] at h
  split at h
  · cases h
  · rename_i b n1 hst
    obtain ⟨hb, hl1, hc1, -⟩ := store_ok hst
    have hg1 := store_grow hst
    have hw1 : Wr n1 c ∧ (n1.cells c).word = v := by
      simp only [Wr, hc1, ↓reduceIte, wv]; exact ⟨trivial, trivial⟩
    have hother : ∀ p, p ≠ c → n1.cells p = n.cells p := fun p hp ↦ by simp [hc1, hp]
    split at h
    · rename_i hb'
      have hs := (hn.store hst).spread_spreadsTo c v
      rw [h] at hs
      obtain ⟨i1, i2, i3⟩ := spreadsTo_facts hs rfl (by simpa using hw1.1)
      refine ⟨hclean, ⟨i1.wr hw1.1, by rw [i1.keep hw1.1]; exact hw1.2⟩, hg1.trans i1,
        fun x ↦ by rw [← hl1]; exact i2 x, fun p hl hw q hq ↦ ?_⟩
      rw [← hl1] at hq
      by_cases hpc : p = c
      · subst hpc; exact i3 p (.inl List.mem_cons_self) q hq
      · exact i3 p (.inr ⟨by rw [hother p hpc]; exact hl, hw⟩) q hq
    · rename_i hb'
      cases h
      refine ⟨hclean, hw1, hg1, fun x ↦ by rw [hl1]; exact .inl rfl, fun p hl hw ↦ ?_⟩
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
theorem put_reach {c : Nat} (hn : n.Clean) (h : n.put c v = .ok n') :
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
    · have hs := (hn.store hst).spread_spreadsTo c v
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
  clean : n.Clean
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
theorem inv_put {c : Nat} (hI : Inv A n) (h : n.put c v = .ok n') :
    Inv A n' ∧ (Wr n' c ∧ (n'.cells c).word = v) ∧ Grow v n n' := by
  obtain ⟨hclean, hc, hg, hl, hP⟩ := put_facts hI.clean h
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
  refine ⟨⟨hclean, fun y w hy ↦ ?_, hedge, fun a b hab ha' ↦ ?_⟩, hc, hg⟩
  · obtain ⟨hw, hwv⟩ := hI.val y w hy
    exact ⟨hg.wr hw, by rw [hg.keep hw]; exact hwv⟩
  · have ha : ¬ Wr n a := fun h ↦ ha' (hg.wr h)
    have hb' : ¬ Wr n' b := fun h ↦ ha' ((hedge a b hab).1.2 h)
    obtain ⟨p1, p2⟩ := hI.path a b hab ha
    exact ⟨path_keep hg hP hl p1 hb', path_keep hg hP hl p2 ha'⟩

/-- A value the memory holds keeps the invariant. -/
theorem inv_add_put {c : Nat} (hI : Inv A n) (hc : Wr n c) (hv : (n.cells c).word = v) :
    Inv (A.add (.put c v)) n where
  clean := hI.clean
  val y w hy := by
    rcases hy with hy | ⟨rfl, rfl⟩
    · exact hI.val y w hy
    · exact ⟨hc, hv⟩
  edge := hI.edge
  path := hI.path

/-- A link between cells written alike keeps the invariant. -/
theorem inv_add_link_written {a b : Nat} (hI : Inv A n) (ha : Wr n a) (hb : Wr n b)
    (hw : (n.cells a).word = (n.cells b).word) : Inv (A.add (.link a b)) n where
  clean := hI.clean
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
  refine ⟨⟨hI.clean.link a b, fun y w hy ↦ ?_, fun x y hxy ↦ ?_, fun x y hxy hx ↦ ?_⟩, hg⟩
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

/-- **One event's replay** keeps the invariant, with the event's operation added, and every
written cell. -/
theorem inv_replay {skip : Nat → Bool} {e : Event} (hI : Inv A n)
    (hs : ∀ c v, e = .put c v → skip c = true → Wr n c ∧ (n.cells c).word = v)
    (h : replay skip n e = some n') :
    Inv (A.addAll (eventOps [e])) n' ∧ ∀ x, Wr n x → Wr n' x ∧ (n'.cells x).word = (n.cells x).word := by
  have hc := hI.clean
  cases e with
  | put c v =>
    show Inv (A.add (.put c v)) n' ∧ _
    simp only [replay] at h
    split at h
    · rename_i hsk
      cases h
      exact ⟨inv_add_put hI (hs c v rfl hsk).1 (hs c v rfl hsk).2, fun _ hx ↦ ⟨hx, rfl⟩⟩
    · obtain ⟨hI', ⟨hw, hv⟩, hg⟩ := inv_put hI (toOption_eq_some h)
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
        have hwa := (isWritten_iff hc).1 h1
        have hwb := (isWritten_iff hc).1 h2
        refine ⟨inv_add_link_written hI hwa hwb ?_, fun _ hx ↦ ⟨hx, rfl⟩⟩
        rwa [memCell_eq hc hwa, memCell_eq hc hwb] at h3
      · cases h
    cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
    · replace h := toOption_eq_some h
      unfold Mem.derefCell at h
      split_ifs at h with h1 h2
      · have hwa := (isWritten_iff hc).1 h1
        obtain ⟨hI', ⟨hw, hv⟩, hg⟩ := inv_put hI h
        refine ⟨written hI' (hg.wr hwa) hw ?_, fun x hx ↦ ⟨hg.wr hx, by rw [hg.keep hx]⟩⟩
        rw [hv, hg.keep hwa, word_eq hc hwa]
      · have hwb := (isWritten_iff hc).1 h2
        obtain ⟨hI', ⟨hw, hv⟩, hg⟩ := inv_put hI h
        refine ⟨written hI' hw (hg.wr hwb) ?_, fun x hx ↦ ⟨hg.wr hx, by rw [hg.keep hx]⟩⟩
        rw [hv, hg.keep hwb, word_eq hc hwb]
      · cases h
        have hna : ¬ Wr n a := fun h ↦ h1 ((isWritten_iff hc).2 h)
        have hnb : ¬ Wr n b := fun h ↦ h2 ((isWritten_iff hc).2 h)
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
theorem inv_fold {skip : Nat → Bool} : ∀ {evs : List Event} {A : Abs} {n n' : Mem T}, Inv A n →
    (∀ c v, Event.put c v ∈ evs → skip c = true → Wr n c ∧ (n.cells c).word = v) →
    evs.foldlM (replay skip) n = some n' → Inv (A.addAll (eventOps evs)) n'
  | [], A, n, n', hI, _, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact hI
  | e :: evs, A, n, n', hI, hs, h => by
    rw [List.foldlM_cons] at h
    cases h1 : replay skip n e with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      obtain ⟨hI1, hmono⟩ := inv_replay hI (fun c v he hc ↦ hs c v (he ▸ List.mem_cons_self) hc) h1
      have := inv_fold hI1 (fun c v hm hc ↦ by
        obtain ⟨hw, hwd⟩ := hs c v (List.mem_cons_of_mem _ hm) hc
        obtain ⟨hw', hwd'⟩ := hmono c hw
        exact ⟨hw', hwd'.trans hwd⟩) h
      rwa [eventOps_cons, Abs.addAll, List.foldl_append]

theorem mergeUsed_cells (m : Mem T) (seg : Segment) : (mergeUsed m seg).cells = m.cells := by
  unfold mergeUsed; split <;> simp

theorem mergeUsed_clean {m : Mem T} (hc : m.Clean) (seg : Segment) : (mergeUsed m seg).Clean := by
  unfold mergeUsed; split
  · exact hc.ensure _
  · exact hc

/-- The invariant holds before the events. -/
theorem inv_init {m : Mem T} {seg : Segment} (hc : m.Clean)
    (hl : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      (m.cells x).state = .linked ∧ (m.cells y).state = .linked)
    (hr : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      ReflTransGen (fun a b ↦ b ∈ (mergeMem0' m seg).links a) y x) :
    Inv (absOf (mergeMem0' m seg)) (mergeMem0 m seg) := by
  have hc0 : (mergeMem0 m seg).Clean := mergeUsed_clean hc seg
  have hc0' : (mergeMem0' m seg).Clean := mergeUsed_clean hc seg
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
  refine ⟨hc0, fun y w ⟨hy, hw⟩ ↦ ?_, fun a b hab ↦ ?_, fun a b hab _ ↦ ?_⟩
  · have hy' := (isWritten_iff hc0').1 hy
    rw [word_eq hc0' hy'] at hw
    unfold Wr at hy' ⊢
    rw [hcells' ] at hy' hw
    rw [hcells]
    exact ⟨hy', hw⟩
  · exact ⟨iff_of_false (hnw a (hl a b hab).1) (hnw b (hl a b hab).2),
      fun h ↦ absurd h (hnw a (hl a b hab).1)⟩
  · exact ⟨.single (hstep a b hab), (hr a b hab).lift id hstep⟩

/-- The invariant after a prefix of the merge's events. -/
theorem inv_merge {m : Mem T} {seg : Segment} {skip : Nat → Bool} {E : List Event}
    (hc : m.Clean)
    (hl : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      (m.cells x).state = .linked ∧ (m.cells y).state = .linked)
    (hr : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      ReflTransGen (fun a b ↦ b ∈ (mergeMem0' m seg).links a) y x)
    (hs : ∀ c v, Event.put c v ∈ E → skip c = true →
      (m.cells c).state = .written ∧ (m.cells c).word = v)
    {evs : List Event} (he : evs <+: E) {n : Mem T}
    (h : evs.foldlM (replay skip) (mergeMem0 m seg) = some n) : Inv (mergeRecord m seg evs) n :=
  inv_fold (inv_init hc hl hr) (fun c v hm hk ↦ by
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
the memory, is the record's. -/
structure RInv (A : Abs) (n : Mem T) : Prop where
  clean : n.Clean
  wr : ∀ x, Wr n x → A.Has x (n.cells x).word
  links : ∀ x y, y ∈ n.links x → A.edge x y

theorem RInv.mono {A' : Abs} (hR : RInv A n) (hle : A.Le A') : RInv A' n :=
  ⟨hR.clean, fun x hx ↦ hle.has (hR.wr x hx), fun x y hy ↦ hle.1 x y (hR.links x y hy)⟩

/-- A store of a value the record gives its cell keeps the invariant. -/
theorem rinv_put {A' : Abs} {c : Nat} (hR : RInv A n) (hle : A.Le A') (hc : A'.Has c v)
    (h : n.put c v = .ok n') : RInv A' n' := by
  obtain ⟨hclean, -, hg, -, -⟩ := put_facts hR.clean h
  obtain ⟨hl, hreach⟩ := put_reach hR.clean h
  refine ⟨hclean, fun x hx ↦ ?_, fun x y hy ↦ hle.1 x y (hR.links x y (hl x hy))⟩
  rcases hg x with he | ⟨hn, he⟩
  · rw [he]
    exact hle.has (hR.wr x (by unfold Wr at hx ⊢; rwa [he] at hx))
  · rw [he]
    exact Abs.Has.of_conn (le_conn hle (conn_of_path (fun a b h ↦ EqvGen.rel a b (hR.links a b h))
      (hreach x hn hx))).symm' hc

/-- **One event's replay** keeps the invariant the other way, with the event's operation
added. -/
theorem rinv_replay {skip : Nat → Bool} {e : Event} (hR : RInv A n)
    (h : replay skip n e = some n') : RInv (A.addAll (eventOps [e])) n' := by
  have hc := hR.clean
  cases e with
  | put c v =>
    show RInv (A.add (.put c v)) n'
    simp only [replay] at h
    split at h
    · cases h
      exact hR.mono (Abs.le_add _ _)
    · exact rinv_put hR (Abs.le_add _ _) (Abs.add_put_has.2 (.inr ⟨Abs.Conn.rfl', rfl⟩))
        (toOption_eq_some h)
  | link a b =>
    show RInv (A.add (.link a b)) n'
    have hle := Abs.le_add A (.link a b)
    have hab : (A.add (.link a b)).Conn a b := EqvGen.rel a b (.inr (.inl ⟨rfl, rfl⟩))
    cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
    · replace h := toOption_eq_some h
      unfold Mem.derefCell at h
      split_ifs at h with h1 h2
      · have hwa := (isWritten_iff hc).1 h1
        refine rinv_put hR hle (Abs.Has.of_conn hab.symm' ?_) h
        rw [word_eq hc hwa]
        exact hle.has (hR.wr a hwa)
      · have hwb := (isWritten_iff hc).1 h2
        refine rinv_put hR hle (Abs.Has.of_conn hab ?_) h
        rw [word_eq hc hwb]
        exact hle.has (hR.wr b hwb)
      · cases h
        obtain ⟨hg, -, -⟩ := linkTo_facts n a b
        obtain ⟨hg', -, -⟩ := linkTo_facts (n.linkTo a b) b a
        have hg := hg.trans hg'
        refine ⟨hc.link a b, fun x hx ↦ ?_, fun x y hy ↦ ?_⟩
        · have hw := hg.word x; simp only [Mem.link] at hx ⊢; rw [hw]; exact hle.has (hR.wr x ((hg.wr x).1 hx))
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
theorem rinv_fold {skip : Nat → Bool} : ∀ {evs : List Event} {A : Abs} {n n' : Mem T}, RInv A n →
    evs.foldlM (replay skip) n = some n' → RInv (A.addAll (eventOps evs)) n'
  | [], A, n, n', hR, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact hR
  | e :: evs, A, n, n', hR, h => by
    rw [List.foldlM_cons] at h
    cases h1 : replay skip n e with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      have := rinv_fold (rinv_replay hR h1) h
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
theorem put_clear {c : Nat} (hn : n.Clean) (h : n.put c v = .ok n') :
    ∀ x, (n.cells x).state = .linked → Wr n' x → n'.links x = [] := by
  rw [Execute.put_eq] at h
  split at h
  · cases h
  · rename_i b n1 hst
    obtain ⟨hb, -, hc1, -⟩ := store_ok hst
    have hother : ∀ x, x ≠ c → n1.cells x = n.cells x := fun x hx ↦ by simp [hc1, hx]
    split at h
    · have hs := (hn.store hst).spread_spreadsTo c v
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

theorem replay_clean {skip : Nat → Bool} {e : Event} (hn : n.Clean)
    (h : replay skip n e = some n') : n'.Clean := by
  cases e with
  | put c v =>
    simp only [replay] at h
    split at h
    · cases h; exact hn
    · exact hn.put (toOption_eq_some h)
  | link a b =>
    cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
    · exact hn.derefCell (toOption_eq_some h)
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

theorem linv_put {c : Nat} (hn : n.Clean) (hL : LInv n) (h : n.put c v = .ok n') : LInv n' := by
  obtain ⟨-, -, hg, -, -⟩ := put_facts hn h
  obtain ⟨hl, -⟩ := put_reach hn h
  intro x y hy
  have hlx := hL x y (hl x hy)
  rcases hg x with he | ⟨-, he⟩
  · rw [he]; exact hlx
  · have hw : Wr n' x := by unfold Wr; rw [he]; rfl
    rw [put_clear hn h x hlx hw] at hy
    cases hy

theorem linv_replay {skip : Nat → Bool} {e : Event} (hn : n.Clean) (hL : LInv n)
    (h : replay skip n e = some n') : LInv n' := by
  cases e with
  | put c v =>
    simp only [replay] at h
    split at h
    · cases h; exact hL
    · exact linv_put hn hL (toOption_eq_some h)
  | link a b =>
    cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
    · replace h := toOption_eq_some h
      unfold Mem.derefCell at h
      split_ifs at h with h1 h2
      · exact linv_put hn hL h
      · exact linv_put hn hL h
      · cases h
        have hna : ¬ Wr n a := fun h ↦ h1 ((isWritten_iff hn).2 h)
        have hnb : ¬ Wr n b := fun h ↦ h2 ((isWritten_iff hn).2 h)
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

theorem linv_fold {skip : Nat → Bool} : ∀ {evs : List Event} {n n' : Mem T}, n.Clean → LInv n →
    evs.foldlM (replay skip) n = some n' → LInv n'
  | [], n, n', _, hL, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact hL
  | e :: evs, n, n', hn, hL, h => by
    rw [List.foldlM_cons] at h
    cases h1 : replay skip n e with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      exact linv_fold (replay_clean hn h1) (linv_replay hn hL h1) h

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

end E2b

open E2b

/-- **E2b: the merge's replay writes every value of the record.** If the merge's replay of the
events `E` from `mergeMem0` reaches `n` after a prefix `evs`, every value the record
`mergeRecord m seg evs` gives a cell is written there in `n`. The hypotheses: `m` has nothing
past `used`; the links of `mergeMem0'` join linked cells, and each is reached back along them
(the links of a statement's memory, `MemRel.links` and `MemRel.conn`); and a store of an event
into a skipped cell (the next segment's first frame) stores the word the cell holds. -/
public theorem mergeReplay_has {m : Mem T} {seg : Segment} {skip : Nat → Bool} {E : List Event}
    (hc : m.Clean)
    (hl : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      (m.cells x).state = .linked ∧ (m.cells y).state = .linked)
    (hr : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      ReflTransGen (fun a b ↦ b ∈ (mergeMem0' m seg).links a) y x)
    (hs : ∀ c v, Event.put c v ∈ E → skip c = true →
      (m.cells c).state = .written ∧ (m.cells c).word = v)
    {evs : List Event} (he : evs <+: E) {n : Mem T}
    (h : evs.foldlM (replay skip) (mergeMem0 m seg) = some n) :
    ∀ x v, (mergeRecord m seg evs).Has x v → n.isWritten x = true ∧ n.word x = v := by
  have hI := inv_merge hc hl hr hs he h
  intro x v hx
  obtain ⟨hw, hv⟩ := hI.has hx
  exact ⟨(isWritten_iff hI.clean).2 hw, (word_eq hI.clean hw).trans hv⟩

/-- **E2b, the links**: under `mergeReplay_has`'s hypotheses, two cells of one component of the
record, unwritten after the replay, are joined both ways by its memory's links. -/
public theorem mergeReplay_links {m : Mem T} {seg : Segment} {skip : Nat → Bool} {E : List Event}
    (hc : m.Clean)
    (hl : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      (m.cells x).state = .linked ∧ (m.cells y).state = .linked)
    (hr : ∀ x y, y ∈ (mergeMem0' m seg).links x →
      ReflTransGen (fun a b ↦ b ∈ (mergeMem0' m seg).links a) y x)
    (hs : ∀ c v, Event.put c v ∈ E → skip c = true →
      (m.cells c).state = .written ∧ (m.cells c).word = v)
    {evs : List Event} (he : evs <+: E) {n : Mem T}
    (h : evs.foldlM (replay skip) (mergeMem0 m seg) = some n) :
    ∀ x y, (mergeRecord m seg evs).Conn x y → n.isWritten x = false →
      ReflTransGen (fun a b ↦ b ∈ n.links a) x y ∧ ReflTransGen (fun a b ↦ b ∈ n.links a) y x := by
  have hI := inv_merge hc hl hr hs he h
  intro x y hxy hx
  exact hI.links hxy fun h ↦ by rw [(isWritten_iff hI.clean).2 h] at hx; cases hx

/-- **E2b, linked cells**: if every link of `mergeMem0` leaves a linked cell, every link after the
merge's replay does. -/
public theorem mergeReplay_linked {m : Mem T} {seg : Segment} {skip : Nat → Bool}
    {evs : List Event} (hc : m.Clean)
    (hlk : ∀ x y, y ∈ (mergeMem0 m seg).links x → (m.cells x).state = .linked)
    {n : Mem T} (h : evs.foldlM (replay skip) (mergeMem0 m seg) = some n) :
    ∀ x y, y ∈ n.links x → (n.cells x).state = .linked :=
  linv_fold (n := mergeMem0 m seg) (mergeUsed_clean hc seg) (fun x y hy ↦ by
    rw [show (mergeMem0 m seg).cells = m.cells from mergeUsed_cells m seg]
    exact hlk x y hy) h

/-- **E2b, the other way: the record holds what the merge's replay writes.** If the merge's replay
of all the events `E` from `mergeMem0` succeeds, every cell it wrote has its word in the record
`mergeRecord m seg E`, and every link it holds joins one component of the record. This needs each
link from an own cell to another cell, which `mergeMem0'` leaves out, to come with a `link` event
between its ends. -/
public theorem mergeReplay_written {m : Mem T} {seg : Segment} {skip : Nat → Bool}
    {E : List Event} (hc : m.Clean)
    (hcomp : ∀ k j, seg.ownIn k = true → j ∈ seg.links k → seg.ownIn j = false →
      Event.link k j ∈ E ∨ Event.link j k ∈ E)
    {n : Mem T} (h : E.foldlM (replay skip) (mergeMem0 m seg) = some n) :
    (∀ x, n.isWritten x = true → (mergeRecord m seg E).Has x (n.word x)) ∧
      ∀ x y, y ∈ n.links x →
        (mergeRecord m seg E).Conn x y ∧ (mergeRecord m seg E).Touched x := by
  set R := mergeRecord m seg E
  have hc0 : (mergeMem0 m seg).Clean := mergeUsed_clean hc seg
  have hR0 : RInv (absOf (mergeMem0 m seg)) (mergeMem0 m seg) :=
    ⟨hc0, fun x hx ↦ ⟨x, Abs.Conn.rfl', (isWritten_iff hc0).2 hx, word_eq hc0 hx⟩,
      fun x y hy ↦ hy⟩
  have hR := rinv_fold hR0 h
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
  refine ⟨fun x hx ↦ ?_, fun x y hy ↦ ⟨hconn x y (EqvGen.rel x y (hR.links x y hy)),
    (hedge x y (hR.links x y hy)).elim (fun h ↦ ⟨y, .inl h⟩) fun h ↦ ⟨y, .inr h⟩⟩⟩
  have hw := (isWritten_iff hR.clean).1 hx
  obtain ⟨y, hxy, hy⟩ := hR.wr x hw
  rw [word_eq hR.clean hw]
  refine ⟨y, hconn x y hxy, ?_⟩
  rcases hv y _ hy with hy | hy
  · exact hle0.2 y _ hy
  · exact hy

end ProverAsm.Model.Segments
