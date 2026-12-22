module

public import ProverAsm.Model.Segments.Step
public import ProverAsm.Model.Segments.SegWalk
public import ProverAsm.Model.Segments.MergeMem
public import ProverAsm.Model.Segments.E2b

/-!
# The merge's invariant at the next segment (E3)

`Segments/STEP.md`, E3: from the lockstep at the end of segment `c`'s walk (`SegSim`, `segWalk_sim`)
and the merge's success, `MergeRel` at segment `c + 1`.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState GPowTable LawfulGPowTable
  MemRel maxSteps)

@[expose] public section

variable {T : Type}

/-! ## The merge, unfolded -/

/-- The cells a merge skips: the next segment's first frame, but after the last segment. -/
def mergeSkip (seg : Segment) (last : Bool) : Nat → Bool :=
  inRange (if last then (0, 0) else seg.next)

/-- The overlay with each count's shortfall against memory's (`o.delta`). -/
def mergeOverlay (m : Mem T) (seg : Segment) (skip : Nat → Bool) : Nat → Option Over :=
  fun c ↦ (seg.overlay c).map fun o ↦
    if skip c then o else { o with delta := (memCell m c).count - o.init }

/-- The merge's memory after its events `m1`: the overlay's counts made serial, and the own
cells' highest count. -/
def mergeMemOut (m m1 : Mem T) (seg : Segment) (skip : Nat → Bool) : Mem T :=
  let m2 := seg.overlayKeys.foldl (putCount skip (mergeOverlay m seg skip)) m1
  { m2 with counts := max m2.counts seg.counts }

/-- The merge's run: the segment's steps added, at the stop's frame and cursors. -/
def mergeRun (run r : Run) (stop : Start) : Run :=
  { run with
    steps := run.steps + r.steps
    fp := stop.fp
    nextFree := stop.nextFree
    streams := run.streams.mapIdx fun i st ↦
      match stop.cursors[i]? with
      | some n => { st with next := n }
      | none => st }

/-- **A merge that succeeded**: its checks held, its events replayed on `mergeMem0` to `m1`, and
its result is `m1` with the counts made serial, and the run at the stop. -/
theorem segMerge_some {s s' : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (h : segMerge s g p b last = some s') :
    ∃ m1, g.2.1.events.toList.foldlM (replay (mergeSkip g.2.1 last)) (mergeMem0 s.1 g.2.1) =
        some m1 ∧
      ¬ maxSteps < s.2.1.steps + g.1.steps ∧ runStart g.1 = p.start b ∧
      (∀ x ∈ g.2.1.seeds, memCell s.1 x.1 = x.2) ∧
      (last = false → ∀ c ∈ cellRange g.2.1.next.1 g.2.1.next.2,
        ((g.2.1.overlay c).map (·.cell)).getD .unwritten =
          (((predArgs p b).find? (·.1 == c)).map (·.2)).getD .unwritten) ∧
      (∀ c ∈ g.2.1.overlayKeys, mergeSkip g.2.1 last c = false → ∀ o, g.2.1.overlay c = some o →
        o.init ≤ (memCell s.1 c).count) ∧
      s' = (mergeMemOut s.1 m1 g.2.1 (mergeSkip g.2.1 last),
        mergeRun s.2.1 g.1 (p.start b), s.2.2) := by
  obtain ⟨m, run, ks⟩ := s
  obtain ⟨r, seg, lanes⟩ := g
  unfold segMerge at h
  dsimp only at h
  have hskip : mergeSkip seg last = inRange (if last = true then (0, 0) else seg.next) := rfl
  generalize hh : (if last = true then (0, 0) else seg.next) = held at h hskip
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  rename_i m1 hr
  cases h
  refine ⟨m1, ?_, ?_⟩
  · rw [hskip, ← Array.foldlM_toList] at *
    exact hr
  refine ⟨fun h ↦ h1 (.inl h), not_not.1 fun h ↦ h1 (.inr (.inl h)), ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hne
    exact h1 (.inr (.inr (List.any_eq_true.2 ⟨x, hx, bne_iff_ne.2 hne⟩)))
  · intro hl c hc
    rw [hl] at hh
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    subst hh
    by_contra hne
    exact h2 (by simp only [hl, Bool.not_false, Bool.true_and]
                 exact List.any_eq_true.2 ⟨c, hc, bne_iff_ne.2 hne⟩)
  · intro c hc hs o ho
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false, List.all_eq_true,
      Bool.or_eq_true] at h3
    rw [hskip] at hs
    have h := h3 c hc
    dsimp only at ho ⊢
    rw [hs, ho] at h
    simpa using h
  · rw [hskip]
    rfl

/-! ## The replay keeps counts -/

/-- `m'` is `m` but for the cells' words and states, the links, `used` and the pages: each cell's
count, the highest count and the table are `m`'s, and the pages cover `used` if they did. -/
structure CountKeep (m m' : Mem T) : Prop where
  count : ∀ k, (m'.cells k).count = (m.cells k).count
  counts : m'.counts = m.counts
  g : m'.g = m.g
  pages : m.used ≤ m.pages * Execute.page → m'.used ≤ m'.pages * Execute.page

namespace CountKeep

variable {m m' m'' : Mem T}

theorem refl (m : Mem T) : CountKeep m m := ⟨fun _ ↦ rfl, rfl, rfl, id⟩

theorem trans (h : CountKeep m m') (h' : CountKeep m' m'') : CountKeep m m'' :=
  ⟨fun k ↦ (h'.count k).trans (h.count k), h'.counts.trans h.counts, h'.g.trans h.g,
    fun hp ↦ h'.pages (h.pages hp)⟩

theorem ensure (m : Mem T) (c : Nat) : CountKeep m (m.ensure c) := by
  refine ⟨fun k ↦ by rw [Mem.cells_ensure], ?_, Mem.g_ensure c, fun h ↦ Mem.pages_ensure h c⟩
  unfold Mem.ensure Mem.grow Mem.reserve; split <;> rfl

theorem setCell {c : Nat} {x : Cell} (hx : x.count = (m.cells c).count) :
    CountKeep m (m.setCell c x) := by
  refine ⟨fun k ↦ ?_, rfl, rfl, id⟩
  rw [Mem.cells_setCell]
  split
  · subst k; exact hx
  · rfl

theorem setLinks (m : Mem T) (c : Nat) (l : List Nat) : CountKeep m (m.setLinks c l) :=
  ⟨fun _ ↦ rfl, rfl, rfl, id⟩

theorem store {c : Nat} {v : E} {p : Bool × Mem T} (h : m.store c v = .ok p) :
    CountKeep m p.2 := by
  simp only [Mem.store] at h
  split_ifs at h
  cases h
  exact (ensure m c).trans (setCell (by rfl))

theorem spreadTo {v : E} : ∀ {ps : List Nat} {a b : List Nat × Mem T},
    Mem.spreadTo v ps a = .ok b → CountKeep a.2 b.2
  | [], a, b, h => by cases h; exact refl _
  | p :: ps, (todo, m), b, h => by
    simp only [Mem.spreadTo, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i q hq
      exact (store hq).trans (spreadTo h)

theorem spreadLoop {v : E} : ∀ {n : Nat} {todo : List Nat} {m m' : Mem T},
    Mem.spreadLoop v n todo m = .ok m' → CountKeep m m'
  | 0, _, _, _, h => by cases h; exact refl _
  | _ + 1, [], _, _, h => by cases h; exact refl _
  | n + 1, c :: todo, m, m', h => by
    simp only [Mem.spreadLoop, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i q hq
      exact (setLinks m c []).trans ((spreadTo hq).trans (spreadLoop h))

theorem put {c : Nat} {v : E} (h : m.put c v = .ok m') : CountKeep m m' := by
  simp only [Mem.put, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i q hq
    split at h
    · exact (store hq).trans (spreadLoop h)
    · cases h; exact store hq

theorem linkTo (m : Mem T) (x y : Nat) : CountKeep m (m.linkTo x y) := by
  unfold Mem.linkTo
  dsimp only
  refine (ensure m x).trans ((?_ : CountKeep _ _).trans (setLinks _ _ _))
  split
  · exact setCell rfl
  · exact refl _

theorem link (m : Mem T) (a b : Nat) : CountKeep m (m.link a b) :=
  (linkTo m a b).trans (linkTo _ b a)

theorem derefCell {a b : Nat} (h : m.derefCell a b = .ok m') : CountKeep m m' := by
  unfold Mem.derefCell at h
  split at h
  · exact put h
  split at h
  · exact put h
  · cases h; exact link m a b

theorem replay {skip : Nat → Bool} {e : Event} (h : Segments.replay skip m e = some m') :
    CountKeep m m' := by
  cases e with
  | put c v =>
    simp only [Segments.replay] at h
    split at h
    · cases h; exact refl _
    · rcases hp : m.put c v with _ | m1
      · rw [hp] at h; cases h
      · rw [hp] at h; cases h; exact put hp
  | link a b =>
    simp only [Segments.replay] at h
    split at h
    · rcases hp : m.derefCell a b with _ | m1
      · rw [hp] at h; cases h
      · rw [hp] at h; cases h; exact derefCell hp
    · cases h
    · split at h
      · cases h; exact refl _
      · cases h
  | unwritten c =>
    simp only [Segments.replay] at h
    split at h
    · cases h; exact refl _
    · cases h

theorem replayAll {skip : Nat → Bool} :
    ∀ {evs : List Event} {m m' : Mem T}, evs.foldlM (Segments.replay skip) m = some m' →
      CountKeep m m'
  | [], m, m', h => by cases h; exact refl _
  | e :: evs, m, m', h => by
    simp only [List.foldlM_cons] at h
    rcases he : Segments.replay skip m e with _ | m1
    · rw [he] at h; cases h
    · rw [he] at h
      exact (replay he).trans (replayAll h)

end CountKeep

/-! ## The counts made serial -/

/-- The count `putCount` gives the overlay cell `c`, or none. -/
def putCountN (skip : Nat → Bool) (overlay : Nat → Option Over) (c : Nat) : Option Nat :=
  match overlay c with
  | some o => if o.cell.count ≠ o.init ∧ skip c = false then some (o.cell.count + o.delta) else none
  | none => none

/-- Cell `x` at `k` with the count `putCount` gives it. -/
def pcCell (skip : Nat → Bool) (overlay : Nat → Option Over) (x : Cell) (k : Nat) : Cell :=
  match putCountN skip overlay k with
  | some n => { x with count := n }
  | none => x

section PutCount

variable (skip : Nat → Bool) (ov : Nat → Option Over)

theorem putCount_of_none {m : Mem T} {c : Nat} (h : putCountN skip ov c = none) :
    putCount skip ov m c = m := by
  unfold putCount
  unfold putCountN at h
  split
  · rename_i o ho
    rw [ho] at h
    dsimp only at h
    split_ifs at h with hc
    rw [ite_eq_right hc]
  · rfl

theorem putCount_of_some {m : Mem T} {c n : Nat} (h : putCountN skip ov c = some n) :
    putCount skip ov m c = { (m.ensure c).setCell c { (m.ensure c).cells c with count := n } with
      counts := max (m.ensure c).counts n } := by
  unfold putCount
  unfold putCountN at h
  split
  · rename_i o ho
    rw [ho] at h
    dsimp only at h
    split_ifs at h with hc
    cases h
    rw [ite_eq_left hc]
  · rename_i ho
    rw [ho] at h
    cases h

theorem putCount_cells (m : Mem T) (c k : Nat) :
    (putCount skip ov m c).cells k = if k = c then pcCell skip ov (m.cells k) k else m.cells k := by
  rcases h : putCountN skip ov c with _ | n
  · rw [putCount_of_none skip ov h]
    split
    · subst k; unfold pcCell; rw [h]
    · rfl
  · rw [putCount_of_some skip ov h]
    show ((m.ensure c).setCell c { (m.ensure c).cells c with count := n }).cells k = _
    rw [Mem.cells_setCell, Mem.cells_ensure]
    split
    · subst k; unfold pcCell; rw [h]
    · rfl

theorem pcCell_pcCell (x : Cell) (k : Nat) :
    pcCell skip ov (pcCell skip ov x k) k = pcCell skip ov x k := by
  unfold pcCell
  split <;> rfl

theorem foldl_putCount_cells :
    ∀ (l : List Nat) (m : Mem T) (k : Nat), (l.foldl (putCount skip ov) m).cells k =
      if k ∈ l then pcCell skip ov (m.cells k) k else m.cells k
  | [], m, k => by simp
  | c :: l, m, k => by
    rw [List.foldl_cons, foldl_putCount_cells l, putCount_cells]
    by_cases hkc : k = c
    · subst hkc
      simp only [↓reduceIte, List.mem_cons, true_or, pcCell_pcCell]
      split <;> rfl
    · simp only [hkc, ↓reduceIte, List.mem_cons, false_or]

theorem putCount_links (m : Mem T) (c : Nat) : (putCount skip ov m c).links = m.links := by
  rcases h : putCountN skip ov c with _ | n
  · rw [putCount_of_none skip ov h]
  · rw [putCount_of_some skip ov h]
    show ((m.ensure c).setCell c { (m.ensure c).cells c with count := n }).links = _
    rw [Mem.links_setCell, Mem.links_ensure]

theorem putCount_g (m : Mem T) (c : Nat) : (putCount skip ov m c).g = m.g := by
  rcases h : putCountN skip ov c with _ | n
  · rw [putCount_of_none skip ov h]
  · rw [putCount_of_some skip ov h]
    show ((m.ensure c).setCell c { (m.ensure c).cells c with count := n }).g = _
    rw [Mem.g_setCell, Mem.g_ensure]

theorem putCount_counts (m : Mem T) (c : Nat) :
    (putCount skip ov m c).counts = max m.counts ((putCountN skip ov c).getD 0) := by
  rcases h : putCountN skip ov c with _ | n
  · rw [putCount_of_none skip ov h]; simp
  · rw [putCount_of_some skip ov h]
    show max (m.ensure c).counts n = _
    rw [(CountKeep.ensure m c).counts]; rfl

/-- A count made serial on a cell below `used` keeps `used` and the pages. -/
theorem putCount_used {m : Mem T} {c : Nat} (hc : (putCountN skip ov c).isSome → c < m.used) :
    (putCount skip ov m c).used = m.used ∧ (putCount skip ov m c).pages = m.pages := by
  rcases h : putCountN skip ov c with _ | n
  · rw [putCount_of_none skip ov h]; exact ⟨rfl, rfl⟩
  · rw [putCount_of_some skip ov h]
    have := Mem.ensure_of_lt (hc (by rw [h]; rfl))
    let x : Cell := { (m.ensure c).cells c with count := n }
    show ((m.ensure c).setCell c x).used = _ ∧ ((m.ensure c).setCell c x).pages = _
    rw [this]; exact ⟨rfl, rfl⟩

theorem foldl_putCount_links :
    ∀ (l : List Nat) (m : Mem T), (l.foldl (putCount skip ov) m).links = m.links
  | [], _ => rfl
  | c :: l, m => by rw [List.foldl_cons, foldl_putCount_links l, putCount_links]

theorem foldl_putCount_g :
    ∀ (l : List Nat) (m : Mem T), (l.foldl (putCount skip ov) m).g = m.g
  | [], _ => rfl
  | c :: l, m => by rw [List.foldl_cons, foldl_putCount_g l, putCount_g]

theorem foldl_putCount_counts :
    ∀ (l : List Nat) (m : Mem T), (l.foldl (putCount skip ov) m).counts =
      l.foldl (fun a c ↦ max a ((putCountN skip ov c).getD 0)) m.counts
  | [], _ => rfl
  | c :: l, m => by rw [List.foldl_cons, foldl_putCount_counts l, putCount_counts]; rfl

theorem foldl_putCount_used :
    ∀ (l : List Nat) (m : Mem T), (∀ c ∈ l, (putCountN skip ov c).isSome → c < m.used) →
      (l.foldl (putCount skip ov) m).used = m.used ∧
        (l.foldl (putCount skip ov) m).pages = m.pages
  | [], _, _ => ⟨rfl, rfl⟩
  | c :: l, m, h => by
    have h1 := putCount_used skip ov (m := m) (h c List.mem_cons_self)
    rw [List.foldl_cons]
    obtain ⟨hu, hp⟩ := foldl_putCount_used l _ fun d hd hs ↦
      h1.1 ▸ h d (List.mem_cons_of_mem _ hd) hs
    exact ⟨hu.trans h1.1, hp.trans h1.2⟩

end PutCount

/-! ## A Rust memory against a record -/

open Reorder Reorder.Abs

/-- The Rust memory `rm` is what the record `A` leaves on the cells `X`: a cell is written with
the value its component was given; one without a value is linked when it is at an end of a link,
and holds `0`; links leave only unwritten cells, along their component, and the links connect
each component. -/
structure RecRel (rm : Mem T) (A : Abs) (X : Nat → Prop) : Prop where
  written : ∀ x, X x → ∀ v, ((rm.cells x).state = .written ∧ (rm.cells x).word = v) ↔ A.Has x v
  linked : ∀ x, X x → (∀ v, ¬ A.Has x v) → ((rm.cells x).state = .linked ↔ A.Touched x)
  zero : ∀ x, X x → (rm.cells x).state ≠ .written → (rm.cells x).word = 0
  linksIn : ∀ x y, X x → y ∈ rm.links x → (∀ v, ¬ A.Has x v) ∧ A.Conn x y ∧ A.Touched x
  linksOut : ∀ x y, X x → (∀ v, ¬ A.Has x v) → A.Conn x y →
    Relation.ReflTransGen (fun a b ↦ b ∈ rm.links a) x y

/-- **A memory related to a statement's that models a record is that record's**, on every cell. -/
theorem recRel_of_models {rm : Mem T} {σ : Exec.Mem} {s : Abs} (hr : MemRel rm σ)
    (hs : Models σ s) : RecRel rm s fun _ ↦ True := by
  have hstate := hr.state
  have hword := hr.word
  -- A cell without a value in the record has none in the statement's memory.
  have hnone : ∀ x, (∀ v, ¬ s.Has x v) → σ.get x = none := fun x hx ↦ hs.none_iff.2 hx
  refine ⟨fun x _ v ↦ ?_, fun x _ hx ↦ ?_, fun x _ hx ↦ ?_, fun x y _ hy ↦ ?_,
    fun x y _ hx hc ↦ ?_⟩
  · rw [hstate, hword, Exec.Mem.peek_eq, ← hs.get]
    constructor
    · rintro ⟨h1, rfl⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (Execute.sstate_eq_written.1 h1)
      rw [hw]; rfl
    · intro h
      exact ⟨Execute.sstate_of_get_some h, by rw [h]; rfl⟩
  · rw [hstate, Execute.sstate_of_get_none (hnone x hx)]
    have hcls : (σ.clsOf x).isSome = true ↔ s.Touched x := by
      rw [← and_iff_right (Conn.rfl' (s := s) (x := x)) (b := s.Touched x),
        ← hs.cls x x (hnone x hx)]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
        exact ⟨k, hk, hk⟩
      · rintro ⟨k, hk, -⟩
        rw [hk]; rfl
    rw [← hcls]
    split <;> simp_all
  · rw [hword, Exec.Mem.peek_eq]
    rcases hg : σ.get x with _ | v
    · rfl
    · exact absurd (by rw [hstate]; exact Execute.sstate_of_get_some hg) hx
  · obtain ⟨⟨k, hk, hv⟩, hyx⟩ := hr.links x y hy
    have hx : σ.get x = none := by rw [Exec.Mem.get_of_clsOf hk, hv]
    have hc := (hs.cls x y hx).1 ⟨k, hk, hyx.trans hk⟩
    exact ⟨hs.none_iff.1 hx, hc⟩
  · rcases (hs.conn_iff (hnone x hx)).1 hc with rfl | ⟨k, hk, hyk⟩
    · exact .refl
    · exact hr.conn x y k hk hyk (by rw [← Exec.Mem.get_of_clsOf hk]; exact hnone x hx)

/-- A cell in a class without a value is linked. -/
theorem MemRel.linked_of_cls {rm : Mem T} {sm : Exec.Mem} (h : MemRel rm sm) {x i : Nat}
    (hi : sm.clsOf x = some i) (hv : (sm.vals[i]?).join = none) :
    (rm.cells x).state = .linked := by
  rw [h.state, Execute.sstate_of_get_none (by rw [Exec.Mem.get_of_clsOf hi, hv]), hi]
  rfl

/-- `B` holds what `A` does on the cells `X`: values, and the components and links of cells
without a value. -/
structure Covers (A B : Abs) (X : Nat → Prop) : Prop where
  has : ∀ x v, X x → A.Has x v → B.Has x v
  conn : ∀ x y, X x → (∀ v, ¬ A.Has x v) → A.Conn x y → B.Conn x y
  touched : ∀ x, X x → (∀ v, ¬ A.Has x v) → A.Touched x → B.Touched x

/-- **Two memories that are two records' on `X`, each record holding the other's there, have the
same words and states there.** -/
theorem cell_eq_of_covers {rm rm' : Mem T} {A A' : Abs} {X : Nat → Prop} (h : RecRel rm A X)
    (h' : RecRel rm' A' X) (hc : Covers A A' X) (hc' : Covers A' A X) {x : Nat} (hx : X x) :
    (rm.cells x).word = (rm'.cells x).word ∧ (rm.cells x).state = (rm'.cells x).state := by
  by_cases hw : (rm.cells x).state = .written
  · have hA := (h.written x hx _).1 ⟨hw, rfl⟩
    obtain ⟨h1, h2⟩ := (h'.written x hx _).2 (hc.has x _ hx hA)
    exact ⟨h2.symm, hw.trans h1.symm⟩
  · have hn : ∀ v, ¬ A.Has x v := fun v hv ↦ hw ((h.written x hx v).2 hv).1
    have hn' : ∀ v, ¬ A'.Has x v := fun v hv ↦ hn v (hc'.has x v hx hv)
    have hw' : (rm'.cells x).state ≠ .written := fun e ↦ hn' _ ((h'.written x hx _).1 ⟨e, rfl⟩)
    refine ⟨(h.zero x hx hw).trans (h'.zero x hx hw').symm, ?_⟩
    have hl : (rm.cells x).state = .linked ↔ (rm'.cells x).state = .linked := by
      rw [h.linked x hx hn, h'.linked x hx hn']
      exact ⟨hc.touched x hx hn, hc'.touched x hx hn'⟩
    revert hw hw' hl
    cases (rm.cells x).state <;> cases (rm'.cells x).state <;> simp

theorem RecRel.mono {rm : Mem T} {A : Abs} {X Y : Nat → Prop} (h : RecRel rm A X)
    (hxy : ∀ x, Y x → X x) : RecRel rm A Y :=
  ⟨fun x hx ↦ h.written x (hxy x hx), fun x hx ↦ h.linked x (hxy x hx),
    fun x hx ↦ h.zero x (hxy x hx), fun x y hx ↦ h.linksIn x y (hxy x hx),
    fun x y hx ↦ h.linksOut x y (hxy x hx)⟩

theorem Covers.mono {A B : Abs} {X Y : Nat → Prop} (h : Covers A B X) (hxy : ∀ x, Y x → X x) :
    Covers A B Y :=
  ⟨fun x v hx ↦ h.has x v (hxy x hx), fun x y hx ↦ h.conn x y (hxy x hx),
    fun x hx ↦ h.touched x (hxy x hx)⟩

/-- `s` holds the link of `a` and `b`: one component, both at an end of a link, or one value at
both. -/
def Refl (s : Abs) (a b : Nat) : Prop :=
  (s.Conn a b ∧ s.Touched a ∧ s.Touched b) ∨ ∃ v, s.Has a v ∧ s.Has b v

namespace Refl

variable {s : Abs} {a b d : Nat}

theorem symm (h : Refl s a b) : Refl s b a := by
  rcases h with ⟨hc, ha, hb⟩ | ⟨v, ha, hb⟩
  · exact .inl ⟨hc.symm', hb, ha⟩
  · exact .inr ⟨v, hb, ha⟩

theorem trans (hok : s.Ok) (h : Refl s a b) (h' : Refl s b d) : Refl s a d := by
  rcases h with ⟨hc, ha, -⟩ | ⟨v, ha, hb⟩ <;> rcases h' with ⟨hc', -, hd⟩ | ⟨w, hb', hd⟩
  · exact .inl ⟨hc.trans' hc', ha, hd⟩
  · exact .inr ⟨w, hb'.of_conn hc, hd⟩
  · exact .inr ⟨v, ha, hb.of_conn hc'.symm'⟩
  · rw [hok b v w hb hb'] at ha
    exact .inr ⟨w, ha, hd⟩

theorem of_edge {t : Abs} (hst : ∀ x y, t.edge x y → s.edge x y) (h : t.edge a b) :
    Refl s a b :=
  .inl ⟨.rel _ _ (hst a b h), ⟨b, .inl (hst a b h)⟩, ⟨a, .inr (hst a b h)⟩⟩

end Refl

/-- **A record whose operations `s` holds**: where every link of `R` from the cells `G` stays in
them and `s` holds it, and every value `R` gives them `s` gives, `s` holds what `R` does there,
given `s` holds no value `R` lacks. -/
theorem covers_of_gen {R s : Abs} {G : Nat → Prop} (hok : s.Ok)
    (hiso : ∀ a b, R.edge a b → G a → G b) (hiso' : ∀ a b, R.edge a b → G b → G a)
    (hedge : ∀ a b, G a → R.edge a b → Refl s a b) (hval : ∀ a v, G a → R.val a v → s.Has a v)
    (hsub : ∀ x v, s.Has x v → R.Has x v) : Covers R s G := by
  -- A component of `R` from `G` stays in `G`, and `s` holds it.
  have hconn : ∀ x y, R.Conn x y → (G x ↔ G y) ∧ (G x → x = y ∨ Refl s x y) := by
    intro x y h
    induction h with
    | rel a b e => exact ⟨⟨hiso a b e, hiso' a b e⟩, fun ha ↦ .inr (hedge a b ha e)⟩
    | refl => exact ⟨Iff.rfl, fun _ ↦ .inl rfl⟩
    | symm a b _ ih =>
      refine ⟨ih.1.symm, fun hb ↦ ?_⟩
      rcases ih.2 (ih.1.2 hb) with e | r
      · exact .inl e.symm
      · exact .inr r.symm
    | trans a b d _ _ ih1 ih2 =>
      refine ⟨ih1.1.trans ih2.1, fun ha ↦ ?_⟩
      rcases ih1.2 ha with rfl | r1 <;> rcases ih2.2 (ih1.1.1 ha) with rfl | r2
      · exact .inl rfl
      · exact .inr r2
      · exact .inr r1
      · exact .inr (r1.trans hok r2)
  refine ⟨fun x v hx ⟨y, hc, hv⟩ ↦ ?_, fun x y hx hn hc ↦ ?_, fun x hx hn ⟨z, hz⟩ ↦ ?_⟩
  · have hy := hval y v ((hconn x y hc).1.1 hx) hv
    rcases (hconn x y hc).2 hx with rfl | ⟨hc', -, -⟩ | ⟨w, hxw, hyw⟩
    · exact hy
    · exact hy.of_conn hc'
    · rwa [hok y v w hy hyw]
  · rcases (hconn x y hc).2 hx with rfl | ⟨hc', -, -⟩ | ⟨w, hxw, -⟩
    · exact Conn.rfl'
    · exact hc'
    · exact absurd (hsub x w hxw) (hn w)
  · have hr : Refl s x z := by
      rcases hz with e | e
      · exact hedge x z hx e
      · exact (hedge z x (hiso' z x e hx) e).symm
    rcases hr with ⟨-, ht, -⟩ | ⟨w, hxw, -⟩
    · exact ht
    · exact absurd (hsub x w hxw) (hn w)

/-- **`R` holds what `s` does**, from `Sub s R`, where `R` holds the values `s` lacks nowhere on
`X` and a cell `s` links only to itself is at an end of a link of `R`. -/
theorem covers_of_sub {R s : Abs} {X : Nat → Prop} (hsub : Sub s R)
    (hback : ∀ x v, X x → R.Has x v → s.Has x v)
    (hself : ∀ x, X x → (∀ v, ¬ s.Has x v) → s.edge x x → R.Touched x) : Covers s R X := by
  -- A cell `s` gives no value has none in `R`, so `Sub` gives the component.
  have hc : ∀ x y, X x → (∀ v, ¬ s.Has x v) → s.Conn x y → x ≠ y → R.Conn x y := by
    intro x y hx hn h hne
    rcases conn_eq_or h with e | ⟨ht, -⟩
    · exact absurd e hne
    rcases hsub.2 x y h ht with h' | ⟨w, hxw, -⟩
    · exact h'
    · exact absurd (hback x w hx hxw) (hn w)
  refine ⟨fun x v _ h ↦ hsub.1 x v h, fun x y hx hn h ↦ ?_, fun x hx hn ⟨z, hz⟩ ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; exact Conn.rfl'
    · exact hc x y hx hn h hxy
  · by_cases hxz : x = z
    · subst hxz
      exact hself x hx hn (hz.elim id id)
    · have h1 : s.Conn x z := hz.elim (fun e ↦ .rel _ _ e) fun e ↦ (Conn.symm' (.rel _ _ e))
      rcases conn_eq_or (hc x z hx hn h1 hxz) with e | ⟨ht, -⟩
      · exact absurd e hxz
      · exact ht

/-! ## The merge's record -/

theorem eventOps_append (evs evs' : List Event) :
    eventOps (evs ++ evs') = eventOps evs ++ eventOps evs' := List.filterMap_append

/-- **The merge's record after its events** is its record before them with their operations. -/
theorem MergeView.record_eq {E : List Event} {own : Nat → Bool} {ownEnd : Nat → Cell}
    {ownLinks : Nat → List Nat} {held : Nat × Nat} (V : MergeView E own ownEnd ownLinks held) :
    ∀ evs, evs <+: E → V.record evs = (V.record []).addAll (eventOps evs) := by
  intro evs
  induction evs using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton evs e ih =>
    intro he
    rw [V.step evs e he, ih (List.IsPrefix.trans (List.prefix_append _ _) he), eventOps_append,
      addAll, addAll, List.foldl_append]
    cases h : e.op? <;> simp [eventOps, h]

theorem addAll_edge (A : Abs) : ∀ (ops : List MemOp) (x y : Nat),
    (A.addAll ops).edge x y ↔ A.edge x y ∨ MemOp.link x y ∈ ops ∨ MemOp.link y x ∈ ops
  | [], x, y => by simp [addAll]
  | o :: ops, x, y => by
    rw [show A.addAll (o :: ops) = (A.add o).addAll ops from rfl, addAll_edge (A.add o) ops]
    cases o with
    | put c v => simp [add]
    | link a b =>
      simp only [add, List.mem_cons, MemOp.link.injEq]
      constructor
      · rintro ((h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h | h) <;> tauto
      · rintro (h | (⟨rfl, rfl⟩ | h) | (⟨rfl, rfl⟩ | h)) <;> tauto

theorem addAll_val (A : Abs) : ∀ (ops : List MemOp) (x : Nat) (v : E),
    (A.addAll ops).val x v ↔ A.val x v ∨ MemOp.put x v ∈ ops
  | [], x, v => by simp [addAll]
  | o :: ops, x, v => by
    rw [show A.addAll (o :: ops) = (A.add o).addAll ops from rfl, addAll_val (A.add o) ops]
    cases o with
    | put c w =>
      simp only [add, List.mem_cons, MemOp.put.injEq]
      constructor
      · rintro ((h | ⟨rfl, rfl⟩) | h) <;> tauto
      · rintro (h | ⟨rfl, rfl⟩ | h) <;> tauto
    | link a b => simp [add]

theorem mem_eventOps {evs : List Event} {o : MemOp} :
    o ∈ eventOps evs ↔ ∃ e ∈ evs, e.op? = some o := List.mem_filterMap

/-! ## The merge's memory, cell by cell -/

theorem countKeep_mergeMem0 (m : Mem T) (seg : Segment) : CountKeep m (mergeMem0 m seg) := by
  have h : CountKeep m (mergeUsed m seg) := by
    unfold mergeUsed; split
    · exact CountKeep.ensure m _
    · exact CountKeep.refl m
  exact ⟨h.count, h.counts, h.g, h.pages⟩

theorem mergeMem0_reads (m : Mem T) (seg : Segment) :
    (mergeMem0 m seg).unwrittenReads = m.unwrittenReads := by
  show (mergeUsed m seg).unwrittenReads = _
  unfold mergeUsed; split
  · exact Execute.Mem.reads_ensure _
  · rfl

theorem memCell_count (m : Mem T) (k : Nat) :
    (memCell m k).count = if k < m.used then (m.cells k).count else 0 := by
  unfold memCell Mem.covered; split <;> rfl

theorem putCountN_mergeOverlay {m : Mem T} {seg : Segment} {skip : Nat → Bool} {k : Nat}
    {o : Over} (ho : seg.overlay k = some o) (hs : skip k = false) :
    putCountN skip (mergeOverlay m seg skip) k = if o.cell.count ≠ o.init then
      some (o.cell.count + ((memCell m k).count - o.init)) else none := by
  unfold putCountN mergeOverlay
  simp only [ho, hs, Option.map_some, Bool.false_eq_true, ↓reduceIte, and_true]

theorem putCountN_none {m : Mem T} {seg : Segment} {skip : Nat → Bool} {k : Nat}
    (h : seg.overlay k = none ∨ skip k = true) :
    putCountN skip (mergeOverlay m seg skip) k = none := by
  unfold putCountN mergeOverlay
  rcases h with h | h
  · simp only [h, Option.map_none]
  · rcases ho : seg.overlay k with _ | o
    · simp only [Option.map_none]
    · simp only [Option.map_some, h, ↓reduceIte, Bool.true_eq_false, and_false]

theorem foldl_max_start (f : Nat → Nat) : ∀ (l : List Nat) (a : Nat),
    l.foldl (fun x k ↦ max x (f k)) a = max a (l.foldl (fun x k ↦ max x (f k)) 0)
  | [], a => by simp
  | k :: l, a => by
    simp only [List.foldl_cons]
    rw [foldl_max_start f l (max a (f k)), foldl_max_start f l (max 0 (f k))]
    omega

theorem foldl_max_congr (B : Nat) (f f' : Nat → Nat) : ∀ (l : List Nat),
    (∀ k ∈ l, max B (f k) = max B (f' k)) →
      max B (l.foldl (fun x k ↦ max x (f k)) 0) = max B (l.foldl (fun x k ↦ max x (f' k)) 0)
  | [], _ => rfl
  | k :: l, h => by
    simp only [List.foldl_cons]
    rw [foldl_max_start f l, foldl_max_start f' l]
    have := foldl_max_congr B f f' l fun j hj ↦ h j (List.mem_cons_of_mem _ hj)
    have := h k List.mem_cons_self
    omega

theorem pcCell_word (skip : Nat → Bool) (ov : Nat → Option Over) (x : Cell) (k : Nat) :
    (pcCell skip ov x k).word = x.word := by
  unfold pcCell; split <;> rfl

theorem pcCell_state (skip : Nat → Bool) (ov : Nat → Option Over) (x : Cell) (k : Nat) :
    (pcCell skip ov x k).state = x.state := by
  unfold pcCell; split <;> rfl

theorem pcCell_count (skip : Nat → Bool) (ov : Nat → Option Over) (x : Cell) (k : Nat) :
    (pcCell skip ov x k).count = (putCountN skip ov k).getD x.count := by
  unfold pcCell; split <;> rename_i h <;> rw [h] <;> rfl

theorem cell_ext {a b : Cell} (h1 : a.word = b.word) (h2 : a.count = b.count)
    (h3 : a.state = b.state) : a = b := by
  cases a; cases b; simp_all

theorem run_ext {r r' : Run} (h1 : r.pc = r'.pc) (h2 : r.fp = r'.fp)
    (h3 : r.nextFree = r'.nextFree) (h4 : r.steps = r'.steps) (h5 : r.streams = r'.streams)
    (h6 : r.bytecodeCount = r'.bytecodeCount) : r = r' := by
  cases r; cases r'; simp_all

theorem isWritten_cell {m : Mem T} {k : Nat} (h : m.isWritten k = true) :
    (m.cells k).state = .written ∧ m.word k = (m.cells k).word := by
  unfold Mem.isWritten Mem.covered at h
  unfold Mem.word Mem.covered
  split at h
  · simp only [beq_iff_eq] at h
    rename_i x hk
    split_ifs at hk
    cases hk
    exact ⟨h, rfl⟩
  · cases h

/-- **The merge's streams are the segment's**: same entries as the serial run's, and the cursors
the segment ended at. -/
theorem mergeRun_streams {run r : Run} {stop : Start}
    (he : r.streams.map (·.entries) = run.streams.map (·.entries))
    (hs : (r.streams.map (·.next)).toList = stop.cursors) :
    (mergeRun run r stop).streams = r.streams := by
  have hsz : r.streams.size = run.streams.size := by
    simpa using congrArg Array.size he
  apply Array.ext
  · simp [mergeRun, hsz]
  · intro i h1 h2
    simp only [mergeRun, Array.getElem_mapIdx]
    have hc : stop.cursors[i]? = some r.streams[i].next := by
      rw [← hs]; simp [h2]
    rw [hc]
    have hent : run.streams[i].entries = r.streams[i].entries := by
      have := congrArg (·[i]?) he
      simp only [Array.getElem?_map] at this
      rw [Array.getElem?_eq_getElem h2, Array.getElem?_eq_getElem (hsz ▸ h2)] at this
      simpa using this.symm
    cases hr : r.streams[i]
    simp only [hr] at hent ⊢
    rw [← hent]

/-! ## The step -/

variable [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]

/-- The cell segment `c + 1` predicts at `k`, of those starting at iteration `b`. -/
def predCell (p : Prediction Arg) (b k : Nat) : Cell :=
  (((predArgs p b).find? (·.1 == k)).map (·.2)).getD .unwritten

theorem predCell_count_le {p : Prediction Arg} {b k n : Nat}
    (h : ∀ x ∈ predArgs p b, x.2.count ≤ n) : (predCell p b k).count ≤ n := by
  unfold predCell
  generalize hf : List.find? _ (predArgs p b) = f
  rcases f with _ | x
  · exact Nat.zero_le _
  · exact h x (List.mem_of_find?_eq_some hf)

omit [SharedGPowTable T] in
/-- **E3: the merge's invariant at segment `c + 1`.** Segment `c` ran from `segInit si` to
`(si', g)`; the serial run went through its iterations from `t` to `t'` in lockstep with it
(`SegSim` at the walk's end, `segWalk_sim`); the merge of `g` into `m` succeeded with `m'`. Then
`m'` is `MergeRel`-related to `t'` at segment `c + 1`.

The hypotheses past the walk and the merge are facts the assembly proves from `SegSim`, the
merge's view (E2) and the prediction:
- `hspec`: the serial memory's record `s` at the walk's end holds the merge's record `R`'s
  operations on the cells outside the later segments (`t`'s links and values, the own links, the
  events), and `Sub s R`;
- `hR0e`, `hR0v`, `hE2`: the merge's record starts from `mergeMem0'` (E2), and the replay's
  result is `R`'s outside the later segments (`RecRel`) and leaves the later segments alone;
  `hm1Linked`: a linked cell of the replay's result has a link;
- the frame of the cells: which cells events and the overlay reach (`E3Links.lean`), own and held
  cells (a held cell enters the agreement only where predicted written), the dispatch start's
  later cells not linked (so no link of `t` or `m` reaches them, from `MemRel` on `t`). -/
theorem mergeRel_of_merge {p : Prediction Arg} {bs : List Nat} {gs : List SegOut} {c : Nat}
    {s0 s' m t si si' t' m' : WalkState T} {g : SegOut} {last : Bool} {ctx : SegCtx T}
    -- the invariant at segment `c`
    (hrel : MergeRel p bs gs c s0 s' m t) (htc : t.1.Clean) {σt : Exec.Mem}
    (hσt : MemRel t.1 σt) (hclen : c + 1 < bs.length)
    (hgc : gs[c]? = some g)
    -- segment `c`'s run (`runSegs_get`)
    (hoff : MemOff (Later p bs (c + 1)) si'.1 s'.1)
    (hkeep : SegKeeps (segInit si p bs c) (si', g))
    -- the serial run through it (`segWalk_sim`)
    (hct : ctx.t = t.1)
    (hcheld : ctx.held = if last then (0, 0) else g.2.1.next)
    (hsim : SegSim ctx t'.1 (toSegMem (si', g)))
    (hrun : t'.2.1 = g.1.shift t.2.1.steps t.2.1.bytecodeCount) (hks : t'.2.2 = t.2.2 ++ g.2.2)
    (hpc : g.1.pc = p.pc) (htpc : t.2.1.pc = p.pc)
    (hentries : g.1.streams.map (·.entries) = t.2.1.streams.map (·.entries))
    (hspec : ∃ σ s, MemRel t'.1 σ ∧ Models σ s ∧ Sub s (ctx.view.record ctx.E) ∧
      (∀ x, ¬ Later p bs (c + 1) x → (∀ v, ¬ s.Has x v) → s.edge x x →
        (ctx.view.record ctx.E).Touched x) ∧
      (∀ a b, b ∈ t.1.links a → Refl s a b) ∧
      (∀ k, (t.1.cells k).state = .written → s.Has k (t.1.cells k).word) ∧
      (∀ k j, g.2.1.ownIn k = true → g.2.1.ownIn j = true → j ∈ g.2.1.links k → Refl s k j) ∧
      (∀ c v, Event.put c v ∈ ctx.E → s.Has c v) ∧
      (∀ a b, Event.link a b ∈ ctx.E → Refl s a b))
    (htLinked0 : ∀ x, (t.1.cells x).state = .linked → ∃ z, z ∈ t.1.links x)
    (htLinked : ∀ x, (t'.1.cells x).state = .linked → ∃ z, z ∈ t'.1.links x)
    -- the merge (E2)
    (hm : segMerge m g p (bs.getD (c + 1) 0) last = some m')
    (hR0e : ∀ a b, (ctx.view.record []).edge a b ↔ b ∈ (mergeMem0' m.1 g.2.1).links a)
    (hR0v : ∀ a v, (ctx.view.record []).val a v →
      (m.1.cells a).state = .written ∧ (m.1.cells a).word = v)
    (hE2 : ∀ m1, g.2.1.events.toList.foldlM (replay (mergeSkip g.2.1 last))
        (mergeMem0 m.1 g.2.1) = some m1 →
      RecRel m1 (ctx.view.record ctx.E) (fun k ↦ ¬ Later p bs (c + 1) k) ∧
      (∀ k, Later p bs (c + 1) k → m1.cells k = m.1.cells k) ∧
      (∀ x y, y ∈ m1.links x → ¬ Later p bs (c + 1) x) ∧ m1.used = max m.1.used g.2.1.used)
    (hpred : ∀ x ∈ predArgs p (bs.getD (c + 1) 0), x.2.count ≤ m.1.counts)
    -- the frame: own, held and later cells
    (hargsOwn : ∀ k, SegCells p bs c k → ownIn (segOwn p bs c) k = true)
    (hownL : ∀ k, ownIn (segOwn p bs c) k = true → ¬ Later p bs (c + 1) k)
    (hheldL : ∀ k, mergeSkip g.2.1 last k = true → Later p bs (c + 1) k)
    (hheldS : ∀ k, mergeSkip g.2.1 last k = true → SegCells p bs (c + 1) k)
    (hSegL : c + 1 + 1 < bs.length → ∀ k, SegCells p bs (c + 1) k → Later p bs (c + 1) k)
    (hpredLinked : ∀ k, (predCell p (bs.getD (c + 1) 0) k).state ≠ .linked)
    (hheldM : ∀ k, mergeSkip g.2.1 last k = true →
      (predCell p (bs.getD (c + 1) 0) k).state = .written → (m.1.cells k).state = .written →
      (m.1.cells k).word = (predCell p (bs.getD (c + 1) 0) k).word)
    (hheldInit : ∀ k o, mergeSkip g.2.1 last k = true → g.2.1.overlay k = some o → o.init = 0)
    (hlinkG : ∀ a b, Event.link a b ∈ ctx.E →
      (¬ Later p bs (c + 1) a ∨ (mergeSkip g.2.1 last a = true ∧
        (predCell p (bs.getD (c + 1) 0) a).state = .written)) ∧
      (¬ Later p bs (c + 1) b ∨ (mergeSkip g.2.1 last b = true ∧
        (predCell p (bs.getD (c + 1) 0) b).state = .written)))
    (hovG : ∀ k o, g.2.1.overlay k = some o →
      ¬ Later p bs (c + 1) k ∨ mergeSkip g.2.1 last k = true)
    (hs0L : ∀ k, Later p bs (c + 1) k → ¬ SegCells p bs c k → (s0.1.cells k).state ≠ .linked)
    (hs0H : ∀ k, mergeSkip g.2.1 last k = true →
      (s0.1.cells k).state = .unwritten ∧ (s0.1.cells k).count = 0)
    (hinit : c + 1 + 1 < bs.length → ∀ k, SegCells p bs (c + 1) k →
      (segInit s0 p bs (c + 1)).1.1.cells k =
      if mergeSkip g.2.1 last k = true then predCell p (bs.getD (c + 1) 0) k else s0.1.cells k)
    (hm1Linked : ∀ m1, g.2.1.events.toList.foldlM (replay (mergeSkip g.2.1 last))
        (mergeMem0 m.1 g.2.1) = some m1 →
      ∀ x, ¬ Later p bs (c + 1) x → (m1.cells x).state = .linked → ∃ z, z ∈ m1.links x) :
    MergeRel p bs gs (c + 1) s0 s' m' t' := by
  obtain ⟨m1, hrep, -, hstart, -, hnext, hle, rfl⟩ := segMerge_some hm
  obtain ⟨hrec1, hm1L, hm1links, hm1used⟩ := hE2 m1 hrep
  obtain ⟨σ, s, hσ, hs, hsub, hself, htl, htw, hol, hput, hlink⟩ := hspec
  have hrect : RecRel t'.1 s fun _ ↦ True := recRel_of_models hσ hs
  set L := Later p bs (c + 1) with hL
  set H := fun k ↦ mergeSkip g.2.1 last k = true with hH
  set R := ctx.view.record ctx.E with hR
  set y := toSegMem (si', g) with hy
  -- The segment's own cells are segment `c`'s.
  have hyown : ∀ k, y.own k = ownIn (segOwn p bs c) k := by
    intro k
    show ownIn g.2.1.own k = _
    rw [hkeep.1]; rfl
  have hgown : ∀ k, g.2.1.ownIn k = ownIn (segOwn p bs c) k := hyown
  have hlater : ∀ k, L k → Later p bs c k := fun k ⟨j, hj, hj', hk⟩ ↦ ⟨j, by omega, hj', hk⟩
  -- A cell of segment `c` is its own, so not a later one; a cell out of the later segments and
  -- not segment `c`'s is out of `c`'s and later.
  have hnotc : ∀ k, ¬ L k → ownIn (segOwn p bs c) k = false → ¬ Later p bs c k := by
    rintro k hk ho ⟨j, hj, hj', hkj⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [hargsOwn k hkj] at ho; cases ho
    · exact hk ⟨j, hj, hj', hkj⟩
  -- No link of `t` or `m` touches a later cell: those are the dispatch start's in `t`, not
  -- linked, and a link joins linked cells.
  have hLc : ∀ k, L k → ¬ SegCells p bs c k := fun k hk h ↦ hownL k (hargsOwn k h) hk
  have htNL : ∀ k, L k → (t.1.cells k).state ≠ .linked := fun k hk ↦ by
    rw [hrel.cellsAfter k hk (hLc k hk)]; exact hs0L k hk (hLc k hk)
  have htLinks : ∀ a b, b ∈ t.1.links a → ¬ L a ∧ ¬ L b := by
    intro a b h
    obtain ⟨⟨i, hi, hv⟩, hba⟩ := hσt.links a b h
    exact ⟨fun ha ↦ htNL a ha (MemRel.linked_of_cls hσt hi hv),
      fun hb ↦ htNL b hb (MemRel.linked_of_cls hσt (hba.trans hi) hv)⟩
  have hmLinks : ∀ a b, b ∈ m.1.links a → ¬ L a ∧ ¬ L b := by
    intro a b h
    by_cases hab : a = b
    · subst hab
      have := hrel.linksSelf a h
      exact ⟨fun ha ↦ htNL a ha this, fun ha ↦ htNL a ha this⟩
    · have ht := hrel.linksIn a b h hab
      clear h hab
      induction ht with
      | single h => exact htLinks _ _ h
      | tail _ h ih => exact ⟨ih.1, (htLinks _ _ h).2⟩
  -- **The merge's record and the serial one agree outside the later segments.**
  have hRe : R = (ctx.view.record []).addAll (eventOps ctx.E) :=
    ctx.view.record_eq ctx.E (List.prefix_refl _)
  have hlinkOp : ∀ a b, MemOp.link a b ∈ eventOps ctx.E → Event.link a b ∈ ctx.E := by
    intro a b h
    obtain ⟨e, he, ho⟩ := mem_eventOps.1 h
    cases e <;> simp_all [Event.op?]
  have hputOp : ∀ a v, MemOp.put a v ∈ eventOps ctx.E → Event.put a v ∈ ctx.E := by
    intro a v h
    obtain ⟨e, he, ho⟩ := mem_eventOps.1 h
    cases e <;> simp_all [Event.op?]
  -- The links of the merge's start: `m`'s, and the own cells' to own cells.
  have hm0links : ∀ a b, b ∈ (mergeMem0' m.1 g.2.1).links a →
      b ∈ m.1.links a ∨ (g.2.1.ownIn a = true ∧ g.2.1.ownIn b = true ∧ b ∈ g.2.1.links a) := by
    intro a b h
    have hu : (mergeUsed m.1 g.2.1).links = m.1.links := by
      unfold mergeUsed; split <;> simp
    simp only [mergeMem0', hu] at h
    split at h
    · rcases List.mem_append.1 h with h | h
      · exact .inl h
      · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
        exact .inr ⟨by assumption, h2, h1⟩
    · exact .inl h
  have hm0L : ∀ a b, b ∈ (mergeMem0' m.1 g.2.1).links a → ¬ L a ∧ ¬ L b := by
    intro a b h
    rcases hm0links a b h with h | ⟨ha, hb, -⟩
    · exact hmLinks a b h
    · exact ⟨hownL a (hgown a ▸ ha), hownL b (hgown b ▸ hb)⟩
  have hREdge : ∀ a b, R.edge a b → b ∈ (mergeMem0' m.1 g.2.1).links a ∨
      Event.link a b ∈ ctx.E ∨ Event.link b a ∈ ctx.E := by
    intro a b h
    rw [hRe, addAll_edge, hR0e] at h
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (hlinkOp a b h))
    · exact .inr (.inr (hlinkOp b a h))
  have hHlast : ∀ k, H k → last = false := by
    intro k hk
    cases hl : last
    · rfl
    · simp only [hH, mergeSkip, hl, ↓reduceIte, inRange] at hk
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hk
      omega
  have hHpred : ∀ k, H k → ((g.2.1.overlay k).map (·.cell)).getD .unwritten =
      predCell p (bs.getD (c + 1) 0) k := by
    intro k hk
    refine hnext (hHlast k hk) k ?_
    have hk' : inRange g.2.1.next k = true := by
      simpa [hH, mergeSkip, hHlast k hk] using hk
    simp only [inRange, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hk'
    simp only [cellRange, List.mem_range']
    exact ⟨k - g.2.1.next.1, by omega, by omega⟩
  set P := fun k ↦ (predCell p (bs.getD (c + 1) 0) k).state = .written with hP
  have hiso : ∀ a b, R.edge a b → (¬ L a ∨ (H a ∧ P a)) ∧ (¬ L b ∨ (H b ∧ P b)) := by
    intro a b h
    rcases hREdge a b h with h | h | h
    · exact ⟨.inl (hm0L a b h).1, .inl (hm0L a b h).2⟩
    · exact hlinkG a b h
    · exact (hlinkG b a h).symm
  have hok := hs.ok
  -- Every link of `R` from those cells is one `s` holds.
  have htrans : ∀ a b, Relation.TransGen (fun a b ↦ b ∈ t.1.links a) a b → Refl s a b := by
    intro a b h
    induction h with
    | single h => exact htl _ _ h
    | tail _ h ih => exact ih.trans hok (htl _ _ h)
  have hedge : ∀ a b, (¬ L a ∨ (H a ∧ P a)) → R.edge a b → Refl s a b := by
    intro a b _ h
    rcases hREdge a b h with h | h | h
    · rcases hm0links a b h with h | ⟨ha, hb, h⟩
      · by_cases hab : a = b
        · subst hab
          obtain ⟨z, hz⟩ := htLinked0 a (hrel.linksSelf a h)
          rcases htl a z hz with ⟨-, ha, -⟩ | ⟨v, ha, -⟩
          · exact .inl ⟨Conn.rfl', ha, ha⟩
          · exact .inr ⟨v, ha, ha⟩
        · exact htrans a b (hrel.linksIn a b h hab)
      · exact hol a b ha hb h
    · exact hlink a b h
    · exact (hlink b a h).symm
  have hval : ∀ a v, (¬ L a ∨ (H a ∧ P a)) → R.val a v → s.Has a v := by
    intro a v ha h
    rw [hRe, addAll_val] at h
    rcases h.imp_left (hR0v a v) with ⟨hw, rfl⟩ | h
    · by_cases hc : Later p bs c a
      · rcases ha with ha | ha
        · -- one of segment `c`'s own cells, as it ended
          have ho : ownIn (segOwn p bs c) a = true := by
            by_contra ho
            exact hnotc a ha (Bool.eq_false_iff.2 ho) hc
          have hma : m.1.cells a = y.mem.cells a :=
            (hrel.cellsLater a hc).trans (hoff.1 a ha)
          rw [hma] at hw ⊢
          obtain ⟨h1, h2⟩ := hsim.ownEq a (by rw [hyown]; exact ho) (by rw [hw]; nofun)
          exact (hrect.written a trivial _).1 ⟨h2.trans hw, h1⟩
        · -- a held cell predicted written: the segment wrote it so, and so did the serial run
          obtain ⟨hH', hP'⟩ := ha
          have hP2 : (predCell p (bs.getD (c + 1) 0) a).state = .written := hP'
          rw [hheldM a hH' hP2 hw]
          have hp := hHpred a hH'
          rcases ho : g.2.1.overlay a with _ | o
          · rw [ho] at hp
            rw [← hp] at hP2
            cases hP2
          · rw [ho] at hp
            have hpe : o.cell = predCell p (bs.getD (c + 1) 0) a := hp
            have hyo : y.own a = false := by
              rw [hyown]; exact Bool.eq_false_iff.2 fun h ↦ hownL a h (hheldL a hH')
            have hw' := hsim.overWritten a o hyo ho (by rw [hpe]; exact hP2)
            obtain ⟨h1, h2⟩ := isWritten_cell hw'.1
            rw [← hpe]
            exact (hrect.written a trivial _).1 ⟨h1, h2.symm.trans hw'.2⟩
      · rw [hrel.cellsOut a hc] at hw ⊢
        exact htw a hw
    · exact hput a v (hputOp a v h)
  have hcovRs : Covers R s (fun k ↦ ¬ L k ∨ (H k ∧ P k)) :=
    covers_of_gen hok (fun a b h _ ↦ (hiso a b h).2) (fun a b h _ ↦ (hiso a b h).1) hedge hval
      hsub.1
  have hcovR : Covers R s (fun k ↦ ¬ L k) := hcovRs.mono fun _ h ↦ .inl h
  have hcovS : Covers s R (fun k ↦ ¬ L k) :=
    covers_of_sub hsub (fun x v hx ↦ hcovR.has x v hx) hself
  have hcell : ∀ x, ¬ L x → (m1.cells x).word = (t'.1.cells x).word ∧
      (m1.cells x).state = (t'.1.cells x).state :=
    fun x hx ↦ cell_eq_of_covers hrec1 (hrect.mono fun _ _ ↦ trivial) hcovR hcovS hx
  -- **The counts made serial.**
  have hk1 : CountKeep m.1 m1 :=
    (countKeep_mergeMem0 m.1 g.2.1).trans (CountKeep.replayAll hrep)
  set skip := mergeSkip g.2.1 last with hskip
  set ov := mergeOverlay m.1 g.2.1 skip with hov
  set keys := g.2.1.overlayKeys with hkeys
  have hcells' : ∀ k, (mergeMemOut m.1 m1 g.2.1 skip).cells k =
      if k ∈ keys then pcCell skip ov (m1.cells k) k else m1.cells k :=
    foldl_putCount_cells skip ov keys m1
  have hchg : ∀ k ∈ keys, (putCountN skip ov k).isSome → k < m1.used := by
    intro k _ hk
    rcases ho : g.2.1.overlay k with _ | o
    · rw [putCountN_none (.inl ho)] at hk; cases hk
    · by_cases hs : skip k = true
      · rw [putCountN_none (.inr hs)] at hk; cases hk
      · rw [putCountN_mergeOverlay ho (Bool.eq_false_iff.2 hs)] at hk
        split at hk
        · rename_i hne
          rw [hm1used]
          exact lt_of_lt_of_le (hsim.overUsed k o ho hne) (le_max_right _ _)
        · cases hk
  obtain ⟨hm2used, hm2pages⟩ := foldl_putCount_used skip ov keys m1 hchg
  have hm'used : (mergeMemOut m.1 m1 g.2.1 skip).used = t'.1.used := by
    show (keys.foldl (putCount skip ov) m1).used = _
    rw [hm2used, hm1used, hsim.used, hrel.used, hct]; rfl
  have hown : ∀ k, ownIn (segOwn p bs c) k = true → Later p bs c k :=
    fun k ho ↦ ⟨c, le_rfl, hclen, .inl ho⟩
  have hskipL : ∀ k, ¬ L k → skip k = false := fun k hk ↦
    Bool.eq_false_iff.2 fun h ↦ hk (hheldL k h)
  -- An overlay cell's count against memory's, out of the later segments.
  have hmemCell : ∀ k, ¬ Later p bs c k → (memCell m.1 k).count = (t.1.cells k).count := by
    intro k hk
    rw [memCell_count]
    split
    · rw [hrel.cellsOut k hk]
    · rw [htc k (by rw [← hrel.used]; omega)]; rfl
  have hcount : ∀ k, ¬ L k →
      ((mergeMemOut m.1 m1 g.2.1 skip).cells k).count = (t'.1.cells k).count := by
    intro k hk
    rw [hcells']
    by_cases ho : ownIn (segOwn p bs c) k = true
    · have hon : g.2.1.overlay k = none := by
        rcases h : g.2.1.overlay k with _ | o
        · rfl
        · have := hsim.overOwn k o h
          rw [hyown, ho] at this; cases this
      have hpn : putCountN skip ov k = none := putCountN_none (.inl hon)
      have hc : (if k ∈ keys then pcCell skip ov (m1.cells k) k else m1.cells k).count =
          (m1.cells k).count := by
        split
        · unfold pcCell; rw [hpn]
        · rfl
      rw [hc, hk1.count, hrel.cellsLater k (hown k ho), hoff.1 k hk,
        hsim.ownCount k (by rw [hyown]; exact ho)]
      rfl
    · have hnc := hnotc k hk (Bool.eq_false_iff.2 ho)
      have hyo : y.own k = false := by rw [hyown]; exact Bool.eq_false_iff.2 ho
      rcases hok : g.2.1.overlay k with _ | o
      · have hpn : putCountN skip ov k = none := putCountN_none (.inl hok)
        have hc : (if k ∈ keys then pcCell skip ov (m1.cells k) k else m1.cells k).count =
            (m1.cells k).count := by
          split
          · unfold pcCell; rw [hpn]
          · rfl
        rw [hc, hk1.count, hrel.cellsOut k hnc, hsim.freshCount k hyo hok, hct]
      · have hkk : k ∈ keys := hsim.overKeys k o hok
        have hoc := hsim.overCount k o hyo hok
        rw [hct] at hoc
        have hle' := hle k hkk (hskipL k hk) o hok
        rw [hmemCell k hnc] at hle'
        rw [ite_eq_left hkk, pcCell_count, putCountN_mergeOverlay hok (hskipL k hk),
          hmemCell k hnc, hk1.count, hrel.cellsOut k hnc]
        split
        · rw [Option.getD_some]; omega
        · rw [Option.getD_none]; omega
  have hm'links : (mergeMemOut m.1 m1 g.2.1 skip).links = m1.links :=
    foldl_putCount_links skip ov keys m1
  have hnoS : ∀ x, ¬ L x → (∀ v, ¬ R.Has x v) → ∀ v, ¬ s.Has x v :=
    fun x hx h v hv ↦ h v (hcovS.has x v hx hv)
  have hnoR : ∀ x, ¬ L x → (∀ v, ¬ s.Has x v) → ∀ v, ¬ R.Has x v :=
    fun x hx h v hv ↦ h v (hcovR.has x v hx hv)
  -- A later cell is not segment `c`'s, so the serial run did not touch it (but in the held
  -- frame): `t`'s there, which is the dispatch start's.
  have hLown : ∀ k, L k → y.own k = false := fun k hk ↦ by
    rw [hyown]; exact Bool.eq_false_iff.2 fun ho ↦ hownL k ho hk
  have hut : ∀ k, L k → g.2.1.overlay k = none → t'.1.cells k = s0.1.cells k := by
    intro k hk ho
    have htk := hrel.cellsAfter k hk (hLc k hk)
    rw [← htk]
    rcases hst : (t.1.cells k).state with _ | _ | _
    · -- unwritten and unlinked in `t`: untouched serially
      rw [← hct]
      refine hsim.untouched k (hLown k hk) ho (by rw [hct]; exact hst) ?_ ?_
      · rw [hct]
        rcases h : t.1.links k with _ | ⟨b, l⟩
        · rfl
        · exact absurd hk (htLinks k b (by rw [h]; exact List.mem_cons_self)).1
      · intro j hj
        rw [hct] at hj
        exact (htLinks j k hj).2 hk
    · exact absurd (htk ▸ hst) (hs0L k hk (hLc k hk))
    · -- written in `t`: kept serially, its count untouched
      obtain ⟨h1, h2⟩ := (hrect.written k trivial _).2 (htw k hst)
      refine cell_ext h2 ?_ (h1.trans hst.symm)
      rw [hsim.freshCount k (hLown k hk) ho, hct]
  have hHcount : ∀ k o, H k → g.2.1.overlay k = some o →
      (t.1.cells k).count = 0 ∧ o.init = 0 ∧ o.cell = predCell p (bs.getD (c + 1) 0) k := by
    intro k o hk ho
    have hkL := hheldL k hk
    refine ⟨?_, hheldInit k o hk ho, ?_⟩
    · rw [hrel.cellsAfter k hkL (hLc k hkL)]; exact (hs0H k hk).2
    · have := hHpred k hk; rw [ho] at this; exact this
  -- No serial link leaves a later cell: one the segment did not touch is `t`'s, not linked; a
  -- held one it touched is its predicted cell, written, or unwritten with no link to it.
  have htLinks' : ∀ a b, b ∈ t'.1.links a → ¬ L a := by
    intro a b hb ha
    obtain ⟨hnv, hc, ht⟩ := hrect.linksIn a b trivial hb
    have hlk : (t'.1.cells a).state = .linked := (hrect.linked a trivial hnv).2 ht
    rcases ho : g.2.1.overlay a with _ | o
    · rw [hut a ha ho] at hlk
      exact hs0L a ha (hLc a ha) hlk
    · have hH' : H a := (hovG a o ho).resolve_left (not_not.2 ha)
      have hyo := hLown a ha
      have hpe := (hHcount a o hH' ho).2.2
      have hview : y.view a = o.cell := by
        simp only [SegMem.view, hyo, Bool.false_eq_true, ↓reduceIte]
        show ((g.2.1.overlay a).map (·.cell)).getD _ = _
        rw [ho]; rfl
      have hHc : inRange ctx.held a = true := by rw [hcheld]; exact hH'
      rcases hst : o.cell.state with _ | _ | _
      · have hvu : (y.view a).state = .unwritten := by rw [hview, hst]
        have hnvb : ∀ v, ¬ s.Has b v := fun v hv ↦ hnv v (hv.of_conn hc)
        rcases Relation.ReflTransGen.cases_tail (hrect.linksOut b a trivial hnvb hc.symm')
          with e | ⟨w, -, hw⟩
        · exact hsim.heldLinks a a hHc hyo hvu (e ▸ hb)
        · exact hsim.heldLinks a w hHc hyo hvu hw
      · exact hpredLinked a (hpe ▸ hst)
      · have := (isWritten_cell (hsim.overWritten a o hyo ho hst).1).1
        rw [this] at hlk; cases hlk
  have hpredc : ∀ k, (predCell p (bs.getD (c + 1) 0) k).count ≤ m.1.counts := by
    exact fun k ↦ predCell_count_le hpred
  -- The run at the stop.
  have hstreams : (mergeRun m.2.1 g.1 (p.start (bs.getD (c + 1) 0))).streams = g.1.streams := by
    refine mergeRun_streams ?_ (congrArg Start.cursors hstart)
    rw [hentries, hrel.run]
  have htake : gs.take (c + 1) = gs.take c ++ [g] := by
    rw [List.take_add_one, hgc]; rfl
  refine
    { cellsOut := fun k hk ↦ ?_
      cellsLater := fun k hk ↦ ?_
      cellsNow := fun hlen k hk ↦ ?_
      cellsAfter := fun k hk hk' ↦ ?_
      used := hm'used
      counts := ?_
      reads := ?_
      linksIn := fun x z hz hxz ↦ ?_
      linksSelf := fun x hx ↦ ?_
      linksSelfOut := fun x hx ↦ ?_
      linksOut := fun x z hz ↦ ?_
      pages := fun _ ↦ ?_
      g := ?_
      run := ?_
      ks := ?_
      atStart := ?_ }
  · -- cellsOut
    refine cell_ext ?_ (hcount k hk) ?_
    · rw [hcells', ← (hcell k hk).1]
      split
      · exact pcCell_word _ _ _ _
      · rfl
    · rw [hcells', ← (hcell k hk).2]
      split
      · exact pcCell_state _ _ _ _
      · rfl
  · -- cellsLater
    rw [hcells']
    have hpn : putCountN skip ov k = none := by
      rcases ho : g.2.1.overlay k with _ | o
      · exact putCountN_none (.inl ho)
      · exact putCountN_none (.inr ((hovG k o ho).resolve_left (not_not.2 hk)))
    have : (if k ∈ keys then pcCell skip ov (m1.cells k) k else m1.cells k) = m1.cells k := by
      split
      · unfold pcCell; rw [hpn]
      · rfl
    rw [this, hm1L k hk, hrel.cellsLater k (hlater k hk)]
  · -- cellsNow
    have hkL := hSegL hlen k hk
    rw [hinit hlen k hk]
    split
    · rename_i hH'
      rcases ho : g.2.1.overlay k with _ | o
      · have hp := hHpred k hH'
        rw [ho, Option.map_none, Option.getD_none] at hp
        rw [← hp, hut k hkL ho]
        have hs := hs0H k hH'
        refine cell_ext ?_ hs.2 hs.1
        rw [← hut k hkL ho]
        exact hrect.zero k trivial (by rw [hut k hkL ho, hs.1]; nofun)
      · obtain ⟨htc0, hi0, hpe⟩ := hHcount k o hH' ho
        rw [← hpe]
        have hyo := hLown k hkL
        have hoc := hsim.overCount k o hyo ho
        rw [hct, htc0, hi0] at hoc
        have hview : y.view k = o.cell := by
          simp only [SegMem.view, hyo, Bool.false_eq_true, ↓reduceIte]
          show ((g.2.1.overlay k).map (·.cell)).getD _ = _
          rw [ho]; rfl
        have hHc : inRange ctx.held k = true := by rw [hcheld]; exact hH'
        have key : (t'.1.cells k).state = o.cell.state ∧ (t'.1.cells k).word = o.cell.word := by
          rcases hst : o.cell.state with _ | _ | _
          · -- unwritten: not written serially, and no link leads to it
            have hvu : (y.view k).state = .unwritten := by rw [hview, hst]
            have hnw := hsim.heldUnwritten k hHc hyo hvu
            have hzero := hsim.unwrittenZero k hyo (by rw [hvu]; nofun)
            rw [hview] at hzero
            have hnotw : (t'.1.cells k).state ≠ .written := by
              intro hw
              unfold Mem.isWritten Mem.covered at hnw
              split_ifs at hnw with hlt
              · simp [hw] at hnw
              · rw [hsim.cleanU k (by omega)] at hw; cases hw
            have hnotl : (t'.1.cells k).state ≠ .linked := by
              intro hl
              obtain ⟨z, hz⟩ := htLinked k hl
              obtain ⟨hnv, hc, -⟩ := hrect.linksIn k z trivial hz
              have hnvz : ∀ v, ¬ s.Has z v := fun v hv ↦ hnv v (hv.of_conn hc)
              rcases Relation.ReflTransGen.cases_tail (hrect.linksOut z k trivial hnvz hc.symm')
                with e | ⟨w, -, hw⟩
              · exact hsim.heldLinks k k hHc hyo hvu (e ▸ hz)
              · exact hsim.heldLinks k w hHc hyo hvu hw
            refine ⟨?_, ?_⟩
            · revert hnotw hnotl; cases (t'.1.cells k).state <;> simp
            · rw [hzero]; exact hrect.zero k trivial hnotw
          · exact absurd (hpe ▸ hst) (hpredLinked k)
          · have hw := hsim.overWritten k o hyo ho hst
            obtain ⟨h1, h2⟩ := isWritten_cell hw.1
            exact ⟨h1, h2.symm.trans hw.2⟩
        exact cell_ext key.2 (by omega) key.1
    · rename_i hH'
      have ho : g.2.1.overlay k = none := by
        rcases h : g.2.1.overlay k with _ | o
        · rfl
        · exact absurd ((hovG k o h).resolve_left (not_not.2 hkL)) hH'
      exact hut k hkL ho
  · -- cellsAfter
    have hkL : L k := let ⟨j, hj, hj', hkj⟩ := hk; ⟨j, by omega, hj', hkj⟩
    have ho : g.2.1.overlay k = none := by
      rcases h : g.2.1.overlay k with _ | o
      · rfl
      · exact absurd (hheldS k ((hovG k o h).resolve_left (not_not.2 hkL))) hk'
    exact hut k hkL ho
  · -- counts
    let term : Nat → Nat := fun k ↦ match g.2.1.overlay k with
      | some o => if o.cell.count ≠ o.init then (t.1.cells k).count + (o.cell.count - o.init)
        else 0
      | none => 0
    have hover : overMax ctx.t y = keys.foldl (fun a k ↦ max a (term k)) 0 := by
      rw [overMax, List.foldl_map, hct]
      rfl
    have hkey : ∀ k ∈ keys, max t.1.counts ((putCountN skip ov k).getD 0) =
        max t.1.counts (term k) := by
      intro k hkk
      rcases ho : g.2.1.overlay k with _ | o
      · rw [putCountN_none (.inl ho)]
        simp only [term, ho, Option.getD_none]
      · by_cases hs : skip k = true
        · rw [putCountN_none (.inr hs)]
          obtain ⟨h0, hi0, hpe⟩ := hHcount k o hs ho
          have hle2 : (o.cell.count) ≤ t.1.counts := by
            rw [hpe, ← hrel.counts]; exact hpredc k
          simp only [term, ho, Option.getD_none, h0, hi0]
          split <;> omega
        · have hs' : skip k = false := Bool.eq_false_iff.2 hs
          have hkL : ¬ L k := (hovG k o ho).resolve_right hs
          have hyo : y.own k = false := hsim.overOwn k o ho
          have hnc : ¬ Later p bs c k := by
            refine hnotc k hkL ?_
            rw [← hyown]; exact hyo
          have hle' := hle k hkk hs' o ho
          rw [hmemCell k hnc] at hle'
          have hmono := hsim.overMono k o ho
          rw [putCountN_mergeOverlay ho hs', hmemCell k hnc]
          simp only [term, ho]
          split
          · rw [Option.getD_some]; omega
          · rw [Option.getD_none]
    show max (keys.foldl (putCount skip ov) m1).counts g.2.1.counts = _
    rw [foldl_putCount_counts, foldl_max_start, hk1.counts, hrel.counts, hsim.counts, hover, hct]
    have := foldl_max_congr t.1.counts _ _ keys hkey
    show max (max t.1.counts _) g.2.1.counts = max t.1.counts (max g.2.1.counts _)
    omega
  · -- reads
    show (keys.foldl (putCount skip ov) m1).unwrittenReads = t'.1.unwrittenReads
    rw [foldl_putCount_reads, replayAll_reads hrep, mergeMem0_reads, hrel.reads, hsim.reads, hct]
  · -- linksIn
    rw [hm'links] at hz
    have hx := hm1links x z hz
    obtain ⟨hnv, hc, -⟩ := hrec1.linksIn x z hx hz
    have hr := hrect.linksOut x z trivial (hnoS x hx hnv) (hcovR.conn x z hx hnv hc)
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hr with e | h
    · exact absurd e.symm hxz
    · exact h
  · -- linksSelf
    rw [hm'links] at hx
    have hxL := hm1links x x hx
    obtain ⟨hnv, -, ht⟩ := hrec1.linksIn x x hxL hx
    exact (hrect.linked x trivial (hnoS x hxL hnv)).2 (hcovR.touched x hxL hnv ht)
  · -- linksSelfOut: a serial self-link is a linked cell, so linked in the merge, which has a link
    rw [hm'links]
    have hxL := htLinks' x x hx
    have hl := MemRel.linked_of_self hσ hx
    have hnv : ∀ v, ¬ s.Has x v := fun v hv ↦ by
      have := ((hrect.written x trivial v).2 hv).1
      rw [hl] at this; cases this
    have ht := (hrect.linked x trivial hnv).1 hl
    exact hm1Linked m1 hrep x hxL
      ((hrec1.linked x hxL (hnoR x hxL hnv)).2 (hcovS.touched x hxL hnv ht))
  · -- linksOut
    rw [hm'links]
    have hx := htLinks' x z hz
    obtain ⟨hnv, hc, -⟩ := hrect.linksIn x z trivial hz
    exact hrec1.linksOut x z hx (hnoR x hx hnv) (hcovS.conn x z hx hnv hc)
  · -- pages
    show (keys.foldl (putCount skip ov) m1).used ≤ (keys.foldl (putCount skip ov) m1).pages * _
    rw [hm2used, hm2pages]
    exact hk1.pages (hrel.pages hσt.pages)
  · -- g
    show (keys.foldl (putCount skip ov) m1).g = _
    rw [foldl_putCount_g, hk1.g, hrel.g]
  · -- run
    rw [hrun]
    have hmrun := hrel.run
    apply run_ext
    · show g.1.pc = m.2.1.pc
      rw [hpc, ← htpc, hmrun]
    · exact congrArg Start.fp hstart
    · exact congrArg Start.nextFree hstart
    · show t.2.1.steps + g.1.steps = m.2.1.steps + g.1.steps
      rw [hmrun]
    · exact (hstreams).symm
    · funext i
      show t.2.1.bytecodeCount i + g.1.bytecodeCount i = m.2.1.bytecodeCount i + _
      rw [htake, hmrun]
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil]
      omega
  · -- ks
    show t'.2.2 = (gs.take (c + 1)).foldl (fun ks g ↦ ks ++ g.2.2) m.2.2
    rw [hks, htake, List.foldl_append, ← hrel.ks]
    rfl
  · -- atStart
    show runStart (mergeRun m.2.1 g.1 (p.start (bs.getD (c + 1) 0))) = _
    unfold runStart
    rw [hstreams, ← hstart]
    rfl

end

end ProverAsm.Model.Segments
