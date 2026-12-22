module

public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Preserve

/-!
# A segment writes memory only in its own cells

A segment's machine `SegMem` writes memory only through `setSlot` on an own cell; every other
operation changes the `Segment` alone. So a segment's walk leaves memory as it found it but for
the cells of its own ranges, and leaves the outer run and Keccak steps alone (`segWalk_frame`).
This is what the merge relies on when it takes the segments' memory, written in place, as each
segment's own cells (`segments.rs:5-12`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell ExecError GPowTable Machine walkStepM
  Preserves walkStepM_pres)

@[expose] public section

variable {T : Type}

/-- Whether `c` lies in one of the own ranges `o`. -/
def ownIn (o : (Nat × Nat) × (Nat × Nat)) (c : Nat) : Bool := inRange o.1 c || inRange o.2 c

/-- `m'` is `m` but for the cells `X`. -/
def MemOff (X : Nat → Prop) (m m' : Mem T) : Prop :=
  (∀ k, ¬X k → m'.cells k = m.cells k) ∧ { m' with cells := m.cells } = m

theorem MemOff.refl (X : Nat → Prop) (m : Mem T) : MemOff X m m := ⟨fun _ _ ↦ rfl, rfl⟩

theorem MemOff.trans {X : Nat → Prop} {m m' m'' : Mem T} (h : MemOff X m m')
    (h' : MemOff X m' m'') : MemOff X m m'' := by
  refine ⟨fun k hk ↦ (h'.1 k hk).trans (h.1 k hk), ?_⟩
  rw [← h.2, ← h'.2]

theorem MemOff.mono {X Y : Nat → Prop} {m m' : Mem T} (h : MemOff X m m')
    (hxy : ∀ k, X k → Y k) : MemOff Y m m' :=
  ⟨fun k hk ↦ h.1 k fun hx ↦ hk (hxy k hx), h.2⟩

/-- `m'` is `m` but for the cells of the own ranges `o`. -/
abbrev MemGrows (o : (Nat × Nat) × (Nat × Nat)) (m m' : Mem T) : Prop :=
  MemOff (fun k ↦ ownIn o k = true) m m'

theorem MemGrows.refl (o : (Nat × Nat) × (Nat × Nat)) (m : Mem T) : MemGrows o m m :=
  MemOff.refl _ m

theorem MemGrows.trans {o : (Nat × Nat) × (Nat × Nat)} {m m' m'' : Mem T} (h : MemGrows o m m')
    (h' : MemGrows o m' m'') : MemGrows o m m'' :=
  MemOff.trans h h'

namespace SegMem

/-- `s'` keeps `s`'s own ranges and memory but for their cells. -/
def Grows (s s' : SegMem T) : Prop := s'.seg.own = s.seg.own ∧ MemGrows s.seg.own s.mem s'.mem

theorem Grows.refl (s : SegMem T) : Grows s s := ⟨rfl, MemGrows.refl _ _⟩

theorem Grows.trans {s s' s'' : SegMem T} (h : Grows s s') (h' : Grows s' s'') : Grows s s'' :=
  ⟨h'.1.trans h.1, h.2.trans (h.1 ▸ h'.2)⟩

theorem Grows.of_eq {s s' : SegMem T} (hm : s'.mem = s.mem) (ho : s'.seg.own = s.seg.own) :
    Grows s s' := ⟨ho, hm ▸ MemGrows.refl _ _⟩

theorem abandon_grows (s : SegMem T) : Grows s s.abandon := .of_eq rfl rfl
theorem event_grows (s : SegMem T) (e : Event) : Grows s (s.event e) := .of_eq rfl rfl
theorem ensure_grows (s : SegMem T) (c : Nat) : Grows s (s.ensure c) := .of_eq rfl rfl
theorem row_grows (s : SegMem T) (t : Nat) : Grows s (s.row t) := .of_eq rfl rfl

theorem over_grows (s : SegMem T) (c : Nat) : Grows s (s.over c).2 := by
  unfold over
  dsimp only
  generalize hs : (if s.foreign c = true then s.abandon else s) = s1
  have h1 : Grows s s1 := by
    subst hs; split
    · exact abandon_grows s
    · exact .refl s
  split
  · exact h1
  · exact h1.trans (.of_eq rfl rfl)

theorem slot_grows (s : SegMem T) (c : Nat) : Grows s (s.slot c).2 := by
  unfold slot; split
  · exact .refl s
  · exact over_grows s c

theorem setSlot_grows (s : SegMem T) (c : Nat) (x : Cell) : Grows s (s.setSlot c x) := by
  unfold setSlot; split
  · rename_i ho
    refine ⟨rfl, fun k hk ↦ ?_, rfl⟩
    have : k ≠ c := by
      rintro rfl
      exact hk ho
    simp only [Mem.setCell, this, ↓reduceIte]
  · exact .of_eq rfl rfl

theorem observe_grows (s : SegMem T) (c : Nat) : Grows s (s.observe c).2 := by
  unfold observe
  dsimp only
  have h := slot_grows s c
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only
  split
  · exact h
  · exact h
  · exact h.trans (abandon_grows _)
  · split
    · exact h.trans (abandon_grows _)
    · exact h.trans (event_grows _ _)
  · exact h.trans (event_grows _ _)

theorem store_grows (s : SegMem T) (c : Nat) (v : E) : Grows s (s.store c v).2 := by
  unfold store
  dsimp only
  have h := slot_grows s c
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only
  split
  · exact h.trans (abandon_grows _)
  · have h2 := h.trans (setSlot_grows s1 c { x with word := v, state := .written })
    split
    · exact h2.trans (event_grows _ _)
    · exact h2

theorem spreadTo_grows (v : E) : ∀ (ps : List Nat) (acc : List Nat × SegMem T),
    Grows acc.2 (spreadTo v ps acc).2
  | [], acc => .refl _
  | p :: ps, (todo, s) => by
    unfold spreadTo
    dsimp only
    have h := store_grows s p v
    revert h
    rcases s.store p v with ⟨l, s1⟩
    intro h
    exact h.trans (spreadTo_grows v ps _)

theorem spreadLoop_grows (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    Grows s (spreadLoop v n todo s)
  | 0, _, s => .refl s
  | _ + 1, [], s => .refl s
  | n + 1, c :: todo, s => by
    unfold spreadLoop
    dsimp only
    have h := spreadTo_grows v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] })
    revert h
    rcases spreadTo v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] }) with
      ⟨todo', s1⟩
    intro h
    exact (Grows.of_eq rfl rfl).trans (h.trans (spreadLoop_grows v n todo' s1))

theorem spread_grows (s : SegMem T) (c : Nat) (v : E) : Grows s (s.spread c v) :=
  spreadLoop_grows v _ _ s

theorem linkTo_grows (s : SegMem T) (x y : Nat) : Grows s (s.linkTo x y) := by
  unfold linkTo
  dsimp only
  have h := (ensure_grows s x).trans (slot_grows (s.ensure x) x)
  revert h
  rcases (s.ensure x).slot x with ⟨cx, s1⟩
  intro h
  dsimp only
  refine h.trans (Grows.trans ?_ (.of_eq rfl rfl))
  split
  · exact setSlot_grows _ _ _
  · exact .refl _

theorem link_grows (s : SegMem T) (a b : Nat) : Grows s (s.link a b) :=
  (linkTo_grows s a b).trans (linkTo_grows _ b a)

theorem put_grows (s : SegMem T) (c : Nat) (v : E) : Grows s (s.put c v) := by
  unfold put
  dsimp only
  have h := (ensure_grows s c).trans (store_grows (s.ensure c) c v)
  revert h
  rcases (s.ensure c).store c v with ⟨l, s1⟩
  intro h
  dsimp only
  split
  · exact h.trans (spread_grows _ _ _)
  · exact h

theorem bump_grows (s : SegMem T) (c : Nat) : Grows s (s.bump c).2 := by
  unfold bump
  dsimp only
  have h := (ensure_grows s c).trans (slot_grows (s.ensure c) c)
  revert h
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h
  dsimp only
  have h2 := h.trans (setSlot_grows s1 c { x with count := x.count + 1 })
  refine Grows.trans ?_ (.of_eq rfl rfl)
  split
  · exact h2.trans (.of_eq rfl rfl)
  · exact h2.trans (.of_eq rfl rfl)

theorem read_grows (s : SegMem T) (c : Nat) : Grows s (s.read c).2.2 := by
  unfold read
  dsimp only
  have h := (ensure_grows s c).trans (slot_grows (s.ensure c) c)
  revert h
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h
  dsimp only
  have h2 : Grows s (if x.state ≠ .written then s1.abandon else s1) := by
    split
    · exact h.trans (abandon_grows _)
    · exact h
  have h3 := h2.trans (bump_grows _ c)
  revert h3
  rcases (if x.state ≠ .written then s1.abandon else s1).bump c with ⟨n, s2⟩
  intro h3
  exact h3

theorem derefCell_grows (s : SegMem T) (a2 a3 : Nat) : Grows s (s.derefCell a2 a3) := by
  unfold derefCell
  dsimp only
  generalize hs : (if (!(s.own a2 && s.own a3)) = true then s.event (.link a2 a3) else s) = s0
  have h0 : Grows s s0 := by
    subst hs; split
    · exact event_grows _ _
    · exact .refl _
  have h1 := h0.trans (slot_grows s0 a2)
  revert h1
  rcases s0.slot a2 with ⟨c2, s1⟩
  intro h1
  have h2 := h1.trans (slot_grows s1 a3)
  revert h2
  rcases s1.slot a3 with ⟨c3, s2⟩
  intro h2
  dsimp only
  split
  · exact h2.trans (put_grows _ _ _)
  · split
    · exact h2.trans (put_grows _ _ _)
    · exact h2.trans (link_grows _ _ _)

variable [GPowTable T] [SharedGPowTable T]

theorem gNote_grows (s : SegMem T) (k : Nat) : Grows s (s.gNote k) := by
  unfold gNote; split
  · exact .of_eq rfl rfl
  · exact abandon_grows s

omit [GPowTable T] in
theorem gGrow_grows (s : SegMem T) (k : Nat) : Grows s (s.gGrow k) := by
  unfold gGrow; split
  · exact .refl s
  · exact abandon_grows s

theorem gPow_grows (s : SegMem T) (k : Nat) : Grows s (s.gPow k).2 := by
  unfold gPow; split
  · exact .refl s
  · exact abandon_grows s

omit [GPowTable T] in
theorem gLogBelow_grows (s : SegMem T) (x : K) (b : Nat) : Grows s (s.gLogBelow x b).2 := by
  unfold gLogBelow
  split
  · exact .refl s
  · split
    · exact .refl s
    · exact .of_eq rfl rfl

/-- What a segment's machine keeps of `s0`, under every operation. -/
theorem grows_preserves (s0 : SegMem T) : Preserves (M := SegMem T) (Grows s0) where
  ensure s c h := h.trans (ensure_grows s c)
  written s c h := by
    show Grows s0 (match s.observe c with | (x, s) => (x.state == Execute.CellState.written, s)).2
    have := h.trans (observe_grows s c)
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show Grows s0 (match s.observe c with | (x, s) => (x.word, s)).2
    have := h.trans (observe_grows s c)
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := h.trans (read_grows s c)
  put s c v m' h e := by cases e; exact h.trans (put_grows s c v)
  bump s c h := h.trans (bump_grows s c)
  derefCell s a b m' h e := by cases e; exact h.trans (derefCell_grows s a b)
  row s t h := h.trans (row_grows s t)
  gNote s k h := h.trans (gNote_grows s k)
  gGrow s k h := h.trans (gGrow_grows s k)
  gPow s k h := h.trans (gPow_grows s k)
  gLogBelow s x b h := h.trans (gLogBelow_grows s x b)

end SegMem

/-- What a segment's walk keeps of the state `x` it started from: its own ranges, memory but for
their cells, and the outer run and Keccak steps. -/
def SegKeeps (x y : WalkState T × SegOut) : Prop :=
  y.2.2.1.own = x.2.2.1.own ∧ MemGrows x.2.2.1.own x.1.1 y.1.1 ∧ y.1.2 = x.1.2

theorem SegKeeps.trans {x y z : WalkState T × SegOut} (h : SegKeeps x y) (h' : SegKeeps y z) :
    SegKeeps x z :=
  ⟨h'.1.trans h.1, h.2.1.trans (h.1 ▸ h'.2.1), h'.2.2.trans h.2.2⟩

variable [GPowTable T] [SharedGPowTable T]

theorem segStep_keeps {plan : Plan} {x y : WalkState T × SegOut}
    (h : (segInterp (T := T) plan).step x = .ok y) : SegKeeps x y := by
  simp only [segInterp, Except.map] at h
  split at h
  · cases h
  · rename_i z hz
    cases h
    have := walkStepM_pres (SegMem.grows_preserves ⟨x.1.1, x.2.2.1⟩) (SegMem.Grows.refl _) hz
    exact ⟨this.1, this.2, rfl⟩

/-- **A segment's walk writes memory only in its own cells.** -/
theorem segWalk_frame {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) : SegKeeps x y := by
  generalize hr : (Except.ok (b, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r at h
  induction h with
  | halt => cases hr; exact ⟨rfl, MemGrows.refl _ _, rfl⟩
  | fault => cases hr
  | stopped => cases hr; exact ⟨rfl, MemGrows.refl _ _, rfl⟩
  | fail => cases hr
  | next _ _ hst _ ih => exact (segStep_keeps hst).trans (ih hr)


/-! ## The segments' runs -/

/-- Segment `c`'s own ranges, of the segments the bounds `bs` delimit (`segInit`). -/
def segOwn (p : Prediction Arg) (bs : List Nat) (c : Nat) : (Nat × Nat) × (Nat × Nat) :=
  ((max (p.start (bs.getD c 0)).fp low, max (p.start (bs.getD (c + 1) 0)).fp low),
    (max (p.start (bs.getD c 0)).nextFree low, max (p.start (bs.getD (c + 1) 0)).nextFree low))

/-- The cells segment `c` may write in memory: its own and its predicted arguments. -/
def SegCells (p : Prediction Arg) (bs : List Nat) (c k : Nat) : Prop :=
  ownIn (segOwn p bs c) k = true ∨ (low ≤ k ∧ k ∈ (predArgs p (bs.getD c 0)).map (·.1))

omit [GPowTable T] [SharedGPowTable T] in
theorem segInit_own (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) :
    (segInit s p bs c).2.2.1.own = segOwn p bs c := rfl

omit [GPowTable T] [SharedGPowTable T] in
/-- A segment's start writes only its predicted arguments, and keeps the outer run. -/
theorem segInit_frame (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) :
    MemOff (SegCells p bs c) s.1 (segInit s p bs c).1.1 ∧ (segInit s p bs c).1.2 = s.2 := by
  refine ⟨?_, rfl⟩
  simp only [segInit]
  split
  · exact MemOff.refl _ _
  · suffices ∀ (l : List (Nat × Cell)) (m : Mem T), MemOff (SegCells p bs c) s.1 m →
        (∀ x ∈ l, x ∈ predArgs p (bs.getD c 0)) →
        MemOff (SegCells p bs c) s.1
          (l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m) from
      this _ _ (MemOff.refl _ _) fun _ h ↦ h
    intro l
    induction l with
    | nil => intro m h _; exact h
    | cons x l ih =>
      intro m h hl
      refine ih _ ?_ fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
      dsimp only
      split
      · rename_i hlow
        refine h.trans ⟨fun k hk ↦ ?_, rfl⟩
        have : k ≠ x.1 := by
          rintro rfl
          exact hk (.inr ⟨hlow, List.mem_map.2 ⟨x, hl x List.mem_cons_self, rfl⟩⟩)
        simp only [Mem.setCell, this, ↓reduceIte]
      · exact h

theorem segOut_some {plan : Plan} {r : Except ExecError (Bool × (WalkState T × SegOut))}
    {s : WalkState T} {g : SegOut} (h : segOut (segMachine (T := T) plan) r = some (s, g)) :
    r = .ok (true, (s, g)) ∧ g.2.1.abandoned = false := by
  unfold segOut at h
  split at h
  · rename_i s1 g1
    simp only [segMachine] at h
    cases hab : g1.2.1.abandoned
    · simp only [hab, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hab⟩
    · simp [hab] at h
  · cases h

/-- **The segments' runs from segment `c`, one by one.** Segment `c + i` ran from the shared state
`si`, which the earlier ones wrote only in their cells, to `si'`, which the later ones turn into
`s'` writing only in theirs; it stopped at its last bound and did not give up. -/
theorem runSegs_get {plan : Plan} {p : Prediction Arg} {bs : List Nat} {c : Nat}
    {s s' : WalkState T} {gs : List SegOut}
    (h : RunSegs (segMachine (T := T) plan) p bs c s (some (s', gs))) :
    s'.2 = s.2 ∧ MemOff (fun k ↦ ∃ j, c ≤ j ∧ j + 1 < bs.length ∧ SegCells p bs j k) s.1 s'.1 ∧
    ∀ i g, gs[i]? = some g → ∃ si si',
      Walk (segInterp plan) (p.stop (bs.getD (c + i + 1) 0)) (segInit si p bs (c + i))
        (.ok (true, (si', g))) ∧ g.2.1.abandoned = false ∧
      si.2 = s.2 ∧ MemOff (fun k ↦ ∃ j, c ≤ j ∧ j < c + i ∧ SegCells p bs j k) s.1 si.1 ∧
      s'.2 = si'.2 ∧
        MemOff (fun k ↦ ∃ j, c + i < j ∧ j + 1 < bs.length ∧ SegCells p bs j k) si'.1 s'.1 ∧
      SegKeeps (segInit si p bs (c + i)) (si', g) := by
  generalize hx : (some (s', gs) : Option (WalkState T × List SegOut)) = x at h
  induction h generalizing s' gs with
  | done =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨rfl, MemOff.refl _ _, fun i g hg ↦ by simp at hg⟩
  | failed => cases hx
  | @ran c s s1 g r rest hlt hw ho _ ih =>
    rcases rest with _ | ⟨s2, gs2⟩
    · cases hx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨hr, hab⟩ := segOut_some ho
    subst hr
    have hw0 : Walk (segInterp plan) (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c)
      (.ok (true, (s1, g))) := hw
    have hk := segWalk_frame hw0
    obtain ⟨hi1, hi2⟩ := segInit_frame s p bs c
    obtain ⟨e2, off2, get2⟩ := ih rfl
    have own1 : MemOff (fun k ↦ SegCells p bs c k) s.1 s1.1 :=
      hi1.trans (hk.2.1.mono fun k hk' ↦ .inl hk')
    have run1 : s1.2 = s.2 := hk.2.2.trans hi2
    refine ⟨e2.trans run1, ?_, ?_⟩
    · exact (own1.mono fun k hk' ↦ ⟨c, Nat.le_refl c, hlt, hk'⟩).trans
        (off2.mono fun k ⟨j, hj, hj', hk'⟩ ↦ ⟨j, Nat.le_of_succ_le hj, hj', hk'⟩)
    · intro i g' hg
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
        subst hg
        refine ⟨s, s1, by simpa using hw0, hab, rfl, MemOff.refl _ _, e2,
          off2.mono fun k ⟨j, hj, hj', hk'⟩ ↦ ⟨j, by omega, hj', hk'⟩, by simpa using hk⟩
      · simp only [List.getElem?_cons_succ] at hg
        obtain ⟨si, si', hw', hab', h1, h2, h3, h4, h5⟩ := get2 i g' hg
        refine ⟨si, si', by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hw', hab',
          h1.trans run1, ?_, h3, h4.mono fun k ⟨j, hj, hj', hk'⟩ ↦ ⟨j, by omega, hj', hk'⟩,
          by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h5⟩
        exact (own1.mono fun k hk' ↦ ⟨c, Nat.le_refl c, by omega, hk'⟩).trans
          (h2.mono fun k ⟨j, hj, hj', hk'⟩ ↦ ⟨j, by omega, by omega, hk'⟩)

end

end ProverAsm.Model.Segments
