module

public import ProverAsm.Model.Segments.Step
public import ProverAsm.Model.Segments.SegSim
public import ProverAsm.Model.Segments.Ready

/-!
# E1: the lockstep relation at a segment's start

`segSim_init` (`STEP.md`, E1): segment `c`'s machine at its start, `segInit si`, is in the lockstep
relation `SegSim` with the serial memory `t` at the segment's first iteration, under the merge's
invariant. Its own cells are `t`'s (`MergeRel.cellsNow`; no earlier segment owns them,
`ready_owns_disjoint`); its seeds are `t`'s (the merge's seed check and `MergeRel.cellsOut`:
seeds lie below `low`, in no segment's cells); any other cell it reads from memory is no
segment's (it would be the next frame's or another's, `parLo`), so the dispatch start's, which
`t` keeps (`StartKept`).

Along the way: a segment's walk keeps its seeds and next frame (`segWalk_fixed`), a dispatched
loop's arguments lie in its frame and are written (`prep_args`), so a segment's cells are cells it
owns (`segCells_owns`), and two segments own no common cell (`owns_unique`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState GPowTable LawfulGPowTable
  MemRel Arms Preserves walkStepM_pres)

@[expose] public section

namespace SegMem

variable {T : Type} {s : SegMem T}

/-! ## A segment keeps its seeds and next frame -/

/-- What a segment never changes: its seeds and the next segment's first frame. -/
def fixed (s : SegMem T) : List (Nat × Cell) × (Nat × Nat) := (s.seg.seeds, s.seg.next)


theorem fixed_abandon : s.abandon.fixed = s.fixed := rfl

theorem fixed_over (c : Nat) : (s.over c).2.fixed = s.fixed := by
  unfold over; dsimp only; split <;> split <;> rfl

theorem fixed_slot (c : Nat) : (s.slot c).2.fixed = s.fixed := by
  unfold slot; split
  · rfl
  · exact fixed_over c

theorem fixed_setSlot (c : Nat) (x : Cell) : (s.setSlot c x).fixed = s.fixed := by
  unfold setSlot; split <;> rfl

theorem fixed_observe (c : Nat) : (s.observe c).2.fixed = s.fixed := by
  unfold observe
  dsimp only
  have h := fixed_slot (s := s) c
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only
  split <;> (try split) <;> exact h

theorem fixed_store (c : Nat) (v : E) : (s.store c v).2.fixed = s.fixed := by
  unfold store
  dsimp only
  have h := fixed_slot (s := s) c
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only
  split
  · exact h
  · split <;> exact (fixed_setSlot (s := s1) _ _).trans h

theorem fixed_spreadTo (v : E) : ∀ (ps : List Nat) (acc : List Nat × SegMem T),
    (spreadTo v ps acc).2.fixed = acc.2.fixed
  | [], _ => rfl
  | p :: ps, (todo, s) => by
    unfold spreadTo
    dsimp only
    have h := fixed_store (s := s) p v
    revert h
    rcases s.store p v with ⟨l, s1⟩
    intro h
    exact (fixed_spreadTo v ps _).trans h

theorem fixed_spreadLoop (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    (spreadLoop v n todo s).fixed = s.fixed
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, c :: todo, s => by
    unfold spreadLoop
    dsimp only
    have h :=
      fixed_spreadTo v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] })
    revert h
    rcases spreadTo v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] }) with
      ⟨todo', s1⟩
    intro h
    exact (fixed_spreadLoop v n todo' s1).trans h

theorem fixed_put (c : Nat) (v : E) : (s.put c v).fixed = s.fixed := by
  unfold put
  dsimp only
  have h := fixed_store (s := s.ensure c) c v
  revert h
  rcases (s.ensure c).store c v with ⟨l, s1⟩
  intro h
  dsimp only
  split
  · exact (fixed_spreadLoop v _ _ _).trans h
  · exact h

theorem fixed_linkTo (x y : Nat) : (s.linkTo x y).fixed = s.fixed := by
  unfold linkTo
  dsimp only
  have h := fixed_slot (s := s.ensure x) x
  revert h
  rcases (s.ensure x).slot x with ⟨cx, s1⟩
  intro h
  dsimp only
  split
  · exact (fixed_setSlot (s := s1) _ _).trans h
  · exact h

theorem fixed_bump (c : Nat) : (s.bump c).2.fixed = s.fixed := by
  unfold bump
  dsimp only
  have h := fixed_slot (s := s.ensure c) c
  revert h
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h
  dsimp only
  split <;> exact (fixed_setSlot (s := s1) _ _).trans h

theorem fixed_read (c : Nat) : (s.read c).2.2.fixed = s.fixed := by
  unfold read
  dsimp only
  have h := fixed_slot (s := s.ensure c) c
  revert h
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h
  have h2 : (if x.state ≠ .written then s1.abandon else s1).fixed = s.fixed := by
    split <;> exact h
  have h3 := (fixed_bump (s := if x.state ≠ .written then s1.abandon else s1) c).trans h2
  revert h3
  rcases (if x.state ≠ .written then s1.abandon else s1).bump c with ⟨n, s2⟩
  exact id

theorem fixed_derefCell (a2 a3 : Nat) : (s.derefCell a2 a3).fixed = s.fixed := by
  unfold derefCell
  dsimp only
  generalize hs : (if (!(s.own a2 && s.own a3)) = true then s.event (.link a2 a3) else s) = s0
  have h0 : s0.fixed = s.fixed := by subst hs; split <;> rfl
  have h1 := (fixed_slot (s := s0) a2).trans h0
  revert h1
  rcases s0.slot a2 with ⟨c2, s1⟩
  intro h1
  have h2 := (fixed_slot (s := s1) a3).trans h1
  revert h2
  rcases s1.slot a3 with ⟨c3, s2⟩
  intro h2
  dsimp only
  split
  · exact (fixed_put _ _).trans h2
  · split
    · exact (fixed_put _ _).trans h2
    · exact ((fixed_linkTo _ _).trans (fixed_linkTo _ _)).trans h2

variable [GPowTable T] [SharedGPowTable T]

theorem fixed_gNote (k : Nat) : (s.gNote k).fixed = s.fixed := by
  unfold gNote; split <;> rfl

omit [GPowTable T] in
theorem fixed_gGrow (k : Nat) : (s.gGrow k).fixed = s.fixed := by
  unfold gGrow; split <;> rfl

theorem fixed_gPow (k : Nat) : (s.gPow k).2.fixed = s.fixed := by
  unfold gPow; split <;> rfl

omit [GPowTable T] in
theorem fixed_gLogBelow (x : K) (b : Nat) : (s.gLogBelow x b).2.fixed = s.fixed := by
  unfold gLogBelow
  split
  · rfl
  · split <;> rfl

/-- **A segment's operations keep its seeds and next frame.** -/
theorem fixed_preserves (l : List (Nat × Cell) × (Nat × Nat)) :
    Preserves (M := SegMem T) (fun s ↦ s.fixed = l) where
  ensure _ _ h := h
  written s c h := by
    show (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2.fixed = l
    have := (fixed_observe (s := s) c).trans h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show (match s.observe c with | (x, s) => (x.word, s)).2.fixed = l
    have := (fixed_observe (s := s) c).trans h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := (fixed_read c).trans h
  put s c v m' h e := by cases e; exact (fixed_put c v).trans h
  bump s c h := (fixed_bump c).trans h
  derefCell s a b m' h e := by cases e; exact (fixed_derefCell a b).trans h
  row _ _ h := h
  gNote s k h := (fixed_gNote k).trans h
  gGrow s k h := (fixed_gGrow k).trans h
  gPow s k h := (fixed_gPow k).trans h
  gLogBelow s x b h := (fixed_gLogBelow x b).trans h

end SegMem

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's walk keeps its seeds and next frame.** -/
theorem segWalk_fixed {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) :
    (toSegMem y).fixed = (toSegMem x).fixed := by
  generalize hr : (Except.ok (b, y) : Except Execute.ExecError (Bool × (WalkState T × SegOut))) = r
    at h
  induction h with
  | halt => cases hr; rfl
  | fault => cases hr
  | stopped => cases hr; rfl
  | fail => cases hr
  | next _ _ hst _ ih =>
    refine (ih hr).trans ?_
    simp only [segInterp, Except.map] at hst
    split at hst
    · cases hst
    · rename_i z hz
      cases hst
      exact walkStepM_pres (SegMem.fixed_preserves _) rfl hz

/-! ## The arguments' offsets -/

omit [GPowTable T] [SharedGPowTable T] in
/-- An argument `predict` finds at offset `o` has offset `o`, and iteration 2's cell there is
written. -/
theorem predictOffset_some {m : Mem T} {at1 at2 : Start} {f : List Cell} {o : Nat} {a : Arg}
    (h : predictOffset m at1 at2 f o = some (some a)) : a.1 = o ∧ a.2.1.state = .written := by
  have hr : ∀ c1 c2, predictOffset.ratio c1 c2 o = some (some a) → a.1 = o ∧ a.2.1 = c2 := by
    intro c1 c2 h
    unfold predictOffset.ratio at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · split at h
      · cases h
      · rcases hb : asBase (c2.word * c1.word⁻¹) with _ | r <;> simp [hb] at h
        subst h; exact ⟨rfl, rfl⟩
  unfold predictOffset at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · rename_i hb
      obtain ⟨h1, h2⟩ := hr _ _ h
      refine ⟨h1, ?_⟩
      rw [h2]
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hb
      exact hb.1.2
  · split at h
    · cases h
    · rename_i hb
      split at h
      · cases h
      · rename_i ht
        obtain ⟨h1, h2⟩ := hr _ _ h
        refine ⟨h1, ?_⟩
        rw [h2]
        by_contra hw
        have ht' : touched (m.cells (at2.fp + o)) = true := by simpa using ht
        exact hb (by simp [ht', hw])

omit [GPowTable T] [SharedGPowTable T] in
/-- `predict`'s arguments lie in iteration 1's frame, written in iteration 2: their offsets are
below its length. -/
theorem predictArgs_some {x : WalkState T} {at1 at2 : Start} {frame1 : List Cell} {l : List Arg}
    (h : predictArgs x at1 frame1 at2 = some l) :
    ∀ a ∈ l, a.1 < at2.fp - at1.fp ∧ a.2.1.state = .written := by
  unfold predictArgs at h
  suffices ∀ (os : List Nat) (acc : Option (List Arg)), (∀ o ∈ os, o < at2.fp - at1.fp) →
      (∀ l, acc = some l → ∀ a ∈ l, a.1 < at2.fp - at1.fp ∧ a.2.1.state = .written) →
      ∀ l, os.foldl (fun acc o ↦ acc.bind fun args ↦ (predictOffset x.1 at1 at2 frame1 o).map
        fun a ↦ args ++ a.toList) acc = some l →
        ∀ a ∈ l, a.1 < at2.fp - at1.fp ∧ a.2.1.state = .written from
    this _ _ (fun o ho ↦ List.mem_range.1 ho) (fun l hl ↦ by cases hl; simp) l h
  intro os
  induction os with
  | nil => intro acc _ hacc l hl; exact hacc l hl
  | cons o os ih =>
    intro acc hos hacc l hl
    refine ih _ (fun o' h' ↦ hos o' (List.mem_cons_of_mem _ h')) ?_ l hl
    intro l' hl'
    rcases acc with _ | args
    · cases hl'
    rcases hp : predictOffset x.1 at1 at2 frame1 o with _ | a
    · simp [hp] at hl'
    · simp only [Option.bind_some, hp, Option.map_some, Option.some.injEq] at hl'
      subst hl'
      intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact hacc args rfl b hb
      · rcases a with _ | a
        · cases hb
        · simp only [Option.toList_some, List.mem_singleton] at hb
          subst hb
          obtain ⟨h1, h2⟩ := predictOffset_some hp
          rw [h1]
          exact ⟨hos o List.mem_cons_self, h2⟩

/-- `predict`'s arguments are those it is given, and its stride iteration 1's frame. -/
theorem predict_args {A : Type} {pc stream : Nat} {at1 : Start} {len : Nat} {at2 : Start}
    {args : Option (List A)} {p : Prediction A} (h : predict pc stream at1 len at2 args = some p) :
    args = some p.args ∧ p.stride = at2.fp - at1.fp := by
  unfold predict at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · rcases args with _ | args
        · cases h
        · simp only [Option.map_some, Option.some.injEq] at h
          rw [← h]
          exact ⟨rfl, rfl⟩

omit [SharedGPowTable T] in
/-- **A dispatched loop's arguments lie in its frame**: their offsets are below the stride, and
their cells are written. -/
theorem prep_args {plan : Plan} {threads : Nat} {s v : WalkState T} {p : Prediction Arg}
    {n : Nat} (h : prep (execDriver plan) threads s (.ready p n v)) :
    ∀ a ∈ p.args, a.1 < p.stride ∧ a.2.1.state = .written := by
  unfold prep at h
  split at h
  · exact h.elim
  · rcases walkThen_cases h with ⟨e, he⟩ | ⟨t, ht⟩ | ⟨t, hw, ht⟩
    · cases he
    · cases ht
    simp only [] at ht
    split at ht
    · cases ht
    rcases walkThen_cases ht with ⟨e, he⟩ | ⟨u, hu⟩ | ⟨u, hwu, hu⟩
    · cases he
    · cases hu
    split at hu
    · cases hu
    · rename_i p' hp
      split at hu
      · cases hu
      · rcases checks_cases _ u _ hu with ⟨o, ho⟩ | ⟨v', hr, hk, hl⟩
        · cases ho
        · split at hk
          · simp only [Prep.ready.injEq] at hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            obtain ⟨ha, hs⟩ := predict_args hp
            rw [hs]
            exact predictArgs_some ha
          · cases hk

/-! ## The segments' cells -/

omit [GPowTable T] [SharedGPowTable T] in
/-- A dispatch has at least two segments, so more iterations than `firstIter`. -/
theorem prep_segs {D : Driver (WalkState T) Execute.ExecError Cell Arg} {threads : Nat}
    {s v : WalkState T} {p : Prediction Arg} {n : Nat} (h : prep D threads s (.ready p n v)) :
    2 ≤ segmentCount n threads ∧ firstIter < n := by
  obtain ⟨_, _, -, -, -, hq, -, -, -⟩ := prep_ready h
  obtain ⟨hsegs, -, -, -⟩ := qualifies_eq_true.mp hq
  have := segmentCount_le n threads
  refine ⟨hsegs, ?_⟩
  simp only [firstIter, minIterations] at this ⊢
  omega

theorem bounds_getD {n segs j : Nat} (hj : j ≤ segs) :
    (bounds n segs).getD j 0 = bound n segs j := by
  simp only [bounds, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : j < segs + 1), Option.map_some, Option.getD_some]

theorem bound_le_last {n segs j : Nat} (hs : 0 < segs) (hn : firstIter < n) (hj : j ≤ segs) :
    bound n segs j ≤ n - 1 :=
  (bound_mono n segs hj).trans (bound_last hs hn).le

theorem firstIter_le_bound (n segs j : Nat) : firstIter ≤ bound n segs j := Nat.le_add_right _ _

theorem bound_lt_succ {n segs j : Nat} (hs : segs ≤ (n - 1 - firstIter) / minIterations)
    (hj : j < segs) : bound n segs j < bound n segs (j + 1) := by
  have h1 := minIterations_le_gap hs hj
  have h2 := bound_mono n segs (Nat.le_succ j)
  simp only [minIterations] at h1
  omega

/-- Segment `j`'s own ranges are the iterations `bound j..bound (j + 1)` it owns. -/
theorem ownIn_segOwn {p : Prediction Arg} {n segs j k : Nat} (hj : j < segs) :
    ownIn (segOwn p (bounds n segs) j) k = true ↔
      p.Owns (bound n segs j) (bound n segs (j + 1)) k := by
  simp only [ownIn, segOwn, inRange, bounds_getD hj.le,
    bounds_getD (Nat.succ_le_of_lt hj : j + 1 ≤ _), Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq, Prediction.Owns]

theorem owns_low {p : Prediction Arg} {a b k : Nat} (h : p.Owns a b k) : low ≤ k := by
  unfold Prediction.Owns at h
  omega

variable [LawfulGPowTable T]

section Cells

variable {plan : Plan} {threads : Nat} {s v : WalkState T} {p : Prediction Arg} {n : Nat}

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- Segment `j`'s cells are cells it owns: its predicted arguments at or above `low` are. -/
theorem segCells_owns (hq : prep (execDriver plan) threads s (.ready p n v)) {j k : Nat}
    (hj : j < segmentCount n threads) (h : SegCells p (bounds n (segmentCount n threads)) j k) :
    p.Owns (bound n (segmentCount n threads) j) (bound n (segmentCount n threads) (j + 1)) k := by
  rcases h with h | ⟨hlow, hk⟩
  · exact (ownIn_segOwn hj).1 h
  · rw [bounds_getD hj.le] at hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have h5 := firstIter_le_bound n (segmentCount n threads) j
    simp only [firstIter] at h5
    exact Prediction.seed_owned p (by omega) (bound_lt_succ (segmentCount_le n threads) hj)
      (prep_args hq a ha).1 hlow

omit [SharedGPowTable T] in
/-- Two segments own no common cell. -/
theorem owns_unique (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    {j j' k : Nat} (hj : j < segmentCount n threads) (hj' : j' < segmentCount n threads)
    (h : p.Owns (bound n (segmentCount n threads) j) (bound n (segmentCount n threads) (j + 1)) k)
    (h' : p.Owns (bound n (segmentCount n threads) j') (bound n (segmentCount n threads) (j' + 1))
      k) : j = j' := by
  obtain ⟨h2, hn⟩ := prep_segs hq
  have hle : ∀ i, i ≤ segmentCount n threads → bound n (segmentCount n threads) i ≤ n :=
    fun i hi ↦ (bound_le_last (by omega) hn hi).trans (Nat.sub_le n 1)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact ready_owns_disjoint Ar hq (bound_mono _ _ hlt) (bound_mono _ _ (Nat.le_succ _))
      (hle _ hj') h h'
  · exact ready_owns_disjoint Ar hq (bound_mono _ _ hlt) (bound_mono _ _ (Nat.le_succ _))
      (hle _ hj) h' h

omit [SharedGPowTable T] in
/-- The next segment's first frame holds no cell of segment `c` or an earlier one. -/
theorem next_not_owns (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    {c j k : Nat} (hc : c < segmentCount n threads) (hj : j ≤ c)
    (hk : p.InNext (bound n (segmentCount n threads) (c + 1)) k)
    (h : p.Owns (bound n (segmentCount n threads) j) (bound n (segmentCount n threads) (j + 1)) k) :
    False := by
  obtain ⟨h2, hn⟩ := prep_segs hq
  have hl : bound n (segmentCount n threads) (c + 1) ≤ n - 1 :=
    bound_le_last (by omega) hn (by omega)
  have h5 := firstIter_le_bound n (segmentCount n threads) (c + 1)
  simp only [firstIter] at h5
  have hd : bound n (segmentCount n threads) (c + 1) + 1 ≤ n := by omega
  have h2b : 2 ≤ bound n (segmentCount n threads) (c + 1) := by omega
  exact ready_owns_disjoint Ar hq (bound_mono _ _ (by omega : j + 1 ≤ c + 1)) (Nat.le_succ _)
    hd h (Prediction.next_owned p h2b (Nat.lt_succ_self _) hk)

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- A later segment's first frame is unwritten at the dispatch's start (`unseenIsEmpty`). -/
theorem unseen_next (hq : prep (execDriver plan) threads s (.ready p n v)) {c k : Nat}
    (hc : c + 1 < segmentCount n threads)
    (hk : p.InNext (bound n (segmentCount n threads) (c + 1)) k) :
    (v.1.cells k).state = .unwritten := by
  obtain ⟨_, _, -, -, -, -, -, -, hun⟩ := prep_ready hq
  have hun' : unseenIsEmpty v p (bounds n (segmentCount n threads)) = true := hun
  unfold unseenIsEmpty at hun'
  simp only [Bool.and_eq_true, List.all_eq_true] at hun'
  have hmem : bound n (segmentCount n threads) (c + 1) ∈
      ((bounds n (segmentCount n threads)).drop 1).dropLast := by
    rw [List.mem_iff_getElem]
    refine ⟨c, by simp [bounds]; omega, ?_⟩
    simp [bounds, List.getElem_dropLast]
  have hr : k ∈ cellRange (max (p.start (bound n (segmentCount n threads) (c + 1))).fp low)
      ((p.start (bound n (segmentCount n threads) (c + 1))).fp + p.stride) := by
    unfold Prediction.InNext at hk
    simp only [cellRange, List.mem_range'_1]
    omega
  have := hun'.2 _ hmem k hr
  simp only [touched, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq] at this
  exact this.1

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- A segment's cell lies at or above `parLo`. -/
theorem parLo_le {j k : Nat}
    (hj : j < segmentCount n threads)
    (h : p.Owns (bound n (segmentCount n threads) j) (bound n (segmentCount n threads) (j + 1)) k) :
    parLo p (bounds n (segmentCount n threads)) ≤ k := by
  have ha : (bounds n (segmentCount n threads)).headD 0 = bound n (segmentCount n threads) 0 := by
    rw [List.headD_eq_getD, bounds_getD (Nat.zero_le _)]
  have hb : (bounds n (segmentCount n threads)).getLastD 0 =
      bound n (segmentCount n threads) (segmentCount n threads) := by
    simp [bounds, List.getLastD_eq_getLast?, List.getLast?_range]
  have f0 := p.start_fp_mono (bound_mono n (segmentCount n threads) (Nat.zero_le j))
  have f1 := p.start_fp_mono 
    (bound_mono n (segmentCount n threads) (c := j + 1) (d := segmentCount n threads) hj)
  have n0 := p.start_nextFree_mono (bound_mono n (segmentCount n threads) (Nat.zero_le j))
  have n1 := p.start_nextFree_mono 
    (bound_mono n (segmentCount n threads) (c := j + 1) (d := segmentCount n threads) hj)
  unfold parLo
  rw [ha, hb]
  unfold Prediction.Owns at h
  rcases h with h | h
  · refine le_trans (List.min?_getD_le_of_mem (List.mem_map_of_mem
      (List.mem_filter.2 ⟨List.mem_cons_self, ?_⟩))) ?_
    · simp only [decide_eq_true_eq]; omega
    · dsimp only; omega
  · refine le_trans (List.min?_getD_le_of_mem (List.mem_map_of_mem
      (List.mem_filter.2 ⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩))) ?_
    · simp only [decide_eq_true_eq]; omega
    · dsimp only; omega

end Cells

/-! ## The segment's start -/

omit [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] in
/-- A segment's start holds at a cell what memory there decides. -/
theorem segInit_cells_congr {s s' : WalkState T} {p : Prediction Arg} {bs : List Nat} {c k : Nat}
    (h : s.1.cells k = s'.1.cells k) :
    (segInit s p bs c).1.1.cells k = (segInit s' p bs c).1.1.cells k := by
  simp only [segInit]
  split
  · exact h
  · suffices ∀ (l : List (Nat × Cell)) (m m' : Mem T), m.cells k = m'.cells k →
        (l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m).cells k =
          (l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m').cells k from
      this _ _ _ h
    intro l
    induction l with
    | nil => exact fun _ _ h ↦ h
    | cons x l ih =>
      intro m m' h
      refine ih _ _ ?_
      dsimp only
      split
      · simp only [Mem.cells_setCell]
        split
        · rfl
        · exact h
      · exact h

omit [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] in
/-- A segment's start holds at a cell memory's cell or a predicted argument. -/
theorem segInit_cells_cases (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c k : Nat) :
    (segInit s p bs c).1.1.cells k = s.1.cells k ∨
      ∃ x ∈ predArgs p (bs.getD c 0), (segInit s p bs c).1.1.cells k = x.2 := by
  simp only [segInit]
  split
  · exact .inl rfl
  · suffices ∀ (l : List (Nat × Cell)) (m : Mem T),
        (m.cells k = s.1.cells k ∨ ∃ x ∈ predArgs p (bs.getD c 0), m.cells k = x.2) →
        (∀ x ∈ l, x ∈ predArgs p (bs.getD c 0)) →
        (l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m).cells k =
            s.1.cells k ∨ ∃ x ∈ predArgs p (bs.getD c 0),
          (l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m).cells k = x.2 from
      this _ _ (.inl rfl) fun _ h ↦ h
    intro l
    induction l with
    | nil => exact fun _ h _ ↦ h
    | cons x l ih =>
      intro m h hl
      refine ih _ ?_ fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
      dsimp only
      split
      · simp only [Mem.cells_setCell]
        split
        · exact .inr ⟨x, hl x List.mem_cons_self, rfl⟩
        · exact h
      · exact h

omit [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] in
/-- A merge checked the segment's seeds against memory. -/
theorem segMerge_seeds {m m' : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (h : segMerge m g p b last = some m') :
    ∀ x ∈ g.2.1.seeds, memCell m.1 x.1 = x.2 := by
  obtain ⟨mm, run, ks⟩ := m
  obtain ⟨r, seg, lanes⟩ := g
  intro x hx
  by_contra hne
  have hany : seg.seeds.any (fun x ↦ memCell mm x.1 != x.2) = true :=
    List.any_eq_true.2 ⟨x, hx, by simpa using hne⟩
  simp [segMerge, hany] at h

omit [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] in
/-- A cell not written under `MemRel` holds `0`. -/
theorem word_zero_of_memRel {u : Mem T} {σ : Exec.Mem} (h : MemRel u σ) {k : Nat}
    (hk : (u.cells k).state ≠ .written) : (u.cells k).word = 0 := by
  rw [h.word]
  have hs := h.state k
  unfold Exec.Mem.peek
  unfold Execute.sstate at hs
  rcases hg : σ.get k with _ | x
  · rfl
  · rw [hg] at hs; exact absurd hs hk

omit [SharedGPowTable T] in
/-- **A segment starts clean**: past `used`, segment `c` sees its predicted arguments, written,
or the dispatch start's cells, unwritten; the earlier segments' cells there it sees as another's. -/
theorem segInit_cleanY (Ar : Arms T) {plan : Plan} {threads : Nat} {s v si : WalkState T}
    {p : Prediction Arg} {n c : Nat}
    (hq : prep (execDriver plan) threads s (.ready p n v)) (hcv : v.1.Clean)
    (hc : c < segmentCount n threads)
    (hsi : MemOff (fun k ↦ ∃ j, 0 ≤ j ∧ j < 0 + c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) (dispatchStart plan v p n).1 si.1) :
    (toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).Clean := by
  set segs := segmentCount n threads with hsegs
  set bs := bounds n segs with hbs
  set s0 := dispatchStart plan v p n with hs0
  set y := toSegMem (segInit si p bs c) with hy
  have hown : ∀ k, y.own k = true ↔ p.Owns (bound n segs c) (bound n segs (c + 1)) k :=
    fun k ↦ ownIn_segOwn hc
  have hnext : ∀ k, inRange y.seg.next k = true ↔ p.InNext (bound n segs (c + 1)) k := by
    intro k
    simp only [hy, toSegMem, segInit, inRange, hbs, bounds_getD (Nat.succ_le_of_lt hc : c + 1 ≤ _),
      Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Prediction.InNext]
  have hforeign : ∀ k j, j < segs → p.Owns (bound n segs j) (bound n segs (j + 1)) k →
      inRange y.seg.next k = false → y.foreign k = true := by
    intro k j hj h hn
    have hl := owns_low h
    have hp := parLo_le hj h
    simp only [SegMem.foreign, hn, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨hl, hp⟩
  have hmemOff : ∀ k, y.own k = false → y.mem.cells k = si.1.cells k := by
    intro k hk
    refine (segInit_frame si p bs c).1.1 k fun h ↦ ?_
    have := (hown k).2 (segCells_owns hq hc h)
    rw [hk] at this
    cases this
  have hsiOff : ∀ k, (∀ j, j < c → ¬ p.Owns (bound n segs j) (bound n segs (j + 1)) k) →
      si.1.cells k = s0.1.cells k := by
    intro k hk
    refine hsi.1 k fun hx ↦ ?_
    obtain ⟨j, -, hj, h⟩ := hx
    exact hk j (by omega) (segCells_owns hq (by omega) h)
  have hused : si.1.used = v.1.used := by
    have := congrArg Mem.used hsi.2
    exact this
  -- Past `used`, segment `c` sees its arguments, written, or the dispatch start's
  -- cells, unwritten; the earlier segments' cells there it sees as another's.
  have hargW : ∀ x ∈ predArgs p (bs.getD c 0), x.2.state = .written := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact (prep_args hq a ha).2
  have hm' : ∀ i, v.1.used ≤ i → si.1.cells i = Cell.unwritten ∨
      (y.foreign i = true ∧ y.own i = false) := by
    intro i hi
    by_cases hE : ∃ j, j < c ∧ p.Owns (bound n segs j) (bound n segs (j + 1)) i
    · obtain ⟨j, hj, h⟩ := hE
      have hown' : y.own i = false := by
        cases ho : y.own i
        · rfl
        · have := owns_unique Ar hq (by omega) hc h ((hown i).1 ho)
          omega
      refine .inr ⟨hforeign i j (by omega) h ?_, hown'⟩
      cases hn : inRange y.seg.next i
      · rfl
      · exact (next_not_owns Ar hq hc hj.le ((hnext i).1 hn) h).elim
    · left
      rw [hsiOff i fun j hj h ↦ hE ⟨j, hj, h⟩]
      exact hcv i hi
  have hyused : y.mem.used = v.1.used := by
    have := congrArg Mem.used (segInit_frame si p bs c).1.2
    exact this.trans hused
  refine ⟨fun i hi ↦ ?_, fun _ _ h ↦ by simp [hy, toSegMem, segInit] at h⟩
  have hi' : v.1.used ≤ i := by
    unfold SegMem.used at hi
    rw [← hyused]
    exact le_trans (le_max_right _ _) hi
  unfold SegMem.view
  cases ho : y.own i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    show (y.fresh i).state ≠ .linked
    unfold SegMem.fresh
    rcases hf : (y.seg.seeds.find? (·.1 == i)).map (·.2) with _ | seed
    · rw [hf]
      dsimp only
      by_cases hn : inRange y.seg.next i = true
      · simp [hn, Cell.unwritten]
      by_cases hfo : y.foreign i = true
      · simp [hfo, Cell.unwritten]
      have hn' : inRange y.seg.next i = false := by simpa using hn
      have hfo' : y.foreign i = false := by simpa using hfo
      simp only [hn', hfo', Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [hmemOff i ho]
        rcases hm' i hi' with h | ⟨h, -⟩
        · rw [h]; simp [Cell.unwritten]
        · rw [h] at hfo'; cases hfo'
      · simp [Cell.unwritten]
    · rw [hf]
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hf
      have hmem := List.mem_of_find?_eq_some hx
      simp only [hy, toSegMem, segInit, List.mem_filter] at hmem
      rw [hargW x hmem.1]
      simp
  · simp only [↓reduceIte]
    rcases segInit_cells_cases si p bs c i with h | ⟨x, hx, h⟩
    · rw [show y.mem.cells i = si.1.cells i from h]
      rcases hm' i hi' with h' | ⟨-, h'⟩
      · rw [h']; simp [Cell.unwritten]
      · rw [ho] at h'; cases h'
    · rw [show y.mem.cells i = x.2 from h, hargW x hx]
      simp

/-- **E1: a segment's start against the serial state.** For segment `c` of a dispatch from `v`,
whose merges so far reached `m`, related (`MergeRel`) to the serial `t`: the segment's machine at
its start, `segInit si`, is in the lockstep relation with `t`'s memory, for any record of the merge
whose base holds `t`'s statement memory `σt` (E2's `hbase`). Its own cells are `t`'s
(`MergeRel.cellsNow`, the earlier segments' cells being others); its seeds are `t`'s (the merge's
seed check, `MergeRel.cellsOut`); any other cell it can see is the dispatch start's, which `t`
keeps (`StartKept`); the held frame, the next segment's first, is unwritten in `t` as at the
dispatch's start (`MergeRel.cellsAfter`, `unseenIsEmpty`). Segment `c`'s pieces (`hsi`, `hw`) are
`runSegs_get`'s at index `c`. -/
theorem segSim_init (Ar : Arms T) {plan : Plan} {threads : Nat}
    {s v s' m t m' si si' : WalkState T} {p : Prediction Arg} {n : Nat} {gs : List SegOut}
    {c : Nat} {g : SegOut} {σv σt : Exec.Mem}
    (hq : prep (execDriver plan) threads s (.ready p n v))
    (hm : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hkept : StartKept (dispatchStart plan v p n) p (bounds n (segmentCount n threads)) 0 t)
    (hσt : MemRel t.1 σt) (htab : LawfulGPowTable.Inv t.1.g) (hct : t.1.Clean)
    (hσv : MemRel v.1 σv) (hgv : LawfulGPowTable.Inv v.1.g) (hcv : v.1.Clean)
    (hc : c < segmentCount n threads)
    (hsi : MemOff (fun k ↦ ∃ j, 0 ≤ j ∧ j < 0 + c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) (dispatchStart plan v p n).1 si.1)
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hmerge : segMerge m g p (bound n (segmentCount n threads) (c + 1))
      (Nat.beq (c + 1) (segmentCount n threads)) = some m')
    (view : MergeView g.2.1.events.toList (ownIn g.2.1.own) si'.1.cells g.2.1.links
      (if Nat.beq (c + 1) (segmentCount n threads) then (0, 0) else g.2.1.next))
    (hbase : Sub (memAbs σt) (view.record [])) :
    SegSim ⟨t.1, σt, g.2.1.events.toList, ownIn g.2.1.own, si'.1.cells, g.2.1.links,
      if Nat.beq (c + 1) (segmentCount n threads) then (0, 0) else g.2.1.next, view,
      (dispatchStart plan v p n).1.g⟩ t.1
      (toSegMem (segInit si p (bounds n (segmentCount n threads)) c)) := by
  set segs := segmentCount n threads with hsegs
  set bs := bounds n segs with hbs
  set s0 := dispatchStart plan v p n with hs0
  set y := toSegMem (segInit si p bs c) with hy
  -- Ownership of segment `c`, and the cells no segment owns.
  have hown : ∀ k, y.own k = true ↔ p.Owns (bound n segs c) (bound n segs (c + 1)) k :=
    fun k ↦ ownIn_segOwn hc
  have hnext : ∀ k, inRange y.seg.next k = true ↔ p.InNext (bound n segs (c + 1)) k := by
    intro k
    simp only [hy, toSegMem, segInit, inRange, hbs, bounds_getD (Nat.succ_le_of_lt hc : c + 1 ≤ _),
      Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Prediction.InNext]
  have hforeign : ∀ k j, j < segs → p.Owns (bound n segs j) (bound n segs (j + 1)) k →
      inRange y.seg.next k = false → y.foreign k = true := by
    intro k j hj h hn
    have hl := owns_low h
    have hp := parLo_le hj h
    simp only [SegMem.foreign, hn, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨hl, hp⟩
  -- A cell segment `c` does not own is memory's at its start.
  have hmemOff : ∀ k, y.own k = false → y.mem.cells k = si.1.cells k := by
    intro k hk
    refine (segInit_frame si p bs c).1.1 k fun h ↦ ?_
    have := (hown k).2 (segCells_owns hq hc h)
    rw [hk] at this
    cases this
  -- A cell no earlier segment owns is the dispatch start's in `si`.
  have hsiOff : ∀ k, (∀ j, j < c → ¬ p.Owns (bound n segs j) (bound n segs (j + 1)) k) →
      si.1.cells k = s0.1.cells k := by
    intro k hk
    refine hsi.1 k fun hx ↦ ?_
    obtain ⟨j, -, hj, h⟩ := hx
    exact hk j (by omega) (segCells_owns hq (by omega) h)
  -- A cell no segment owns is in no later segment's cells.
  have hnotLater : ∀ k, (∀ j, j < segs → ¬ p.Owns (bound n segs j) (bound n segs (j + 1)) k) →
      ∀ {c'}, ¬ Later p bs c' k := by
    rintro k hk c' ⟨j, -, hj, h⟩
    have hj' : j < segs := by rw [hbs, bounds_length] at hj; omega
    exact hk j hj' (segCells_owns hq hj' h)
  -- A cell the segment sees from memory, neither its own, the next frame's, nor another's.
  have hplain : ∀ k, y.own k = false → inRange y.seg.next k = false → y.foreign k = false →
      (∀ j, j < segs → ¬ p.Owns (bound n segs j) (bound n segs (j + 1)) k) ∧
        y.mem.cells k = s0.1.cells k := by
    intro k hk hn hf
    have hno : ∀ j, j < segs → ¬ p.Owns (bound n segs j) (bound n segs (j + 1)) k :=
      fun j hj h ↦ by rw [hforeign k j hj h hn] at hf; cases hf
    exact ⟨hno, (hmemOff k hk).trans (hsiOff k fun j hj ↦ hno j (by omega))⟩
  -- The seeds the merge checked are the segment's.
  have hfixed := (Prod.mk.inj (segWalk_fixed hw)).imp Eq.symm Eq.symm
  have hseeds : y.seg.seeds = g.2.1.seeds := hfixed.1
  have hseedck := segMerge_seeds hmerge
  -- A seed lies below `low`, in no segment's cells.
  have hseedLow : ∀ x ∈ y.seg.seeds, x.1 < low := by
    intro x hx
    simp only [hy, toSegMem, segInit, List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  have hseedCell : ∀ x ∈ y.seg.seeds, memCell t.1 x.1 = x.2 := by
    intro x hx
    have hnl : ¬ Later p bs c x.1 := hnotLater x.1 fun j _ h ↦ by
      have := owns_low h; have := hseedLow x hx; omega
    rw [← hseedck x (hseeds ▸ hx)]
    simp only [memCell, Mem.covered, hm.used, hm.cellsOut x.1 hnl]
  have hfind : ∀ k seed, (y.seg.seeds.find? (·.1 == k)).map (·.2) = some seed →
      memCell t.1 k = seed := by
    intro k seed h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    have hmem := List.mem_of_find?_eq_some hx
    have hk := List.find?_some hx
    simp only [beq_iff_eq] at hk
    rw [← hk]
    exact hseedCell x hmem
  -- Segment `c`'s own cells are `t`'s: as segment `c` started, from `si` or `s0` alike.
  have hownEq : ∀ k, y.own k = true → t.1.cells k = y.mem.cells k := by
    intro k hk
    have ho := (hown k).1 hk
    rw [hm.cellsNow (by rw [hbs, bounds_length]; omega) k (Or.inl hk)]
    refine segInit_cells_congr (hsiOff k fun j hj h ↦ ?_).symm
    have := owns_unique Ar hq (by omega) hc h ho
    omega
  -- A cell written in `t`'s memory is covered.
  have hcov : ∀ k (x : Cell), t.1.cells k = x → x.state = .written →
      t.1.isWritten k = true ∧ t.1.word k = x.word := by
    intro k x hx hxw
    have hlt : k < t.1.used := by
      by_contra hge
      have := hct k (Nat.le_of_not_lt hge)
      rw [hx] at this
      rw [this] at hxw
      cases hxw
    simp [Mem.isWritten, Mem.word, Mem.covered, hlt, hx, hxw]
  have hused : si.1.used = v.1.used := by
    have := congrArg Mem.used hsi.2
    exact this
  -- The held frame: the next segment's first frame, unless segment `c` is the last.
  have hheld : ∀ k, inRange (if Nat.beq (c + 1) segs then (0, 0) else g.2.1.next) k = true →
      c + 1 < segs ∧ p.InNext (bound n segs (c + 1)) k := by
    intro k hk
    cases hb : Nat.beq (c + 1) segs
    · have hgn : g.2.1.next = y.seg.next := hfixed.2.symm
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hgn] at hk
      have hne : c + 1 ≠ segs := fun h ↦ by rw [h, Nat.beq_refl] at hb; cases hb
      exact ⟨by omega, (hnext k).1 hk⟩
    · rw [hb] at hk
      simp [inRange] at hk
  -- The held frame is unwritten in `t`, as at the dispatch's start.
  have hheldT : ∀ k, inRange (if Nat.beq (c + 1) segs then (0, 0) else g.2.1.next) k = true →
      (t.1.cells k).state = .unwritten := by
    intro k hk
    obtain ⟨hc1, hin⟩ := hheld k hk
    have h2 : 2 ≤ bound n segs (c + 1) := by
      have := firstIter_le_bound n segs (c + 1)
      simp only [firstIter] at this
      omega
    have ho1 := Prediction.next_owned p h2 (bound_lt_succ (segmentCount_le n threads) hc1) hin
    have hnc : ¬ SegCells p bs c k := fun h' ↦ by
      have := owns_unique Ar hq hc hc1 (segCells_owns hq hc h') ho1
      omega
    have hL : Later p bs (c + 1) k :=
      ⟨c + 1, le_rfl, by rw [hbs, bounds_length]; omega, .inl ((ownIn_segOwn hc1).2 ho1)⟩
    rw [hm.cellsAfter k hL hnc]
    exact unseen_next hq hc1 hin
  refine
    { ownEq := fun k hk _ ↦ by rw [hownEq k hk]; exact ⟨rfl, rfl⟩
      ownCount := fun k hk ↦ by rw [hownEq k hk]
      overWritten := fun k o _ h _ ↦ by simp [hy, toSegMem, segInit] at h
      overCount := fun k o _ h ↦ by simp [hy, toSegMem, segInit] at h
      freshCount := fun _ _ _ ↦ rfl
      freshWritten := ?_
      unwrittenZero := ?_
      overMono := fun k o h ↦ by simp [hy, toSegMem, segInit] at h
      overKeys := fun k o h ↦ by simp [hy, toSegMem, segInit] at h
      used := (Nat.max_zero _).symm
      counts := by simp [overMax, hy, toSegMem, segInit]
      reads := rfl
      heldUnwritten := fun k hk _ _ ↦ by
        have := hheldT k hk
        by_cases hlt : k < t.1.used <;> simp [Mem.isWritten, Mem.covered, hlt, this]
      heldLinks := fun k j hk _ _ hj ↦ by
        obtain ⟨⟨cl, hcl, -⟩, heq⟩ := hσt.links j k hj
        have hs := hσt.state k
        rw [hheldT k hk] at hs
        unfold Execute.sstate at hs
        rw [heq, hcl] at hs
        split at hs <;> simp at hs
      overOwn := fun k o h ↦ by simp [hy, toSegMem, segInit] at h
      overUsed := fun k o h ↦ by simp [hy, toSegMem, segInit] at h
      heldNext := fun k hk ↦ (hnext k).2 (hheld k hk).2
      untouched := fun _ _ _ _ _ _ ↦ rfl
      spec := ⟨σt, memAbs σt, hσt, Reorder.Models.ofMem ⟨hσt.wf, hσt.above⟩, hbase,
        fun k j hj ↦ by simp [hy, toSegMem, segInit] at hj, ⟨fun _ _ h ↦ h, fun _ _ h _ ↦ .inl h⟩,
        fun _ _ h ↦ by simp [hy, toSegMem, segInit] at h,
        fun _ _ h ↦ by simp [hy, toSegMem, segInit] at h⟩
      own := by
        funext k
        show ownIn (segInit si p bs c).2.2.1.own k = ownIn g.2.1.own k
        rw [(segWalk_frame hw).1]
      cleanU := hct
      cleanY := segInit_cleanY Ar hq hcv hc hsi
      tableU := htab
      shared := ?_
      sharedInv := ?_
      cache := fun x k h ↦ by simp [hy, toSegMem, segInit] at h }
  · -- freshWritten: a seed is `t`'s; another cell it sees is the start's, which `t` kept.
    intro k hk _ hwr
    unfold SegMem.fresh at hwr ⊢
    rcases hf : (y.seg.seeds.find? (·.1 == k)).map (·.2) with _ | seed
    · rw [hf] at hwr ⊢
      dsimp only at hwr ⊢
      by_cases hn : inRange y.seg.next k = true
      · simp [hn, Cell.unwritten] at hwr
      by_cases hfo : y.foreign k = true
      · simp [hfo, Cell.unwritten] at hwr
      have hn' : inRange y.seg.next k = false := by simpa using hn
      have hfo' : y.foreign k = false := by simpa using hfo
      simp only [hn', hfo', Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hwr ⊢
      by_cases hpg : k / Execute.page < y.mem.pages
      · simp only [hpg, ↓reduceIte] at hwr ⊢
        obtain ⟨hno, hcell⟩ := hplain k hk hn' hfo'
        rw [hcell] at hwr ⊢
        obtain ⟨h1, h2⟩ := hkept k (hnotLater k hno) hwr
        obtain ⟨h3, h4⟩ := hcov k _ rfl h1
        exact ⟨h3, h4.trans h2⟩
      · simp [hpg, Cell.unwritten] at hwr
    · rw [hf] at hwr ⊢
      have hs := hfind k seed hf
      unfold memCell Mem.covered at hs
      split at hs
      · exact hcov k _ hs hwr
      · subst hs
        simp [Cell.unwritten] at hwr
  · -- unwrittenZero: a seed is `t`'s; another cell is the start's or unwritten.
    intro k hk hnw
    have hv : y.view k = y.fresh k := by
      unfold SegMem.view
      simp only [hk, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hv] at hnw ⊢
    unfold SegMem.fresh at hnw ⊢
    rcases hf : (y.seg.seeds.find? (·.1 == k)).map (·.2) with _ | seed
    · rw [hf] at hnw ⊢
      dsimp only at hnw ⊢
      by_cases hn : inRange y.seg.next k = true
      · simp [hn, Cell.unwritten]
      by_cases hfo : y.foreign k = true
      · simp [hfo, Cell.unwritten]
      have hn' : inRange y.seg.next k = false := by simpa using hn
      have hfo' : y.foreign k = false := by simpa using hfo
      simp only [hn', hfo', Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hnw ⊢
      by_cases hpg : k / Execute.page < y.mem.pages
      · simp only [hpg, ↓reduceIte] at hnw ⊢
        rw [(hplain k hk hn' hfo').2] at hnw ⊢
        exact word_zero_of_memRel hσv hnw
      · simp [hpg, Cell.unwritten]
    · rw [hf] at hnw ⊢
      have hs := hfind k seed hf
      unfold memCell Mem.covered at hs
      split at hs
      · rw [← hs] at hnw ⊢
        exact word_zero_of_memRel hσt hnw
      · rw [← hs]
        rfl
  · -- shared: the segment's table is the dispatch's.
    have h1 := congrArg Mem.g (segInit_frame si p bs c).1.2
    have h2 := congrArg Mem.g hsi.2
    exact h1.trans h2
  · -- sharedInv: the dispatch grew a good table below `maxIndex`.
    show LawfulGPowTable.Inv s0.1.g
    obtain ⟨_, _, -, -, -, hq', -, -, -⟩ := prep_ready hq
    obtain ⟨-, -, -, hreach⟩ := qualifies_eq_true.mp hq'
    exact LawfulGPowTable.inv_growTo hgv
      (lt_trans hreach (by decide : Execute.maxCells < Execute.maxIndex))

end

end ProverAsm.Model.Segments
