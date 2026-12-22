module

public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.E2c
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Segments.Sim.Hist

/-!
# The hypotheses of `segSpec` and of the merge's view (E2c) in the merge's step

`mergeInv_step` builds the merge's view (`mergeView`, E2c) and the serial record at the segment's
end (`segSpec`) from the merge's invariant at segment `c` and segment `c`'s run. Their hypotheses
on the merge's memory before its events (`mergeMem0'`):

- `mergeMem0'_touched_t` (`segSpec`'s `hR0t`): a serial link of a cell to itself is matched by a
  link from the cell in the merged memory (`MergeRel.linksSelfOut`), which `mergeMem0'` keeps.
- `mergeMem0'_touched_own` (`hR0o`): `mergeMem0'` installs the own links between own cells.
- `ownEnd_mergeMem0'` (E2c's `hown`): an own cell written at the segment's end is written in
  `mergeMem0'` with its word. Its cell is the segment's in the merged memory (`cellsLater`,
  `hoff`). It is covered: a cell the segment changed lies below the segment's `used` (`Keep`), and
  one it did not is the serial `t`'s at the segment's start (`cellsNow`), below `t`'s `used`.
- `held_put_written` (E2c's `hs`): a held cell the segment stored `v` in holds `v` at its end
  (`Keep`), which the merge checked against the next segment's predicted argument, written in the
  merged memory (`hheldM`, SegE3's `held_merged`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover Relation
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState GPowTable LawfulGPowTable
  Preserves walkStepM_pres Arms)
open Reorder

@[expose] public section

namespace SegMem

variable {T : Type}

/-! ## What a segment's walk keeps -/

/-- The links lead below the segment's `used`. -/
def LB (s : SegMem T) : Prop := ∀ c p, p ∈ s.seg.links c → p < s.seg.used

/-- Each store event of `X` on a cell not its own: the overlay holds the cell, written with the
stored word. -/
def PutW (s : SegMem T) (X : List Event) : Prop :=
  ∀ c v, Event.put c v ∈ X → s.own c = false →
    (s.seg.overlay c).isSome ∧ (s.view c).state = .written ∧ (s.view c).word = v

/-- **What a segment's operations keep**: its own ranges, `used` only grows, memory changes only
below `used`, the overlay only grows, a written cell keeps its word, and each new store event's
cell holds the stored word. -/
structure Keep (s s' : SegMem T) : Prop where
  own : s'.own = s.own
  used : s.seg.used ≤ s'.seg.used
  cells : ∀ k, s'.mem.cells k ≠ s.mem.cells k → k < s'.seg.used
  over : ∀ k, (s.seg.overlay k).isSome → (s'.seg.overlay k).isSome
  written : ∀ k, (s.view k).state = .written →
    (s'.view k).state = .written ∧ (s'.view k).word = (s.view k).word
  events : ∃ X, s'.seg.events.toList = s.seg.events.toList ++ X ∧ PutW s' X

namespace Keep

variable {s s' s'' : SegMem T}

theorem PutW.keep {X : List Event} (h : PutW s X) (hk : Keep s s') : PutW s' X := by
  intro c v hc ho
  rw [hk.own] at ho
  obtain ⟨h1, h2, h3⟩ := h c v hc ho
  obtain ⟨h4, h5⟩ := hk.written c h2
  exact ⟨hk.over c h1, h4, h5.trans h3⟩

theorem refl (s : SegMem T) : Keep s s :=
  ⟨rfl, le_rfl, fun _ h ↦ absurd rfl h, fun _ ↦ id, fun _ h ↦ ⟨h, rfl⟩,
    ⟨[], by simp, fun _ _ h ↦ by cases h⟩⟩

theorem trans (h : Keep s s') (h' : Keep s' s'') : Keep s s'' := by
  refine ⟨h'.own.trans h.own, h.used.trans h'.used, fun k hk ↦ ?_,
    fun k hk ↦ h'.over k (h.over k hk),
    fun k hk ↦ ?_, ?_⟩
  · by_cases e : s'.mem.cells k = s.mem.cells k
    · exact h'.cells k (by rwa [e])
    · exact lt_of_lt_of_le (h.cells k e) h'.used
  · obtain ⟨a, b⟩ := h.written k hk
    obtain ⟨c, d⟩ := h'.written k a
    exact ⟨c, d.trans b⟩
  · obtain ⟨X, hX, hP⟩ := h.events
    obtain ⟨Y, hY, hQ⟩ := h'.events
    refine ⟨X ++ Y, by rw [hY, hX, List.append_assoc], fun c v hc ho ↦ ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact PutW.keep hP h' c v hc ho
    · exact hQ c v hc ho

/-- A step that changes no cell the segment sees, nor memory, and records no store. -/
theorem of_same (ho : s'.own = s.own) (hu : s.seg.used ≤ s'.seg.used)
    (hm : s'.mem.cells = s.mem.cells)
    (hov : ∀ k, (s.seg.overlay k).isSome → (s'.seg.overlay k).isSome) (hv : s'.view = s.view)
    (he : ∃ X, s'.seg.events.toList = s.seg.events.toList ++ X ∧ ∀ c v, Event.put c v ∉ X) :
    Keep s s' := by
  obtain ⟨X, hX, hn⟩ := he
  exact ⟨ho, hu, fun k hk ↦ absurd (by rw [hm]) hk, hov, fun k hk ↦ by rw [hv]; exact ⟨hk, rfl⟩,
    ⟨X, hX, fun c v hc ↦ absurd hc (hn c v)⟩⟩

end Keep

open Keep

/-- One step's facts in the walk: from links below `used`, the step keeps `Keep`, and the links
stay below `used`. -/
def Step (s s' : SegMem T) : Prop := LB s → Keep s s' ∧ LB s'

theorem Step.trans {s s' s'' : SegMem T} (h : Step s s') (h' : Step s' s'') : Step s s'' :=
  fun hl ↦ let ⟨a, b⟩ := h hl; let ⟨c, d⟩ := h' b; ⟨a.trans c, d⟩

theorem Step.of_keep {s s' : SegMem T} (hk : Keep s s')
    (hl : ∀ c p, p ∈ s'.seg.links c → p ∈ s.seg.links c) : Step s s' :=
  fun hb ↦ ⟨hk, fun c p hp ↦ lt_of_lt_of_le (hb c p (hl c p hp)) hk.used⟩

theorem Step.refl (s : SegMem T) : Step s s := .of_keep (.refl s) fun _ _ ↦ id

variable {s : SegMem T}

theorem keep_ensure (s : SegMem T) (c : Nat) : Keep s (s.ensure c) :=
  .of_same rfl (le_max_left _ _) rfl (fun _ ↦ id) rfl
    ⟨[], by simp [SegMem.ensure], fun _ _ h ↦ by cases h⟩

theorem step_ensure (s : SegMem T) (c : Nat) : Step s (s.ensure c) :=
  .of_keep (keep_ensure s c) fun _ _ ↦ id

theorem keep_abandon (s : SegMem T) : Keep s s.abandon :=
  .of_same rfl le_rfl rfl (fun _ ↦ id) rfl ⟨[], by simp [abandon], fun _ _ h ↦ by cases h⟩

theorem keep_event (s : SegMem T) (e : Event) (he : ∀ c v, e ≠ .put c v) : Keep s (s.event e) :=
  .of_same rfl le_rfl rfl (fun _ ↦ id) rfl
    ⟨[e], by simp [event], fun c v h ↦ by simp only [List.mem_singleton] at h; exact he c v h.symm⟩

theorem keep_over (s : SegMem T) (c : Nat) : Keep s (s.over c).2 := by
  refine .of_same (over_own s c) (le_of_eq (over_seg_used s c).symm)
    (congrArg Mem.cells (over_mem s c)) (fun k hk ↦ ?_) (over_view s c)
    ⟨[], by rw [(over_rest s c).2.2.1]; simp, fun _ _ h ↦ by cases h⟩
  rcases over_overlay s c with ⟨ho, -⟩ | ⟨-, ho, -⟩
  · rw [ho]; exact hk
  · rw [ho]; unfold setAt; split
    · rfl
    · exact hk

theorem keep_slot (s : SegMem T) (c : Nat) : Keep s (s.slot c).2 := by
  unfold slot; split
  · exact .refl s
  · exact keep_over s c

theorem slot_links_sub (s : SegMem T) (c : Nat) :
    ∀ k p, p ∈ (s.slot c).2.seg.links k → p ∈ s.seg.links k :=
  fun k p hp ↦ by rwa [slot_links] at hp

theorem step_slot (s : SegMem T) (c : Nat) : Step s (s.slot c).2 :=
  .of_keep (keep_slot s c) (slot_links_sub s c)

/-- A write through `slot`'s reference, below `used` if own, which keeps a written cell's
word. -/
theorem keep_setSlot (s : SegMem T) (c : Nat) (x : Cell)
    (he : s.own c = true ∨ (s.seg.overlay c).isSome) (hc : s.own c = true → c < s.seg.used)
    (hx : (s.view c).state = .written → x.state = .written ∧ x.word = (s.view c).word) :
    Keep s (s.setSlot c x) := by
  have hv := setSlot_view (s := s) x he
  refine ⟨setSlot_own c x, le_of_eq (setSlot_seg_used c x).symm, fun k hk ↦ ?_, fun k hk ↦ ?_,
    fun k hk ↦ ?_, ⟨[], ?_, fun _ _ h ↦ by cases h⟩⟩
  · rw [setSlot_seg_used]
    unfold setSlot at hk
    split at hk
    · rename_i ho
      by_cases e : k = c
      · subst e; exact hc ho
      · simp [Mem.setCell, e] at hk
    · exact absurd rfl hk
  · unfold setSlot
    split
    · exact hk
    · simp only [setAt]
      split
      · subst_vars; simpa using hk
      · exact hk
  · rw [hv]
    simp only [setAt]
    split
    · subst_vars; exact hx hk
    · exact ⟨hk, rfl⟩
  · unfold setSlot; split <;> simp

theorem setSlot_links_sub (s : SegMem T) (c : Nat) (x : Cell) :
    ∀ k p, p ∈ (s.setSlot c x).seg.links k → p ∈ s.seg.links k :=
  fun k p hp ↦ by rwa [setSlot_links] at hp

/-- A store below `used`. -/
theorem keep_store (s : SegMem T) (c : Nat) (v : E) (hc : c < s.seg.used) :
    Keep s (s.store c v).2 := by
  have h1 := keep_slot s c
  have he := slot_entered s c
  have hc' : (s.slot c).2.own c = true → c < (s.slot c).2.seg.used := fun _ ↦ by
    rw [slot_seg_used]; exact hc
  rw [store_eq]
  split
  · exact h1.trans (keep_abandon _)
  · rename_i hn
    dsimp only
    have h2 := keep_setSlot (s.slot c).2 c { s.view c with word := v, state := .written } he hc'
      (fun hw ↦ by
        rw [slot_view] at hw ⊢
        refine ⟨rfl, ?_⟩
        by_contra hne
        exact hn ⟨hw, fun e ↦ hne e.symm⟩)
    have hv : ((s.slot c).2.setSlot c { s.view c with word := v, state := .written }).view c =
        { s.view c with word := v, state := .written } := by
      rw [setSlot_view _ he]; simp [setAt]
    split
    · rename_i hne
      refine (h1.trans h2).trans ⟨rfl, le_rfl, fun _ h ↦ absurd rfl h, fun _ ↦ id,
        fun _ h ↦ ⟨h, rfl⟩, ⟨[.put c v], by simp [event], fun c' v' hc'' ho ↦ ?_⟩⟩
      simp only [List.mem_singleton, Event.put.injEq] at hc''
      rw [hc''.1] at ho ⊢
      rw [hc''.2]
      refine ⟨?_, by simp [view_event, hv], by simp [view_event, hv]⟩
      have ho' : (s.slot c).2.own c = false := by
        have := setSlot_own (s := (s.slot c).2) c { s.view c with word := v, state := .written }
        rw [← this]; exact ho
      have := he.resolve_left (by rw [ho']; exact Bool.false_ne_true)
      show ((s.slot c).2.setSlot c _).seg.overlay c |>.isSome
      unfold setSlot
      simp only [ho', Bool.false_eq_true, ↓reduceIte, setAt]
      simpa using this
    · exact h1.trans h2

theorem store_links_sub (s : SegMem T) (c : Nat) (v : E) :
    ∀ k p, p ∈ (s.store c v).2.seg.links k → p ∈ s.seg.links k :=
  fun k p hp ↦ by rwa [store_links] at hp

theorem keep_spreadTo (v : E) : ∀ (ps todo : List Nat) (s : SegMem T),
    (∀ p ∈ ps, p < s.seg.used) → Keep s (spreadTo v ps (todo, s)).2
  | [], _, s, _ => .refl s
  | p :: ps, todo, s, hps => by
    rw [spreadTo_cons]
    exact (keep_store s p v (hps p List.mem_cons_self)).trans
      (keep_spreadTo v ps _ _ fun q hq ↦ by
        rw [store_seg_used]; exact hps q (List.mem_cons_of_mem _ hq))

theorem keep_clearLinks (s : SegMem T) (c : Nat) : Keep s (s.clearLinks c) :=
  .of_same rfl le_rfl rfl (fun _ ↦ id) rfl ⟨[], by simp [clearLinks], fun _ _ h ↦ by cases h⟩

theorem step_spreadLoop (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    Step s (spreadLoop v n todo s)
  | 0, _, s => .refl s
  | _ + 1, [], s => .refl s
  | n + 1, c :: todo, s => by
    rw [spreadLoop_cons]
    refine Step.trans (fun hl ↦ ⟨?_, ?_⟩) (step_spreadLoop v n _ _)
    · exact (keep_clearLinks s c).trans (keep_spreadTo v _ _ _ fun p hp ↦ hl c p hp)
    · obtain ⟨h1, h2, h3⟩ := spreadTo_frame v (s.seg.links c) todo (s.clearLinks c)
      intro k p hp
      rw [h3] at hp
      rw [h1]
      change p ∈ setAt s.seg.links c [] k at hp
      unfold setAt at hp
      split at hp
      · cases hp
      · exact hl k p hp

theorem step_put (s : SegMem T) (c : Nat) (v : E) : Step s (s.put c v) := by
  unfold put
  dsimp only
  have h0 := step_ensure s c
  have hc : c < (s.ensure c).seg.used := by show c < max s.seg.used (c + 1); omega
  have h1 : Step (s.ensure c) ((s.ensure c).store c v).2 :=
    .of_keep (keep_store _ c v hc) (store_links_sub _ c v)
  refine h0.trans (h1.trans ?_)
  generalize ((s.ensure c).store c v) = r
  obtain ⟨l, s1⟩ := r
  dsimp only
  split
  · exact step_spreadLoop v _ _ _
  · exact .refl _

theorem keep_linkTo (s : SegMem T) (x y : Nat) : Keep s (s.linkTo x y) := by
  unfold linkTo
  dsimp only
  have h0 := keep_ensure s x
  have he := slot_entered (s.ensure x) x
  have hf := slot_fst (s.ensure x) x
  have h1 := keep_slot (s.ensure x) x
  have hu : ((s.ensure x).slot x).2.own x = true → x < ((s.ensure x).slot x).2.seg.used :=
    fun _ ↦ by rw [slot_seg_used]; show x < max s.seg.used (x + 1); omega
  have hv := slot_view (s.ensure x) x
  generalize (s.ensure x).slot x = pp at he hf h1 hu hv
  obtain ⟨cx, s1⟩ := pp
  dsimp only at he hf h1 hu hv ⊢
  have h2 : Keep s1 (if cx.state = .unwritten then s1.setSlot x { cx with state := .linked }
      else s1) := by
    split
    · rename_i hun
      refine keep_setSlot s1 x _ he hu fun hw ↦ ?_
      have hxv : cx = s1.view x := by rw [hv, hf]
      rw [← hxv, hun] at hw; cases hw
    · exact .refl _
  refine h0.trans (h1.trans (h2.trans ?_))
  exact .of_same rfl le_rfl rfl (fun _ ↦ id) rfl ⟨[], by simp, fun _ _ h ↦ by cases h⟩

theorem step_link (s : SegMem T) (a b : Nat) : Step s (s.link a b) := by
  intro hl
  refine ⟨(keep_linkTo s a b).trans (keep_linkTo _ b a), fun k p hp ↦ ?_⟩
  rw [LinkSim.link_seg_used]
  rcases LinkSim.mem_link_links.1 hp with hp | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := hl k p hp; omega
  · omega
  · omega

theorem keep_bump (s : SegMem T) (c : Nat) : Keep s (s.bump c).2 := by
  unfold bump
  dsimp only
  have h0 := keep_ensure s c
  have he := slot_entered (s.ensure c) c
  have hf := slot_fst (s.ensure c) c
  have h1 := keep_slot (s.ensure c) c
  have hu : ((s.ensure c).slot c).2.own c = true → c < ((s.ensure c).slot c).2.seg.used :=
    fun _ ↦ by rw [slot_seg_used]; show c < max s.seg.used (c + 1); omega
  have hv := slot_view (s.ensure c) c
  generalize (s.ensure c).slot c = pp at he hf h1 hu hv
  obtain ⟨x, s1⟩ := pp
  dsimp only at he hf h1 hu hv ⊢
  have hxv : x = s1.view c := by rw [hv, hf]
  have h2 := keep_setSlot s1 c { x with count := x.count + 1 } he hu fun hw ↦ by
    subst hxv; exact ⟨hw, rfl⟩
  refine h0.trans (h1.trans (h2.trans ?_))
  split <;> exact .of_same rfl le_rfl rfl (fun _ ↦ id) rfl ⟨[], by simp, fun _ _ h ↦ by cases h⟩

theorem step_bump (s : SegMem T) (c : Nat) : Step s (s.bump c).2 :=
  .of_keep (keep_bump s c) fun k p hp ↦ by rwa [(HistSim.bump_links s c).1] at hp

theorem step_read (s : SegMem T) (c : Nat) : Step s (s.read c).2.2 := by
  refine .of_keep ?_ fun k p hp ↦ by rwa [(HistSim.read_links s c).1] at hp
  unfold read
  dsimp only
  have h1 := (keep_ensure s c).trans (keep_slot (s.ensure c) c)
  generalize (s.ensure c).slot c = pp at h1
  obtain ⟨x, s1⟩ := pp
  dsimp only at h1 ⊢
  have h2 : Keep s (if x.state ≠ .written then s1.abandon else s1) := by
    split
    · exact h1.trans (keep_abandon _)
    · exact h1
  have h3 := h2.trans (keep_bump _ c)
  generalize (if x.state ≠ .written then s1.abandon else s1).bump c = pp at h3
  obtain ⟨n, s2⟩ := pp
  exact h3

theorem step_observe (s : SegMem T) (c : Nat) : Step s (s.observe c).2 := by
  refine .of_keep ?_ fun k p hp ↦ by rwa [(HistSim.observe_links s c).1] at hp
  unfold observe
  have h1 := keep_slot s c
  generalize s.slot c = pp at h1
  obtain ⟨x, s1⟩ := pp
  dsimp only at h1 ⊢
  split <;> (try split) <;> first
    | exact h1
    | exact h1.trans (keep_abandon _)
    | exact h1.trans (keep_event _ _ fun _ _ h ↦ by cases h)

theorem step_derefCell (s : SegMem T) (a b : Nat) : Step s (s.derefCell a b) := by
  rw [LinkSim.derefCell_eq]
  have h0 : Step s (LinkSim.pre s a b) := by
    unfold LinkSim.pre
    have he : Step s (if (!(s.own a && s.own b)) = true then s.event (.link a b) else s) := by
      split
      · exact .of_keep (keep_event s _ fun _ _ h ↦ by cases h) fun _ _ ↦ id
      · exact .refl s
    exact he.trans ((step_slot _ a).trans (step_slot _ b))
  refine h0.trans ?_
  split
  · exact step_put _ _ _
  · split
    · exact step_put _ _ _
    · exact step_link _ a b

/-- A step that changes nothing the walk's facts read but fields they do not. -/
theorem step_of {s s' : SegMem T} (ho : s'.own = s.own) (hu : s'.seg.used = s.seg.used)
    (hm : s'.mem = s.mem) (hov : s'.seg.overlay = s.seg.overlay) (hv : s'.view = s.view)
    (hl : s'.seg.links = s.seg.links) (he : s'.seg.events = s.seg.events) : Step s s' :=
  .of_keep (.of_same ho (le_of_eq hu.symm) (by rw [hm]) (fun k h ↦ by rw [hov]; exact h) hv
    ⟨[], by simp [he], fun _ _ h ↦ by cases h⟩) fun k p h ↦ by rwa [hl] at h

variable [GPowTable T] [SharedGPowTable T]

/-- **A segment's operations keep `Keep` from `s0`, and links below `used`.** -/
theorem keep_preserves (s0 : SegMem T) :
    Preserves (M := SegMem T) (fun s ↦ Keep s0 s ∧ LB s) where
  ensure s c h := let ⟨a, b⟩ := step_ensure s c h.2; ⟨h.1.trans a, b⟩
  written s c h := by
    show Keep s0 (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2 ∧
      LB (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2
    have := step_observe s c h.2
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact fun ⟨a, b⟩ ↦ ⟨h.1.trans a, b⟩
  get s c h := by
    show Keep s0 (match s.observe c with | (x, s) => (x.word, s)).2 ∧
      LB (match s.observe c with | (x, s) => (x.word, s)).2
    have := step_observe s c h.2
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact fun ⟨a, b⟩ ↦ ⟨h.1.trans a, b⟩
  read s c h := let ⟨a, b⟩ := step_read s c h.2; ⟨h.1.trans a, b⟩
  put s c v m' h e := by
    cases e; exact let ⟨a, b⟩ := step_put s c v h.2; ⟨h.1.trans a, b⟩
  bump s c h := let ⟨a, b⟩ := step_bump s c h.2; ⟨h.1.trans a, b⟩
  derefCell s a b m' h e := by
    cases e; exact let ⟨x, y⟩ := step_derefCell s a b h.2; ⟨h.1.trans x, y⟩
  row s t h :=
    let ⟨a, b⟩ := step_of (s := s) (s' := s.row t) rfl rfl rfl rfl rfl rfl rfl h.2
    ⟨h.1.trans a, b⟩
  gNote s k h := by
    have : Step s (s.gNote k) := by
      unfold gNote; split
      · exact step_of rfl rfl rfl rfl rfl rfl rfl
      · exact .of_keep (keep_abandon s) fun _ _ ↦ id
    exact let ⟨a, b⟩ := this h.2; ⟨h.1.trans a, b⟩
  gGrow s k h := by
    have : Step s (s.gGrow k) := by
      unfold gGrow; split
      · exact .refl s
      · exact .of_keep (keep_abandon s) fun _ _ ↦ id
    exact let ⟨a, b⟩ := this h.2; ⟨h.1.trans a, b⟩
  gPow s k h := by
    have : Step s (s.gPow k).2 := by
      unfold gPow; split
      · exact .refl s
      · exact .of_keep (keep_abandon s) fun _ _ ↦ id
    exact let ⟨a, b⟩ := this h.2; ⟨h.1.trans a, b⟩
  gLogBelow s x b h := by
    have : Step s (s.gLogBelow x b).2 := by
      unfold gLogBelow
      split
      · exact .refl s
      · split
        · exact .refl s
        · exact step_of rfl rfl rfl rfl rfl rfl rfl
    exact let ⟨a, b⟩ := this h.2; ⟨h.1.trans a, b⟩

end SegMem

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's walk keeps `Keep` from its start**, whose links lead below its `used`. -/
theorem segWalk_keep {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) (hx : (toSegMem x).LB) :
    (toSegMem x).Keep (toSegMem y) := by
  suffices ∀ s0 : SegMem T, s0.Keep (toSegMem x) → (toSegMem x).LB → s0.Keep (toSegMem y) from
    this _ (.refl _) hx
  intro s0
  clear hx
  generalize hr : (Except.ok (b, y) : Except Execute.ExecError (Bool × (WalkState T × SegOut))) = r
    at h
  induction h with
  | halt => cases hr; exact fun h _ ↦ h
  | fault => cases hr
  | stopped => cases hr; exact fun h _ ↦ h
  | fail => cases hr
  | next _ _ hst _ ih =>
    intro hk hl
    simp only [segInterp, Except.map] at hst
    split at hst
    · cases hst
    · rename_i z hz
      cases hst
      have := walkStepM_pres (SegMem.keep_preserves s0) ⟨hk, hl⟩ hz
      exact ih hr this.1 this.2

/-! ## The merge's memory before its events -/

section Mem0

variable {T : Type}

theorem mergeUsed_cells (m : Mem T) (seg : Segment) : (mergeUsed m seg).cells = m.cells := by
  unfold mergeUsed; split <;> simp

theorem mergeUsed_links (m : Mem T) (seg : Segment) : (mergeUsed m seg).links = m.links := by
  unfold mergeUsed; split <;> simp

theorem le_mergeUsed_used (m : Mem T) (seg : Segment) :
    m.used ≤ (mergeUsed m seg).used ∧ seg.used ≤ (mergeUsed m seg).used := by
  unfold mergeUsed
  split
  · rw [Execute.Mem.used_ensure]; omega
  · omega

/-- `mergeMem0'` keeps the merged memory's links. -/
theorem links_mergeMem0' {m : Mem T} {seg : Segment} {x z : Nat} (h : z ∈ m.links x) :
    z ∈ (mergeMem0' m seg).links x := by
  show z ∈ (if seg.ownIn x then (mergeUsed m seg).links x ++ (seg.links x).filter seg.ownIn
    else (mergeUsed m seg).links x)
  rw [mergeUsed_links]
  split
  · exact List.mem_append_left _ h
  · exact h

/-- **`segSpec`'s `hR0t`**: a serial link of a cell to itself is matched by a link from it in the
merged memory (`linksSelfOut`), which the merge's record starts from. -/
theorem mergeRecord_touched_t {p : Prediction Arg} {bs : List Nat} {gs : List SegOut} {c : Nat}
    {s0 s' m t : WalkState T} (hrel : MergeRel p bs gs c s0 s' m t) (seg : Segment) :
    ∀ x, x ∈ t.1.links x → (mergeRecord m.1 seg []).Touched x := by
  intro x hx
  obtain ⟨z, hz⟩ := hrel.linksSelfOut x hx
  exact ⟨z, .inl (links_mergeMem0' (seg := seg) hz)⟩

/-- **`segSpec`'s `hR0o`**: the merge installs the own links between own cells before its
events. -/
theorem mergeRecord_touched_own (m : Mem T) (seg : Segment) :
    ∀ x, seg.ownIn x = true → x ∈ seg.links x → (mergeRecord m seg []).Touched x := by
  intro x hx hl
  refine ⟨x, .inl ?_⟩
  show x ∈ (if seg.ownIn x then (mergeUsed m seg).links x ++ (seg.links x).filter seg.ownIn
    else (mergeUsed m seg).links x)
  simp only [hx, ↓reduceIte]
  exact List.mem_append_right _ (List.mem_filter.2 ⟨hl, hx⟩)

end Mem0

/-! ## Own cells at the segment's end, and held stores -/

section Step

variable {T : Type} [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] {plan : Plan}
  {threads : Nat} {s v s' m m' t si si' : WalkState T} {p : Prediction Arg} {n c : Nat}
  {g : SegOut} {gs : List SegOut}

omit [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] in
theorem segInit_LB (x : WalkState T) (bs : List Nat) (c : Nat) :
    (toSegMem (segInit x p bs c)).LB := fun _ _ h ↦ by cases h

/-- **E2c's `hown`**: an own cell written at the segment's end is written in `mergeMem0'` with its
word. Its cell there is the segment's (`cellsLater`, `hoff`); it is covered, by the segment's
`used` if the segment changed it (`segWalk_keep`), else by `t`'s, where the segment's start holds
it (`cellsNow`; own cells are no earlier segment's, `hsi`). -/
theorem ownEnd_mergeMem0' (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (htc : t.1.Clean) (hc : c < segmentCount n threads)
    (hsi : MemOff (fun k ↦ ∃ j, 0 ≤ j ∧ j < 0 + c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) (dispatchStart plan v p n).1 si.1)
    {stop : Stop} {b : Bool}
    (hw : Walk (segInterp plan) stop (segInit si p (bounds n (segmentCount n threads)) c)
      (.ok (b, (si', g))))
    (hoff : MemOff (Later p (bounds n (segmentCount n threads)) (c + 1)) si'.1 s'.1) :
    ∀ k, g.2.1.ownIn k = true → (si'.1.cells k).state = .written →
      (mergeMem0' m.1 g.2.1).isWritten k = true ∧
        (mergeMem0' m.1 g.2.1).word k = (si'.1.cells k).word := by
  set bs := bounds n (segmentCount n threads) with hbs
  intro k hk hwk
  have hown : g.2.1.own = segOwn p bs c := (segWalk_frame hw).1.trans (segInit_own si p bs c)
  have hko : ownIn (segOwn p bs c) k = true := by
    rw [← hown]; exact hk
  have hlen : c + 1 < bs.length := by rw [hbs, bounds_length]; omega
  have hseg : SegCells p bs c k := .inl hko
  have hcell : (mergeMem0' m.1 g.2.1).cells k = si'.1.cells k := by
    show (mergeUsed m.1 g.2.1).cells k = _
    rw [mergeUsed_cells, hrel.cellsLater k ⟨c, le_rfl, hlen, hseg⟩,
      hoff.1 k (ownIn_not_later Ar hq hc k hko)]
  -- The cell is covered.
  have hlt : k < (mergeMem0' m.1 g.2.1).used := by
    have hu := le_mergeUsed_used m.1 g.2.1
    show k < (mergeUsed m.1 g.2.1).used
    have hK := segWalk_keep hw (segInit_LB si bs c)
    by_cases e : si'.1.cells k = (segInit si p bs c).1.1.cells k
    · -- Unchanged by the segment: the serial `t` holds it at the segment's start.
      have hsi' : si.1.cells k = (dispatchStart plan v p n).1.cells k := by
        refine hsi.1 k fun ⟨j, _, hj, hjk⟩ ↦ ?_
        have hjs : j < segmentCount n threads := by omega
        have := owns_unique Ar hq hjs hc (segCells_owns hq hjs hjk) ((ownIn_segOwn hc).1 hko)
        omega
      have ht : t.1.cells k = si'.1.cells k := by
        rw [hrel.cellsNow hlen k hseg, e, segInit_cells_congr hsi'.symm]
      have : k < t.1.used := by
        by_contra hn
        have := htc k (Nat.le_of_not_lt hn)
        rw [ht] at this
        rw [this] at hwk
        cases hwk
      have := hrel.used
      omega
    · have := hK.cells k e
      exact lt_of_lt_of_le this hu.2
  simp [Mem.isWritten, Mem.word, Mem.covered, hlt, hcell, hwk]

/-- **E2c's `hs`**: a store event on a held cell (the next segment's first frame) stored the word
the merged memory holds there: the segment's overlay cell holds it at the end (`segWalk_keep`),
which the merge checked against the next segment's predicted argument (`segMerge_some`), and the
merged memory holds that (`held_merged`). -/
theorem held_put_written (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs)))
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hm : segMerge m g p (bound n (segmentCount n threads) (c + 1))
      (Nat.beq (c + 1) (segmentCount n threads)) = some m') :
    ∀ c' w, Event.put c' w ∈ g.2.1.events.toList →
      inRange (if Nat.beq (c + 1) (segmentCount n threads) then (0, 0) else g.2.1.next) c' =
        true →
      (m.1.cells c').state = .written ∧ (m.1.cells c').word = w := by
  set bs := bounds n (segmentCount n threads) with hbs
  set last := Nat.beq (c + 1) (segmentCount n threads) with hlast
  intro c' w hput hheld
  have hk : mergeSkip g.2.1 last c' = true := hheld
  obtain ⟨hc1, -⟩ := mergeSkip_next hc hw hk
  -- The held cell is no own cell of segment `c`.
  have hno : (toSegMem (si', g)).own c' = false := by
    cases ho : (toSegMem (si', g)).own c'
    · rfl
    · exfalso
      have hown : g.2.1.own = segOwn p bs c := (segWalk_frame hw).1.trans (segInit_own si p bs c)
      have hko : ownIn (segOwn p bs c) c' = true := by rw [← hown]; exact ho
      have h1 := segCells_owns hq hc1 (held_segCells hc hw c' hk)
      have := owns_unique Ar hq hc1 hc h1 ((ownIn_segOwn hc).1 hko)
      omega
  -- The segment's overlay holds the stored word at its end.
  have hK := segWalk_keep hw (segInit_LB si bs c)
  obtain ⟨X, hX, hP⟩ := hK.events
  have hX' : X = g.2.1.events.toList := by
    have : (toSegMem (segInit si p bs c)).seg.events.toList = [] := rfl
    rw [this, List.nil_append] at hX
    exact hX.symm
  obtain ⟨hsome, hws, hww⟩ := hP c' w (by rw [hX']; exact hput) hno
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hsome
  have hview : (toSegMem (si', g)).view c' = o.cell := SegMem.view_of_over hno ho
  -- The merge checked it against the predicted argument.
  have hl : last = false := by
    cases hb : last
    · rfl
    · rw [hb] at hheld; simp [inRange] at hheld
  obtain ⟨-, -, -, -, -, hnext, -⟩ := segMerge_some hm
  have hin : c' ∈ cellRange g.2.1.next.1 g.2.1.next.2 := by
    rw [hl] at hheld
    simp only [Bool.false_eq_true, ↓reduceIte, inRange, Bool.and_eq_true, Nat.ble_eq,
      Nat.blt_eq] at hheld
    simp only [cellRange, List.mem_range'_1]
    omega
  have hpred := hnext hl c' hin
  rw [show g.2.1.overlay c' = some o from ho] at hpred
  have hb : bs.getD (c + 1) 0 = bound n (segmentCount n threads) (c + 1) :=
    bounds_getD (Nat.succ_le_of_lt hc)
  have hpc : predCell p (bs.getD (c + 1) 0) c' = o.cell := by
    rw [hb]; exact hpred.symm
  obtain ⟨h1, h2⟩ := held_merged Ar hq hr hrel hc hw hk (by rw [hpc, ← hview]; exact hws)
  refine ⟨h1, ?_⟩
  rw [h2, hpc, ← hview, hww]

end Step

end

end ProverAsm.Model.Segments
