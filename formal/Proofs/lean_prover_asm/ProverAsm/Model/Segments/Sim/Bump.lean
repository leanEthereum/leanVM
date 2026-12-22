module

public import ProverAsm.Model.Segments.SegSim
import ProverAsm.Model.Execute.MemFacts

/-!
# The lockstep of `bump` and `read` (C4)

`Machine::bump` raises a cell's count: an own cell's, which the segment writes in place and whose
count is the serial one (`ownCount`), or an overlay cell's, whose serial count is `t`'s plus the
segment's accesses (`overCount`). `Machine::read` of a cell the segment sees not written gives
up; of one it sees written, it is a `bump` and the serial read finds the cell written too, so it
changes only its count.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState GPowTable LawfulGPowTable MemRel Machine)
open Reorder

@[expose] public section

theorem setAt_setAt {α : Type} (f : Nat → α) (c : Nat) (a b : α) :
    setAt (setAt f c a) c b = setAt f c b := by
  funext i; unfold setAt; split <;> rfl

@[simp] theorem setAt_eq {α : Type} (f : Nat → α) (c : Nat) (v : α) : setAt f c v c = v := by
  simp [setAt]

theorem setAt_same {α : Type} (f : Nat → α) {c i : Nat} (h : i = c) (v : α) : setAt f c v i = v := by
  simp [setAt, h]

theorem setAt_ne {α : Type} (f : Nat → α) {c i : Nat} (h : i ≠ c) (v : α) : setAt f c v i = f i := by
  simp [setAt, h]

namespace SegMem

variable {T : Type} {s : SegMem T} {c : Nat}

@[simp] theorem ensure_own (k : Nat) : (s.ensure k).own = s.own := rfl

/-- `bump` of an own cell writes it in place. -/
theorem bump_own (h : s.own c = true) : (s.bump c).2 =
    { mem := s.mem.setCell c { s.mem.cells c with count := (s.mem.cells c).count + 1 }
      seg := { s.seg with
        used := max s.seg.used (c + 1)
        counts := max s.seg.counts ((s.mem.cells c).count + 1)
        nbump := s.seg.nbump + 1 } } := by
  unfold SegMem.bump
  simp only [ensure_own, h, SegMem.slot, SegMem.setSlot, ite_true]
  rfl

@[simp] theorem ensure_foreign (k : Nat) : (s.ensure k).foreign = s.foreign := rfl
@[simp] theorem ensure_fresh (k : Nat) : (s.ensure k).fresh = s.fresh := rfl

/-- `bump` of a cell another segment owns gives up. -/
theorem bump_foreign (ho : s.own c = false) (hf : s.foreign c = true) :
    (s.bump c).2.seg.abandoned = true := by
  unfold SegMem.bump
  have ho' := ho
  simp only [SegMem.own, Bool.or_eq_false_iff] at ho'
  rcases hov : s.seg.overlay c with _ | o
  · have hov' : (s.ensure c).seg.overlay c = none := hov
    simp only [ensure_own, ho, SegMem.slot, SegMem.over_eq, ensure_foreign, hf, hov']
    simp [SegMem.setSlot, SegMem.own, ho', SegMem.ensure, SegMem.abandon]
  · have hov' : (s.ensure c).seg.overlay c = some o := hov
    simp only [ensure_own, ho, SegMem.slot, SegMem.over_eq, ensure_foreign, hf, hov']
    simp [SegMem.setSlot, SegMem.own, ho', SegMem.ensure, SegMem.abandon]

/-- `bump` of an overlay cell the segment holds raises its count. -/
theorem bump_some {o : Over} (ho : s.own c = false) (hf : s.foreign c = false)
    (hov : s.seg.overlay c = some o) : (s.bump c).2 =
    { mem := s.mem
      seg := { s.seg with
        used := max s.seg.used (c + 1)
        overlay := setAt s.seg.overlay c (some { o with cell := { o.cell with count := o.cell.count + 1 } })
        pending := s.seg.pending.push (s.seg.nbump, c)
        nbump := s.seg.nbump + 1 } } := by
  unfold SegMem.bump
  have hov' : (s.ensure c).seg.overlay c = some o := hov
  simp only [ensure_own, ho, SegMem.slot, SegMem.over_eq, ensure_foreign, hf, hov']
  have ho' := ho
  simp only [SegMem.own, Bool.or_eq_false_iff] at ho'
  simp [SegMem.setSlot, SegMem.own, ho', SegMem.ensure, hov]

/-- `bump` of a cell the overlay does not hold yet enters it. -/
theorem bump_none (ho : s.own c = false) (hf : s.foreign c = false)
    (hov : s.seg.overlay c = none) : (s.bump c).2 =
    { mem := s.mem
      seg := { s.seg with
        used := max s.seg.used (c + 1)
        overlay := setAt s.seg.overlay c
          (some ⟨{ s.fresh c with count := (s.fresh c).count + 1 }, (s.fresh c).count, 0⟩)
        overlayKeys := s.seg.overlayKeys ++ [c]
        pending := s.seg.pending.push (s.seg.nbump, c)
        nbump := s.seg.nbump + 1 } } := by
  unfold SegMem.bump
  have hov' : (s.ensure c).seg.overlay c = none := hov
  simp only [ensure_own, ho, SegMem.slot, SegMem.over_eq, ensure_foreign, ensure_fresh, hf, hov']
  have ho' := ho
  simp only [SegMem.own, Bool.or_eq_false_iff] at ho'
  simp [SegMem.setSlot, SegMem.own, ho', SegMem.ensure, setAt_setAt, setAt_eq]

/-- What `bump` does to the segment, for a cell it does not give up on. -/
structure BumpFacts (y y' : SegMem T) (c : Nat) : Prop where
  own : y'.own = y.own
  g : y'.mem.g = y.mem.g
  cells : ∀ k, y'.mem.cells k =
    if y.own c = true ∧ k = c then { y.mem.cells c with count := (y.mem.cells c).count + 1 }
    else y.mem.cells k
  events : y'.seg.events = y.seg.events
  links : y'.seg.links = y.seg.links
  used : y'.seg.used = max y.seg.used (c + 1)
  counts : y'.seg.counts =
    if y.own c = true then max y.seg.counts ((y.mem.cells c).count + 1) else y.seg.counts
  cache : y'.seg.cache = y.seg.cache
  aband : y'.seg.abandoned = y.seg.abandoned
  next : y'.seg.next = y.seg.next
  fresh : ∀ k, k ≠ c → y'.fresh k = y.fresh k
  overOther : ∀ k, k ≠ c → y'.seg.overlay k = y.seg.overlay k
  overOwn : y.own c = true → y'.seg.overlay = y.seg.overlay ∧
    y'.seg.overlayKeys = y.seg.overlayKeys
  /-- A cell that is not its own enters the overlay with its count raised. -/
  overSelf : y.own c = false → ∃ o' init0, y'.seg.overlay c = some o' ∧
    o'.cell = { y.view c with count := (y.view c).count + 1 } ∧ o'.init = init0 ∧
    ((∃ o, y.seg.overlay c = some o ∧ o.init = init0 ∧
        y'.seg.overlayKeys = y.seg.overlayKeys) ∨
      (y.seg.overlay c = none ∧ init0 = (y.view c).count ∧
        y'.seg.overlayKeys = y.seg.overlayKeys ++ [c]))

theorem bumpFacts (y : SegMem T) (c : Nat) (hf : ¬ (y.own c = false ∧ y.foreign c = true)) :
    BumpFacts y (y.bump c).2 c := by
  rcases ho : y.own c with _ | _
  · have hf' : y.foreign c = false := by simpa [ho] using hf
    have ho' := ho
    simp only [SegMem.own, Bool.or_eq_false_iff] at ho'
    rcases hov : y.seg.overlay c with _ | o
    · rw [bump_none ho hf' hov]
      refine ⟨rfl, rfl, fun k ↦ by simp [ho], rfl, rfl, rfl, by simp [ho], rfl, rfl, rfl, fun k hk ↦ ?_, fun k hk ↦ ?_,
        fun h ↦ absurd h (by simp [ho]), fun _ ↦ ?_⟩
      · simp [SegMem.fresh, SegMem.foreign]
      · simp [setAt, hk]
      · refine ⟨⟨{ y.fresh c with count := (y.fresh c).count + 1 }, (y.fresh c).count, 0⟩,
          (y.fresh c).count, by simp, ?_, rfl, .inr ⟨hov, ?_, rfl⟩⟩ <;> simp [SegMem.view, ho, hov]
    · rw [bump_some ho hf' hov]
      refine ⟨rfl, rfl, fun k ↦ by simp [ho], rfl, rfl, rfl, by simp [ho], rfl, rfl, rfl, fun k hk ↦ ?_, fun k hk ↦ ?_,
        fun h ↦ absurd h (by simp [ho]), fun _ ↦ ?_⟩
      · simp [SegMem.fresh, SegMem.foreign]
      · simp [setAt, hk]
      · refine ⟨{ o with cell := { o.cell with count := o.cell.count + 1 } }, o.init, by simp, ?_, rfl,
          .inl ⟨o, hov, rfl, rfl⟩⟩
        simp [SegMem.view, ho, hov]
  · rw [bump_own ho]
    have ho' := ho
    simp only [SegMem.own, Bool.or_eq_true] at ho'
    refine ⟨rfl, rfl, fun k ↦ by simp [Mem.setCell, ho], rfl, rfl, rfl, by simp [ho], rfl, rfl, rfl, fun k hk ↦ ?_,
      fun k hk ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd h (by simp [ho])⟩
    simp [SegMem.fresh, SegMem.foreign, Mem.setCell, hk]

/-- The state `read` bumps: the cell entered, and the segment given up if it is not written. -/
def readState (s : SegMem T) (c : Nat) : SegMem T :=
  if (s.view c).state ≠ .written then ((s.ensure c).slot c).2.abandon else ((s.ensure c).slot c).2

theorem read_fst (s : SegMem T) (c : Nat) : (s.read c).1 = (s.view c).word := by
  unfold SegMem.read
  dsimp only
  rcases hs : (s.ensure c).slot c with ⟨x, s0⟩
  have h1 := slot_fst (s.ensure c) c
  rw [hs] at h1
  rw [h1]
  rfl

theorem read_snd (s : SegMem T) (c : Nat) : (s.read c).2.2 = ((s.readState c).bump c).2 := by
  unfold SegMem.read SegMem.readState
  dsimp only
  rcases hs : (s.ensure c).slot c with ⟨x, s0⟩
  have h1 := slot_fst (s.ensure c) c
  rw [hs] at h1
  have h2 : s0 = ((s.ensure c).slot c).2 := by rw [hs]
  rw [h2]
  have h3 : x = s.view c := h1
  rw [h3]

/-- Entering the cell first and then bumping it is bumping it. -/
theorem bump_slot (hf : ¬ (s.own c = false ∧ s.foreign c = true)) :
    (((s.ensure c).slot c).2.bump c).2 = (s.bump c).2 := by
  rcases ho : s.own c with _ | _
  · have hf' : s.foreign c = false := by simpa [ho] using hf
    have ho' := ho
    simp only [SegMem.own, Bool.or_eq_false_iff] at ho'
    rcases hov : s.seg.overlay c with _ | o
    · have hov' : (s.ensure c).seg.overlay c = none := hov
      have e : ((s.ensure c).slot c).2 = { s with
          seg := { s.seg with
            used := max s.seg.used (c + 1)
            overlay := setAt s.seg.overlay c (some ⟨s.fresh c, (s.fresh c).count, 0⟩)
            overlayKeys := s.seg.overlayKeys ++ [c] } } := by
        simp only [SegMem.slot, ensure_own, ho, SegMem.over_eq, ensure_foreign, ensure_fresh, hf', hov']
        simp [SegMem.ensure]
      have h1 : ((s.ensure c).slot c).2.own c = false := by
        rw [slot_own]; simpa using ho
      have h2 : ((s.ensure c).slot c).2.foreign c = false := by
        rw [e]; simpa [SegMem.foreign] using hf'
      have h3 : ((s.ensure c).slot c).2.seg.overlay c = some ⟨s.fresh c, (s.fresh c).count, 0⟩ := by
        rw [e]; simp
      rw [bump_some h1 h2 h3, bump_none ho hf' hov, e]
      simp [setAt_setAt]
    · have hov' : (s.ensure c).seg.overlay c = some o := hov
      have e : ((s.ensure c).slot c).2 = s.ensure c := by
        simp only [SegMem.slot, ensure_own, ho, SegMem.over_eq, ensure_foreign, hf', hov']
        simp
      rw [e, bump_some (s := s.ensure c) (by simpa using ho) (by simpa using hf') hov',
        bump_some ho hf' hov]
      simp [SegMem.ensure]
  · have e : ((s.ensure c).slot c).2 = s.ensure c := by
      simp [SegMem.slot, ho]
    rw [e, bump_own ho, bump_own (show (s.ensure c).own c = true from ho)]
    simp [SegMem.ensure]

/-- Entering a cell another segment owns gives up. -/
private theorem slot_foreign (ho : s.own c = false) (hf : s.foreign c = true) :
    ((s.ensure c).slot c).2.seg.abandoned = true := by
  simp only [SegMem.slot, ensure_own, ho]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [SegMem.over_eq]
  rcases hov : s.seg.overlay c with _ | o
  · have hov' : (s.ensure c).seg.overlay c = none := hov
    simp [ensure_foreign, hf, hov', SegMem.abandon]
  · have hov' : (s.ensure c).seg.overlay c = some o := hov
    simp [ensure_foreign, hf, hov', SegMem.abandon]

/-- `bump` keeps a segment that gave up given up. -/
theorem bump_abandoned (h : s.seg.abandoned = true) : (s.bump c).2.seg.abandoned = true := by
  by_cases hf : s.own c = false ∧ s.foreign c = true
  · exact bump_foreign hf.1 hf.2
  · rw [(bumpFacts s c hf).aband]; exact h

end SegMem

/-! ### The serial side -/

theorem _root_.ProverAsm.Model.Execute.Mem.bump_counts {T : Type} (m : Mem T) (c : Nat) :
    (m.bump c).2.counts = max m.counts ((m.cells c).count + 1) := by
  unfold Mem.bump
  simp [Mem.ensure, Mem.grow, Mem.reserve]
  split <;> rfl

/-- A written cell stays written, with its word, when another cell's count is raised. -/
theorem bump_isWritten {T : Type} {u : Mem T} {c k : Nat} (h : u.isWritten k = true) :
    (u.bump c).2.isWritten k = true ∧ (u.bump c).2.word k = u.word k := by
  have hk : k < u.used := by
    by_contra hn
    simp [Mem.isWritten, Mem.covered, hn] at h
  have hk' : k < (u.ensure c).used := by
    rw [Mem.used_ensure]; omega
  by_cases hkc : k = c
  · subst hkc
    simp [Mem.isWritten, Mem.covered, Mem.word, hk, hk', Execute.bump_cells] at h ⊢
    exact h
  · simp [Mem.isWritten, Mem.covered, Mem.word, hk, hk', Execute.bump_cells, hkc] at h ⊢
    exact h

/-- A written cell, and a cell's word. -/
private theorem word_of_isWritten {T : Type} {u : Mem T} {k : Nat} (h : u.isWritten k = true) :
    u.word k = (u.cells k).word := by
  have hk : k < u.used := by
    by_contra hn
    simp [Mem.isWritten, Mem.covered, hn] at h
  simp [Mem.word, Mem.covered, hk]

private theorem state_of_isWritten {T : Type} {u : Mem T} {k : Nat} (h : u.isWritten k = true) :
    (u.cells k).state = .written := by
  have hk : k < u.used := by
    by_contra hn
    simp [Mem.isWritten, Mem.covered, hn] at h
  simpa [Mem.isWritten, Mem.covered, hk] using h

/-- A cell that is not written stays so when a count is raised. -/
theorem bump_isWritten_false {T : Type} {u : Mem T} {c k : Nat} (hc : u.Clean)
    (h : u.isWritten k = false) : (u.bump c).2.isWritten k = false := by
  by_contra hw
  have hw' : (u.bump c).2.isWritten k = true := by simpa using hw
  have hst := state_of_isWritten hw'
  have hst' : (u.cells k).state = .written := by
    rw [Execute.bump_cells] at hst
    by_cases hkc : k = c <;> simpa [hkc] using hst
  have hlt : k < u.used := by
    by_contra hn
    rw [hc k (by omega)] at hst'
    cases hst'
  simp [Mem.isWritten, Mem.covered, hlt, hst'] at h

/-- `read` of a written cell is `bump`. -/
theorem read_eq_bump {T : Type} {u : Mem T} {c : Nat} (h : (u.cells c).state = .written) :
    (u.read c).2.2 = (u.bump c).2 := by
  unfold Mem.read Mem.bump
  simp only [Mem.cells_ensure, h, ite_true]
  rcases hx : u.cells c with ⟨w, n, st⟩
  rw [hx] at h
  simp only at h
  subst h
  rfl

/-- `ensure` on the statement's memory keeps what it models, with `used` raised. -/
private theorem models_ensure {m : Exec.Mem} {s : Abs} (h : Models m s) (c : Nat) :
    Models (m.ensure c) { s with used := max s.used (c + 1) } where
  good := ⟨h.good.wf.ensure c, fun x hx ↦ by
    rw [Exec.Mem.ensure_used] at hx
    rw [Exec.Mem.get_ensure, Exec.Mem.clsOf_ensure]
    exact h.good.above x (by omega)⟩
  get x v := by rw [Exec.Mem.get_ensure]; exact h.get x v
  used := by simp [Exec.Mem.ensure_used, h.used]
  cls x y hx := by
    rw [Exec.Mem.get_ensure] at hx
    have := h.cls x y hx
    simp only [Exec.Mem.SameClass, Exec.Mem.clsOf_ensure]
    exact this

/-! ### The overlay's highest count -/

/-- What an overlay cell adds to `overMax`. -/
def overVal {T : Type} (t : Mem T) (y : SegMem T) (k : Nat) : Nat :=
  match y.seg.overlay k with
  | some o => if o.cell.count ≠ o.init then (t.cells k).count + (o.cell.count - o.init) else 0
  | none => 0

theorem foldl_max_le_iff (l : List Nat) (a m : Nat) :
    l.foldl max a ≤ m ↔ a ≤ m ∧ ∀ x ∈ l, x ≤ m := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp [max_le_iff]; tauto

theorem overMax_le_iff {T : Type} (t : Mem T) (y : SegMem T) (m : Nat) :
    overMax t y ≤ m ↔ ∀ k ∈ y.seg.overlayKeys, overVal t y k ≤ m := by
  unfold overMax
  rw [foldl_max_le_iff, List.forall_mem_map]
  simp only [Nat.zero_le, true_and]
  exact Iff.rfl

theorem le_overMax {T : Type} (t : Mem T) (y : SegMem T) {k : Nat} (hk : k ∈ y.seg.overlayKeys) :
    overVal t y k ≤ overMax t y :=
  (overMax_le_iff t y _).1 le_rfl k hk

/-! ### `bump` -/

section Sim

variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] [LawfulSharedGPowTable T]
  (ctx : SegCtx T) {u : Mem T} {y : SegMem T} {c : Nat}

omit [SharedGPowTable T] [LawfulSharedGPowTable T] in
/-- A cell the segment sees written is written serially, with its word. -/
private theorem SegSim.view_written (h : SegSim ctx u y) {k : Nat} (hk : y.own k = false)
    (hw : (y.view k).state = .written) : u.isWritten k = true ∧ u.word k = (y.view k).word := by
  rcases hov : y.seg.overlay k with _ | o
  · have hv : y.view k = y.fresh k := by simp [SegMem.view, hk, hov]
    rw [hv] at hw ⊢
    exact h.freshWritten k hk hov hw
  · have hv : y.view k = o.cell := by simp [SegMem.view, hk, hov]
    rw [hv] at hw ⊢
    exact h.overWritten k o hk hov hw

omit [LawfulSharedGPowTable T] in
/-- **`bump`** (C4): the count of an own cell is the serial one, and an overlay cell's serial
count is `t`'s plus the segment's accesses. -/
theorem sim_bump
    (h : SegSim ctx u y) :
    SegEsc ctx (Machine.bump y c).2 ∨ SegSim ctx (Machine.bump u c).2 (Machine.bump y c).2 := by
  by_cases hfo : y.own c = false ∧ y.foreign c = true
  · exact .inl (.inl (SegMem.bump_foreign hfo.1 hfo.2))
  refine .inr ?_
  have F := SegMem.bumpFacts y c hfo
  show SegSim ctx (u.bump c).2 (y.bump c).2
  obtain ⟨σ, s, hσ, hM, hSub, hlinks, hσs, hput, hlink⟩ := h.spec
  have hune : ∀ k, k ≠ c → (u.bump c).2.cells k = u.cells k := fun k hk ↦ by
    simp [Execute.bump_cells, hk]
  have huc : (u.bump c).2.cells c = { u.cells c with count := (u.cells c).count + 1 } := by
    simp [Execute.bump_cells]
  -- the segment's cell `c`, when it is an overlay cell
  have hrel : y.own c = false → ∃ o' init0, (y.bump c).2.seg.overlay c = some o' ∧
      o'.cell = { y.view c with count := (y.view c).count + 1 } ∧ o'.init = init0 ∧
      (u.cells c).count + init0 = (ctx.t.cells c).count + (y.view c).count ∧
      init0 ≤ (y.view c).count ∧ c ∈ (y.bump c).2.seg.overlayKeys ∧
      overVal ctx.t y c ≤ (u.cells c).count + 1 ∧
      (∀ k, k ∈ y.seg.overlayKeys → k ∈ (y.bump c).2.seg.overlayKeys) ∧
      (∀ k, k ∈ (y.bump c).2.seg.overlayKeys → k ≠ c → k ∈ y.seg.overlayKeys) := by
    intro hc
    obtain ⟨o', init0, h1, h2, h3, h4⟩ := F.overSelf hc
    rcases h4 with ⟨o, hov, hi, hk⟩ | ⟨hov, hi, hk⟩
    · have hv : y.view c = o.cell := by simp [SegMem.view, hc, hov]
      have := h.overCount c o hc hov
      have hm := h.overMono c o hov
      refine ⟨o', init0, h1, h2, h3, ?_, ?_, hk ▸ h.overKeys c o hov, ?_, fun k hk' ↦ hk ▸ hk',
        fun k hk' _ ↦ hk ▸ hk'⟩
      · rw [hv]; omega
      · rw [hv, ← hi]; exact hm
      · unfold overVal
        rw [hov]
        simp only
        split_ifs <;> omega
    · have := h.freshCount c hc hov
      refine ⟨o', init0, h1, h2, h3, ?_, hi.le, by rw [hk]; simp, ?_, fun k hk' ↦ by rw [hk]; simp [hk'],
        fun k hk' hne ↦ by rw [hk] at hk'; simpa [hne] using hk'⟩
      · omega
      · simp [overVal, hov]
  have hview : ∀ k, (y.bump c).2.view k =
      if k = c then { y.view c with count := (y.view c).count + 1 } else y.view k := by
    intro k
    by_cases hkc : k = c
    · subst hkc
      simp only [ite_true]
      rcases hco : y.own k with _ | _
      · obtain ⟨o', _, h1, h2, -⟩ := hrel hco
        simp [SegMem.view, F.own, hco, h1, h2]
      · simp [SegMem.view, F.own, hco, F.cells]
    · simp only [hkc, ite_false]
      unfold SegMem.view
      rw [F.own]
      rcases hko : y.own k with _ | _
      · simp [F.overOther k hkc, F.fresh k hkc]
      · simp [F.cells, hkc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ownEq
    intro k hk hs
    rw [F.own] at hk
    by_cases hc : y.own c = true ∧ k = c
    · obtain ⟨hco, rfl⟩ := hc
      rw [F.cells] at hs ⊢
      simp only [hco, true_and, ite_true] at hs ⊢
      rw [huc]
      exact h.ownEq k hk hs
    · have hk' : k ≠ c := fun e ↦ hc ⟨e ▸ hk, e⟩
      rw [F.cells, ite_eq_right hc] at hs ⊢
      rw [hune k hk']
      exact h.ownEq k hk hs
  · -- ownCount
    intro k hk
    rw [F.own] at hk
    by_cases hc : y.own c = true ∧ k = c
    · obtain ⟨hco, rfl⟩ := hc
      rw [F.cells]
      simp only [hco, true_and, ite_true]
      rw [huc]
      simp [h.ownCount k hk]
    · have hk' : k ≠ c := fun e ↦ hc ⟨e ▸ hk, e⟩
      rw [F.cells, ite_eq_right hc, hune k hk']
      exact h.ownCount k hk
  · -- overWritten
    intro k o hk hov hw
    rw [F.own] at hk
    by_cases hkc : k = c
    · subst hkc
      obtain ⟨o', init0, h1, h2, -, -, -, -⟩ := hrel hk
      rw [h1] at hov
      cases hov
      rw [h2] at hw
      have hw' : (y.view k).state = .written := hw
      obtain ⟨hu1, hu2⟩ := h.view_written ctx hk hw'
      obtain ⟨p1, p2⟩ := bump_isWritten (c := k) hu1
      refine ⟨p1, ?_⟩
      rw [p2, hu2, h2]
    · rw [F.overOther k hkc] at hov
      obtain ⟨hu1, hu2⟩ := h.overWritten k o hk hov hw
      obtain ⟨p1, p2⟩ := bump_isWritten (c := c) hu1
      exact ⟨p1, by rw [p2, hu2]⟩
  · -- overCount
    intro k o hk hov
    rw [F.own] at hk
    by_cases hkc : k = c
    · subst hkc
      obtain ⟨o', init0, h1, h2, h3, h4, -, -⟩ := hrel hk
      rw [h1] at hov
      cases hov
      rw [huc, h2, h3]
      simp only
      omega
    · rw [F.overOther k hkc] at hov
      rw [hune k hkc]
      exact h.overCount k o hk hov
  · -- freshCount
    intro k hk hov
    rw [F.own] at hk
    have hkc : k ≠ c := by
      rintro rfl
      by_cases hc : y.own k = true
      · rw [hc] at hk; cases hk
      · obtain ⟨o', -, h1, -⟩ := hrel (by simpa using hc)
        rw [h1] at hov; cases hov
    rw [F.overOther k hkc] at hov
    rw [hune k hkc]
    exact h.freshCount k hk hov
  · -- freshWritten
    intro k hk hov hw
    rw [F.own] at hk
    have hkc : k ≠ c := by
      rintro rfl
      by_cases hc : y.own k = true
      · rw [hc] at hk; cases hk
      · obtain ⟨o', -, h1, -⟩ := hrel (by simpa using hc)
        rw [h1] at hov; cases hov
    rw [F.overOther k hkc] at hov
    rw [F.fresh k hkc] at hw ⊢
    obtain ⟨hu1, hu2⟩ := h.freshWritten k hk hov hw
    obtain ⟨p1, p2⟩ := bump_isWritten (c := c) hu1
    exact ⟨p1, by rw [p2, hu2]⟩
  · -- unwrittenZero
    intro k hk hs
    rw [F.own] at hk
    rw [hview] at hs ⊢
    by_cases hkc : k = c
    · subst hkc
      simp only [ite_true] at hs ⊢
      exact h.unwrittenZero k hk hs
    · simp only [hkc, ite_false] at hs ⊢
      exact h.unwrittenZero k hk hs
  · -- heldUnwritten
    intro k hk hko hs
    rw [F.own] at hko
    rw [hview] at hs
    have hs' : (y.view k).state = .unwritten := by
      by_cases hkc : k = c
      · subst hkc; simpa using hs
      · simpa [hkc] using hs
    exact bump_isWritten_false h.cleanU (h.heldUnwritten k hk hko hs')
  · -- heldLinks
    intro k j hk hko hs
    rw [F.own] at hko
    rw [hview] at hs
    have hs' : (y.view k).state = .unwritten := by
      by_cases hkc : k = c
      · subst hkc; simpa using hs
      · simpa [hkc] using hs
    rw [Execute.bump_links]
    exact h.heldLinks k j hk hko hs'
  · -- overMono
    intro k o hov
    by_cases hkc : k = c
    · subst hkc
      rcases hco : y.own k with _ | _
      · obtain ⟨o', init0, h1, h2, h3, -, h5, -⟩ := hrel hco
        rw [h1] at hov
        cases hov
        rw [h2, h3]
        simp only
        omega
      · rw [(F.overOwn hco).1] at hov
        exact h.overMono k o hov
    · rw [F.overOther k hkc] at hov
      exact h.overMono k o hov
  · -- overKeys
    intro k o hov
    by_cases hkc : k = c
    · subst hkc
      rcases hco : y.own k with _ | _
      · obtain ⟨-, -, -, -, -, -, -, h6, -⟩ := hrel hco
        exact h6
      · rw [(F.overOwn hco).1] at hov
        rw [(F.overOwn hco).2]
        exact h.overKeys k o hov
    · rw [F.overOther k hkc] at hov
      obtain ⟨o', hov'⟩ : ∃ o', y.seg.overlay k = some o' := ⟨o, hov⟩
      rcases hco : y.own c with _ | _
      · obtain ⟨-, -, -, -, -, -, -, -, -, h8, -⟩ := hrel hco
        exact h8 k (h.overKeys k o' hov')
      · rw [(F.overOwn hco).2]; exact h.overKeys k o' hov'
  · -- overOwn
    intro k o hov
    rw [F.own]
    by_cases hco : y.own c = true
    · rw [(F.overOwn hco).1] at hov
      exact h.overOwn k o hov
    · have hco' : y.own c = false := by simpa using hco
      by_cases hkc : k = c
      · subst hkc; exact hco'
      · rw [F.overOther k hkc] at hov
        exact h.overOwn k o hov
  · -- overUsed
    intro k o hov hne
    rw [F.used]
    by_cases hkc : k = c
    · subst hkc; omega
    · rw [F.overOther k hkc] at hov
      have := h.overUsed k o hov hne
      omega
  · -- heldNext
    intro k hk
    rw [F.next]
    exact h.heldNext k hk
  · -- untouched
    intro k hk hov h1 h2 h3
    rw [F.own] at hk
    have hkc : k ≠ c := by
      rintro rfl
      by_cases hc : y.own k = true
      · rw [hc] at hk; cases hk
      · obtain ⟨o', -, h5, -⟩ := hrel (by simpa using hc)
        rw [h5] at hov; cases hov
    rw [F.overOther k hkc] at hov
    rw [hune k hkc]
    exact h.untouched k hk hov h1 h2 h3
  · -- used
    rw [Execute.bump_used, Mem.used_ensure, F.used, h.used]
    omega
  · -- counts
    rw [Mem.bump_counts, h.counts, F.counts]
    by_cases hc : y.own c = true
    · obtain ⟨ho1, ho2⟩ := F.overOwn hc
      have hom : overMax ctx.t (y.bump c).2 = overMax ctx.t y := by
        unfold overMax; simp only [ho1, ho2]
      rw [hom, ite_eq_left hc, h.ownCount c hc]
      omega
    · have hc' : y.own c = false := by simpa using hc
      obtain ⟨o', init0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hrel hc'
      have hv' : overVal ctx.t (y.bump c).2 c = (u.cells c).count + 1 := by
        unfold overVal
        rw [h1]
        simp only [h2, h3]
        split_ifs <;> omega
      have hmax : overMax ctx.t (y.bump c).2 = max (overMax ctx.t y) ((u.cells c).count + 1) := by
        apply le_antisymm
        · rw [overMax_le_iff]
          intro k hk
          by_cases hkc : k = c
          · subst hkc; rw [hv']; exact le_max_right _ _
          · have : overVal ctx.t (y.bump c).2 k = overVal ctx.t y k := by
              unfold overVal; rw [F.overOther k hkc]
            rw [this]
            exact le_trans (le_overMax _ _ (h9 k hk hkc)) (le_max_left _ _)
        · refine max_le ((overMax_le_iff _ _ _).2 fun k hk ↦ ?_) ?_
          · by_cases hkc : k = c
            · subst hkc; exact le_trans h7 (by rw [← hv']; exact le_overMax _ _ h6)
            · have : overVal ctx.t (y.bump c).2 k = overVal ctx.t y k := by
                unfold overVal; rw [F.overOther k hkc]
              rw [← this]; exact le_overMax _ _ (h8 k hk)
          · rw [← hv']; exact le_overMax _ _ h6
      rw [hmax, ite_eq_right hc]
      omega
  · -- reads
    rw [Execute.bump_reads, h.reads]
  · -- spec
    refine ⟨σ.ensure c, { s with used := max s.used (c + 1) }, (Execute.bump_rel hσ c).1,
      models_ensure hM c, ?_, ?_, hσs, ?_, ?_⟩
    · rw [F.events]; exact hSub
    · intro k j hj
      rw [F.links] at hj
      exact hlinks k j hj
    · intro k v hk
      rw [F.events] at hk
      exact hput k v hk
    · intro a b hab
      rw [F.events] at hab
      exact hlink a b hab
  · -- own
    rw [F.own]; exact h.own
  · exact h.cleanU.bump c
  · exact h.cleanY.bump c
  · rw [Execute.bump_g]; exact h.tableU
  · rw [F.g]; exact h.shared
  · exact h.sharedInv
  · intro x k hk
    rw [F.cache] at hk
    exact h.cache x k hk

omit [LawfulSharedGPowTable T] in
/-- **`read`** (C4): a cell the segment sees not written gives up; of a written one, `read` is a
`bump`, and the serial cell is written too. -/
theorem sim_read
    (h : SegSim ctx u y) :
    SegEsc ctx (Machine.read y c).2.2 ∨
      (Machine.read u c).1 = (Machine.read y c).1 ∧
        SegSim ctx (Machine.read u c).2.2 (Machine.read y c).2.2 := by
  show SegEsc ctx (y.read c).2.2 ∨ (u.read c).1 = (y.read c).1 ∧
    SegSim ctx (u.read c).2.2 (y.read c).2.2
  rw [SegMem.read_snd, SegMem.read_fst]
  by_cases hw : (y.view c).state = .written
  · by_cases hfo : y.own c = false ∧ y.foreign c = true
    · refine .inl (.inl (SegMem.bump_abandoned ?_))
      simp only [SegMem.readState, hw, ne_eq, not_true_eq_false, ite_false]
      exact SegMem.slot_foreign hfo.1 hfo.2
    · have hrs : y.readState c = ((y.ensure c).slot c).2 := by
        simp [SegMem.readState, hw]
      rw [hrs, SegMem.bump_slot hfo]
      -- the serial cell is written, with the segment's word
      have hu : (u.cells c).state = .written ∧ (u.cells c).word = (y.view c).word := by
        rcases hc : y.own c with _ | _
        · obtain ⟨h1, h2⟩ := h.view_written ctx hc hw
          exact ⟨state_of_isWritten h1, by rw [← word_of_isWritten h1, h2]⟩
        · have hv : y.view c = y.mem.cells c := by simp [SegMem.view, hc]
          rw [hv] at hw ⊢
          have := h.ownEq c hc (by rw [hw]; simp)
          exact ⟨this.2.trans hw, this.1⟩
      rcases sim_bump ctx h (c := c) with hE | hS
      · exact .inl hE
      · refine .inr ⟨?_, ?_⟩
        · show (u.read c).1 = _
          rw [Execute.read_fst, hu.2]
        · rw [read_eq_bump hu.1]; exact hS
  · refine .inl (.inl (SegMem.bump_abandoned ?_))
    simp [SegMem.readState, hw, SegMem.abandon]

end Sim

end

end ProverAsm.Model.Segments
