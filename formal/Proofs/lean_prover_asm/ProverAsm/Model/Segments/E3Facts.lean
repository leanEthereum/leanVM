module

public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.Step

/-!
# The merge's step: the prediction and frame facts (Group P)

The hypotheses of `mergeRel_of_merge` (`E3.lean`) that follow from the prediction, the dispatch's
tests and the segment's walk, at segment `c` of a dispatch from `v` (`STEP.md`, E3-discharge,
Group P). Each lemma takes only what it needs of `mergeInv_step`'s context.

Along the way: a pass of the loop keeps the streams' entries over any machine
(`walkStepM_entries`), so the serial run and a segment's walk do.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Semantics

@[expose] public section

/-! ## A pass keeps the streams' entries -/

/-- The streams' entries of a run. -/
abbrev Run.entries (r : Run) : Array (Option (Array (List E))) := r.streams.map (·.entries)

theorem Stream.pop_entries {s s' : Stream} {len : Nat} {e : List E}
    (h : s.pop len = .ok (e, s')) : s'.entries = s.entries := by
  unfold Stream.pop at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

theorem popStream_entries {ss ss' : Array Stream} {sid len : Nat} {e : List E}
    (h : popStream ss sid len = .ok (e, ss')) :
    ss'.map (·.entries) = ss.map (·.entries) := by
  unfold popStream at h
  split at h
  · cases h
  · rename_i s hs
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      cases h
      obtain ⟨e', s'⟩ := p
      have he := Stream.pop_entries hp
      apply Array.ext
      · simp
      · intro i h1 h2
        simp only [Array.getElem_map, Array.set!_eq_setIfInBounds]
        by_cases hi : sid = i
        · subst hi
          obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.1 hs
          rw [Array.getElem_setIfInBounds_self (by simpa using hlt), he, hget]
        · rw [Array.getElem_setIfInBounds_ne (by simpa using h2) hi]

variable {M : Type}

/-- `x` returns a value with `Q` where it succeeds. -/
def ResS {α : Type} (Q : α → Prop) (x : MachineM M α) : Prop :=
  ∀ m a m', x m = .ok (a, m') → Q a

namespace ResS

variable {α β : Type} {Q : α → Prop}

theorem triv (x : MachineM M α) : ResS (fun _ ↦ True) x := fun _ _ _ _ ↦ trivial

theorem pure {a : α} (h : Q a) : ResS Q (Pure.pure a : MachineM M α) := by
  intro m b m' hb; cases hb; exact h

theorem throw (e : Fault) : ResS Q (MonadExcept.throw e : MachineM M α) := by
  intro _ _ _ h; cases h

theorem lift (x : Except Fault α) :
    ResS (fun a ↦ x = .ok a) (MonadLiftT.monadLift x : MachineM M α) := by
  intro m a m' h
  cases x with
  | error => cases h
  | ok => cases h; rfl

theorem bind {P : α → Prop} {R : β → Prop} {x : MachineM M α} {f : α → MachineM M β}
    (hx : ResS P x) (hf : ∀ a, P a → ResS R (f a)) : ResS R (x >>= f) := by
  intro m b m' h
  rw [MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; exact hf p.1 (hx m p.1 p.2 hxm) p.2 b m' h

theorem foldlM {γ : Type} {E' : β → α} {f : β → γ → MachineM M β}
    (hf : ∀ b a, ResS (fun b' ↦ E' b' = E' b) (f b a)) :
    ∀ (l : List γ) (b : β), ResS (fun b' ↦ E' b' = E' b) (l.foldlM f b)
  | [], b => pure rfl
  | a :: l, b => bind (hf b a) fun b' hb' ↦ by
      intro m c m' h
      exact (foldlM hf l b' m c m' h).trans hb'

end ResS

variable [Machine M]

/-- One step of `res`: a split, a pure, a throw, or a bind past a value it does not read. -/
local syntax "res_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| res_step) => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact ResS.pure rfl
  | with_reducible exact ResS.throw _
  | with_reducible refine ResS.bind (ResS.triv _) fun _ _ ↦ ?_)

/-- Close a goal `ResS (entries · = …) x` by `x`'s structure. -/
local macro "res" : tactic => `(tactic| repeat' res_step)

theorem allocateS_entries (r : Run) (ptr size : Nat) :
    ResS (fun r' ↦ r'.entries = r.entries) (allocateS r ptr size : MachineM M Run) := by
  unfold allocateS; res

theorem runHintS_entries (r : Run) (h : RHint) (sid : Nat) :
    ResS (fun r' ↦ r'.entries = r.entries) (runHintS r h sid : MachineM M Run) := by
  unfold runHintS
  cases h <;> dsimp only
  -- The witness hints: the streams `popStream` returns.
  case witnessStack =>
    refine ResS.bind (ResS.triv _) fun _ _ ↦ ResS.bind (ResS.lift _) fun _ hp ↦ ?_
    exact ResS.bind (ResS.triv _) fun _ _ ↦ ResS.pure (popStream_entries hp)
  case witnessHeap =>
    refine ResS.bind (ResS.triv _) fun _ _ ↦ ResS.bind (ResS.triv _) fun _ _ ↦
      ResS.bind (ResS.triv _) fun _ _ ↦ ResS.bind (ResS.lift _) fun _ hp ↦ ?_
    exact ResS.bind (ResS.triv _) fun _ _ ↦ ResS.pure (popStream_entries hp)
  all_goals repeat' (first | with_reducible exact allocateS_entries _ _ _ | res_step)

theorem runArithS_entries (isXor : Bool) (r : Run) (a b c : Nat) :
    ResS (fun r' ↦ r'.entries = r.entries) (runArithS isXor r a b c : MachineM M Run) := by
  unfold runArithS; res

theorem runOpS_entries (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    ResS (fun x : Run × Array KeccakState ↦ x.1.entries = r.entries)
      (runOpS plan ks r op : MachineM M (Run × Array KeccakState)) := by
  unfold runOpS
  cases op <;> dsimp only
  case xor => exact ResS.bind (runArithS_entries _ _ _ _ _) fun _ h ↦ ResS.pure h
  case mul => exact ResS.bind (runArithS_entries _ _ _ _ _) fun _ h ↦ ResS.pure h
  all_goals res

theorem stepAtS_entries (plan : Plan) (ks : Array KeccakState) (r : Run) :
    ResS (fun x : Run × Array KeccakState ↦ x.1.entries = r.entries)
      (stepAtS plan ks r : MachineM M (Run × Array KeccakState)) := by
  unfold stepAtS
  refine ResS.bind (ResS.foldlM (E' := Run.entries) (fun _ _ ↦ runHintS_entries _ _ _) _ _)
    fun r1 h1 ↦ ResS.bind (ResS.triv _) fun _ _ ↦ ?_
  intro m x m' h
  exact (runOpS_entries plan ks _ _ m x m' h).trans h1

/-- **A pass of the loop keeps the streams' entries**, over any machine. -/
theorem walkStepM_entries {plan : Plan} {ks : Array KeccakState} {m : M} {r : Run}
    {y : M × Run × Array KeccakState} (hy : walkStepM plan ks m r = .ok y) :
    y.2.1.entries = r.entries := by
  unfold walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      exact stepAtS_entries plan ks r m (r', ks') m' heq

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState GPowTable LawfulGPowTable
  MemRel Arms Preserves walkStepM_pres walkStepM_entries walkStep_eq_M)

@[expose] public section

/-! ## The held frame's overlay cells enter with no count -/

namespace SegMem

variable {T : Type} {s : SegMem T}

/-- The segment's seeds and next frame are `l`, and an overlay cell of the next frame entered with
no count. -/
def HeldInit (l : List (Nat × Cell) × (Nat × Nat)) (s : SegMem T) : Prop :=
  s.fixed = l ∧ ∀ k o, inRange l.2 k = true → s.seg.overlay k = some o → o.init = 0

variable {l : List (Nat × Cell) × (Nat × Nat)}

theorem HeldInit.of (h : HeldInit l s) {s' : SegMem T} (hf : s'.fixed = s.fixed)
    (ho : s'.seg.overlay = s.seg.overlay) : HeldInit l s' :=
  ⟨hf.trans h.1, fun k o hk hs ↦ h.2 k o hk (ho ▸ hs)⟩

theorem HeldInit.over (hl : ∀ k, inRange l.2 k = true → l.1.find? (·.1 == k) = none)
    (h : HeldInit l s) (c : Nat) : HeldInit l (s.over c).2 := by
  unfold SegMem.over
  dsimp only
  generalize hs1 : (if s.foreign c = true then s.abandon else s) = s1
  have h1 : HeldInit l s1 := by subst hs1; split <;> exact h.of rfl rfl
  split
  · exact h1
  · refine ⟨h1.1, fun k o hk ho ↦ ?_⟩
    simp only [setAt] at ho
    split at ho
    · rename_i hkc
      subst hkc
      cases ho
      -- A cell of the next frame enters unwritten: it is no seed.
      have hf : s1.seg.seeds = l.1 ∧ s1.seg.next = l.2 := Prod.mk.inj h1.1
      unfold SegMem.fresh
      rw [hf.1, hl k hk]
      simp [hf.2, hk, Cell.unwritten]
    · exact h1.2 k o hk ho

theorem HeldInit.slot (hl : ∀ k, inRange l.2 k = true → l.1.find? (·.1 == k) = none)
    (h : HeldInit l s) (c : Nat) : HeldInit l (s.slot c).2 := by
  unfold SegMem.slot; split
  · exact h
  · exact h.over hl c

theorem HeldInit.setSlot (h : HeldInit l s) (c : Nat) (x : Cell) : HeldInit l (s.setSlot c x) := by
  refine ⟨(fixed_setSlot c x).trans h.1, fun k o hk ho ↦ ?_⟩
  unfold SegMem.setSlot at ho
  split at ho
  · exact h.2 k o hk ho
  · simp only [setAt] at ho
    split at ho
    · subst_vars
      rcases hs : s.seg.overlay k with _ | o'
      · rw [hs] at ho; cases ho
      · rw [hs] at ho
        cases ho
        exact h.2 k o' hk hs
    · exact h.2 k o hk ho

variable (hl : ∀ k, inRange l.2 k = true → l.1.find? (·.1 == k) = none)
include hl

theorem HeldInit.observe (h : HeldInit l s) (c : Nat) : HeldInit l (s.observe c).2 := by
  unfold SegMem.observe
  dsimp only
  have h1 := h.slot hl c
  revert h1
  rcases s.slot c with ⟨x, s1⟩
  intro h1
  dsimp only
  split <;> (try split) <;> exact h1.of rfl rfl

theorem HeldInit.store (h : HeldInit l s) (c : Nat) (v : E) : HeldInit l (s.store c v).2 := by
  unfold SegMem.store
  dsimp only
  have h1 := h.slot hl c
  revert h1
  rcases s.slot c with ⟨x, s1⟩
  intro h1
  dsimp only
  split
  · exact h1.of rfl rfl
  · have h2 := h1.setSlot c { x with word := v, state := .written }
    split
    · exact h2.of rfl rfl
    · exact h2

theorem HeldInit.spreadTo (v : E) : ∀ (ps : List Nat) (acc : List Nat × SegMem T),
    HeldInit l acc.2 → HeldInit l (spreadTo v ps acc).2
  | [], _, h => h
  | p :: ps, (todo, s), h => by
    unfold SegMem.spreadTo
    dsimp only
    have h1 := HeldInit.store hl h p v
    revert h1
    rcases s.store p v with ⟨b, s1⟩
    intro h1
    exact HeldInit.spreadTo v ps _ h1

theorem HeldInit.spreadLoop (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    HeldInit l s → HeldInit l (spreadLoop v n todo s)
  | 0, _, _, h => h
  | _ + 1, [], _, h => h
  | n + 1, c :: todo, s, h => by
    unfold SegMem.spreadLoop
    dsimp only
    have h1 := HeldInit.spreadTo hl v (s.seg.links c)
      (todo, { s with seg.links := setAt s.seg.links c [] }) (h.of rfl rfl)
    revert h1
    rcases SegMem.spreadTo v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] })
      with ⟨todo', s1⟩
    intro h1
    exact HeldInit.spreadLoop v n todo' s1 h1

theorem HeldInit.put (h : HeldInit l s) (c : Nat) (v : E) : HeldInit l (s.put c v) := by
  unfold SegMem.put
  dsimp only
  have h1 := HeldInit.store hl (h.of (s' := s.ensure c) rfl rfl) c v
  revert h1
  rcases (s.ensure c).store c v with ⟨b, s1⟩
  intro h1
  dsimp only
  split
  · exact HeldInit.spreadLoop hl v _ _ _ h1
  · exact h1

theorem HeldInit.linkTo (h : HeldInit l s) (x y : Nat) : HeldInit l (s.linkTo x y) := by
  unfold SegMem.linkTo
  dsimp only
  have h1 := (h.of (s' := s.ensure x) rfl rfl).slot hl x
  revert h1
  rcases (s.ensure x).slot x with ⟨cx, s1⟩
  intro h1
  dsimp only
  have h2 : HeldInit l (if cx.state = .unwritten then s1.setSlot x { cx with state := .linked }
      else s1) := by
    split
    · exact h1.setSlot _ _
    · exact h1
  exact h2.of rfl rfl

theorem HeldInit.bump (h : HeldInit l s) (c : Nat) : HeldInit l (s.bump c).2 := by
  unfold SegMem.bump
  dsimp only
  have h1 := (h.of (s' := s.ensure c) rfl rfl).slot hl c
  revert h1
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h1
  dsimp only
  have h2 := h1.setSlot c { x with count := x.count + 1 }
  split <;> exact h2.of rfl rfl

theorem HeldInit.read (h : HeldInit l s) (c : Nat) : HeldInit l (s.read c).2.2 := by
  unfold SegMem.read
  dsimp only
  have h1 := (h.of (s' := s.ensure c) rfl rfl).slot hl c
  revert h1
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h1
  have h2 : HeldInit l (if x.state ≠ .written then s1.abandon else s1) := by
    split
    · exact h1.of rfl rfl
    · exact h1
  have h3 := HeldInit.bump hl h2 c
  revert h3
  rcases (if x.state ≠ .written then s1.abandon else s1).bump c with ⟨n, s2⟩
  exact id

theorem HeldInit.derefCell (h : HeldInit l s) (a2 a3 : Nat) : HeldInit l (s.derefCell a2 a3) := by
  unfold SegMem.derefCell
  dsimp only
  generalize hs : (if (!(s.own a2 && s.own a3)) = true then s.event (.link a2 a3) else s) = s0
  have h0 : HeldInit l s0 := by subst hs; split <;> exact h.of rfl rfl
  have h1 := h0.slot hl a2
  revert h1
  rcases s0.slot a2 with ⟨c2, s1⟩
  intro h1
  have h2 := h1.slot hl a3
  revert h2
  rcases s1.slot a3 with ⟨c3, s2⟩
  intro h2
  dsimp only
  split
  · exact HeldInit.put hl h2 _ _
  · split
    · exact HeldInit.put hl h2 _ _
    · exact HeldInit.linkTo hl (HeldInit.linkTo hl h2 _ _) _ _

omit hl in
variable [GPowTable T] [SharedGPowTable T] in
/-- **A segment's operations keep `HeldInit`.** -/
theorem heldInit_preserves (hl : ∀ k, inRange l.2 k = true → l.1.find? (·.1 == k) = none) :
    Preserves (M := SegMem T) (HeldInit l) where
  ensure _ _ h := h.of rfl rfl
  written s c h := by
    show HeldInit l (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2
    have := HeldInit.observe hl h c
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show HeldInit l (match s.observe c with | (x, s) => (x.word, s)).2
    have := HeldInit.observe hl h c
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := HeldInit.read hl h c
  put s c v m' h e := by cases e; exact HeldInit.put hl h c v
  bump s c h := HeldInit.bump hl h c
  derefCell s a b m' h e := by cases e; exact HeldInit.derefCell hl h a b
  row _ _ h := h.of rfl rfl
  gNote s k h := h.of (fixed_gNote k) (by
    show (s.gNote k).seg.overlay = _; unfold SegMem.gNote; split <;> rfl)
  gGrow s k h := h.of (fixed_gGrow k) (by
    show (s.gGrow k).seg.overlay = _; unfold SegMem.gGrow; split <;> rfl)
  gPow s k h := h.of (fixed_gPow k) (by
    show (s.gPow k).2.seg.overlay = _; unfold SegMem.gPow; split <;> rfl)
  gLogBelow s x b h := h.of (fixed_gLogBelow x b) (by
    show (s.gLogBelow x b).2.seg.overlay = _
    unfold SegMem.gLogBelow
    split
    · rfl
    · split <;> rfl)

end SegMem

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's walk keeps `HeldInit`.** -/
theorem segWalk_heldInit {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    {l : List (Nat × Cell) × (Nat × Nat)}
    (hl : ∀ k, inRange l.2 k = true → l.1.find? (·.1 == k) = none)
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y)))
    (hx : (toSegMem x).HeldInit l) : (toSegMem y).HeldInit l := by
  generalize hr : (Except.ok (b, y) : Except Execute.ExecError (Bool × (WalkState T × SegOut))) = r
    at h
  induction h with
  | halt => cases hr; exact hx
  | fault => cases hr
  | stopped => cases hr; exact hx
  | fail => cases hr
  | next _ _ hst _ ih =>
    refine ih ?_ hr
    simp only [segInterp, Except.map] at hst
    split at hst
    · cases hst
    · rename_i z hz
      cases hst
      exact walkStepM_pres (SegMem.heldInit_preserves hl) hx hz

/-! ## Runs: the pc and the streams' entries -/

omit [SharedGPowTable T] in
/-- The serial run keeps the streams' entries. -/
theorem reaches_entries {plan : Plan} {x t : WalkState T} (h : Reaches (execInterp plan) x t) :
    t.2.1.entries = x.2.1.entries := by
  induction h with
  | refl => rfl
  | step _ hst _ ih => exact ih.trans (walkStepM_entries ((walkStep_eq_M _ _ _ _).trans hst))

/-- A segment's walk keeps the streams' entries. -/
theorem segWalk_entries {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) : y.2.1.entries = x.2.1.entries := by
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
      exact walkStepM_entries hz

omit [SharedGPowTable T] in
/-- **The serial run at a stop of the loop is at its pc**: what `MergeInvG`'s `t.2.1.pc = p.pc`
needs at the next segment. -/
theorem walk_pc {plan : Plan} {p : Prediction Arg} {i : Nat} {t t' : WalkState T}
    (h : Walk (execInterp plan) (p.stop i) t (.ok (true, t'))) : t'.2.1.pc = p.pc :=
  reached_pc (Walk.reached_of_stopped h)

/-- **`hpc`**: a segment stops at the loop's pc. -/
theorem segWalk_pc {plan : Plan} {p : Prediction Arg} {i : Nat} {x : WalkState T × SegOut}
    {y : WalkState T} {g : SegOut}
    (h : Walk (segInterp (T := T) plan) (p.stop i) x (.ok (true, (y, g)))) : g.1.pc = p.pc := by
  have := Walk.reached_of_stopped h
  simp only [Prediction.stop, reached, segInterp, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.2

/-! ## The prediction -/

omit [GPowTable T] [SharedGPowTable T] in
/-- `predict`'s arguments come in increasing offsets, so at distinct ones. -/
theorem predictArgs_nodup {x : WalkState T} {at1 at2 : Start} {frame1 : List Cell} {l : List Arg}
    (h : predictArgs x at1 frame1 at2 = some l) : (l.map (·.1)).Nodup := by
  unfold predictArgs at h
  suffices ∀ (os : List Nat) (acc : Option (List Arg)), os.Pairwise (· < ·) →
      (∀ l, acc = some l → (l.map (·.1)).Nodup ∧ ∀ a ∈ l, ∀ o ∈ os, a.1 < o) →
      ∀ l, os.foldl (fun acc o ↦ acc.bind fun args ↦ (predictOffset x.1 at1 at2 frame1 o).map
        fun a ↦ args ++ a.toList) acc = some l → (l.map (·.1)).Nodup from
    this _ _ List.pairwise_lt_range (fun l hl ↦ by cases hl; simp) l h
  intro os
  induction os with
  | nil => intro acc _ hacc l hl; exact (hacc l hl).1
  | cons o os ih =>
    intro acc hos hacc l hl
    refine ih _ (List.pairwise_cons.1 hos).2 ?_ l hl
    intro l' hl'
    rcases acc with _ | args
    · cases hl'
    obtain ⟨hnd, hlt⟩ := hacc args rfl
    rcases hp : predictOffset x.1 at1 at2 frame1 o with _ | a
    · simp [hp] at hl'
    · simp only [Option.bind_some, hp, Option.map_some, Option.some.injEq] at hl'
      subst hl'
      rcases a with _ | a
      · simp only [Option.toList_none, List.append_nil]
        exact ⟨hnd, fun b hb o' ho' ↦ hlt b hb o' (List.mem_cons_of_mem _ ho')⟩
      · have ha := (predictOffset_some hp).1
        refine ⟨?_, fun b hb o' ho' ↦ ?_⟩
        · simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
          refine List.nodup_append.2 ⟨hnd, List.nodup_singleton _, ?_⟩
          intro y hy z hz
          simp only [List.mem_singleton] at hz
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
          have := hlt b hb o List.mem_cons_self
          omega
        · rcases List.mem_append.1 hb with hb | hb
          · exact hlt b hb o' (List.mem_cons_of_mem _ ho')
          · simp only [Option.toList_some, List.mem_singleton] at hb
            subst hb
            rw [ha]
            exact List.rel_of_pairwise_cons hos ho'

/-- `predict`'s start of iteration 2 and cursor steps. -/
theorem predict_cursors {A : Type} {pc stream : Nat} {at1 : Start} {len : Nat} {at2 : Start}
    {args : Option (List A)} {p : Prediction A} (h : predict pc stream at1 len at2 args = some p) :
    p.at2 = at2 ∧ p.dcur = List.zipWith (· - ·) at2.cursors at1.cursors := by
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

variable [LawfulGPowTable T]

section GroupP

variable {plan : Plan} {threads : Nat} {s v : WalkState T} {p : Prediction Arg} {n : Nat}

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- A dispatched loop's arguments lie at distinct offsets. -/
theorem prep_args_nodup (hq : prep (execDriver plan) threads s (.ready p n v)) :
    (p.args.map (·.1)).Nodup := by
  unfold prep at hq
  split at hq
  · exact hq.elim
  · rcases walkThen_cases hq with ⟨e, he⟩ | ⟨t, ht⟩ | ⟨t, -, ht⟩
    · cases he
    · cases ht
    simp only [] at ht
    split at ht
    · cases ht
    rcases walkThen_cases ht with ⟨e, he⟩ | ⟨u, hu⟩ | ⟨u, -, hu⟩
    · cases he
    · cases hu
    split at hu
    · cases hu
    · rename_i p' hp
      split at hu
      · cases hu
      · rcases checks_cases _ u _ hu with ⟨o, ho⟩ | ⟨v', -, hk, -⟩
        · cases ho
        · split at hk
          · simp only [Prep.ready.injEq] at hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            exact predictArgs_nodup (predict_args hp).1
          · cases hk

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- Every predicted start's cursors cover the dispatch start's streams. -/
theorem prep_cursors (hq : prep (execDriver plan) threads s (.ready p n v)) (k : Nat) :
    v.2.1.streams.size ≤ (p.start k).cursors.length := by
  unfold prep at hq
  split at hq
  · exact hq.elim
  · rcases walkThen_cases hq with ⟨e, he⟩ | ⟨t, ht⟩ | ⟨t, -, ht⟩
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
      · rcases checks_cases _ u _ hu with ⟨o, ho⟩ | ⟨v', hr, hk, -⟩
        · cases ho
        · split at hk
          · simp only [Prep.ready.injEq] at hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            obtain ⟨hat2, hdcur⟩ := predict_cursors hp
            have huv := congrArg Array.size (reaches_entries hr)
            have htu := congrArg Array.size (reaches_entries hwu.reaches)
            simp only [Execute.Run.entries, Array.size_map] at huv htu
            simp only [Prediction.start, List.length_zipWith, hat2, hdcur, Driver.startOf,
              execDriver, execInterp, Execute.interpCursors, Array.length_toList, Array.size_map]
            omega
          · cases hk

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- **`hargsOwn`**: segment `c`'s cells are its own. -/
theorem segCells_ownIn (hq : prep (execDriver plan) threads s (.ready p n v)) {c : Nat}
    (hc : c < segmentCount n threads) :
    ∀ k, SegCells p (bounds n (segmentCount n threads)) c k →
      ownIn (segOwn p (bounds n (segmentCount n threads)) c) k = true :=
  fun _ h ↦ (ownIn_segOwn hc).2 (segCells_owns hq hc h)

omit [SharedGPowTable T] in
/-- **`hownL`**: segment `c`'s own cells are no later segment's. -/
theorem ownIn_not_later (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    {c : Nat} (hc : c < segmentCount n threads) :
    ∀ k, ownIn (segOwn p (bounds n (segmentCount n threads)) c) k = true →
      ¬ Later p (bounds n (segmentCount n threads)) (c + 1) k := by
  rintro k hk ⟨j, hj, hjl, hkj⟩
  have hjs : j < segmentCount n threads := by rw [bounds_length] at hjl; omega
  have := owns_unique Ar hq hjs hc (segCells_owns hq hjs hkj) ((ownIn_segOwn hc).1 hk)
  omega

omit [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] in
/-- **`hSegL`**: a cell of segment `c + 1`, if there is one, is a later one. -/
theorem segCells_later {bs : List Nat} {c : Nat} (hlen : c + 1 + 1 < bs.length) :
    ∀ k, SegCells p bs (c + 1) k → Later p bs (c + 1) k :=
  fun _ hk ↦ ⟨c + 1, le_rfl, hlen, hk⟩

omit [LawfulGPowTable T] in
/-- The merge's held frame is the next segment's first frame, of a segment not the last. -/
theorem mergeSkip_next {c : Nat} {si si' : WalkState T} {g : SegOut} {stop : Stop} {b : Bool}
    (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) stop (segInit si p (bounds n (segmentCount n threads)) c)
      (.ok (b, (si', g)))) {k : Nat}
    (hk : mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = true) :
    c + 1 < segmentCount n threads ∧ p.InNext (bound n (segmentCount n threads) (c + 1)) k := by
  have hnext : g.2.1.next = ((max (p.start (bound n (segmentCount n threads) (c + 1))).fp low),
      (p.start (bound n (segmentCount n threads) (c + 1))).fp + p.stride) := by
    have := congrArg Prod.snd (segWalk_fixed hw)
    rw [← bounds_getD (Nat.succ_le_of_lt hc : c + 1 ≤ _)]
    exact this
  unfold mergeSkip at hk
  cases hb : Nat.beq (c + 1) (segmentCount n threads)
  · rw [hb] at hk
    simp only [Bool.false_eq_true, ↓reduceIte, hnext, inRange, Bool.and_eq_true, Nat.ble_eq,
      Nat.blt_eq] at hk
    have hne : c + 1 ≠ segmentCount n threads := fun h ↦ by rw [h, Nat.beq_refl] at hb; cases hb
    exact ⟨by omega, hk⟩
  · rw [hb] at hk
    simp [inRange] at hk

omit [LawfulGPowTable T] in
/-- **`hheldS`**: a held cell is segment `c + 1`'s. -/
theorem held_segCells {c : Nat} {si si' : WalkState T} {g : SegOut} {stop : Stop} {b : Bool}
    (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) stop (segInit si p (bounds n (segmentCount n threads)) c)
      (.ok (b, (si', g)))) :
    ∀ k, mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = true →
      SegCells p (bounds n (segmentCount n threads)) (c + 1) k := by
  intro k hk
  obtain ⟨hc1, hin⟩ := mergeSkip_next hc hw hk
  have h2 : 2 ≤ bound n (segmentCount n threads) (c + 1) := by
    have := firstIter_le_bound n (segmentCount n threads) (c + 1)
    simp only [firstIter] at this
    omega
  exact .inl ((ownIn_segOwn hc1).2
    (Prediction.next_owned p h2 (bound_lt_succ (segmentCount_le n threads) hc1) hin))

omit [LawfulGPowTable T] in
/-- **`hheldL`**: a held cell is a later one. -/
theorem held_later {c : Nat} {si si' : WalkState T} {g : SegOut} {stop : Stop} {b : Bool}
    (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) stop (segInit si p (bounds n (segmentCount n threads)) c)
      (.ok (b, (si', g)))) :
    ∀ k, mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = true →
      Later p (bounds n (segmentCount n threads)) (c + 1) k := by
  intro k hk
  have hc1 := (mergeSkip_next hc hw hk).1
  exact ⟨c + 1, le_rfl, by rw [bounds_length]; omega, held_segCells hc hw k hk⟩

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- **`hpredLinked`**: no predicted argument is linked. -/
theorem predCell_not_linked (hq : prep (execDriver plan) threads s (.ready p n v)) (b k : Nat) :
    (predCell p b k).state ≠ .linked := by
  unfold predCell
  rcases hf : (predArgs p b).find? (·.1 == k) with _ | x
  · simp [hf, Cell.unwritten]
  · have hx := List.mem_of_find?_eq_some hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    simp only [hf, Option.map_some, Option.getD_some]
    rw [show ({ a.2.1 with word := a.2.1.word * ofK (a.2.2 ^ (b - 2)) } : Cell).state =
      a.2.1.state from rfl, (prep_args hq a ha).2]
    exact fun h ↦ by cases h

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- **`hpred`**: a predicted argument's count is the dispatch start's at iteration `FIRST`'s
argument (`argsHold`), so at most the merged state's highest count. -/
theorem predArgs_count_le (hq : prep (execDriver plan) threads s (.ready p n v))
    (hv : v.1.CountsLe) {m t : WalkState T} (hvt : v.1.counts ≤ t.1.counts)
    (hmt : m.1.counts = t.1.counts) (b : Nat) :
    ∀ x ∈ predArgs p b, x.2.count ≤ m.1.counts := by
  intro x hx
  obtain ⟨_, _, -, -, -, -, -, hargs, -⟩ := prep_ready hq
  have hargs' : argsHold v p firstIter = true := hargs
  unfold argsHold at hargs'
  rw [List.all_eq_true] at hargs'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  have h1 := hargs' _ (List.mem_map_of_mem ha)
  simp only [beq_iff_eq] at h1
  have h2 := congrArg Cell.count h1
  show a.2.1.count ≤ _
  rw [hmt]
  exact le_trans (h2 ▸ hv _) hvt

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- A later segment's first frame is untouched at the dispatch's start (`unseenIsEmpty`). -/
theorem unseen_cell (hq : prep (execDriver plan) threads s (.ready p n v)) {c k : Nat}
    (hc : c + 1 < segmentCount n threads)
    (hk : p.InNext (bound n (segmentCount n threads) (c + 1)) k) :
    (v.1.cells k).state = .unwritten ∧ (v.1.cells k).count = 0 := by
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
  exact this

omit [LawfulGPowTable T] in
/-- **`hs0H`**: a held cell is untouched at the dispatch's start. -/
theorem held_untouched (hq : prep (execDriver plan) threads s (.ready p n v)) {c : Nat}
    {si si' : WalkState T} {g : SegOut} {stop : Stop} {b : Bool}
    (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) stop (segInit si p (bounds n (segmentCount n threads)) c)
      (.ok (b, (si', g)))) :
    ∀ k, mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = true →
      ((dispatchStart plan v p n).1.cells k).state = .unwritten ∧
        ((dispatchStart plan v p n).1.cells k).count = 0 := by
  intro k hk
  obtain ⟨hc1, hin⟩ := mergeSkip_next hc hw hk
  exact unseen_cell hq hc1 hin

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- **`hs0L`**: a later segment's cell is not linked at the dispatch's start: it has no link there
(`unseenIsEmpty`), and a linked cell has one. -/
theorem later_not_linked (hq : prep (execDriver plan) threads s (.ready p n v))
    (hv : v.1.LinkedLinks) {c : Nat} :
    ∀ k, Later p (bounds n (segmentCount n threads)) (c + 1) k →
      ((dispatchStart plan v p n).1.cells k).state ≠ .linked := by
  rintro k ⟨j, -, hjl, hkj⟩ hlk
  have hj : j < segmentCount n threads := by rw [bounds_length] at hjl; omega
  have h := segCells_owns hq hj hkj
  obtain ⟨_, _, -, -, -, -, -, -, hun⟩ := prep_ready hq
  have hun' : unseenIsEmpty v p (bounds n (segmentCount n threads)) = true := hun
  unfold unseenIsEmpty at hun'
  simp only [Bool.and_eq_true, List.all_eq_true] at hun'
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
  have hown : k ∈ cellRange (max (p.start ((bounds n (segmentCount n threads)).headD 0)).fp low)
      (max (p.start ((bounds n (segmentCount n threads)).getLastD 0)).fp low) ++
      cellRange (max (p.start ((bounds n (segmentCount n threads)).headD 0)).nextFree low)
      (max (p.start ((bounds n (segmentCount n threads)).getLastD 0)).nextFree low) := by
    rw [ha, hb]
    unfold Prediction.Owns at h
    simp only [cellRange, List.mem_append, List.mem_range'_1]
    omega
  have hl := hun'.1 k hown
  obtain ⟨z, hz⟩ := hv k hlk
  simp only [List.isEmpty_iff] at hl
  rw [hl] at hz
  cases hz

omit [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] in
/-- Writing arguments at or above `low` leaves a cell no argument there names. -/
theorem foldl_setArgs_other (k : Nat) :
    ∀ (l : List (Nat × Cell)) (m : Mem T), (∀ x ∈ l, low ≤ x.1 → x.1 ≠ k) →
      (l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m).cells k = m.cells k
  | [], _, _ => rfl
  | x :: l, m, h => by
    rw [List.foldl_cons, foldl_setArgs_other k l _ fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]
    split
    · rename_i hlow
      simp only [Mem.cells_setCell, (h x List.mem_cons_self hlow).symm, ↓reduceIte]
    · rfl

omit [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] in
/-- Writing arguments at distinct cells puts each, at or above `low`, in place. -/
theorem foldl_setArgs_mem :
    ∀ (l : List (Nat × Cell)) (m : Mem T), (l.map (·.1)).Nodup → ∀ x ∈ l, low ≤ x.1 →
      (l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m).cells x.1 = x.2
  | [], _, _, _, hx, _ => by cases hx
  | y :: l, m, hnd, x, hx, hlow => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [foldl_setArgs_other _ l _ fun z hz _ hzx ↦ hnd.1 (by
        rw [← hzx]; exact List.mem_map_of_mem (f := (·.1)) hz)]
      simp [hlow]
    · exact foldl_setArgs_mem l _ hnd.2 x hx hlow

omit [LawfulGPowTable T] in
/-- **`hinit`**: segment `c + 1`'s start holds its predicted arguments in the held frame, which
is otherwise untouched, and the dispatch start's cells elsewhere. -/
theorem segInit_next_cells (hq : prep (execDriver plan) threads s (.ready p n v))
    {σv : Exec.Mem} (hσv : MemRel v.1 σv) {c : Nat} {si si' : WalkState T} {g : SegOut}
    {stop : Stop} {b : Bool} (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) stop (segInit si p (bounds n (segmentCount n threads)) c)
      (.ok (b, (si', g)))) :
    c + 1 + 1 < (bounds n (segmentCount n threads)).length →
      ∀ k, SegCells p (bounds n (segmentCount n threads)) (c + 1) k →
        (segInit (dispatchStart plan v p n) p (bounds n (segmentCount n threads)) (c + 1)).1.1.cells
            k =
          if mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = true then
            predCell p ((bounds n (segmentCount n threads)).getD (c + 1) 0) k
          else (dispatchStart plan v p n).1.cells k := by
  intro hlen k _
  set bs := bounds n (segmentCount n threads) with hbs
  have hc1 : c + 1 < segmentCount n threads := by rw [hbs, bounds_length] at hlen; omega
  have hb : bs.getD (c + 1) 0 = bound n (segmentCount n threads) (c + 1) :=
    bounds_getD (Nat.succ_le_of_lt hc : c + 1 ≤ _)
  have hinit : (segInit (dispatchStart plan v p n) p bs (c + 1)).1.1 =
      (predArgs p (bs.getD (c + 1) 0)).foldl
        (fun (m : Mem T) x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m)
        (dispatchStart plan v p n).1 := by
    simp only [segInit, Nat.add_one_ne_zero, ↓reduceIte]
  -- The held cells are the next segment's first frame.
  have hheld : mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = true ↔
      p.InNext (bound n (segmentCount n threads) (c + 1)) k := by
    refine ⟨fun h ↦ (mergeSkip_next hc hw h).2, fun h ↦ ?_⟩
    have hnext : g.2.1.next = ((max (p.start (bound n (segmentCount n threads) (c + 1))).fp low),
        (p.start (bound n (segmentCount n threads) (c + 1))).fp + p.stride) := by
      have := congrArg Prod.snd (segWalk_fixed hw)
      rw [← hb]
      exact this
    have hlast : Nat.beq (c + 1) (segmentCount n threads) = false := by
      cases hbq : Nat.beq (c + 1) (segmentCount n threads)
      · rfl
      · have := Nat.eq_of_beq_eq_true hbq
        omega
    unfold Prediction.InNext at h
    simp only [mergeSkip, hlast, Bool.false_eq_true, ↓reduceIte, hnext, inRange,
      Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    exact h
  -- An argument at or above `low` lies in the held frame.
  have hargHeld : ∀ x ∈ predArgs p (bs.getD (c + 1) 0), low ≤ x.1 →
      p.InNext (bound n (segmentCount n threads) (c + 1)) x.1 := by
    intro x hx hlow
    obtain ⟨a, ha, hxa⟩ := List.mem_map.1 hx
    have hx1 : x.1 = (p.start (bs.getD (c + 1) 0)).fp + a.1 := by rw [← hxa]
    have := (prep_args hq a ha).1
    rw [hb] at hx1
    unfold Prediction.InNext
    omega
  have hnd : ((predArgs p (bs.getD (c + 1) 0)).map (·.1)).Nodup := by
    have heq : (predArgs p (bs.getD (c + 1) 0)).map (·.1) =
        (p.args.map (·.1)).map ((p.start (bs.getD (c + 1) 0)).fp + ·) := by
      simp [predArgs, Function.comp_def]
    rw [heq]
    exact (prep_args_nodup hq).map fun _ _ h ↦ Nat.add_left_cancel h
  rw [hinit]
  rcases hf : (predArgs p (bs.getD (c + 1) 0)).find? (·.1 == k) with _ | x
  · -- No argument at `k`: memory's cell, untouched where held.
    have hother := foldl_setArgs_other k (predArgs p (bs.getD (c + 1) 0))
      (dispatchStart plan v p n).1 fun x hx _ hxk ↦ by
        have := List.find?_eq_none.1 hf x hx
        simp [hxk] at this
    rw [hother]
    split
    · rename_i hk
      obtain ⟨hst, hcnt⟩ := unseen_cell hq hc1 (hheld.1 hk)
      have hword := word_zero_of_memRel hσv (k := k) (by rw [hst]; exact fun h ↦ by cases h)
      unfold predCell
      rw [hf]
      simp only [Option.map_none, Option.getD_none]
      show v.1.cells k = Cell.unwritten
      cases hcell : v.1.cells k
      simp only [hcell] at hst hcnt hword
      simp [Cell.unwritten, hst, hcnt, hword]
    · rfl
  · have hx := List.mem_of_find?_eq_some hf
    have hxk : x.1 = k := by simpa using List.find?_some hf
    by_cases hlow : low ≤ k
    · -- An argument at `k`: held, and the fold puts it there.
      have hin := hargHeld x hx (hxk ▸ hlow)
      rw [hxk] at hin
      have hset := foldl_setArgs_mem _ (dispatchStart plan v p n).1 hnd x hx (hxk ▸ hlow)
      rw [hxk] at hset
      simp only [hheld.2 hin, ↓reduceIte, hset]
      unfold predCell
      rw [hf]
      rfl
    · -- Below `low`: no argument is written there, and no cell there is held.
      have hnh : mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = false := by
        cases h : mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k
        · rfl
        · have := hheld.1 h
          unfold Prediction.InNext at this
          omega
      rw [hnh]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact foldl_setArgs_other k _ _ fun y _ hy hyk ↦ hlow (hyk ▸ hy)

omit [LawfulGPowTable T] in
/-- **`hheldInit`**: an overlay cell of the held frame entered with no count. -/
theorem held_overlay_init {c : Nat} {si si' : WalkState T} {g : SegOut} {stop : Stop} {b : Bool}
    (hw : Walk (segInterp plan) stop (segInit si p (bounds n (segmentCount n threads)) c)
      (.ok (b, (si', g)))) :
    ∀ k o, mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = true →
      g.2.1.overlay k = some o → o.init = 0 := by
  set y0 := toSegMem (segInit si p (bounds n (segmentCount n threads)) c) with hy0
  have hl : ∀ k, inRange y0.fixed.2 k = true → y0.fixed.1.find? (·.1 == k) = none := by
    intro k hk
    rw [List.find?_eq_none]
    intro x hx
    simp only [hy0, SegMem.fixed, toSegMem, segInit, List.mem_filter, decide_eq_true_eq] at hx
    simp only [hy0, SegMem.fixed, toSegMem, segInit, inRange, Bool.and_eq_true, Nat.ble_eq,
      Nat.blt_eq] at hk
    simp only [beq_iff_eq]
    omega
  have h0 : y0.HeldInit y0.fixed := ⟨rfl, fun k o _ ho ↦ by simp [hy0, toSegMem, segInit] at ho⟩
  have h1 := segWalk_heldInit hl hw h0
  intro k o hk ho
  have hfix : g.2.1.next = y0.seg.next := congrArg Prod.snd h1.1
  unfold mergeSkip at hk
  cases hb : Nat.beq (c + 1) (segmentCount n threads)
  · rw [hb] at hk
    simp only [Bool.false_eq_true, ↓reduceIte, hfix] at hk
    exact h1.2 k o hk ho
  · rw [hb] at hk
    simp [inRange] at hk

omit [LawfulGPowTable T] in
/-- **`hentries`**: a segment's run has the dispatch start's streams' entries, which the serial
`t` keeps. -/
theorem segWalk_entries_eq (hq : prep (execDriver plan) threads s (.ready p n v)) {c : Nat}
    {si si' t : WalkState T} {g : SegOut} {stop : Stop} {b : Bool}
    (hw : Walk (segInterp plan) stop (segInit si p (bounds n (segmentCount n threads)) c)
      (.ok (b, (si', g))))
    (hsi : si.2 = (dispatchStart plan v p n).2)
    (ht : t.2.1.streams.map (·.entries) = v.2.1.streams.map (·.entries)) :
    g.1.streams.map (·.entries) = t.2.1.streams.map (·.entries) := by
  have h1 : g.1.entries = (segInit si p (bounds n (segmentCount n threads)) c).2.1.entries :=
    segWalk_entries hw
  refine h1.trans (ht ▸ ?_)
  have hst : si.2.1.streams = v.2.1.streams := by rw [hsi]; rfl
  have hcur := prep_cursors hq ((bounds n (segmentCount n threads)).getD c 0)
  show (Array.zipWith (fun st n ↦ { st with next := n }) si.2.1.streams
    (p.start ((bounds n (segmentCount n threads)).getD c 0)).cursors.toArray).map (·.entries) = _
  rw [hst]
  apply Array.ext
  · simp only [Array.size_map, Array.size_zipWith, List.size_toArray]
    omega
  · intro i h1 h2
    simp [Array.getElem_zipWith]

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- **What the serial walk through segment `c` keeps of `MergeInvG`'s new conjuncts**: `SerialOk`,
the highest count at least the dispatch start's, the loop's pc at the stop, and the streams'
entries. -/
theorem walk_keeps {p : Prediction Arg} {i : Nat} {t t' : WalkState T}
    (h : Walk (execInterp plan) (p.stop i) t (.ok (true, t'))) (hok : t.1.SerialOk)
    (hc : v.1.counts ≤ t.1.counts)
    (he : t.2.1.streams.map (·.entries) = v.2.1.streams.map (·.entries)) :
    t'.1.SerialOk ∧ v.1.counts ≤ t'.1.counts ∧ t'.2.1.pc = p.pc ∧
      t'.2.1.streams.map (·.entries) = v.2.1.streams.map (·.entries) :=
  ⟨walk_serialOk h hok, le_trans hc (walk_counts_le h), walk_pc h,
    (reaches_entries h.reaches).trans he⟩

end GroupP

end

end ProverAsm.Model.Segments
