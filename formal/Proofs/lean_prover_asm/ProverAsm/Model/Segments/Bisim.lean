module

public import ProverAsm.Model.Segments.Ready
public import ProverAsm.Model.Execute.Walk
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Execute.ErrSim
public import ProverAsm.Model.Execute.Count

/-!
# The run with segments against the statement's executor

The run with segments is the serial run but for its dispatches (`ProverAsm.Model.Segments.Serial`).
A relation between two runs of `walk::<Mem>` that steps alike with equal errors would make that an
equality, but no useful one exists: two memories whose cells' links hold the same cells in another
order step to the same memory but for the links' order, yet where a `put` reaches two written
cells of a class with other words, the conflict it reports is the first one its walk meets, which
the order decides. So this module compares the run with segments with the statement's executor
(`Exec.loop`) instead, through the executor's model's relation (`StRelG`), which reads the links
only as sets.

- `MemEquiv m m'`, `WalkRel`: the memories hold the same cells, `used`, counts and unwritten reads,
  their links connect the same cells (a link of `m'` is a path of `m`'s, a link of `m` a path of
  `m'`'s), and `m'`'s pages cover `used` where `m`'s do. A merged dispatch leaves a memory so
  related to the serial run's, with a good g-power table, where its start is related to a
  statement's state (`DispatchSoundRel`, the merge's claim).
- `StRelG.of_rel`: the relation to the statement's state survives it, to a good g-power table.
- `Tracks K x σ`: the state `x` is related to the statement's `σ`, with `K` lane states between
  its own and those of the `KECCAK` steps left to the statement's run (`specKeccaks`), or is past
  an unwritten read with the statement's run from `σ` failing on an unwritten read.
  `walk_tracks`, `reaches_tracks`: a walk or a serial piece keeps it, with the statement's result
  (`specRun`) unchanged.
- `executeAs_spec`: `execute_as` with segments, under the merge's claim, either fails where the
  statement's run fails, at its `pc` with a fault of its code (`ExecErrMatch`), or ends in a state
  related to the statement's final state with the lane states of all the statement's `KECCAK`
  steps, or, past an unwritten read, ends where the statement's run fails on an unwritten read.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable Arms StRelG StRel
  MemRel GInj PlanRel interpHead interpStep walkStep walkHead ExecError)

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T]

/-! ## The relation -/

/-- Two memories the statement cannot tell apart: the same cells, `used`, counts and unwritten
reads, links that connect the same cells, and `m'`'s pages covering `used` where `m`'s do. -/
structure MemEquiv (m m' : Mem T) : Prop where
  cells : m'.cells = m.cells
  used : m'.used = m.used
  counts : m'.counts = m.counts
  /-- A link of `m'` to another cell is a path of `m`'s links. -/
  linksIn : ∀ x y, y ∈ m'.links x → x ≠ y → Relation.TransGen (fun a b ↦ b ∈ m.links a) x y
  /-- A cell linked to itself in `m'` is linked in `m`. -/
  linksSelf : ∀ x, x ∈ m'.links x → (m.cells x).state = .linked
  /-- A cell linked to itself in `m` has a link in `m'`. -/
  linksSelfOut : ∀ x, x ∈ m.links x → ∃ z, z ∈ m'.links x
  /-- A link of `m` is a path of `m'`'s links. -/
  linksOut : ∀ x y, y ∈ m.links x → Relation.ReflTransGen (fun a b ↦ b ∈ m'.links a) x y
  reads : m'.unwrittenReads = m.unwrittenReads
  /-- `m'`'s pages cover its `used` where `m`'s do. -/
  pages : m.used ≤ m.pages * Execute.page → m'.used ≤ m'.pages * Execute.page

/-- `MemEquiv` on the memories, and the same run and Keccak steps. -/
def WalkRel (x y : WalkState T) : Prop := MemEquiv x.1 y.1 ∧ y.2 = x.2

omit [GPowTable T] [LawfulGPowTable T] in
/-- A linked cell is in a class without a value. -/
theorem MemRel.pending_of_linked {rm : Mem T} {sm : Exec.Mem} (h : MemRel rm sm) {x : Nat}
    (hx : (rm.cells x).state = .linked) : sm.Pending x := by
  rw [h.state] at hx
  unfold Execute.sstate at hx
  split at hx
  · cases hx
  · rename_i hg
    split at hx
    · rename_i hk
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
      exact ⟨k, hk, by rw [← Exec.Mem.get_of_clsOf hk, hg]⟩
    · cases hx

omit [GPowTable T] [LawfulGPowTable T] in
/-- A cell linked to itself is linked. -/
theorem MemRel.linked_of_self {rm : Mem T} {sm : Exec.Mem} (h : MemRel rm sm) {x : Nat}
    (hx : x ∈ rm.links x) : (rm.cells x).state = .linked := by
  obtain ⟨⟨k, hk, hv⟩, -⟩ := h.links x x hx
  rw [h.state, Execute.sstate_of_get_none (by rw [Exec.Mem.get_of_clsOf hk, hv]), hk]
  rfl

omit [GPowTable T] [LawfulGPowTable T] in
/-- The relation to the statement's memory reads the links only as sets. -/
theorem MemRel.of_equiv {rm rm' : Mem T} {sm : Exec.Mem} (h : MemRel rm sm)
    (he : MemEquiv rm rm') : MemRel rm' sm where
  used := he.used.trans h.used
  pages := he.pages h.pages
  wf := h.wf
  state c := by rw [he.cells]; exact h.state c
  word c := by rw [he.cells]; exact h.word c
  above := h.above
  links x y hy := by
    by_cases hxy : x = y
    · subst hxy
      exact ⟨MemRel.pending_of_linked h (he.linksSelf x hy), rfl⟩
    have ht := he.linksIn x y hy hxy
    clear hy hxy
    induction ht with
    | single hab => exact h.links _ _ hab
    | tail _ hbc ih =>
      obtain ⟨hp, hc⟩ := ih
      exact ⟨hp, (h.links _ _ hbc).2.trans hc⟩
  conn x y k hx hy hv := by
    have hc := h.conn x y k hx hy hv
    clear hy
    induction hc with
    | refl => exact .refl
    | tail _ hab ih => exact ih.trans (he.linksOut _ _ hab)
  reads := he.reads.trans h.reads

/-- **The relation to the statement's state survives `WalkRel`**, to a good g-power table. -/
theorem StRelG.of_rel {names : Array String} {C : Exec.Ctx} {x y : WalkState T} {s : Exec.St}
    (h : StRelG names C x.1 x.2.1 s) (hr : WalkRel x y) (hg : LawfulGPowTable.Inv y.1.g) :
    StRelG names C y.1 y.2.1 s := by
  obtain ⟨he, hxy⟩ := hr
  rw [hxy]
  exact ⟨{ h.1 with mem := MemRel.of_equiv h.1.mem he }, hg⟩

omit [GPowTable T] [LawfulGPowTable T] in
theorem Mem.Bad.of_rel {x y : WalkState T} (h : Execute.Mem.Bad x.1) (hr : WalkRel x y) :
    Execute.Mem.Bad y.1 := by
  unfold Execute.Mem.Bad at *; rw [hr.1.reads]; exact h

/-! ## The statement's run -/

variable {names : Array String} {C : Exec.Ctx} {plan : Plan}

/-- The statement's run from `s`, with the steps it has left. -/
def specRun (C : Exec.Ctx) (s : Exec.St) : Except (Nat × Exec.Fault) Exec.St :=
  Exec.loop C (Execute.maxSteps - s.steps) s

/-- The `KECCAK` steps of the statement's run from `s` (`Execute.loopKeccaks`). -/
def specKeccaks (C : Exec.Ctx) (s : Exec.St) : Nat :=
  Execute.loopKeccaks C (Execute.maxSteps - s.steps) s

/-- The statement's run fails where the model's error `e` says (`Execute.ExecErrMatch`). -/
def SpecErr (C : Exec.Ctx) (s : Exec.St) (e : ExecError) : Prop :=
  ∃ e', specRun C s = .error e' ∧ Execute.ExecErrMatch e e'

/-- The statement's run fails on an unwritten read. -/
def SpecUnwritten (C : Exec.Ctx) (s : Exec.St) : Prop :=
  ∃ e', specRun C s = .error e' ∧ Execute.UnwrittenAt e'

theorem SpecUnwritten.err {s : Exec.St} (h : SpecUnwritten C s) (e : ExecError) :
    SpecErr C s e :=
  let ⟨e', h1, h2⟩ := h; ⟨e', h1, .inl h2⟩

theorem loop_succ {n : Nat} {s : Exec.St} (hhalt : ¬ (s.pc = C.ops.size - 1 ∧ s.fp = 0))
    (hout : ¬ C.ops.size - 1 < s.pc) :
    Exec.loop C (n + 1) s = (Exec.step C s).bind (Exec.loop C n) := by
  unfold Exec.loop; simp only [hhalt, hout, ↓reduceIte]; rfl

/-- A step of the statement's run takes its `KECCAK` steps, one if its instruction is a
`KECCAK`. -/
theorem specKeccaks_step {s s' : Exec.St} (hhalt : ¬ (s.pc = C.ops.size - 1 ∧ s.fp = 0))
    (hout : ¬ C.ops.size - 1 < s.pc) (hs : Exec.step C s = .ok s')
    (hs1 : s'.steps = s.steps + 1) (hlt : s.steps < Execute.maxSteps) :
    specKeccaks C s =
      (if Execute.execIsKeccak (C.ops[s.pc]?.getD default) then 1 else 0) + specKeccaks C s' := by
  unfold specKeccaks
  rw [show Execute.maxSteps - s.steps = Execute.maxSteps - s'.steps + 1 by omega]
  conv_lhs => unfold Execute.loopKeccaks
  simp only [hhalt, hout, ↓reduceIte, hs]

/-- `x` is related to the statement's `σ`, with `K` lane states between its own and those of the
statement's `KECCAK` steps left, or past an unwritten read with the statement's run from `σ`
failing on an unwritten read. -/
def Tracks (names : Array String) (C : Exec.Ctx) (K : Nat) (x : WalkState T) (σ : Exec.St) :
    Prop :=
  (StRelG names C x.1 x.2.1 σ ∧ x.2.2.size + specKeccaks C σ = K) ∨
    (Execute.Mem.Bad x.1 ∧ SpecUnwritten C σ)

/-- How the head test and the statement's loop agree. -/
theorem head_cases (hP : PlanRel names plan C) {x : WalkState T} {s : Exec.St}
    (h : StRelG names C x.1 x.2.1 s) :
    (interpHead plan x = .ok true ∧ specRun C s = .ok s ∧ specKeccaks C s = 0) ∨
      (∃ e, interpHead plan x = .error e ∧ SpecErr C s e) ∨
      (interpHead plan x = .ok false ∧ ¬ (s.pc = C.ops.size - 1 ∧ s.fp = 0) ∧
        ¬ C.ops.size - 1 < s.pc) := by
  have hpc : x.2.1.pc = s.pc := h.1.pc
  have hfp : x.2.1.fp = s.fp := h.1.fp
  have hsize := hP.size
  by_cases hhalt : s.pc = C.ops.size - 1 ∧ s.fp = 0
  · refine .inl ⟨?_, ?_, ?_⟩
    · unfold interpHead walkHead; simp only [hsize, hpc, hfp, hhalt, and_self, ↓reduceIte]; rfl
    · unfold specRun Exec.loop; simp only [hhalt, and_self, ↓reduceIte]; rfl
    · unfold specKeccaks Execute.loopKeccaks; simp only [hhalt, and_self, ↓reduceIte]
  by_cases hout : C.ops.size - 1 < s.pc
  · refine .inr (.inl ⟨⟨plan.prog.size - 1, .haltOutsideMain x.2.1.fp⟩, ?_,
      (C.ops.size - 1, .haltOutsideMain s.fp), ?_, .inr ⟨by rw [hsize], rfl⟩⟩)
    · unfold interpHead walkHead; simp only [hsize, hpc, hfp, hhalt, hout, ↓reduceIte]; rfl
    · unfold specRun Exec.loop; simp only [hhalt, hout, ↓reduceIte]; rfl
  · refine .inr (.inr ⟨?_, hhalt, hout⟩)
    unfold interpHead walkHead; simp only [hsize, hpc, hfp, hhalt, hout, ↓reduceIte]; rfl

section Step

variable (hg : GInj) (A : Arms T) (hP : PlanRel names plan C) (hsz : plan.prog.size ≤ 2 ^ 29)
  (hpos : 0 < plan.prog.size)

include hg A hP hsz hpos

/-- A pass of the loop that succeeds keeps `Tracks`, with the statement's result unchanged. -/
theorem step_tracks {K : Nat} {x t : WalkState T} {s : Exec.St} (h : StRelG names C x.1 x.2.1 s)
    (hk : x.2.2.size + specKeccaks C s = K) (hh : interpHead plan x = .ok false)
    (hst : interpStep plan x = .ok t) :
    ∃ s', specRun C s = specRun C s' ∧ Tracks names C K t s' := by
  rcases head_cases hP h with ⟨h1, _⟩ | ⟨e, h1, _⟩ | ⟨_, hhalt, hout⟩
  · rw [hh] at h1; cases h1
  · rw [hh] at h1; cases h1
  have hsteps := Execute.walkStep_steps (T := T) (ks := x.2.2) (m := x.1) (r := x.2.1)
    (m' := t.1) (r' := t.2.1) (ks' := t.2.2) hst
  have hpc : x.2.1.pc < plan.prog.size := by
    rw [hP.size, h.1.pc]; rw [hP.size] at hpos; omega
  have hS := Execute.walkStep_simE hg A hP hsz (ks := x.2.2) h hpc hsteps.2
  have hst' : walkStep plan x.2.2 x.1 x.2.1 = .ok t := hst
  have hlt : s.steps < Execute.maxSteps := h.1.steps ▸ hsteps.2
  rcases hstep : Exec.step C s with e' | s'
  · rw [hstep, hst'] at hS
    rcases hS with ⟨_, he, _⟩ | ⟨hu, _, he, hbad⟩
    · cases he
    · cases he
      refine ⟨s, rfl, .inr ⟨hbad, e', ?_, hu⟩⟩
      unfold specRun
      rw [show Execute.maxSteps - s.steps = Execute.maxSteps - s.steps - 1 + 1 by omega,
        loop_succ hhalt hout, hstep]
      rfl
  · rw [hstep, hst'] at hS
    obtain ⟨_, he, hrel⟩ := hS
    cases he
    have hs1 : s'.steps = s.steps + 1 := by
      rw [← hrel.1.steps, hsteps.1, h.1.steps]
    refine ⟨s', ?_, .inl ⟨hrel, ?_⟩⟩
    · unfold specRun
      rw [show Execute.maxSteps - s.steps = Execute.maxSteps - s'.steps + 1 by omega,
        loop_succ hhalt hout, hstep]
      rfl
    · have hst2 : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hst
      have hop : (plan.prog[x.2.1.pc]!).isKeccak =
          Execute.execIsKeccak (C.ops[s.pc]?.getD default) := by
        rw [getElem!_pos plan.prog x.2.1.pc hpc, ← h.1.pc,
          Array.getElem?_eq_getElem (hP.size ▸ hpc), Option.getD_some]
        exact (hP.ops x.2.1.pc hpc).isKeccak
      rw [← hk, Execute.walkStep_ks A hst2, specKeccaks_step hhalt hout hstep hs1 hlt, hop]
      omega

/-- A pass of the loop that fails fails the statement's run, alike. -/
theorem step_fails {x : WalkState T} {s : Exec.St} {e : ExecError} (h : StRelG names C x.1 x.2.1 s)
    (hh : interpHead plan x = .ok false) (hst : interpStep plan x = .error e) : SpecErr C s e := by
  rcases head_cases hP h with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, hhalt, hout⟩
  · rw [hh] at h1; cases h1
  · rw [hh] at h1; cases h1
  have hst' : walkStep plan x.2.2 x.1 x.2.1 = .error e := hst
  by_cases hlim : x.2.1.steps < Execute.maxSteps
  · have hpc : x.2.1.pc < plan.prog.size := by
      rw [hP.size, h.1.pc]; rw [hP.size] at hpos; omega
    have hS := Execute.walkStep_simE hg A hP hsz (ks := x.2.2) h hpc hlim
    have hlt : s.steps < Execute.maxSteps := h.1.steps ▸ hlim
    rcases hstep : Exec.step C s with e' | s'
    · rw [hstep, hst'] at hS
      rcases hS with ⟨_, he, hm⟩ | ⟨_, _, he, _⟩
      · cases he
        refine ⟨e', ?_, hm⟩
        unfold specRun
        rw [show Execute.maxSteps - s.steps = Execute.maxSteps - s.steps - 1 + 1 by omega,
          loop_succ hhalt hout, hstep]
        rfl
      · cases he
    · rw [hstep, hst'] at hS
      obtain ⟨_, he, _⟩ := hS
      cases he
  · have h0 : Execute.maxSteps - s.steps = 0 := by rw [← h.1.steps]; omega
    have he : e = ⟨x.2.1.pc, .stepLimit⟩ := by
      unfold walkStep at hst'; rw [ite_eq_left (Nat.le_of_not_lt hlim)] at hst'; cases hst'; rfl
    subst he
    refine ⟨(s.pc, .stepLimit), ?_, .inr ⟨h.1.pc, rfl⟩⟩
    unfold specRun
    rw [h0]
    unfold Exec.loop; simp only [hhalt, hout, ↓reduceIte]; rfl

end Step

/-! ## Walks and serial pieces -/

/-- A walk from a state past an unwritten read fails or ends past it. -/
theorem Walk.bad (A : Arms T) {stop : Stop} {x : WalkState T}
    {res : Except ExecError (Bool × WalkState T)}
    (h : Walk (execInterp plan) stop x res) (hb : Execute.Mem.Bad x.1) :
    (∃ e, res = .error e) ∨ ∃ b y, res = .ok (b, y) ∧ Execute.Mem.Bad y.1 := by
  induction h with
  | halt _ => exact .inr ⟨_, _, rfl, hb⟩
  | fault _ => exact .inl ⟨_, rfl⟩
  | stopped _ _ => exact .inr ⟨_, _, rfl, hb⟩
  | fail _ _ _ => exact .inl ⟨_, rfl⟩
  | @next x t r _ _ hst _ ih =>
    have hst' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hst
    obtain ⟨l, hl⟩ := Execute.walkStep_reads A hst'
    exact ih (Execute.Mem.bad_of_reads hb hl)

omit [GPowTable T] [LawfulGPowTable T] in
/-- `WalkRel` keeps nothing past `used`. -/
theorem Mem.Clean.of_rel {x y : WalkState T} (h : x.1.Clean) (hr : WalkRel x y) : y.1.Clean := by
  intro c hc
  rw [hr.1.cells]
  exact h c (hr.1.used ▸ hc)

omit [GPowTable T] [LawfulGPowTable T] in
/-- `WalkRel` keeps `SerialOk`: the cells and the highest count are the serial ones, and a
linked cell's link is a path of links from it, or a link to itself, which `linksSelfOut` keeps. -/
theorem Mem.SerialOk.of_rel {x y : WalkState T} (h : x.1.SerialOk) (hr : WalkRel x y) :
    y.1.SerialOk := by
  refine ⟨Mem.Clean.of_rel h.1 hr, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hr.1.cells, hr.1.counts]; exact h.2.1 k
  · rw [hr.1.cells] at hk
    obtain ⟨z, hz⟩ := h.2.2 k hk
    by_cases hkz : k = z
    · subst hkz; exact hr.1.linksSelfOut k hz
    · rcases Relation.reflTransGen_iff_eq_or_transGen.1 (hr.1.linksOut k z hz) with e | ht
      · exact absurd e.symm hkz
      · obtain ⟨w, hw, -⟩ := Relation.TransGen.head'_iff.1 ht
        exact ⟨w, hw⟩

/-- A serial piece from a state past an unwritten read ends past it. -/
theorem Reaches.bad (A : Arms T) {x t : WalkState T} (h : Reaches (execInterp plan) x t)
    (hb : Execute.Mem.Bad x.1) : Execute.Mem.Bad t.1 := by
  induction h with
  | refl => exact hb
  | @step x t u _ hst _ ih =>
    have hst' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hst
    obtain ⟨l, hl⟩ := Execute.walkStep_reads A hst'
    exact ih (Execute.Mem.bad_of_reads hb hl)

/-- What a walk is to the statement's run from `σ`: a failure where the statement fails; a stop or
a halt in a state it tracks, with the statement's result unchanged, and at a halt related to a
halting state. -/
def WalkSim (names : Array String) (C : Exec.Ctx) (K : Nat) (σ : Exec.St) :
    Except ExecError (Bool × WalkState T) → Prop
  | .error e => SpecErr C σ e
  | .ok (b, y) => ∃ σ', specRun C σ = specRun C σ' ∧ Tracks names C K y σ' ∧
      (b = false → StRelG names C y.1 y.2.1 σ' → specRun C σ' = .ok σ' ∧ specKeccaks C σ' = 0)

section Walks

variable (hg : GInj) (A : Arms T) (hP : PlanRel names plan C) (hsz : plan.prog.size ≤ 2 ^ 29)
  (hpos : 0 < plan.prog.size)

include hg A hP hsz hpos

/-- **A walk keeps `Tracks`.** -/
theorem walk_tracks {K : Nat} {stop : Stop} {x : WalkState T}
    {res : Except ExecError (Bool × WalkState T)}
    (h : Walk (execInterp plan) stop x res) : ∀ {σ : Exec.St}, Tracks names C K x σ →
    WalkSim names C K σ res := by
  induction h with
  | @halt x hh =>
    intro σ hσ
    refine ⟨σ, rfl, hσ, fun _ hr ↦ ?_⟩
    rcases head_cases hP hr with ⟨_, h2, h3⟩ | ⟨e, h1, _⟩ | ⟨h1, _⟩
    · exact ⟨h2, h3⟩
    · have : interpHead plan x = .ok true := hh
      rw [this] at h1; cases h1
    · have : interpHead plan x = .ok true := hh
      rw [this] at h1; cases h1
  | @fault x e hh =>
    intro σ hσ
    have he : interpHead plan x = .error e := hh
    rcases hσ with ⟨hr, _⟩ | ⟨_, hf⟩
    · rcases head_cases hP hr with ⟨h1, _⟩ | ⟨_, h1, hf⟩ | ⟨h1, _⟩
      · rw [he] at h1; cases h1
      · rw [he] at h1; cases h1; exact hf
      · rw [he] at h1; cases h1
    · exact hf.err e
  | stopped _ _ =>
    intro σ hσ
    exact ⟨σ, rfl, hσ, fun hb ↦ absurd hb (by decide)⟩
  | @fail x e hh _ hst =>
    intro σ hσ
    rcases hσ with ⟨hr, _⟩ | ⟨_, hf⟩
    · exact step_fails hg A hP hsz hpos hr hh hst
    · exact hf.err e
  | @next x t res hh _ hst hw ih =>
    intro σ hσ
    rcases hσ with ⟨hr, hk⟩ | ⟨hb, hf⟩
    · obtain ⟨σ', he, ht⟩ := step_tracks hg A hP hsz hpos hr hk hh hst
      have := ih ht
      rcases res with e | ⟨b, y⟩
      · obtain ⟨e', he', hm⟩ := (show SpecErr C σ' e from this)
        exact ⟨e', he.trans he', hm⟩
      · obtain ⟨σ'', he', hy, hfin⟩ := this
        exact ⟨σ'', he.trans he', hy, hfin⟩
    · have hst' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hst
      obtain ⟨l, hl⟩ := Execute.walkStep_reads A hst'
      have hbt := Execute.Mem.bad_of_reads hb hl
      rcases Walk.bad A hw hbt with ⟨e, rfl⟩ | ⟨b, y, rfl, hby⟩
      · exact hf.err e
      · exact ⟨σ, rfl, .inr ⟨hby, hf⟩, fun _ hr ↦ absurd hr.1.mem.reads hby⟩

/-- **A serial piece keeps `Tracks`.** -/
theorem reaches_tracks {K : Nat} {x t : WalkState T} (h : Reaches (execInterp plan) x t) :
    ∀ {σ : Exec.St}, Tracks names C K x σ →
      ∃ σ', specRun C σ = specRun C σ' ∧ Tracks names C K t σ' := by
  induction h with
  | refl => intro σ hσ; exact ⟨σ, rfl, hσ⟩
  | @step x t u hh hst _ ih =>
    intro σ hσ
    rcases hσ with ⟨hr, hk⟩ | ⟨hb, hf⟩
    · obtain ⟨σ', he, ht⟩ := step_tracks hg A hP hsz hpos hr hk hh hst
      obtain ⟨σ'', he', hu⟩ := ih ht
      exact ⟨σ'', he.trans he', hu⟩
    · have hst' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hst
      obtain ⟨l, hl⟩ := Execute.walkStep_reads A hst'
      have hbt := Execute.Mem.bad_of_reads hb hl
      exact ⟨σ, rfl, .inr ⟨Reaches.bad A ‹Reaches _ t u› hbt, hf⟩⟩

end Walks

/-! ## The run with segments -/

variable {G : Type}

/-- **The merge's claim**, over `walk::<Mem>`: a dispatch that merged, from a state `v` the tests
before it reached, leaves a state `WalkRel`-related to one the serial run from `v` reaches, with a
good g-power table, where `v` is related to a statement's state; and past an unwritten read where
`v` is. -/
def DispatchSoundRel (names : Array String) (C : Exec.Ctx) (plan : Plan)
    (M : SegMachine (WalkState T) ExecError Arg G) (threads : Nat) : Prop :=
  DispatchSound (execDriver plan) M threads fun v w t ↦
    (∀ σ, StRelG names C v.1 v.2.1 σ → v.1.SerialOk → WalkRel t w ∧ LawfulGPowTable.Inv w.1.g) ∧
    (Execute.Mem.Bad v.1 → Execute.Mem.Bad w.1)

/-- What `segments::run` returns, against the statement's run from `σ` with `K` lane states
between those of a state tracked against `σ` and of the `KECCAK` steps left. -/
def LoopsSim (names : Array String) (C : Exec.Ctx) (K : Nat) (σ : Exec.St) :
    Except ExecError (Option (WalkState T)) → Prop
  | .error e => SpecErr C σ e
  | .ok (some w) =>
    (∃ σ', specRun C σ = .ok σ' ∧ StRelG names C w.1 w.2.1 σ' ∧ w.2.2.size = K) ∨
      (Execute.Mem.Bad w.1 ∧ SpecUnwritten C σ)
  | .ok none => True

theorem LoopsSim.of_eq {K : Nat} {σ σ' : Exec.St} {r : Except ExecError (Option (WalkState T))}
    (he : specRun C σ = specRun C σ') (h : LoopsSim names C K σ' r) :
    LoopsSim names C K σ r := by
  rcases r with e | _ | w
  · obtain ⟨e', h', hm⟩ := h; exact ⟨e', he.trans h', hm⟩
  · trivial
  · rcases h with ⟨σ'', h1, h2⟩ | ⟨hb, e', h', hu⟩
    · exact .inl ⟨σ'', he.trans h1, h2⟩
    · exact .inr ⟨hb, e', he.trans h', hu⟩

/-- A serial walk's end, as `segments::run` returns it. -/
theorem loopsSim_of_walkSim {K : Nat} {σ : Exec.St} {t : WalkState T}
    (h : WalkSim names C K σ (.ok (false, t))) : LoopsSim names C K σ (.ok (some t)) := by
  obtain ⟨σ', he, ht, hfin⟩ := h
  rcases ht with ⟨hr, hk⟩ | ⟨hb, e', hf, hu⟩
  · obtain ⟨h1, h0⟩ := hfin rfl hr
    exact .inl ⟨σ', he.trans h1, hr, by rw [h0] at hk; exact hk⟩
  · exact .inr ⟨hb, e', he.trans hf, hu⟩

section Run

variable (hg : GInj) (A : Arms T) (hP : PlanRel names plan C) (hsz : plan.prog.size ≤ 2 ^ 29)
  (hpos : 0 < plan.prog.size) {M : SegMachine (WalkState T) ExecError Arg G} {threads : Nat}
  (hD : DispatchSoundRel names C plan M threads)

include hg A hP hsz hpos hD

/-- **`segments::run` against the statement's run**, from a state it tracks, past an unwritten
read or with nothing past `used`. -/
theorem loops_spec {K : Nat} {s : WalkState T} {r : Except ExecError (Option (WalkState T))}
    (h : Loops (execDriver plan) M threads s r) :
    ∀ {σ : Exec.St}, Tracks names C K s σ → (Execute.Mem.Bad s.1 ∨ s.1.SerialOk) →
      LoopsSim names C K σ r := by
  have hrc : ∀ {x t : WalkState T}, Reaches (execDriver plan).toInterp x t →
      (Execute.Mem.Bad x.1 ∨ x.1.SerialOk) → (Execute.Mem.Bad t.1 ∨ t.1.SerialOk) :=
    fun hx hc ↦ hc.imp (Reaches.bad A hx) (reaches_serialOk hx)
  have hwc : ∀ {stop : Stop} {x t : WalkState T} {b : Bool},
      Walk (execDriver plan).toInterp stop x (.ok (b, t)) →
      (Execute.Mem.Bad x.1 ∨ x.1.SerialOk) → (Execute.Mem.Bad t.1 ∨ t.1.SerialOk) := by
    intro stop x t b hx hc
    rcases hc with hb | hc
    · rcases Walk.bad A hx hb with ⟨e, he⟩ | ⟨b', y, hy, hby⟩
      · cases he
      · cases hy; exact .inl hby
    · exact .inr (walk_serialOk hx hc)
  have hw : ∀ {stop : Stop} {x res}, Walk (execDriver plan).toInterp stop x res →
      ∀ {σ : Exec.St}, Tracks names C K x σ → WalkSim names C K σ res :=
    fun hx _ hσ ↦ walk_tracks hg A hP hsz hpos hx hσ
  have hr : ∀ {x t : WalkState T}, Reaches (execDriver plan).toInterp x t →
      ∀ {σ : Exec.St}, Tracks names C K x σ → ∃ σ', specRun C σ = specRun C σ' ∧
        Tracks names C K t σ' :=
    fun hx _ hσ ↦ reaches_tracks hg A hP hsz hpos hx hσ
  -- A pass of the loop from a state `t` tracked against `σ`.
  have hbody : ∀ {t : WalkState T} {o : Outcome (WalkState T) ExecError},
      body (execDriver plan) M threads t o → ∀ {σ : Exec.St}, Tracks names C K t σ →
      (Execute.Mem.Bad t.1 ∨ t.1.SerialOk) →
      match o with
      | .err e => SpecErr C σ e
      | .brk u => LoopsSim names C K σ (.ok (some u))
      | .cont w => ∃ σ', specRun C σ = specRun C σ' ∧ Tracks names C K w σ' ∧
          (Execute.Mem.Bad w.1 ∨ w.1.SerialOk)
      | .abort => True := by
    intro t o hb σ hσ hc
    obtain ⟨q, hq, ho⟩ := hb
    have hs := prep_serial hq
    rcases q with o' | ⟨p, n, v⟩
    · rcases o' with e | u | u | _ <;> subst ho
      · exact hw hs hσ
      · exact loopsSim_of_walkSim (hw hs hσ)
      · obtain ⟨σ', he, ht⟩ := hr hs hσ
        exact ⟨σ', he, ht, hrc hs hc⟩
      · trivial
    · obtain ⟨d, hd, rfl⟩ := ho
      rcases d with _ | w
      · trivial
      · obtain ⟨σv, hev, hv⟩ := hr hs hσ
        obtain ⟨t', ht', hrel, hbw⟩ := hD t p n v w hq hd
        obtain ⟨σ', he', ht''⟩ := hr ht' hv
        have hcv := hrc hs hc
        refine ⟨σ', hev.trans he', ?_⟩
        rcases hv with ⟨hvr, _⟩ | ⟨hvb, _⟩
        · have hvc : v.1.SerialOk := hcv.resolve_left fun hb ↦ hb hvr.1.mem.reads
          obtain ⟨hwr, hgw⟩ := hrel σv hvr hvc
          have hcw : Execute.Mem.Bad w.1 ∨ w.1.SerialOk :=
            (hrc ht' (.inr hvc)).imp (fun hb ↦ Mem.Bad.of_rel hb hwr)
              fun h ↦ Mem.SerialOk.of_rel h hwr
          rcases ht'' with ⟨hrl, hk⟩ | ⟨hbad, hf⟩
          · exact ⟨.inl ⟨StRelG.of_rel hrl hwr hgw, by rw [hwr.2]; exact hk⟩, hcw⟩
          · exact ⟨.inr ⟨Mem.Bad.of_rel hbad hwr, hf⟩, hcw⟩
        · rcases ht'' with ⟨hrl, _⟩ | ⟨_, hf⟩
          · exact absurd hrl.1.mem.reads (Reaches.bad A ht' hvb)
          · exact ⟨.inr ⟨hbw hvb, hf⟩, .inl (hbw hvb)⟩
  induction h with
  | fault hx =>
    intro σ hσ _
    exact hw hx hσ
  | done hx =>
    intro σ hσ _
    exact loopsSim_of_walkSim (hw hx hσ)
  | err hx hb =>
    intro σ hσ hc
    obtain ⟨σ', he, ht, _⟩ := hw hx hσ
    obtain ⟨e', hf, hm⟩ := hbody hb ht (hwc hx hc)
    exact ⟨e', he.trans hf, hm⟩
  | brk hx hb =>
    intro σ hσ hc
    obtain ⟨σ', he, ht, _⟩ := hw hx hσ
    exact LoopsSim.of_eq he (hbody hb ht (hwc hx hc))
  | abort _ _ => intro _ _ _; trivial
  | cont hx hb _ ih =>
    intro σ hσ hc
    obtain ⟨σ', he, ht, _⟩ := hw hx hσ
    obtain ⟨σ'', he', hu, hcu⟩ := hbody hb ht (hwc hx hc)
    exact LoopsSim.of_eq (he.trans he') (ih hu hcu)

/-- **`execute_as` with segments against the statement's run**: from a state related to the
statement's `σ`, under the merge's claim, it fails where the statement's run fails, alike, or ends
in a state related to the statement's final state with the lane states of the statement's
`KECCAK` steps, or, past an unwritten read, where the statement's run fails on an unwritten
read. -/
theorem executeAs_spec {s0 : WalkState T} {σ : Exec.St} (h0 : StRelG names C s0.1 s0.2.1 σ)
    (h0c : s0.1.SerialOk) {r : Except ExecError (WalkState T)}
    (h : ExecuteAs (execDriver plan) M threads true s0 r) :
    LoopsSim names C (s0.2.2.size + specKeccaks C σ) σ (r.map some) := by
  obtain ⟨o, ho, hr⟩ := h
  have hl := loops_spec hg A hP hsz hpos hD ho (.inl ⟨h0, rfl⟩) (.inr h0c)
  rcases o with e | _ | w
  · subst hr; exact hl
  · obtain ⟨w, hw', hrw⟩ := hr
    have hs := walk_tracks hg A hP hsz hpos hw' (σ := σ) (.inl ⟨h0, rfl⟩)
    rcases w with e | ⟨b, y⟩
    · rcases r with e' | y' <;> cases hrw
      exact hs
    · rcases r with e' | y' <;> cases hrw
      cases b
      · exact loopsSim_of_walkSim hs
      · exact (Walk.never_not_stopped hw').elim
  · subst hr; exact hl

end Run

end

end ProverAsm.Model.Segments
