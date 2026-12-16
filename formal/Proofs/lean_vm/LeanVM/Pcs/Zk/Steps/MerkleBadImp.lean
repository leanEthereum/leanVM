module

public import LeanVM.Pcs.Zk.Steps.MerkleBadGame
public import LeanVM.Pcs.Zk.Steps.MerkleBadSched

/-!
# A bad log meets a hit

`bad_imp_hit`: in a run of the engine's form, a bad log (`LogBad`) gives a step of the
trace that hits (`StepHit`) or a hit at the end of the run (`EndHit`).

* **Traces of possible steps** (`Steps`): a trace of a run is a chain of possible steps of the
  environment, and the strategy follows its transcript (`steps_of_mem_runTrace`).
* **A step of the environment** (`StepOf`, `qEnv_step`): what a move does to the driver and what
  it appends to the log. A query appends nothing, and the rows of a taken opening append exactly
  their programmed points.
* **The driver along a trace** (`DriverInv`): while it is not stopped, its program is on the
  schedule of the verifier's program (`Sched`) for the commitments and the openings left, its
  trees are those of the commitments of its history, with the heights of their levels, and no
  matrix from the next opening on is opened; its history opens every matrix within its level.
* **The script along a history** (`iopRun_words_stable`, `after_query_rows`): the matrices
  committed along a history are those of the complete run against any answers that extend the
  history's, and the rows sent after a query are the rows of those matrices.
* **The opened rows are programmed** (`opened_programmed`), **the planted trees are matrices of
  the complete run** (`PlantedAt`), and the case analysis (`hit_of_bad`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## Lists -/

section Lists

variable {α : Type}

/-- An element at a position inside a prefix is in the prefix. -/
theorem mem_of_append_eq_of_lt {A R before after : List α} {e : α}
    (h : A ++ R = before ++ e :: after) (hlt : before.length < A.length) : e ∈ A := by
  have h1 : (A ++ R)[before.length]? = some e := by
    rw [h]
    simp
  rw [List.getElem?_append_left hlt] at h1
  exact List.mem_of_getElem? h1

/-- An element at a position inside the middle of three parts is in the middle, after the
first. -/
theorem mem_added_of_append_eq {A added R before after : List α} {e : α}
    (h : A ++ (added ++ R) = before ++ e :: after) (hle : A.length ≤ before.length)
    (hlt : before.length < A.length + added.length) : (∃ b, before = A ++ b) ∧ e ∈ added := by
  obtain ⟨b, rfl⟩ : A <+: before :=
    List.prefix_of_prefix_length_le (List.prefix_append A _) ⟨_, h.symm⟩ hle
  rw [List.append_assoc, List.append_cancel_left_eq] at h
  refine ⟨⟨b, rfl⟩, mem_of_append_eq_of_lt h ?_⟩
  rw [List.length_append] at hlt
  omega

/-- An element is paired with its image in the list zipped with its image. -/
theorem mem_zip_map {β : Type} (g : α → β) (l : List α) {x : α} (hx : x ∈ l) :
    (x, g x) ∈ l.zip (l.map g) := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons a l ih =>
    rw [List.map_cons, List.zip_cons_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hx)

end Lists

/-! ## Histories and logs -/

/-- The commitments of two histories in a row. -/
theorem commitsOf_append (a b : History) : commitsOf (a ++ b) = commitsOf a + commitsOf b := by
  simp [commitsOf, List.filter_append]

/-- The commitments of a history after one more. -/
theorem commitsOf_cons_commit (u : Unit) (r : (Move.commit u : Move Unit).Answer) (τ : History) :
    commitsOf (⟨.commit u, r⟩ :: τ) = commitsOf τ + 1 := by
  simp [commitsOf]

/-- The positions two histories in a row open. -/
theorem openedOf_append (a b : History) (i : Nat) :
    openedOf (a ++ b) i = openedOf a i ++ openedOf b i := by
  simp [openedOf, openingsOf_append, List.flatMap_append]

/-- The positions a history opens after one more query. -/
theorem openedOf_concat_query (history : History) (opening : Nat × List Nat) (i : Nat) :
    openedOf (history ++ [⟨.query, opening⟩]) i =
      openedOf history i ++ if opening.1 = i then opening.2 else [] := by
  rw [openedOf_append]
  simp [openedOf, openingsOf]

/-- A move that is not a query opens nothing. -/
theorem openedOf_concat_other (history : History) (q : Move Unit) (r : q.Answer)
    (hq : q ≠ .query) (i : Nat) : openedOf (history ++ [⟨q, r⟩]) i = openedOf history i := by
  rw [openedOf_append]
  cases q <;> first | exact absurd rfl hq | simp [openedOf, openingsOf]

/-- The queries of `H` of a log are its `hashed` events. -/
theorem mem_hashedOf {log : List LazyEvent} {data : Bytes} :
    data ∈ hashedOf log ↔ LazyEvent.hashed data ∈ log := by
  constructor
  · intro h
    obtain ⟨event, hevent, h⟩ := List.mem_filterMap.mp h
    cases event <;> simp at h
    subst h
    exact hevent
  · exact fun h ↦ List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- A step that appends `added` to the log adds the queries of `H` of `added`, when the log
after has at most `N` of them. -/
theorem freshHashed_of_append {N : Nat} {log added : List LazyEvent}
    (h : (hashedOf (log ++ added)).length ≤ N) :
    freshHashed N log (log ++ added) = hashedOf added := by
  rw [freshHashed, List.take_of_length_le h, hashedOf_append]
  simp

/-- The leaves of a matrix are the bytes of its rows. -/
theorem mem_leafContents {height : Nat} {word : Word} {data : Bytes} :
    data ∈ leafContents height word ↔ ∃ x, x < 2 ^ height ∧ (word x).flatMap K.toBytes = data := by
  simp [leafContents]

/-- Leaves that are not distinct come from two equal rows. -/
theorem exists_of_not_nodup_leafContents {height : Nat} {word : Word}
    (h : ¬(leafContents height word).Nodup) :
    ∃ x x', x < 2 ^ height ∧ x' < 2 ^ height ∧ x' ≠ x ∧ word x = word x' := by
  by_contra hno
  refine h (List.Nodup.map_on (fun x hx y hy hxy ↦ ?_) List.nodup_range)
  by_contra hne
  exact hno ⟨x, y, List.mem_range.mp hx, List.mem_range.mp hy, fun h ↦ hne h.symm,
    flatMap_toBytes_injective _ _ hxy⟩

/-! ## Traces of possible steps -/

section Traces

variable {Q : Type} {A : Q → Type} {α σ : Type}

/-- **A trace of possible steps** of an environment from a state: the answer and the state after
each move are a possible outcome of the environment on the move, from the state before. -/
def Steps (env : (q : Q) → StateT σ ProbComp (A q)) : σ → Trace Q A σ → Prop
  | _, [] => True
  | s, x :: T => x.2 ∈ support ((env x.1).run s) ∧ Steps env x.2.2 T

/-- **The trace of a run is a trace of possible steps**, and the computation follows its
transcript to the result. -/
theorem steps_of_mem_runTrace (env : (q : Q) → StateT σ ProbComp (A q)) (c : Rpm.Free Q A α)
    (s : σ) :
    ∀ y ∈ support (c.runTrace env s), Steps env s y.1 ∧ c.Follows (Trace.transcript y.1) y.2 := by
  induction c generalizing s with
  | pure a =>
    intro y hy
    rw [Rpm.Free.runTrace_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨trivial, .nil _⟩
  | query q k ih =>
    intro y hy
    rw [Rpm.Free.runTrace_query, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rw [support_map] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨h1, h2⟩ := ih z.1 z.2 y' hy'
    exact ⟨⟨hz, h1⟩, Rpm.Free.follows_query_cons_self_iff.mpr h2⟩

/-- The state after two traces in a row. -/
theorem finalState_append (s : σ) (T₁ T₂ : Trace Q A σ) :
    Trace.finalState s (T₁ ++ T₂) = Trace.finalState (Trace.finalState s T₁) T₂ := by
  induction T₁ generalizing s with
  | nil => rfl
  | cons x T₁ ih => exact ih x.2.2

/-- The transcript of two traces in a row. -/
theorem transcript_append (T₁ T₂ : Trace Q A σ) :
    Trace.transcript (T₁ ++ T₂) = Trace.transcript T₁ ++ Trace.transcript T₂ :=
  List.map_append

/-- A trace of possible steps in two parts. -/
theorem steps_append (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) (T₁ T₂ : Trace Q A σ) :
    Steps env s (T₁ ++ T₂) ↔ Steps env s T₁ ∧ Steps env (Trace.finalState s T₁) T₂ := by
  induction T₁ generalizing s with
  | nil => exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  | cons x T₁ ih =>
    simp only [List.cons_append, Steps, ih, Trace.finalState, and_assoc]

end Traces

/-! ## The quiet run -/

/-- The quiet run from a state, unfolded. -/
theorem qRun_run {α : Type} (x : OracleComp LSpec α) (s : QState) :
    (qRun x).run s =
      (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((simulateQ (lazyImpl quietBase) x).run s.1).run s.2 :=
  rfl

/-- The quiet run of a value. -/
theorem qRun_pure {α : Type} (a : α) : qRun (pure a : OracleComp LSpec α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [qRun_run, simulateQ_pure, StateT.run_pure, map_pure]

/-- The quiet run of a sequence is the sequence of the quiet runs. -/
theorem qRun_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    qRun (x >>= f) = qRun x >>= fun a ↦ qRun (f a) := by
  refine StateT.ext fun s ↦ ?_
  simp only [qRun_run, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]

/-- **What a computation returns in the quiet run, and what it appends to the log**: from every
state, the log after is the log before with some events `added`, and the value and `added`
satisfy `P`. -/
def QReturns {α : Type} (x : OracleComp LSpec α) (P : α → List LazyEvent → Prop) : Prop :=
  ∀ s : QState, ∀ z ∈ support ((qRun x).run s), ∃ added, z.2.2.2 = s.2.2 ++ added ∧ P z.1 added

namespace QReturns

variable {α β : Type}

/-- A value appends nothing. -/
theorem pure {a : α} {P : α → List LazyEvent → Prop} (h : P a []) :
    QReturns (Pure.pure a : OracleComp LSpec α) P := fun s z hz ↦ by
  rw [qRun_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨[], (List.append_nil _).symm, h⟩

/-- A sequence appends what its two parts append, in order. -/
theorem bind {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {Q : α → List LazyEvent → Prop} {P : β → List LazyEvent → Prop} (hx : QReturns x Q)
    (hf : ∀ a e, Q a e → QReturns (f a) fun b e' ↦ P b (e ++ e')) : QReturns (x >>= f) P :=
  fun s z hz ↦ by
    rw [qRun_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨r, hr, hz⟩ := hz
    obtain ⟨e, he, hQ⟩ := hx s r hr
    obtain ⟨e', he', hP⟩ := hf r.1 e hQ r.2 z hz
    exact ⟨e ++ e', by rw [he', he, List.append_assoc], hP⟩

/-- Every computation writes the log at its end. -/
theorem any (x : OracleComp LSpec α) : QReturns x fun _ _ ↦ True := fun s z hz ↦ by
  rw [qRun_run, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨e, he⟩ := quiet_log_append x s.1 s.2 r hr
  exact ⟨e, he, trivial⟩

/-- A weaker property of what is returned and appended. -/
theorem mono {x : OracleComp LSpec α} {P Q : α → List LazyEvent → Prop} (h : QReturns x P)
    (hPQ : ∀ a e, P a e → Q a e) : QReturns x Q := fun s z hz ↦ by
  obtain ⟨e, he, hP⟩ := h s z hz
  exact ⟨e, he, hPQ _ _ hP⟩

/-- A sequence returns values satisfying `P` if its second part does, after any value. -/
theorem bind_any {x : OracleComp LSpec α} {f : α → OracleComp LSpec β} {P : β → Prop}
    (hf : ∀ a, QReturns (f a) fun b _ ↦ P b) : QReturns (x >>= f) fun b _ ↦ P b :=
  (any x).bind fun a _ _ ↦ hf a

/-- A property that holds whatever is appended. -/
theorem of_forall {x : OracleComp LSpec α} {P : α → List LazyEvent → Prop}
    (h : QReturns x fun b _ ↦ ∀ e, P b e) : QReturns x P :=
  h.mono fun _ e h ↦ h e

end QReturns

/-- Programming a point appends it to the log. -/
theorem program_returns (data : Bytes) (digest : Digest256) :
    QReturns (lazyOps.program data digest) fun _ added ↦ added = [.opened data] := by
  intro s z hz
  have h : (qRun (lazyOps.program data digest)).run s =
      (fun r ↦ (r.1.1, (r.1.2, r.2))) <$>
        ((lazyImpl quietBase (.inr (.inl (data, digest)))).run s.1).run s.2 := by
    simp [qRun_run, lazyOps]
  rw [h, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  simp only [lazyImpl, quietBase, loggedBase, StateT.run_lift] at hr
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.run_bind] at hr
  simp only [StateT.modifyGet, StateT.run, pure_bind] at hr
  change r ∈ support (Pure.pure _) at hr
  rw [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  exact ⟨_, rfl, rfl⟩

/-- Programming a list of points appends them to the log, in order. -/
theorem forM_program_returns {γ : Type} (g : γ → Bytes) (h : γ → Digest256) :
    ∀ l : List γ, QReturns (l.forM fun p ↦ lazyOps.program (g p) (h p))
      fun _ added ↦ added = l.map fun p ↦ LazyEvent.opened (g p)
  | [] => .pure rfl
  | a :: l => by
    change QReturns (lazyOps.program (g a) (h a) >>= fun _ ↦
      l.forM fun p ↦ lazyOps.program (g p) (h p)) _
    refine (program_returns (g a) (h a)).bind fun _ e he ↦
      (forM_program_returns g h l).mono fun _ e' he' ↦ ?_
    rw [he, he']
    rfl

/-- What a computation with a state returns in the quiet run and appends to the log, from what
it returns from its first state. -/
theorem qFlat_returns {D α : Type} (x : StateT D (OracleComp LSpec) α) (s : D × QState)
    {P : α × D → List LazyEvent → Prop} (hx : QReturns (x.run s.1) P) :
    ∀ z ∈ support ((qFlat x).run s),
      ∃ added, z.2.2.2.2 = s.2.2.2 ++ added ∧ P (z.1, z.2.1) added := by
  intro z hz
  have hz' : z ∈ support ((fun r : (α × D) × QState ↦ (r.1.1, (r.1.2, r.2))) <$>
      (qRun (x.run s.1)).run s.2) := hz
  rw [support_map] at hz'
  obtain ⟨r, hr, rfl⟩ := hz'
  exact hx s.2 r hr

/-! ## A step of the environment -/

/-- **What a step of the environment does**: the driver before, the answer, the driver after
and the events appended to the log. A move that is not taken stops the driver; a taken move
advances the program. A query appends nothing and a stopped one is answered `(0, [])`; the rows
of a taken opening append the programmed points, the bytes of the rows at the opened
positions, and rows that are not taken append nothing. -/
def StepOf {A : Type} : (q : Move Unit) → LazyDriver A → q.Answer → LazyDriver A →
    List LazyEvent → Prop
  | .send x, d, _, d', _ =>
    d'.stopped = true ∨ ∃ k, d.stopped = false ∧ d.program = .read k ∧ d'.program = k x ∧
      d'.trees = d.trees ∧ d'.awaiting = d.awaiting ∧ d'.stopped = false
  | .sample, d, r, d', _ =>
    d'.stopped = true ∨ ∃ k, d.stopped = false ∧ d.program = .sample k ∧ d'.program = k r ∧
      d'.trees = d.trees ∧ d'.awaiting = d.awaiting ∧ d'.stopped = false
  | .grind, d, _, d', _ =>
    d'.stopped = true ∨ ∃ bits k, d.stopped = false ∧ d.program = .grind bits k ∧
      d'.program = k ∧ d'.trees = d.trees ∧ d'.awaiting = d.awaiting ∧ d'.stopped = false
  | .commit _, d, _, d', _ =>
    d'.stopped = true ∨ ∃ height width row k, ∃ tree : LeanVM.Prover.Tree, d.stopped = false ∧
      d.awaiting = false ∧ d.program = .commit height width row k ∧ tree.height = height ∧
      d'.program = k ∧
      d'.trees = d.trees ++ [(tree, row)] ∧ d'.awaiting = false ∧ d'.stopped = false
  | .query, d, r, d', added =>
    added = [] ∧ ((d'.stopped = true ∧ r = (0, [])) ∨
      ∃ i ps complete k tr, d.stopped = false ∧ d.awaiting = false ∧
        d.program = .query i ps complete k ∧ d.trees[i]? = some tr ∧
        r = (i, ps.map (· % 2 ^ tr.1.height)) ∧ d'.program = d.program ∧ d'.trees = d.trees ∧
        d'.awaiting = true ∧ d'.stopped = false)
  | .rows opened, d, _, d', added =>
    (∀ i ps complete k tr, d.stopped = false → d.awaiting = true →
        d.program = .query i ps complete k → d.trees[i]? = some tr →
        added = ((ps.map (· % 2 ^ tr.1.height)).zip opened).map
            (fun p ↦ LazyEvent.opened (p.2.flatMap K.toBytes)) ∧
          d'.program = k opened ∧ d'.trees = d.trees ∧ d'.awaiting = false ∧
          d'.stopped = false) ∧
      ((∃ i ps complete k tr, d.stopped = false ∧ d.awaiting = true ∧
          d.program = .query i ps complete k ∧ d.trees[i]? = some tr) ∨
        (d'.stopped = true ∧ added = []))

/-- **A step of the environment** appends events to the log, adds the move and its answer to the
driver's history, and does to the driver what `StepOf` says. -/
theorem qEnv_step (fuel : Nat) {A : Type} (q : Move Unit) (s : LazyDriver A × QState) :
    ∀ z ∈ support ((qEnv fuel q).run s), ∃ added, z.2.2.2.2 = s.2.2.2 ++ added ∧
      z.2.1.heard = s.1.heard ++ [⟨q, z.1⟩] ∧ StepOf q s.1 z.1 z.2.1 added := by
  cases q with
  | send x =>
    refine qFlat_returns (driveLazy lazyOps fuel (fun _ ↦ (0, [])) (.send x)) s
      (P := fun z added ↦ z.2.heard = s.1.heard ++ [⟨.send x, z.1⟩] ∧
        StepOf (.send x) s.1 z.1 z.2 added) ?_
    simp only [driveLazy, StateT.run]
    split
    · next k hs ha hp =>
      exact .of_forall (.bind_any fun _ ↦ .pure fun _ ↦
        ⟨rfl, Or.inr ⟨k, hs, hp, rfl, rfl, rfl, hs⟩⟩)
    · exact .pure ⟨rfl, Or.inl rfl⟩
  | sample =>
    refine qFlat_returns (driveLazy lazyOps fuel (fun _ ↦ (0, [])) .sample) s
      (P := fun z added ↦ z.2.heard = s.1.heard ++ [⟨.sample, z.1⟩] ∧
        StepOf .sample s.1 z.1 z.2 added) ?_
    simp only [driveLazy, StateT.run]
    split
    · next k hs ha hp =>
      exact .of_forall (.bind_any fun _ ↦ .pure fun _ ↦
        ⟨rfl, Or.inr ⟨k, hs, hp, rfl, rfl, rfl, hs⟩⟩)
    · exact .pure ⟨rfl, Or.inl rfl⟩
  | grind =>
    refine qFlat_returns (driveLazy lazyOps fuel (fun _ ↦ (0, [])) .grind) s
      (P := fun z added ↦ z.2.heard = s.1.heard ++ [⟨.grind, z.1⟩] ∧
        StepOf .grind s.1 z.1 z.2 added) ?_
    simp only [driveLazy, StateT.run]
    split
    · next bits k hs ha hp =>
      refine .of_forall (.bind_any fun r ↦ ?_)
      split
      · exact .pure fun _ ↦ ⟨rfl, Or.inl rfl⟩
      · exact .bind_any fun _ ↦ .pure fun _ ↦ ⟨rfl, Or.inr ⟨bits, k, hs, hp, rfl, rfl, rfl, hs⟩⟩
    · exact .pure ⟨rfl, Or.inl rfl⟩
  | commit shown =>
    refine qFlat_returns (driveLazy lazyOps fuel (fun _ ↦ (0, [])) (.commit fun _ ↦ [])) s
      (P := fun z added ↦ z.2.heard = s.1.heard ++ [⟨.commit shown, z.1⟩] ∧
        StepOf (.commit shown) s.1 z.1 z.2 added) ?_
    simp only [driveLazy, StateT.run]
    split
    · next height width row k hs ha hp =>
      exact .of_forall (.bind_any fun _ ↦ .bind_any fun _ ↦ .bind_any fun _ ↦ .bind_any fun _ ↦
        .pure fun _ ↦ ⟨rfl, Or.inr ⟨height, width, row, k, _, hs, ha, hp, rfl, rfl, rfl, ha, hs⟩⟩)
    · exact .pure ⟨rfl, Or.inl rfl⟩
  | query =>
    refine qFlat_returns (driveLazy lazyOps fuel (fun _ ↦ (0, [])) .query) s
      (P := fun z added ↦ z.2.heard = s.1.heard ++ [⟨.query, z.1⟩] ∧
        StepOf .query s.1 z.1 z.2 added) ?_
    simp only [driveLazy, StateT.run]
    split
    · next i ps complete k hs ha hp =>
      split
      · exact .pure ⟨rfl, And.intro rfl (Or.inl ⟨rfl, rfl⟩)⟩
      · next tree row htree =>
        exact .pure ⟨rfl, And.intro rfl (Or.inr ⟨i, ps, complete, k, (tree, row), hs, ha, hp,
          htree, rfl, rfl, rfl, rfl, hs⟩)⟩
    · exact .pure ⟨rfl, And.intro rfl (Or.inl ⟨rfl, rfl⟩)⟩
  | rows opened =>
    refine qFlat_returns (driveLazy lazyOps fuel (fun _ ↦ (0, [])) (.rows opened)) s
      (P := fun z added ↦ z.2.heard = s.1.heard ++ [⟨.rows opened, z.1⟩] ∧
        StepOf (.rows opened) s.1 z.1 z.2 added) ?_
    simp only [driveLazy, StateT.run]
    split
    · next i ps complete k hs ha hp =>
      split
      · next hnone =>
        refine .pure ⟨rfl, And.intro (fun i' ps' complete' k' tr _ _ hp' htr ↦ ?_)
          (Or.inr ⟨rfl, rfl⟩)⟩
        rw [hp] at hp'
        cases hp'
        rw [hnone] at htr
        cases htr
      · next tree row htree =>
        refine (forM_program_returns
          (fun p : Nat × List K ↦ p.2.flatMap K.toBytes) _ _).bind fun _ e he ↦ .pure ?_
        refine ⟨rfl, And.intro (fun i' ps' complete' k' tr _ _ hp' htr ↦ ?_)
          (Or.inl ⟨i, ps, complete, k, (tree, row), hs, ha, hp, htree⟩)⟩
        rw [hp] at hp'
        cases hp'
        rw [htree] at htr
        cases htr
        exact ⟨by rw [List.append_nil, he], rfl, rfl, rfl, hs⟩
    · next hno =>
      refine .pure ⟨rfl, And.intro (fun i ps complete k tr hs ha hp _ ↦ ?_) (Or.inr ⟨rfl, rfl⟩)⟩
      exact absurd hp (hno i ps complete k hs ha)

/-- A query or the rows of an opening add no query of `H`. -/
theorem stepOf_hashed_nil {A : Type} {q : Move Unit} {d d' : LazyDriver A} {r : q.Answer}
    {added : List LazyEvent} (h : StepOf q d r d' added)
    (hq : q = .query ∨ ∃ opened, q = .rows opened) : hashedOf added = [] := by
  rcases hq with rfl | ⟨opened, rfl⟩
  · rw [h.1]
    rfl
  · rcases h.2 with ⟨i, ps, complete, k, tr, hs, ha, hp, htr⟩ | ⟨-, h0⟩
    · rw [(h.1 i ps complete k tr hs ha hp htr).1]
      simp [hashedOf, List.filterMap_map]
    · rw [h0]
      rfl

/-! ## The driver along a trace -/

/-- **The invariant of the driver** at the levels `levels`. Its history opens every matrix
within its level. While it is not stopped: its program is on schedule (`Sched`) for the
commitments of the levels after its trees and the openings of the levels from `index` on; its
trees are the first tree and those of the commitments of its history, tree `i` at the height of
the domain of level `i`; and its history opens no matrix from `index` on, the matrix `index`
excepted while its rows are awaited. -/
structure DriverInv {A : Type} (levels : List Level) (d : LazyDriver A) : Prop where
  opens : ∀ i level, levels[i]? = some level → OpensWell d.heard i level
  live : d.stopped = false → ∃ index,
    Sched (fun _ _ _ _ ↦ True) d.program ((levels.drop d.trees.length).map Level.logDomain) index
        ((levels.drop index).map Level.queries) ∧
      d.trees.length = commitsOf d.heard + 1 ∧
      index + d.awaiting.toNat ≤ d.trees.length ∧
      (∀ (i : Nat) (tr : LeanVM.Prover.Tree × Nat), d.trees[i]? = some tr →
        ∃ level : Level, levels[i]? = some level ∧ tr.1.height = level.logDomain) ∧
      ∀ j, index + d.awaiting.toNat ≤ j → openedOf d.heard j = []

/-- The invariant after a move that opens nothing and keeps the trees and the schedule. -/
theorem DriverInv.of_keep {A : Type} {levels : List Level} {d d' : LazyDriver A}
    (hinv : DriverInv levels d) (hop : ∀ i, openedOf d'.heard i = openedOf d.heard i)
    (hlive : d'.stopped = false → d.stopped = false ∧ d'.trees = d.trees ∧
      d'.awaiting = d.awaiting ∧ commitsOf d'.heard = commitsOf d.heard ∧
      ∀ heights index counts, Sched (fun _ _ _ _ ↦ True) d.program heights index counts →
        Sched (fun _ _ _ _ ↦ True) d'.program heights index counts) :
    DriverInv levels d' := by
  refine ⟨fun i level hl ↦ ?_, fun hst ↦ ?_⟩
  · have h := hinv.opens i level hl
    unfold OpensWell at h ⊢
    rw [hop]
    exact h
  · obtain ⟨hs, ht, ha, hc, hsch⟩ := hlive hst
    obtain ⟨index, h1, h2, h3, h4, h5⟩ := hinv.live hs
    refine ⟨index, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht]
      exact hsch _ _ _ h1
    · rw [ht, hc]
      exact h2
    · rw [ht, ha]
      exact h3
    · rw [ht]
      exact h4
    · intro j hj
      rw [hop]
      exact h5 j (by rwa [ha] at hj)

/-- The levels from one on, mapped: the level and the rest, or nothing. -/
theorem drop_map_cases {β : Type} (levels : List Level) (n : Nat) (f : Level → β) :
    (levels[n]? = none ∧ (levels.drop n).map f = []) ∨
      ∃ level, levels[n]? = some level ∧
        (levels.drop n).map f = f level :: (levels.drop (n + 1)).map f := by
  rcases h : levels[n]? with _ | level
  · exact .inl ⟨rfl, by rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp h), List.map_nil]⟩
  · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact .inr ⟨_, rfl, by rw [List.drop_eq_getElem_cons hlt, List.map_cons]⟩

/-- **A step of the environment keeps the invariant of the driver.** -/
theorem DriverInv.step {A : Type} {levels : List Level} {q : Move Unit} {d d' : LazyDriver A}
    {r : q.Answer} {added : List LazyEvent} (hinv : DriverInv levels d)
    (hheard : d'.heard = d.heard ++ [⟨q, r⟩]) (hstep : StepOf q d r d' added) :
    DriverInv levels d' := by
  cases q with
  | send x =>
    refine hinv.of_keep (fun i ↦ by rw [hheard, openedOf_concat_other _ _ _ (by simp)])
      fun hst ↦ ?_
    rcases hstep with h | ⟨k, hs, hp, hp', ht', ha', -⟩
    · rw [h] at hst
      cases hst
    · refine ⟨hs, ht', ha', by simp [hheard, commitsOf_concat], fun _ _ _ hsch ↦ ?_⟩
      rw [hp']
      rw [hp] at hsch
      exact hsch x
  | sample =>
    refine hinv.of_keep (fun i ↦ by rw [hheard, openedOf_concat_other _ _ _ (by simp)])
      fun hst ↦ ?_
    rcases hstep with h | ⟨k, hs, hp, hp', ht', ha', -⟩
    · rw [h] at hst
      cases hst
    · refine ⟨hs, ht', ha', by simp [hheard, commitsOf_concat], fun _ _ _ hsch ↦ ?_⟩
      rw [hp']
      rw [hp] at hsch
      exact hsch r
  | grind =>
    refine hinv.of_keep (fun i ↦ by rw [hheard, openedOf_concat_other _ _ _ (by simp)])
      fun hst ↦ ?_
    rcases hstep with h | ⟨bits, k, hs, hp, hp', ht', ha', -⟩
    · rw [h] at hst
      cases hst
    · refine ⟨hs, ht', ha', by simp [hheard, commitsOf_concat], fun _ _ _ hsch ↦ ?_⟩
      rw [hp']
      rw [hp] at hsch
      exact hsch
  | commit shown =>
    have hop : ∀ i, openedOf d'.heard i = openedOf d.heard i := fun i ↦ by
      rw [hheard, openedOf_concat_other _ _ _ (by simp)]
    refine ⟨fun i level hl ↦ ?_, fun hst ↦ ?_⟩
    · have h := hinv.opens i level hl
      unfold OpensWell at h ⊢
      rw [hop]
      exact h
    · rcases hstep with h | ⟨height, width, row, k, tree, hs, ha, hp, htree, hp', ht', ha', -⟩
      · rw [h] at hst
        cases hst
      · obtain ⟨index, h1, h2, h3, h4, h5⟩ := hinv.live hs
        rw [hp] at h1
        rcases drop_map_cases levels d.trees.length Level.logDomain with ⟨-, hnil⟩ |
          ⟨level, hlevel, hcons⟩
        · rw [hnil] at h1
          exact h1.elim
        · rw [hcons] at h1
          obtain ⟨hh, h1⟩ := h1
          refine ⟨index, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hp', ht', List.length_append]
            exact h1
          · rw [ht', List.length_append, h2]
            simp [hheard, commitsOf_concat]
          · rw [ht', ha', List.length_append]
            rw [ha] at h3
            simp only [Bool.toNat_false, List.length_cons, List.length_nil] at h3 ⊢
            omega
          · intro i tr hi
            rw [ht'] at hi
            by_cases hlt : i < d.trees.length
            · rw [List.getElem?_append_left hlt] at hi
              exact h4 i tr hi
            · have hlen := (List.getElem?_eq_some_iff.mp hi).1
              rw [List.length_append, List.length_cons, List.length_nil] at hlen
              obtain rfl : i = d.trees.length := by omega
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
              obtain rfl : (tree, row) = tr := by simpa using hi
              exact ⟨level, hlevel, htree.trans hh⟩
          · intro j hj
            rw [hop]
            exact h5 j (by rw [ha]; rwa [ha'] at hj)
  | query =>
    obtain ⟨-, hstep⟩ := hstep
    rcases hstep with ⟨h, rfl⟩ | ⟨i, ps, complete, k, tr, hs, ha, hp, htr, rfl, hp', ht', ha', -⟩
    · refine hinv.of_keep (fun i ↦ by rw [hheard, openedOf_concat_query]; simp) fun hst ↦ ?_
      rw [h] at hst
      cases hst
    · obtain ⟨index, h1, h2, h3, h4, h5⟩ := hinv.live hs
      have hsched := h1
      rw [hp] at h1
      rw [ha] at h3 h5
      simp only [Bool.toNat_false, Nat.add_zero] at h3 h5
      rcases drop_map_cases levels index Level.queries with ⟨-, hnil⟩ | ⟨level, hlevel, hcons⟩
      · rw [hnil] at h1
        exact h1.elim
      · rw [hcons] at h1
        obtain ⟨rfl, hcount, -⟩ := h1
        obtain ⟨level', hlevel', hheight⟩ := h4 i tr htr
        obtain rfl : level = level' := Option.some.inj (hlevel.symm.trans hlevel')
        refine ⟨fun i' lv hl ↦ ?_, fun _ ↦ ⟨i, ?_, ?_, ?_, ?_, ?_⟩⟩
        · unfold OpensWell
          rw [hheard, openedOf_concat_query]
          by_cases hii : i = i'
          · subst hii
            obtain rfl : level = lv := Option.some.inj (hlevel.symm.trans hl)
            rw [ite_eq_left rfl, h5 i (Nat.le_refl _), List.nil_append]
            refine ⟨fun a ha ↦ ?_, (List.toFinset_card_le _).trans ?_⟩
            · obtain ⟨p, -, rfl⟩ := List.mem_map.mp ha
              rw [hheight]
              exact Nat.mod_lt _ (Nat.two_pow_pos _)
            · rw [List.length_map]
              exact hcount
          · rw [ite_eq_right hii, List.append_nil]
            exact hinv.opens i' lv hl
        · rw [hp', ht']
          exact hsched
        · rw [ht', h2, hheard]
          exact congrArg (· + 1) (commitsOf_concat _ .query _).symm
        · rw [ht', ha']
          exact (List.getElem?_eq_some_iff.mp htr).1
        · rw [ht']
          exact h4
        · intro j hj
          rw [ha'] at hj
          simp only [Bool.toNat_true] at hj
          rw [hheard, openedOf_concat_query, ite_eq_right (by omega), List.append_nil]
          exact h5 j (by omega)
  | rows opened =>
    have hop : ∀ i, openedOf d'.heard i = openedOf d.heard i := fun i ↦ by
      rw [hheard, openedOf_concat_other _ _ _ (by simp)]
    refine ⟨fun i level hl ↦ ?_, fun hst ↦ ?_⟩
    · have h := hinv.opens i level hl
      unfold OpensWell at h ⊢
      rw [hop]
      exact h
    · rcases hstep.2 with ⟨i, ps, complete, k, tr, hs, ha, hp, htr⟩ | ⟨h, -⟩
      swap
      · rw [h] at hst
        cases hst
      obtain ⟨-, hp', ht', ha', -⟩ := hstep.1 i ps complete k tr hs ha hp htr
      obtain ⟨index, h1, h2, h3, h4, h5⟩ := hinv.live hs
      rw [hp] at h1
      rw [ha] at h3 h5
      simp only [Bool.toNat_true] at h3 h5
      rcases drop_map_cases levels index Level.queries with ⟨-, hnil⟩ | ⟨level, hlevel, hcons⟩
      · rw [hnil] at h1
        exact h1.elim
      · rw [hcons] at h1
        obtain ⟨rfl, -, hk⟩ := h1
        refine ⟨i + 1, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hp', ht']
          exact hk opened
        · rw [ht', h2]
          simp [hheard, commitsOf_concat]
        · rw [ht', ha']
          exact h3
        · rw [ht']
          exact h4
        · intro j hj
          rw [ha'] at hj
          rw [hop]
          exact h5 j hj

/-- **Along a trace of possible steps**, the driver's history grows by the transcript, its
invariant is kept, and the log is appended to. -/
theorem steps_driver (fuel : Nat) {A : Type} (levels : List Level) :
    ∀ (T : Trace (Move Unit) Move.Answer (LazyDriver A × QState)) (s : LazyDriver A × QState),
      Steps (qEnv fuel) s T → DriverInv levels s.1 →
      (Trace.finalState s T).1.heard = s.1.heard ++ Trace.transcript T ∧
        DriverInv levels (Trace.finalState s T).1 ∧
        ∃ e, (Trace.finalState s T).2.2.2 = s.2.2.2 ++ e
  | [], s, _, hinv => ⟨(List.append_nil _).symm, hinv, [], (List.append_nil _).symm⟩
  | x :: T, s, hT, hinv => by
    obtain ⟨added, hlog, hheard, hstep⟩ := qEnv_step fuel x.1 s x.2 hT.1
    obtain ⟨h1, h2, e, h3⟩ := steps_driver fuel levels T x.2.2 hT.2 (hinv.step hheard hstep)
    refine ⟨?_, h2, added ++ e, ?_⟩
    · rw [Trace.finalState_cons, h1, hheard, Trace.transcript_cons, List.append_assoc,
        List.singleton_append]
    · rw [Trace.finalState_cons, h3, hlog, List.append_assoc]

/-! ## The script along a history -/

/-- One at a commitment, zero elsewhere. -/
def atCommit {α : Type} : Rpm.Free (Move Unit) Move.Answer α → Nat
  | .query (.commit _) _ => 1
  | _ => 0

/-- A run keeps the matrices it starts from. -/
theorem iopRun_words_getElem? {α : Type} (S : Script α) (st : RunState) (j : Nat)
    (hj : j < st.words.length) : (S.iopRun st).2.words[j]? = st.words[j]? := by
  induction S generalizing st with
  | ret a => rfl
  | send x k ih => exact ih _ hj
  | sample k ih => exact ih _ _ hj
  | grind k ih => exact ih _ hj
  | commit word k ih =>
    refine (ih { st with words := st.words ++ [word] } ?_).trans (List.getElem?_append_left hj)
    rw [List.length_append]
    omega
  | query k ih => exact ih _ _ hj

/-- Two runs of a script from the same matrices keep them. -/
theorem iopRun_words_keep {α : Type} (S : Script α) (w : List Word) (st₁ st₂ : RunState)
    (h₁ : st₁.words = w) (h₂ : st₂.words = w) (j : Nat) (hj : j < w.length) :
    (S.iopRun st₁).2.words[j]? = (S.iopRun st₂).2.words[j]? := by
  subst h₁
  exact (iopRun_words_getElem? S st₁ j hj).trans
    (by rw [← h₂] at hj ⊢
        exact (iopRun_words_getElem? S st₂ j hj).symm)

/-- Two runs of a script from the same matrices commit the same first matrix, if the script
starts with a commitment. -/
theorem iopRun_words_start {α : Type} (S : Script α) (w : List Word) (st₁ st₂ : RunState)
    (h₁ : st₁.words = w) (h₂ : st₂.words = w) (j : Nat)
    (hj : j < w.length + atCommit (S.toIop w)) :
    (S.iopRun st₁).2.words[j]? = (S.iopRun st₂).2.words[j]? := by
  subst h₁
  cases S with
  | commit word k =>
    have hj' : j < (st₁.words ++ [word]).length := by
      rw [List.length_append]
      exact hj
    exact (iopRun_words_getElem? k { st₁ with words := st₁.words ++ [word] } j hj').trans
      (by rw [← h₂] at hj' ⊢
          exact (iopRun_words_getElem? k { st₂ with words := st₂.words ++ [word] } j hj').symm)
  | _ =>
    have hj' : j < st₁.words.length := hj
    exact (iopRun_words_getElem? _ st₁ j hj').trans
      (by rw [← h₂] at hj' ⊢
          exact (iopRun_words_getElem? _ st₂ j hj').symm)

/-- **The matrices committed along a history are those of every run that extends its answers.**
If the IOP view of a script is answered along a history, two runs of the script against answers
that start with the history's commit the same matrices along the history, and the same next
matrix if the script is then at a commitment. -/
theorem iopRun_words_stable {α : Type} (S : Script α) (ch₁ ch₂ : List E)
    (op₁ op₂ : List (Nat × List Nat)) (c' : Rpm.Free (Move Unit) Move.Answer α) (j : Nat) :
    ∀ (w : List Word) (τ : History) (m₁ m₂ : List Message), (S.toIop w).After τ c' →
      j < w.length + commitsOf τ + atCommit c' →
      (S.iopRun ⟨w, challengesOf τ ++ ch₁, openingsOf τ ++ op₁, m₁⟩).2.words[j]? =
        (S.iopRun ⟨w, challengesOf τ ++ ch₂, openingsOf τ ++ op₂, m₂⟩).2.words[j]? := by
  induction S with
  | ret a =>
    intro w τ m₁ m₂ h hj
    obtain ⟨rfl, rfl⟩ := Rpm.Free.after_pure_iff.mp h
    exact iopRun_words_start _ w _ _ rfl rfl j hj
  | send x k ih =>
    intro w τ m₁ m₂ h hj
    cases τ with
    | nil =>
      obtain rfl := Rpm.Free.after_nil_iff.mp h
      exact iopRun_words_start _ w _ _ rfl rfl j hj
    | cons y τ =>
      obtain ⟨r, rfl, h'⟩ := Rpm.Free.after_query_cons_iff.mp h
      exact ih w τ _ _ h' hj
  | sample k ih =>
    intro w τ m₁ m₂ h hj
    cases τ with
    | nil =>
      obtain rfl := Rpm.Free.after_nil_iff.mp h
      exact iopRun_words_start _ w _ _ rfl rfl j hj
    | cons y τ =>
      obtain ⟨r, rfl, h'⟩ := Rpm.Free.after_query_cons_iff.mp h
      exact ih r w τ _ _ h' hj
  | grind k ih =>
    intro w τ m₁ m₂ h hj
    cases τ with
    | nil =>
      obtain rfl := Rpm.Free.after_nil_iff.mp h
      exact iopRun_words_start _ w _ _ rfl rfl j hj
    | cons y τ =>
      obtain ⟨r, rfl, h'⟩ := Rpm.Free.after_query_cons_iff.mp h
      exact ih w τ _ _ h' hj
  | commit word k ih =>
    intro w τ m₁ m₂ h hj
    cases τ with
    | nil =>
      obtain rfl := Rpm.Free.after_nil_iff.mp h
      exact iopRun_words_start _ w _ _ rfl rfl j hj
    | cons y τ =>
      obtain ⟨r, rfl, h'⟩ := Rpm.Free.after_query_cons_iff.mp h
      refine ih (w ++ [word]) τ _ _ h' ?_
      rw [commitsOf_cons_commit] at hj
      rw [List.length_append, List.length_cons, List.length_nil]
      omega
  | query k ih =>
    intro w τ m₁ m₂ h hj
    cases τ with
    | nil =>
      obtain rfl := Rpm.Free.after_nil_iff.mp h
      exact iopRun_words_start _ w _ _ rfl rfl j hj
    | cons y τ =>
      obtain ⟨opening, rfl, h'⟩ := Rpm.Free.after_query_cons_iff.mp h
      cases τ with
      | nil =>
        obtain rfl := Rpm.Free.after_nil_iff.mp h'
        exact iopRun_words_keep _ w _ _ rfl rfl j hj
      | cons y τ =>
        obtain ⟨r, rfl, h''⟩ := Rpm.Free.after_query_cons_iff.mp h'
        exact ih _ w τ _ _ h'' hj

/-- **The rows sent after a query are rows of the run's matrices.** If the IOP view of a script
is answered along a history and then a query, it sends rows next, and, for an opening of a
matrix committed by then, they are the rows at the opened positions of that matrix in every run
of the script against answers that start with the history's. -/
theorem after_query_rows {α : Type} (S : Script α) (opening : Nat × List Nat)
    (c' : Rpm.Free (Move Unit) Move.Answer α) :
    ∀ (w : List Word) (τ : History), (S.toIop w).After (τ ++ [⟨.query, opening⟩]) c' →
      ∃ rows k, c' = .query (.rows rows) k ∧
        ∀ (ch : List E) (op : List (Nat × List Nat)) (m : List Message),
          opening.1 < w.length + commitsOf τ →
          rows = opening.2.map (((S.iopRun ⟨w, challengesOf τ ++ ch, openingsOf τ ++ op,
            m⟩).2.words).getD opening.1 fun _ ↦ []) := by
  induction S with
  | ret a =>
    intro w τ h
    exact absurd (Rpm.Free.after_pure_iff.mp h).1 (by simp)
  | send x k ih =>
    intro w τ h
    cases τ with
    | nil =>
      obtain ⟨r, hr, -⟩ := Rpm.Free.after_query_cons_iff.mp h
      cases hr
    | cons y τ =>
      obtain ⟨r, rfl, h'⟩ := Rpm.Free.after_query_cons_iff.mp h
      obtain ⟨rows, k', hc, hrows⟩ := ih w τ h'
      exact ⟨rows, k', hc, fun ch op m hlt ↦ hrows ch op _ hlt⟩
  | sample k ih =>
    intro w τ h
    cases τ with
    | nil =>
      obtain ⟨r, hr, -⟩ := Rpm.Free.after_query_cons_iff.mp h
      cases hr
    | cons y τ =>
      obtain ⟨r, rfl, h'⟩ := Rpm.Free.after_query_cons_iff.mp h
      obtain ⟨rows, k', hc, hrows⟩ := ih r w τ h'
      exact ⟨rows, k', hc, fun ch op m hlt ↦ hrows ch op _ hlt⟩
  | grind k ih =>
    intro w τ h
    cases τ with
    | nil =>
      obtain ⟨r, hr, -⟩ := Rpm.Free.after_query_cons_iff.mp h
      cases hr
    | cons y τ =>
      obtain ⟨r, rfl, h'⟩ := Rpm.Free.after_query_cons_iff.mp h
      obtain ⟨rows, k', hc, hrows⟩ := ih w τ h'
      exact ⟨rows, k', hc, fun ch op m hlt ↦ hrows ch op _ hlt⟩
  | commit word k ih =>
    intro w τ h
    cases τ with
    | nil =>
      obtain ⟨r, hr, -⟩ := Rpm.Free.after_query_cons_iff.mp h
      cases hr
    | cons y τ =>
      obtain ⟨r, rfl, h'⟩ := Rpm.Free.after_query_cons_iff.mp h
      obtain ⟨rows, k', hc, hrows⟩ := ih (w ++ [word]) τ h'
      refine ⟨rows, k', hc, fun ch op m hlt ↦ hrows ch op m ?_⟩
      rw [commitsOf_cons_commit] at hlt
      rw [List.length_append, List.length_cons, List.length_nil]
      omega
  | query k ih =>
    intro w τ h
    cases τ with
    | nil =>
      obtain ⟨r, hr, h'⟩ := Rpm.Free.after_query_cons_iff.mp h
      cases hr
      obtain rfl := Rpm.Free.after_nil_iff.mp h'
      refine ⟨_, _, rfl, fun ch op m hlt ↦ ?_⟩
      have hlt' : opening.1 < w.length := hlt
      refine List.map_congr_left fun x _ ↦ congrFun ?_ x
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      exact congrArg (·.getD fun _ ↦ [])
        (iopRun_words_getElem? (k _) ⟨w, _, _, _⟩ opening.1 hlt').symm
    | cons y τ =>
      obtain ⟨o', rfl, h'⟩ := Rpm.Free.after_query_cons_iff.mp h
      cases τ with
      | nil =>
        obtain ⟨r, hr, -⟩ := Rpm.Free.after_query_cons_iff.mp h'
        cases hr
      | cons y τ =>
        obtain ⟨r, rfl, h''⟩ := Rpm.Free.after_query_cons_iff.mp h'
        obtain ⟨rows, k', hc, hrows⟩ := ih _ w τ h''
        exact ⟨rows, k', hc, fun ch op m hlt ↦ hrows ch op _ hlt⟩

/-! ## The prover's coins and its first move -/

/-- The prover's coins have the samplers' lengths. -/
theorem proverCoins_wellFormed (shape : Shape) :
    ∀ c ∈ support (proverCoins shape).toProbComp,
      CommitWellFormed shape c.1 ∧ ProveWellFormed shape c.2 := by
  classical
  intro c hc
  have hu := proverCoins_uniformOn shape
  by_contra hnot
  have h0 : Rpm.Pr (proverCoins shape) (· = c) = 0 := by
    rw [hu.2.2 c, ite_eq_right]
    exact fun h ↦ hnot ⟨h.1, h.2⟩
  have h1 : Pr{let a ← (proverCoins shape).toProbComp}[a = c] = 0 := by
    rw [Rpm.prEvent_toProbComp, h0]
    simp
  exact (prEvent_eq_zero_iff _ _).mp h1 c hc rfl

/-- The honest prover's program on two levels or more, with the coins of a code switch, starts
by sending a scalar. -/
theorem proveWhir_send (first next : Level) (rest : List Level) (lanes : List (List K))
    (claims : List (List E × E)) (r : SwitchRandomness) (coins : List SwitchRandomness) :
    ∃ x k, proveWhir (first :: next :: rest) lanes claims (r :: coins) = .send x k :=
  ⟨_, _, rfl⟩

/-! ## The engine's run -/

section Engine

variable (o : Opening) (first : Level) (rest : List Level) (N : Nat)

/-- The prover's strategy in an opening, on coins. -/
abbrev Opening.strategy (coins : LaneRandomness K × List SwitchRandomness) :
    Rpm.Free (Move Unit) Move.Answer Unit :=
  iopStrategy o.shape (first :: rest) first o.commitment o.claim o.oodPoints o.words coins

/-- The first state's driver satisfies the invariant. -/
theorem driverInv_start (s : QState) : DriverInv (first :: rest) (o.start first rest s).1 := by
  refine ⟨fun i level _ ↦ ⟨fun a ha ↦ absurd ha List.not_mem_nil, Nat.zero_le _⟩, fun _ ↦
    ⟨0, ?_, rfl, Nat.le_succ 0, fun i tr hi ↦ ?_, fun j _ ↦ rfl⟩⟩
  · exact verifyWhir_sched (first :: rest) _
  · have hi' : ([((⟨first.logDomain, fun _ ↦ [], o.firstLevels⟩ : Tree), o.shape.lanes)] :
        List (Tree × Nat))[i]? = some tr := hi
    rcases i with _ | i
    · obtain rfl : _ = tr := Option.some.inj hi'
      exact ⟨first, rfl, rfl⟩
    · simp at hi'

/-- **A prefix of a trace of possible steps from the first state**: the driver's history is the
transcript, the driver satisfies its invariant, and the log is a prefix of the last log. -/
theorem start_prefix (fuel : Nat) (s : QState)
    (T T₁ T₂ : Trace (Move Unit) Move.Answer EnvState)
    (hsteps : Steps (qEnv fuel) (o.start first rest s) T) (hT : T = T₁ ++ T₂) :
    (Trace.finalState (o.start first rest s) T₁).1.heard = Trace.transcript T₁ ∧
      DriverInv (first :: rest) (Trace.finalState (o.start first rest s) T₁).1 ∧
      Steps (qEnv fuel) (Trace.finalState (o.start first rest s) T₁) T₂ ∧
      ∃ e, (Trace.finalState (o.start first rest s) T).2.2.2 =
        (Trace.finalState (o.start first rest s) T₁).2.2.2 ++ e := by
  subst hT
  obtain ⟨hs₁, hs₂⟩ := (steps_append _ _ _ _).mp hsteps
  obtain ⟨h1, h2, -⟩ := steps_driver fuel (first :: rest) T₁ _ hs₁ (driverInv_start o first rest s)
  obtain ⟨-, -, e, h3⟩ := steps_driver fuel (first :: rest) T₂ _ hs₂ h2
  exact ⟨h1, h2, hs₂, e, by rw [finalState_append, h3]⟩

/-- **The matrices committed along a history are those of every longer history** that the
strategy is answered along: matrix `j`, for `j` at most the commitments of the history, and one
more if the strategy is then at a commitment. -/
theorem wordsOf_agree (coins : LaneRandomness K × List SwitchRandomness) (τ₁ τ₂ : History)
    (c₁ : Rpm.Free (Move Unit) Move.Answer Unit) (h₁ : (o.strategy first rest coins).After τ₁ c₁)
    (j : Nat) (hj : j < 1 + commitsOf τ₁ + atCommit c₁) :
    (o.wordsOf first rest coins τ₁).getD j (fun _ ↦ []) =
      (o.wordsOf first rest coins (τ₁ ++ τ₂)).getD j fun _ ↦ [] := by
  have h := iopRun_words_stable
    (proveWhir (first :: rest) (levelLanes first o.words.toArray coins.1) o.claims coins.2)
    [] (challengesOf τ₂) [] (openingsOf τ₂) c₁ j
    [encodeFirst first (levelLanes first o.words.toArray coins.1)] τ₁ [] [] h₁ hj
  rw [List.append_nil, List.append_nil, ← challengesOf_append, ← openingsOf_append] at h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  exact congrArg (·.getD fun _ ↦ []) h

/-- A matrix new at a step is committed, or being committed, at every later point of the
trace. -/
theorem newAt_lt (T₁ : Trace (Move Unit) Move.Answer EnvState)
    (x : (q : Move Unit) × q.Answer × EnvState)
    (T₂ Ta U₂ : Trace (Move Unit) Move.Answer EnvState) (hU : T₁ ++ x :: T₂ = Ta ++ U₂)
    (hlen : T₁.length ≤ Ta.length) (j : Nat) (hnew : j ∈ newAt (Trace.transcript T₁) x.1)
    (c₁ c₂ : Rpm.Free (Move Unit) Move.Answer Unit) (h₂ : c₁.After (Trace.transcript U₂) c₂) :
    j < 1 + commitsOf (Trace.transcript Ta) + atCommit c₁ := by
  obtain ⟨U₁, rfl, hU'⟩ : ∃ U₁, Ta = T₁ ++ U₁ ∧ x :: T₂ = U₁ ++ U₂ := by
    rcases List.append_eq_append_iff.mp hU with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · exact ⟨a', h1, h2⟩
    · have hc' : c' = [] := by
        have := congrArg List.length h1
        rw [List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hc'
      exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
  rw [transcript_append, commitsOf_append]
  simp only [newAt, List.mem_append] at hnew
  rcases hnew with h0 | hc
  · have : j = 0 := by
      split_ifs at h0
      · simpa using h0
      · simp at h0
    omega
  · obtain ⟨q, z⟩ := x
    cases q with
    | commit u =>
      have hj : j = commitsOf (Trace.transcript T₁) + 1 := by simpa using hc
      cases U₁ with
      | nil =>
        obtain rfl : U₂ = ⟨.commit u, z⟩ :: T₂ := hU'.symm
        cases c₁ with
        | pure a => exact absurd (Rpm.Free.after_pure_iff.mp h₂).1 (by simp)
        | query q' k' =>
          obtain ⟨r, hr, -⟩ := Rpm.Free.after_query_cons_iff.mp h₂
          cases hr
          simp only [atCommit]
          omega
      | cons y U₁ =>
        obtain ⟨rfl, -⟩ := List.cons.inj hU'
        rw [Trace.transcript_cons, commitsOf_cons_commit]
        omega
    | _ => simp at hc

/-- **The matrices up to one new at a step are the complete run's at every later point of the
trace.** -/
theorem planted_words (coins : LaneRandomness K × List SwitchRandomness)
    (T₁ : Trace (Move Unit) Move.Answer EnvState) (x : (q : Move Unit) × q.Answer × EnvState)
    (T₂ : Trace (Move Unit) Move.Answer EnvState)
    (hf : (o.strategy first rest coins).Follows (Trace.transcript (T₁ ++ x :: T₂)) ())
    (j : Nat) (hnew : j ∈ newAt (Trace.transcript T₁) x.1)
    (Ta U₂ : Trace (Move Unit) Move.Answer EnvState) (hU : T₁ ++ x :: T₂ = Ta ++ U₂)
    (hlen : T₁.length ≤ Ta.length) (i : Nat) (hi : i ≤ j) :
    (o.wordsOf first rest coins (Trace.transcript Ta)).getD i (fun _ ↦ []) =
      (o.wordsOf first rest coins (Trace.transcript (T₁ ++ x :: T₂))).getD i fun _ ↦ [] := by
  have hlt := fun c₁ c₂ ↦ newAt_lt T₁ x T₂ Ta U₂ hU hlen j hnew c₁ c₂
  rw [hU, transcript_append] at hf ⊢
  obtain ⟨c₁, h₁, h₂⟩ := Rpm.Free.after_append_iff.mp hf
  exact wordsOf_agree o first rest coins _ _ c₁ h₁ i (by have := hlt c₁ _ h₂; omega)

/-- **The rows of a taken opening are programmed.** In a trace of possible steps, the rows sent
after a query append to the log the bytes of each row, paired with the opened positions. -/
theorem rows_programmed (fuel : Nat) {A : Type} (s : LazyDriver A × QState)
    (opening : Nat × List Nat) (s₁ : LazyDriver A × QState) (opened : List (List K))
    (z : Unit × LazyDriver A × QState)
    (h₁ : (opening, s₁) ∈ support ((qEnv fuel .query).run s))
    (h₂ : z ∈ support ((qEnv fuel (.rows opened)).run s₁)) :
    ∀ p ∈ opening.2.zip opened, LazyEvent.opened (p.2.flatMap K.toBytes) ∈ z.2.2.2.2 := by
  intro p hp
  obtain ⟨-, -, -, -, hq⟩ := qEnv_step fuel .query s _ h₁
  rcases hq with ⟨-, h0⟩ | ⟨i, ps, complete, k, tr, hs, ha, hprog, htr, hr, hp', ht', ha', hs'⟩
  · have : opening = (0, []) := h0
    subst this
    simp at hp
  · obtain ⟨added, hlog, -, hrows, -⟩ := qEnv_step fuel (.rows opened) s₁ z h₂
    have hr' : opening = (i, ps.map (· % 2 ^ tr.1.height)) := hr
    subst hr'
    obtain ⟨hadded, -⟩ := hrows i ps complete k tr hs' ha' (hp'.trans hprog) (ht' ▸ htr)
    rw [hlog, hadded]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- An opening of a history is the answer to a query of the trace. -/
theorem exists_query_of_mem_openingsOf {σ : Type} :
    ∀ (T : Trace (Move Unit) Move.Answer σ) (opening : Nat × List Nat),
      opening ∈ openingsOf (Trace.transcript T) →
      ∃ V₁ sv V₂, T = V₁ ++ ⟨.query, opening, sv⟩ :: V₂
  | [], _, h => absurd h List.not_mem_nil
  | ⟨q, r, sv⟩ :: T, opening, h => by
    have key : opening ∈ openingsOf (Trace.transcript T) →
        ∃ V₁ sv' V₂, (⟨q, r, sv⟩ : (q : Move Unit) × q.Answer × σ) :: T =
          V₁ ++ ⟨.query, opening, sv'⟩ :: V₂ := fun h' ↦ by
      obtain ⟨V₁, sv', V₂, rfl⟩ := exists_query_of_mem_openingsOf T opening h'
      exact ⟨⟨q, r, sv⟩ :: V₁, sv', V₂, rfl⟩
    cases q with
    | query =>
      have h' : opening ∈ r :: openingsOf (Trace.transcript T) := h
      rcases List.mem_cons.mp h' with rfl | h'
      · exact ⟨[], sv, T, rfl⟩
      · exact key h'
    | _ => exact key h

/-- **An opened row is programmed, unless its rows are the next move.** Along a trace of the
strategy from the first state, cut in two, if the first part opens position `x` of matrix `j`,
then the log after the first part holds the programming of `H` at the bytes of row `x` of matrix
`j` of the complete run, or the second part starts with the rows of that opening. -/
theorem opened_programmed (fuel : Nat) (s : QState)
    (coins : LaneRandomness K × List SwitchRandomness)
    (T Ta Tb : Trace (Move Unit) Move.Answer EnvState)
    (hsteps : Steps (qEnv fuel) (o.start first rest s) T)
    (hfol : (o.strategy first rest coins).Follows (Trace.transcript T) ()) (hT : T = Ta ++ Tb)
    (j x : Nat) (hx : x ∈ openedOf (Trace.transcript Ta) j) :
    LazyEvent.opened ((((o.wordsOf first rest coins (Trace.transcript T)).getD j fun _ ↦ [])
        x).flatMap K.toBytes) ∈ (Trace.finalState (o.start first rest s) Ta).2.2.2 ∨
      ∃ rows z Tb', Tb = ⟨.rows rows, z⟩ :: Tb' := by
  obtain ⟨opening, hopening, hxo⟩ := List.mem_flatMap.mp hx
  have hj : opening.1 = j := by
    by_contra hne
    rw [ite_eq_right hne] at hxo
    exact absurd hxo List.not_mem_nil
  rw [ite_eq_left hj] at hxo
  obtain ⟨V₁, sv, V₂, rfl⟩ := exists_query_of_mem_openingsOf Ta opening hopening
  subst hT
  -- The driver before the query.
  obtain ⟨hheard, hinv, hsteps₁, -⟩ := start_prefix o first rest fuel s _ V₁
    (⟨.query, opening, sv⟩ :: (V₂ ++ Tb)) hsteps (by simp)
  obtain ⟨-, -, -, -, hq⟩ := qEnv_step fuel .query _ _ hsteps₁.1
  have hlt : opening.1 < 1 + commitsOf (Trace.transcript V₁) := by
    rcases hq with ⟨-, h0⟩ | ⟨i, ps, complete, k, tr, hs, -, -, htr, hr, -⟩
    · have : opening = (0, []) := h0
      subst this
      exact absurd hxo List.not_mem_nil
    · have hr' : opening = (i, ps.map (· % 2 ^ tr.1.height)) := hr
      obtain ⟨index, -, hlen, -⟩ := hinv.live hs
      rw [hheard] at hlen
      have := (List.getElem?_eq_some_iff.mp htr).1
      rw [hr']
      show i < _
      omega
  -- The script after the query.
  have hfol' : (o.strategy first rest coins).Follows
      ((Trace.transcript V₁ ++ [⟨.query, opening⟩]) ++ Trace.transcript (V₂ ++ Tb)) () := by
    have := hfol
    simp only [transcript_append, Trace.transcript_cons, List.append_assoc,
      List.singleton_append] at this ⊢
    exact this
  obtain ⟨c', hc', hrest⟩ := Rpm.Free.after_append_iff.mp hfol'
  obtain ⟨rows, k', rfl, hrows⟩ := after_query_rows
    (proveWhir (first :: rest) (levelLanes first o.words.toArray coins.1) o.claims coins.2)
    opening c' [encodeFirst first (levelLanes first o.words.toArray coins.1)]
    (Trace.transcript V₁) hc'
  have hrows' : rows = opening.2.map
      ((o.wordsOf first rest coins (Trace.transcript
        (V₁ ++ ⟨.query, opening, sv⟩ :: V₂ ++ Tb))).getD opening.1 fun _ ↦ []) := by
    have h := hrows (challengesOf (⟨.query, opening⟩ :: Trace.transcript (V₂ ++ Tb)))
      (openingsOf (⟨.query, opening⟩ :: Trace.transcript (V₂ ++ Tb))) [] hlt
    rw [← challengesOf_append, ← openingsOf_append] at h
    rw [h]
    simp only [transcript_append, Trace.transcript_cons, List.append_assoc]
    rfl
  -- The rows are the next move.
  rcases hVT : V₂ ++ Tb with _ | ⟨v, R⟩
  · rw [hVT] at hrest
    exact absurd (Rpm.Free.after_nil_iff.mp hrest) (by simp)
  · rw [hVT] at hrest hsteps₁
    obtain ⟨q', z⟩ := v
    obtain ⟨r, hr, -⟩ := Rpm.Free.after_query_cons_iff.mp hrest
    cases hr
    have hprog := rows_programmed fuel _ opening sv rows z hsteps₁.1 hsteps₁.2.1
      (x, ((o.wordsOf first rest coins (Trace.transcript
        (V₁ ++ ⟨.query, opening, sv⟩ :: V₂ ++ Tb))).getD opening.1 fun _ ↦ []) x)
      (by rw [hrows']; exact mem_zip_map _ _ hxo)
    rw [hj] at hprog
    cases V₂ with
    | nil => exact .inr ⟨rows, z, R, hVT⟩
    | cons v' V₂ =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hVT
      refine .inl ?_
      obtain ⟨-, -, -, e, he⟩ := start_prefix o first rest fuel s
        (V₁ ++ ⟨.query, opening, sv⟩ :: ⟨.rows rows, z⟩ :: V₂)
        (V₁ ++ [⟨.query, opening, sv⟩, ⟨.rows rows, z⟩]) V₂
        ((steps_append _ _ _ _).mp (by simpa using hsteps)).1 (by simp)
      rw [he, finalState_append]
      exact List.mem_append_left _ hprog

/-- **A tree planted in a run is a matrix of the complete run, new at a step**: the leaves `l`
are those of matrix `j` of the run against the whole transcript, at the height of the domain of
its level, and `j` is new at a step of the trace before which no row of it is opened. -/
def PlantedAt (coins : LaneRandomness K × List SwitchRandomness)
    (T : Trace (Move Unit) Move.Answer EnvState) (j : Nat) (l : List Bytes) : Prop :=
  ∃ level T₁ x T₂, T = T₁ ++ x :: T₂ ∧ j ∈ newAt (Trace.transcript T₁) x.1 ∧
    (first :: rest)[j]? = some level ∧ openedOf (Trace.transcript T₁) j = [] ∧
    l = leafContents level.logDomain
      ((o.wordsOf first rest coins (Trace.transcript T)).getD j fun _ ↦ [])

/-- The oracle of level `0` is matrix `0`, new at the first step. -/
theorem plantedAt_first (coins : LaneRandomness K × List SwitchRandomness)
    (T : Trace (Move Unit) Move.Answer EnvState) (hne : T ≠ []) :
    PlantedAt o first rest coins T 0 (leafContents first.logDomain
      (encodeFirst first (levelLanes first o.words.toArray coins.1))) := by
  obtain ⟨x, T₂, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨first, [], x, T₂, rfl, by simp [newAt], rfl, rfl, ?_⟩
  have h := iopRun_words_getElem?
    (proveWhir (first :: rest) (levelLanes first o.words.toArray coins.1) o.claims coins.2)
    ⟨[encodeFirst first (levelLanes first o.words.toArray coins.1)],
      challengesOf (Trace.transcript (x :: T₂)), openingsOf (Trace.transcript (x :: T₂)), []⟩ 0
    (Nat.zero_lt_one)
  have h' : ((o.wordsOf first rest coins (Trace.transcript (x :: T₂))).getD 0 fun _ ↦ []) =
      encodeFirst first (levelLanes first o.words.toArray coins.1) := by
    rw [List.getD_eq_getElem?_getD]
    exact congrArg (·.getD fun _ ↦ []) h
  rw [h']

/-- The leaves a step plants, if any: at a commitment the driver takes. -/
theorem stepPlanted_cases (wordsOf : History → List Word) (q : Move Unit)
    (d : LazyDriver (List (List E))) :
    stepPlanted wordsOf q d = [] ∨ ∃ u height width row k, q = .commit u ∧ d.stopped = false ∧
      d.awaiting = false ∧ d.program = .commit height width row k ∧
      stepPlanted wordsOf q d = [leafContents height
        ((wordsOf (d.heard ++ [⟨.commit (), ()⟩])).getD d.trees.length fun _ ↦ [])] := by
  cases q with
  | commit u =>
    obtain ⟨program, sponge, trees, front, back, heard, awaiting, stopped, failed⟩ := d
    cases stopped <;> cases awaiting <;> cases program <;>
      first | exact .inl rfl | exact .inr ⟨u, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  | _ => exact .inl rfl

/-- A tree planted along a trace is planted at one of its steps. -/
theorem exists_step_of_mem_plantedAlong (wordsOf : History → List Word) :
    ∀ (T : Trace (Move Unit) Move.Answer EnvState) (s : EnvState) (l : List Bytes),
      l ∈ plantedAlong wordsOf s T →
      ∃ T₁ x T₂, T = T₁ ++ x :: T₂ ∧
        stepPlanted wordsOf x.1 (Trace.finalState s T₁).1 = [l]
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: T, s, l, h => by
    rcases List.mem_append.mp h with h | h
    · rcases stepPlanted_cases wordsOf x.1 s.1 with h0 | ⟨_, _, _, _, _, -, -, -, -, h1⟩
      · rw [h0] at h
        exact absurd h List.not_mem_nil
      · rw [h1] at h
        obtain rfl := List.mem_singleton.mp h
        exact ⟨[], x, T, rfl, h1⟩
    · obtain ⟨T₁, y, T₂, rfl, hy⟩ := exists_step_of_mem_plantedAlong wordsOf T x.2.2 l h
      exact ⟨x :: T₁, y, T₂, rfl, hy⟩

/-- Two trees planted along a trace, in order, are planted at two of its steps, in order. -/
theorem exists_steps_of_sublist_plantedAlong (wordsOf : History → List Word) :
    ∀ (T : Trace (Move Unit) Move.Answer EnvState) (s : EnvState) (a b : List Bytes),
      List.Sublist [a, b] (plantedAlong wordsOf s T) →
      ∃ T₁ x T₂ y T₃, T = T₁ ++ x :: (T₂ ++ y :: T₃) ∧
        stepPlanted wordsOf x.1 (Trace.finalState s T₁).1 = [a] ∧
        stepPlanted wordsOf y.1 (Trace.finalState s (T₁ ++ x :: T₂)).1 = [b]
  | [], _, _, _, h => by simp [plantedAlong] at h
  | x :: T, s, a, b, h => by
    have ih : List.Sublist [a, b] (plantedAlong wordsOf x.2.2 T) →
        ∃ T₁ x' T₂ y T₃, x :: T = T₁ ++ x' :: (T₂ ++ y :: T₃) ∧
          stepPlanted wordsOf x'.1 (Trace.finalState s T₁).1 = [a] ∧
          stepPlanted wordsOf y.1 (Trace.finalState s (T₁ ++ x' :: T₂)).1 = [b] := fun h' ↦ by
      obtain ⟨T₁, x', T₂, y, T₃, rfl, ha, hb⟩ :=
        exists_steps_of_sublist_plantedAlong wordsOf T x.2.2 a b h'
      exact ⟨x :: T₁, x', T₂, y, T₃, rfl, ha, hb⟩
    have h' : List.Sublist [a, b]
        (stepPlanted wordsOf x.1 s.1 ++ plantedAlong wordsOf x.2.2 T) := h
    rcases stepPlanted_cases wordsOf x.1 s.1 with h0 | ⟨_, _, _, _, _, -, -, -, -, h1⟩
    · rw [h0] at h'
      exact ih h'
    · rw [h1] at h'
      cases h' with
      | cons _ h' => exact ih h'
      | cons_cons _ h' =>
        obtain ⟨T₂, y, T₃, rfl, hy⟩ := exists_step_of_mem_plantedAlong wordsOf T x.2.2 b
          (List.singleton_sublist.mp h')
        exact ⟨[], x, T₂, y, T₃, rfl, h1, hy⟩

/-- **A tree planted at a step is the next matrix of the complete run.** -/
theorem plantedAt_of_step (fuel : Nat) (s : QState)
    (coins : LaneRandomness K × List SwitchRandomness)
    (T T₁ : Trace (Move Unit) Move.Answer EnvState) (x : (q : Move Unit) × q.Answer × EnvState)
    (T₂ : Trace (Move Unit) Move.Answer EnvState)
    (hsteps : Steps (qEnv fuel) (o.start first rest s) T)
    (hfol : (o.strategy first rest coins).Follows (Trace.transcript T) ())
    (hT : T = T₁ ++ x :: T₂) (l : List Bytes)
    (hl : stepPlanted (o.wordsOf first rest coins) x.1
      (Trace.finalState (o.start first rest s) T₁).1 = [l]) :
    PlantedAt o first rest coins T (commitsOf (Trace.transcript T₁) + 1) l ∧
      ∃ u, x.1 = .commit u := by
  obtain ⟨hheard, hinv, -, -⟩ := start_prefix o first rest fuel s T T₁ (x :: T₂) hsteps hT
  subst hT
  rcases stepPlanted_cases (o.wordsOf first rest coins) x.1
    (Trace.finalState (o.start first rest s) T₁).1 with h0 | ⟨u, height, width, row, k, hq, hs,
      ha, hp, h1⟩
  · rw [h0] at hl
    cases hl
  rw [h1] at hl
  obtain rfl := (List.cons.inj hl).1
  obtain ⟨index, hsched, hlen, hidx, -, hopened⟩ := hinv.live hs
  rw [hheard] at hlen hopened
  rw [ha] at hidx hopened
  simp only [Bool.toNat_false, Nat.add_zero] at hidx hopened
  rw [hp] at hsched
  rcases drop_map_cases (first :: rest)
      (Trace.finalState (o.start first rest s) T₁).1.trees.length Level.logDomain with
    ⟨-, hnil⟩ | ⟨level, hlevel, hcons⟩
  · rw [hnil] at hsched
    exact hsched.elim
  rw [hcons] at hsched
  obtain ⟨rfl, -⟩ := hsched
  have hnew : commitsOf (Trace.transcript T₁) + 1 ∈ newAt (Trace.transcript T₁) x.1 := by
    rw [hq]
    simp [newAt]
  refine ⟨⟨level, T₁, x, T₂, rfl, hnew, hlen ▸ hlevel, hopened _ (hlen ▸ hidx), ?_⟩, u, hq⟩
  rw [hheard, hlen]
  obtain ⟨q, z⟩ := x
  subst hq
  have hw := planted_words o first rest coins T₁ ⟨.commit u, z⟩ T₂ hfol _ hnew
    (T₁ ++ [⟨.commit u, z⟩]) T₂ (by simp) (by simp) _ (Nat.le_refl _)
  rw [← hw, transcript_append]
  rfl

/-- **The planted trees of a run are matrices of the complete run, in order**: the oracle of
level `0` is matrix `0`, a tree planted along the trace a later matrix, and of two trees the
first is an earlier matrix. -/
theorem planted_facts (fuel : Nat) (s : QState)
    (coins : LaneRandomness K × List SwitchRandomness)
    (T : Trace (Move Unit) Move.Answer EnvState)
    (hsteps : Steps (qEnv fuel) (o.start first rest s) T)
    (hfol : (o.strategy first rest coins).Follows (Trace.transcript T) ()) (hne : T ≠ [])
    (P : List (List Bytes))
    (hP : P = leafContents first.logDomain
      (encodeFirst first (levelLanes first o.words.toArray coins.1)) ::
        plantedAlong (o.wordsOf first rest coins) (o.start first rest s) T) :
    (∀ l ∈ P, ∃ j, PlantedAt o first rest coins T j l) ∧
      ∀ a b, List.Sublist [a, b] P →
        ∃ i j, i < j ∧ PlantedAt o first rest coins T i a ∧ PlantedAt o first rest coins T j b := by
  subst hP
  have hmem : ∀ l ∈ plantedAlong (o.wordsOf first rest coins) (o.start first rest s) T,
      ∃ j, 0 < j ∧ PlantedAt o first rest coins T j l := fun l hl ↦ by
    obtain ⟨T₁, x, T₂, hT, hx⟩ := exists_step_of_mem_plantedAlong _ T _ l hl
    exact ⟨_, Nat.succ_pos _,
      (plantedAt_of_step o first rest fuel s coins T T₁ x T₂ hsteps hfol hT l hx).1⟩
  refine ⟨fun l hl ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨0, plantedAt_first o first rest coins T hne⟩
    · obtain ⟨j, -, hj⟩ := hmem l hl
      exact ⟨j, hj⟩
  · cases hab with
    | cons _ hab =>
      obtain ⟨T₁, x, T₂, y, T₃, hT, ha, hb⟩ := exists_steps_of_sublist_plantedAlong _ T _ a b hab
      obtain ⟨hpa, u, hu⟩ := plantedAt_of_step o first rest fuel s coins T T₁ x (T₂ ++ y :: T₃)
        hsteps hfol hT a ha
      obtain ⟨hpb, -⟩ := plantedAt_of_step o first rest fuel s coins T (T₁ ++ x :: T₂) y T₃
        hsteps hfol (by rw [hT, List.append_assoc, List.cons_append]) b hb
      refine ⟨_, _, ?_, hpa, hpb⟩
      obtain ⟨q, z⟩ := x
      obtain rfl : q = .commit u := hu
      rw [transcript_append, commitsOf_append, Trace.transcript_cons, commitsOf_cons_commit]
      omega
    | cons_cons _ hab =>
      obtain ⟨j, hj, hpb⟩ := hmem b (List.singleton_sublist.mp hab)
      exact ⟨0, j, hj, plantedAt_first o first rest coins T hne, hpb⟩

/-- **A position of the log after a point of the trace is in a later step or after the trace.** -/
theorem locate (fuel : Nat) {A : Type} (p : Nat) :
    ∀ (T : Trace (Move Unit) Move.Answer (LazyDriver A × QState)) (s : LazyDriver A × QState),
      Steps (qEnv fuel) s T → s.2.2.2.length ≤ p →
      (∃ U₁ u U₂, T = U₁ ++ u :: U₂ ∧ (Trace.finalState s U₁).2.2.2.length ≤ p ∧
        p < u.2.2.2.2.2.length) ∨ (Trace.finalState s T).2.2.2.length ≤ p
  | [], _, _, hp => .inr hp
  | x :: T, s, hT, hp => by
    by_cases hx : p < x.2.2.2.2.2.length
    · exact .inl ⟨[], x, T, rfl, hp, hx⟩
    · rcases locate fuel p T x.2.2 hT.2 (Nat.le_of_not_lt hx) with ⟨U₁, u, U₂, rfl, h1, h2⟩ | h
      · exact .inl ⟨x :: U₁, u, U₂, rfl, h1, h2⟩
      · exact .inr h

/-- **A new matrix hits**, from the rows of the complete run: at the step that makes matrix `j`
new, a row of `j` is one of the first `N` queries of `H` before the step, another row of `j`, or
a row of an earlier matrix. -/
theorem any_newHit (s : QState) (coins : LaneRandomness K × List SwitchRandomness)
    (T₁ : Trace (Move Unit) Move.Answer EnvState) (x : (q : Move Unit) × q.Answer × EnvState)
    (T₂ : Trace (Move Unit) Move.Answer EnvState)
    (hfol : (o.strategy first rest coins).Follows (Trace.transcript (T₁ ++ x :: T₂)) ())
    (j : Nat) (level : Level) (x₀ : Nat) (hnew : j ∈ newAt (Trace.transcript T₁) x.1)
    (hlevel : (first :: rest)[j]? = some level) (hop : openedOf (Trace.transcript T₁) j = [])
    (hx₀ : x₀ < 2 ^ level.logDomain)
    (W : Nat → Word) (hW : W = fun i ↦
      (o.wordsOf first rest coins (Trace.transcript (T₁ ++ x :: T₂))).getD i fun _ ↦ [])
    (halt : (W j x₀).flatMap K.toBytes ∈
          (hashedOf (Trace.finalState (o.start first rest s) T₁).2.2.2).take N ∨
        (∃ x', x' < 2 ^ level.logDomain ∧ x' ≠ x₀ ∧ W j x₀ = W j x') ∨
        ∃ i level' x', i < j ∧ (first :: rest)[i]? = some level' ∧ x' < 2 ^ level'.logDomain ∧
          W j x₀ = W i x') :
    Trace.Any (StepHit o first rest N coins) (o.start first rest s) (T₁ ++ x :: T₂) := by
  have hrow : ∀ i, i ≤ j → ∀ y, rowAlong (first :: rest) o.claims (coinsInput o.words coins)
      (Trace.transcript T₁) i y = W i y := fun i hi y ↦ by
    rw [hW]
    exact congrFun (planted_words o first rest coins T₁ x T₂ hfol j hnew T₁ (x :: T₂) rfl
      (Nat.le_refl _) i hi) y
  refine Trace.any_iff_exists.mpr ⟨T₁, x, T₂, rfl, .inr ⟨j, hnew, level, x₀, hlevel, hop, hx₀, ?_⟩⟩
  rcases halt with h | ⟨x', hx', hne, h⟩ | ⟨i, level', x', hi, hlevel', hx', h⟩
  · exact .inl (by rw [hrow j (Nat.le_refl _)]; exact h)
  · exact .inr (.inl ⟨x', hx', hne, by
      rw [hrow j (Nat.le_refl _), hrow j (Nat.le_refl _)]; exact h⟩)
  · exact .inr (.inr ⟨i, level', x', hi, hlevel', hx', by
      rw [hrow j (Nat.le_refl _), hrow i (Nat.le_of_lt hi)]; exact h⟩)

/-- **A bad log meets a hit**, on a trace of possible steps that the strategy follows. -/
theorem hit_of_bad (s : QState) (coins : LaneRandomness K × List SwitchRandomness)
    (T : Trace (Move Unit) Move.Answer EnvState) (L : List LazyEvent)
    (hsteps : Steps (qEnv proverFuel) (o.start first rest s) T)
    (hfol : (o.strategy first rest coins).Follows (Trace.transcript T) ()) (hne : T ≠ [])
    (hend : ∃ e, L = (Trace.finalState (o.start first rest s) T).2.2.2 ++ e)
    (hbad : LogBad (L, leafContents first.logDomain
      (encodeFirst first (levelLanes first o.words.toArray coins.1)) ::
        plantedAlong (o.wordsOf first rest coins) (o.start first rest s) T))
    (hN : (hashedOf L).length ≤ N) :
    Trace.Any (StepHit o first rest N coins) (o.start first rest s) T ∨
      GuessHit (first :: rest) o.claims (coinsInput o.words coins) (Trace.transcript T)
        (freshHashed N (Trace.finalState (o.start first rest s) T).2.2.2 L) := by
  obtain ⟨hplanted, hpairs⟩ := planted_facts o first rest proverFuel s coins T hsteps hfol hne _ rfl
  obtain ⟨eEnd, hL⟩ := hend
  rcases hbad with ⟨data, before, after, hlog, hopen, hmem⟩ | hdup
  · -- A query of `H` at a planted leaf.
    obtain ⟨l, hl, hdata⟩ := List.mem_flatten.mp hmem
    obtain ⟨j, level, T₁, x, T₂, rfl, hnew, hlevel, hop, rfl⟩ := hplanted l hl
    obtain ⟨x₀, hx₀, hdx⟩ := mem_leafContents.mp hdata
    obtain ⟨-, -, hsteps₂, e₁, he₁⟩ := start_prefix o first rest proverFuel s _ T₁ (x :: T₂)
      hsteps rfl
    have hlog' : L = before ++ LazyEvent.hashed data :: after := hlog
    by_cases hp : before.length < (Trace.finalState (o.start first rest s) T₁).2.2.2.length
    · -- Before the matrix is new.
      refine .inl (any_newHit o first rest N s coins T₁ x T₂ hfol j level x₀ hnew hlevel hop hx₀
        _ rfl (.inl ?_))
      have hin : LazyEvent.hashed data ∈ (Trace.finalState (o.start first rest s) T₁).2.2.2 :=
        mem_of_append_eq_of_lt (R := e₁ ++ eEnd)
          (by rw [← hlog', hL, he₁, List.append_assoc]) hp
      rw [hdx, List.take_of_length_le]
      · exact mem_hashedOf.mpr hin
      · refine le_trans ?_ hN
        rw [hL, he₁, hashedOf_append, hashedOf_append, List.length_append, List.length_append]
        omega
    · rcases locate proverFuel before.length (x :: T₂) _ hsteps₂ (Nat.le_of_not_lt hp) with
        ⟨U₁, u, U₂, hU, hlo, hhi⟩ | hlast
      · -- In a step at or after the one that makes the matrix new.
        have hsplit : T₁ ++ x :: T₂ = (T₁ ++ U₁) ++ u :: U₂ := by
          rw [hU, List.append_assoc]
        obtain ⟨hheard, hinv, hsteps₃, -⟩ := start_prefix o first rest proverFuel s _ (T₁ ++ U₁)
          (u :: U₂) hsteps hsplit
        obtain ⟨-, -, -, e₃, he₃⟩ := start_prefix o first rest proverFuel s _ (T₁ ++ U₁ ++ [u]) U₂
          hsteps (by rw [hsplit]; simp)
        have hfs : Trace.finalState (o.start first rest s) (T₁ ++ U₁ ++ [u]) = u.2.2 := by
          rw [finalState_append]
          rfl
        rw [hfs] at he₃
        rw [← finalState_append] at hlo
        obtain ⟨added, hadded, -, hstep⟩ := qEnv_step proverFuel u.1 _ u.2 hsteps₃.1
        have hLu : (Trace.finalState (o.start first rest s) (T₁ ++ U₁)).2.2.2 ++
            (added ++ (e₃ ++ eEnd)) = before ++ LazyEvent.hashed data :: after := by
          rw [← hlog', hL, he₃, hadded]
          simp only [List.append_assoc]
        obtain ⟨⟨b, hb⟩, hin⟩ := mem_added_of_append_eq hLu hlo (by
          rw [hadded, List.length_append] at hhi
          exact hhi)
        have hfresh : freshHashed N (Trace.finalState (o.start first rest s) (T₁ ++ U₁)).2.2.2
            u.2.2.2.2.2 = hashedOf added := by
          rw [hadded]
          refine freshHashed_of_append (le_trans ?_ hN)
          rw [hL, he₃, hadded]
          simp only [hashedOf_append, List.length_append]
          omega
        refine .inl (Trace.any_iff_exists.mpr ⟨T₁ ++ U₁, u, U₂, hsplit, .inl ⟨data, ?_, j, level,
          x₀, hlevel, hx₀, ?_, ?_, ?_⟩⟩)
        · rw [hfresh]
          exact mem_hashedOf.mpr hin
        · rw [← hheard]
          exact hinv.opens j level hlevel
        · intro hx
          rcases opened_programmed o first rest proverFuel s coins _ (T₁ ++ U₁) (u :: U₂) hsteps
            hfol hsplit j x₀ hx with hprog | ⟨rows, z, Tb', hrows⟩
          · exact hopen (hb ▸ List.mem_append_left _ (hdx ▸ hprog))
          · obtain ⟨rfl, -⟩ := List.cons.inj hrows
            have h0 := stepOf_hashed_nil hstep (.inr ⟨rows, rfl⟩)
            have := mem_hashedOf.mpr hin
            rw [h0] at this
            exact absurd this List.not_mem_nil
        · exact (congrArg (·.flatMap K.toBytes) (congrFun (planted_words o first rest coins T₁ x
            T₂ hfol j hnew (T₁ ++ U₁) (u :: U₂) hsplit (by simp) j (Nat.le_refl _)) x₀)).trans hdx
      · -- After the trace.
        rw [← finalState_append] at hlast
        change (Trace.finalState (o.start first rest s) (T₁ ++ x :: T₂)).2.2.2.length ≤ _ at hlast
        obtain ⟨hheard, hinv, -, -⟩ := start_prefix o first rest proverFuel s _ (T₁ ++ x :: T₂) []
          hsteps (List.append_nil _).symm
        have hLe : (Trace.finalState (o.start first rest s) (T₁ ++ x :: T₂)).2.2.2 ++
            (eEnd ++ []) = before ++ LazyEvent.hashed data :: after := by
          rw [List.append_nil, ← hL, hlog']
        obtain ⟨⟨b, hb⟩, hin⟩ := mem_added_of_append_eq hLe hlast (by
          have := congrArg List.length hLe
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          omega)
        refine .inr ⟨data, ?_, j, level, x₀, hlevel, hx₀, ?_, ?_, hdx⟩
        · rw [hL, freshHashed_of_append (by rw [← hL]; exact hN)]
          exact mem_hashedOf.mpr hin
        · rw [← hheard]
          exact hinv.opens j level hlevel
        · intro hx
          rcases opened_programmed o first rest proverFuel s coins _ (T₁ ++ x :: T₂) [] hsteps
            hfol (List.append_nil _).symm j x₀ hx with hprog | ⟨rows, z, Tb', hrows⟩
          · exact hopen (hb ▸ List.mem_append_left _ (hdx ▸ hprog))
          · cases hrows
  · -- Two equal planted leaves.
    rw [List.nodup_flatten] at hdup
    rcases not_and_or.mp hdup with hnd | hpw
    · -- In one tree.
      simp only [not_forall] at hnd
      obtain ⟨l, hl, hnd⟩ := hnd
      obtain ⟨j, level, T₁, x, T₂, rfl, hnew, hlevel, hop, rfl⟩ := hplanted l hl
      obtain ⟨x₀, x', hx₀, hx', hne', hxx⟩ := exists_of_not_nodup_leafContents hnd
      exact .inl (any_newHit o first rest N s coins T₁ x T₂ hfol j level x₀ hnew hlevel hop hx₀
        _ rfl (.inr (.inl ⟨x', hx', hne', hxx⟩)))
    · -- In two trees.
      rw [List.pairwise_iff_forall_sublist] at hpw
      simp only [not_forall] at hpw
      obtain ⟨a, b, hab, hdisj⟩ := hpw
      obtain ⟨i, j, hij, ⟨level', -, -, -, -, -, hlevel', -, rfl⟩,
        ⟨level, T₁, x, T₂, rfl, hnew, hlevel, hop, rfl⟩⟩ := hpairs a b hab
      rw [List.disjoint_left] at hdisj
      simp only [not_forall, Classical.not_not] at hdisj
      obtain ⟨data, hda, hdb⟩ := hdisj
      obtain ⟨x', hx', rfl⟩ := mem_leafContents.mp hda
      obtain ⟨x₀, hx₀, hxx⟩ := mem_leafContents.mp hdb
      exact .inl (any_newHit o first rest N s coins T₁ x T₂ hfol j level x₀ hnew hlevel hop hx₀
        _ rfl (.inr (.inr ⟨i, level', x', hij, hlevel', hx', flatMap_toBytes_injective _ _ hxx⟩)))

/-- **A run of the engine's form** is a trace of possible steps from the first state that the
strategy follows, with at least one step, and the last log is the log after the trace with what
the end appends. -/
theorem engine_run (hlevels : ladder o.shape.n o.shape.logInvRate = some (first :: rest))
    (s : QState) :
    ∀ t ∈ support (engineTriple o first rest s),
      Steps (qEnv proverFuel) (o.start first rest s) t.2.1.1 ∧
        (o.strategy first rest t.1).Follows (Trace.transcript t.2.1.1) () ∧ t.2.1.1 ≠ [] ∧
        ∃ e, t.2.2.2.2.2 = (Trace.finalState (o.start first rest s) t.2.1.1).2.2.2 ++ e := by
  intro t ht
  simp only [engineTriple, enginePair, bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at ht
  obtain ⟨coins, hcoins, y, hy, z, hz, rfl⟩ := ht
  obtain ⟨hsteps, hfol⟩ := steps_of_mem_runTrace _ _ _ y hy
  obtain ⟨e, he, -⟩ := QReturns.any _ _ z hz
  refine ⟨hsteps, hfol, fun hnil ↦ ?_, e, he⟩
  -- The strategy starts with a move.
  obtain ⟨levels', hl', hf⟩ := ladder_facts o.valid
  obtain rfl := Option.some.inj (hlevels.symm.trans hl')
  have h3 := hf.three_le_length
  obtain ⟨-, hc2⟩ := proverCoins_wellFormed o.shape coins hcoins
  have hwf := (proveWellFormed_iff hlevels coins.2).mp hc2
  rcases rest with _ | ⟨next, rest⟩
  · simp at h3
  obtain ⟨c1, c2⟩ := coins
  rcases c2 with _ | ⟨r, c2⟩
  · exact hwf
  obtain ⟨x, k, hx⟩ := proveWhir_send first next rest
    (levelLanes first o.words.toArray c1) o.claims r c2
  have hfol' : (Rpm.Free.query (.send x) fun _ ↦ k.toIop
      [encodeFirst first (levelLanes first o.words.toArray c1)]).Follows
        (Trace.transcript y.1) y.2 := by
    have h := hfol
    simp only [iopStrategy] at h
    rw [show inputClaims o.commitment o.claim o.oodPoints = o.claims from rfl, hx] at h
    exact h
  rw [show y.1 = [] from hnil] at hfol'
  exact Rpm.Free.not_follows_query_nil hfol'

end Engine

/-- **A bad log meets a hit** (`bad_imp_hit`). In a run of the engine's form at the levels of
the shape, if the log and the planted trees are bad (`LogBad`) and the log has at most `N`
queries of `H`, then a step of the trace hits (`StepHit`) or the end of the run does
(`EndHit`). -/
theorem bad_imp_hit (o : Opening) (first : Level) (rest : List Level) (N : Nat)
    (hlevels : ladder o.shape.n o.shape.logInvRate = some (first :: rest)) (s : QState) :
    ∀ t ∈ support (engineTriple o first rest s),
      LogBad (engineOut o first rest s t) → (hashedOf (engineOut o first rest s t).1).length ≤ N →
        Trace.Any (StepHit o first rest N t.1) (o.start first rest s) t.2.1.1 ∨
          EndHit o first rest N s t.1 t.2.1 t.2.2 := by
  intro t ht hbad hN
  obtain ⟨hsteps, hfol, hne, hend⟩ := engine_run o first rest hlevels s t ht
  exact hit_of_bad o first rest N s t.1 t.2.1.1 t.2.2.2.2.2 hsteps hfol hne hend hbad hN

end LeanPcs.Zk

end
