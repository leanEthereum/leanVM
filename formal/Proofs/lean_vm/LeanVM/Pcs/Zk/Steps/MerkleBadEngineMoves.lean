module

public import LeanVM.Pcs.Zk.Steps.MerkleBadEngineNote

/-!
# The script's moves on `noteBase`, as a trace of the quiet run

The run on `noteBase` of the script's moves in the Merkle-lazy environment, in three steps.

* **The leaves a move records** (`moveNotes`, `nRun_driveLazy`): a move records leaves only if it
  is a commitment that the driver takes, and then those of the matrix it is shown. So the run of
  any moves on `noteBase` is their trace in the quiet run (`wEnv`), with the leaves recorded
  along it (`notesAlong`, `nRun_interp`).
* **The IOP view** (`viewTrace`, `runTrace_toIop`): the trace of a script's IOP view in `qEnv` is
  the trace of its moves in `wEnv`, each commitment showing nothing.
* **Causality** (`notesAlong_eq`): the matrix a script commits after a history is the one its run
  commits against the answers of that history (`Script.iopRun`), at the index of the matrices
  committed before. So along a trace of a script the leaves recorded are those `plantedAlong`
  reads off the history.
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

/-! ## The leaves a move records -/

/-- **The leaves a move of the script records**: those of the matrix of a commitment that the
driver takes, at the height the verifier's program asks. -/
def moveNotes {A : Type} : Move Word → LazyDriver A → List (List Bytes)
  | .commit word, d => match d.stopped, d.awaiting, d.program with
    | false, false, .commit height _ _ _ => [leafContents height word]
    | _, _, _ => []
  | _, _ => []

/-- **A computation records the leaves `leaves`**: its run on `noteBase` is its quiet run, with
`leaves` after the planted trees. -/
def Records {α : Type} (x : OracleComp LSpec α) (leaves : List (List Bytes)) : Prop :=
  ∀ s : NState, (nRun x).run s = (fun r ↦ (r.1, (r.2, s.2 ++ leaves))) <$> (qRun x).run s.1

/-- A computation that records no leaves records the empty list. -/
theorem NoNote.records {α : Type} {x : OracleComp LSpec α} (h : NoNote x) : Records x [] :=
  fun s ↦ by rw [h.run, List.append_nil]

/-- A record of leaves, then a computation that records none, records those leaves. -/
theorem Records.note_bind {α : Type} (leaves : List Bytes) {f : Unit → OracleComp LSpec α}
    (hf : NoNote (f ())) : Records (lazyOps.note leaves >>= f) [leaves] := fun s ↦ by
  rw [nRun_bind, StateT.run_bind, nRun_note, pure_bind, hf.run, qRun_bind, qRun_note, pure_bind]

section Env

variable (fuel : Nat) {A : Type}

/-- **A move of the script on `noteBase`** is the move in the quiet run, with the leaves it
records. -/
theorem nRun_driveLazy (fallback : History → Nat × List Nat) (q : Move Word) (d : LazyDriver A) :
    Records ((driveLazy lazyOps fuel fallback q).run d) (moveNotes q d) := by
  cases q with
  | send x =>
    refine NoNote.records ?_
    simp only [driveLazy, StateT.run]
    split
    · exact (noNote_absorb _ _ _).bind fun _ ↦ .pure _
    · exact .pure _
  | sample =>
    refine NoNote.records ?_
    simp only [driveLazy, StateT.run]
    split
    · exact (noNote_squeeze _).bind fun _ ↦ .pure _
    · exact .pure _
  | grind =>
    refine NoNote.records ?_
    simp only [driveLazy, StateT.run]
    split
    · refine (noNote_findNonceM _ _ _).bind fun r ↦ ?_
      split
      · exact .pure _
      · exact (noNote_absorbNonce _ _).bind fun _ ↦ .pure _
    · exact .pure _
  | commit word =>
    obtain ⟨program, sponge, trees, front, back, heard, awaiting, stopped, failed⟩ := d
    cases stopped <;> cases awaiting <;> cases program
    all_goals first
      | exact (NoNote.pure _).records
      | exact Records.note_bind _ ((noNote_plantLevels _).bind fun _ ↦
          (noNote_absorb _ _ _).bind fun _ ↦ (noNote_absorb _ _ _).bind fun _ ↦ .pure _)
  | query =>
    refine NoNote.records ?_
    simp only [driveLazy, StateT.run]
    split
    · split <;> exact .pure _
    · exact .pure _
  | rows opened =>
    refine NoNote.records ?_
    simp only [driveLazy, StateT.run]
    split
    · split
      · exact .pure _
      · exact (noNote_forM _ (fun _ ↦ noNote_program _ _) _).bind fun _ ↦ .pure _
    · exact .pure _

/-- The Merkle-lazy environment reads no committed matrix in the quiet run. -/
theorem qRun_driveLazy_commit (fallback : History → Nat × List Nat) (word word' : Word)
    (d : LazyDriver A) :
    qRun ((driveLazy lazyOps fuel fallback (.commit word)).run d) =
      qRun ((driveLazy lazyOps fuel fallback (.commit word')).run d) := by
  obtain ⟨program, sponge, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  cases stopped <;> cases awaiting <;> cases program <;> rfl

/-- **The environment of the script's moves in the quiet run**, a commitment showing its matrix:
`driveLazy`, a stopped run answering a query by the opening `(0, [])`. -/
noncomputable def wEnv (q : Move Word) : StateT (LazyDriver A × QState) ProbComp q.Answer :=
  qFlat (driveLazy lazyOps fuel (fun _ ↦ (0, [])) q)

/-- A move of the environment from a state, unfolded. -/
theorem wEnv_run (q : Move Word) (s : LazyDriver A × QState) :
    (wEnv fuel q).run s = (fun r ↦ (r.1.1, (r.1.2, r.2))) <$>
      (qRun ((driveLazy lazyOps fuel (fun _ ↦ (0, [])) q).run s.1)).run s.2 :=
  rfl

/-- **The leaves recorded along a trace** of the script's moves from a state, in order
(`moveNotes`). -/
def notesAlong : LazyDriver A × QState →
    Trace (Move Word) Move.Answer (LazyDriver A × QState) → List (List Bytes)
  | _, [] => []
  | s, x :: T => moveNotes x.1 s.1 ++ notesAlong x.2.2 T

/-- **Moves in the Merkle-lazy environment, run on `noteBase`**, are their trace in the quiet
run: the last state of the trace, with the leaves recorded along it. -/
theorem nRun_interp {α : Type} (c : Rpm.Free (Move Word) Move.Answer α) (d : LazyDriver A)
    (s : QState) (n : List (List Bytes)) :
    (nRun ((c.interp (driveLazy lazyOps fuel fun _ ↦ (0, []))).run d)).run (s, n) =
      (fun y ↦ ((y.2, (Trace.finalState (d, s) y.1).1),
          ((Trace.finalState (d, s) y.1).2, n ++ notesAlong (d, s) y.1))) <$>
        c.runTrace (wEnv fuel) (d, s) := by
  induction c generalizing d s n with
  | pure a =>
    simp only [Rpm.Free.interp_pure, StateT.run_pure, nRun_pure, Rpm.Free.runTrace_pure, map_pure,
      Trace.finalState, notesAlong, List.append_nil]
  | query q k ih =>
    rw [Rpm.Free.interp_query, StateT.run_bind, nRun_bind, StateT.run_bind,
      nRun_driveLazy fuel _ q d (s, n), Rpm.Free.runTrace_query, wEnv_run, bind_map_left, map_bind,
      bind_map_left]
    refine bind_congr fun r ↦ ?_
    rw [ih, Functor.map_map]
    simp only [Trace.finalState_cons, notesAlong, List.append_assoc]

end Env

/-! ## The IOP view of a trace -/

/-- A move of the script with its answer and a state, the commitment showing nothing. -/
def viewEntry {σ : Type} : (q : Move Word) × q.Answer × σ → (q : Move Unit) × q.Answer × σ
  | ⟨.send x, z⟩ => ⟨.send x, z⟩
  | ⟨.sample, z⟩ => ⟨.sample, z⟩
  | ⟨.grind, z⟩ => ⟨.grind, z⟩
  | ⟨.commit _, z⟩ => ⟨.commit (), z⟩
  | ⟨.query, z⟩ => ⟨.query, z⟩
  | ⟨.rows opened, z⟩ => ⟨.rows opened, z⟩

/-- **The IOP view of a trace** of the script's moves: each commitment shows nothing. -/
def viewTrace {σ : Type} (T : Trace (Move Word) Move.Answer σ) : Trace (Move Unit) Move.Answer σ :=
  T.map viewEntry

/-- The IOP view of a trace ends in the same state. -/
theorem finalState_viewTrace {σ : Type} (s : σ) (T : Trace (Move Word) Move.Answer σ) :
    Trace.finalState s (viewTrace T) = Trace.finalState s T := by
  induction T generalizing s with
  | nil => rfl
  | cons x T ih =>
    obtain ⟨q, z⟩ := x
    cases q <;> exact ih _

/-- **The trace of a script's IOP view in `qEnv`** is the IOP view of the trace of its moves in
`wEnv`. -/
theorem runTrace_toIop (fuel : Nat) {A α : Type} (S : Script α) (words : List Word)
    (s : LazyDriver A × QState) :
    (S.toIop words).runTrace (qEnv fuel) s =
      (fun y ↦ (viewTrace y.1, y.2)) <$> (S.moves id words).runTrace (wEnv fuel) s := by
  induction S generalizing words s with
  | ret a =>
    change Pure.pure _ = _ <$> Pure.pure _
    rw [map_pure]
    rfl
  | send x k ih =>
    change (Rpm.Free.query (.send x) fun _ ↦ k.toIop words).runTrace (qEnv fuel) s =
      _ <$> (Rpm.Free.query (.send x) fun _ ↦ k.moves id words).runTrace (wEnv fuel) s
    rw [Rpm.Free.runTrace_query, Rpm.Free.runTrace_query, map_bind]
    refine bind_congr (x := (wEnv fuel (.send x)).run s) fun z ↦ ?_
    rw [ih, Functor.map_map, Functor.map_map]
    rfl
  | sample k ih =>
    change (Rpm.Free.query .sample fun c ↦ (k c).toIop words).runTrace (qEnv fuel) s =
      _ <$> (Rpm.Free.query .sample fun c ↦ (k c).moves id words).runTrace (wEnv fuel) s
    rw [Rpm.Free.runTrace_query, Rpm.Free.runTrace_query, map_bind]
    refine bind_congr (x := (wEnv fuel .sample).run s) fun z ↦ ?_
    rw [ih z.1 words z.2, Functor.map_map, Functor.map_map]
    rfl
  | grind k ih =>
    change (Rpm.Free.query .grind fun _ ↦ k.toIop words).runTrace (qEnv fuel) s =
      _ <$> (Rpm.Free.query .grind fun _ ↦ k.moves id words).runTrace (wEnv fuel) s
    rw [Rpm.Free.runTrace_query, Rpm.Free.runTrace_query, map_bind]
    refine bind_congr (x := (wEnv fuel .grind).run s) fun z ↦ ?_
    rw [ih, Functor.map_map, Functor.map_map]
    rfl
  | commit word k ih =>
    change (Rpm.Free.query (.commit ()) fun _ ↦ k.toIop (words ++ [word])).runTrace (qEnv fuel) s =
      _ <$> (Rpm.Free.query (.commit word) fun _ ↦
        k.moves id (words ++ [word])).runTrace (wEnv fuel) s
    have hc : (qEnv fuel (.commit ())).run s = (wEnv fuel (.commit word)).run s := by
      rw [wEnv_run, qRun_driveLazy_commit fuel _ word (fun _ ↦ []) s.1]
      rfl
    rw [Rpm.Free.runTrace_query, Rpm.Free.runTrace_query, map_bind, hc]
    refine bind_congr fun z ↦ ?_
    rw [ih, Functor.map_map, Functor.map_map]
    rfl
  | query k ih =>
    change (Rpm.Free.query .query fun opening ↦
        Rpm.Free.query (.rows (opening.2.map (words.getD opening.1 fun _ ↦ []))) fun _ ↦
          (k (opening.2.map (words.getD opening.1 fun _ ↦ []))).toIop words).runTrace
        (qEnv fuel) s =
      _ <$> (Rpm.Free.query .query fun opening ↦
        Rpm.Free.query (.rows (opening.2.map (words.getD opening.1 fun _ ↦ []))) fun _ ↦
          (k (opening.2.map (words.getD opening.1 fun _ ↦ []))).moves id words).runTrace
        (wEnv fuel) s
    rw [Rpm.Free.runTrace_query, Rpm.Free.runTrace_query, map_bind]
    refine bind_congr (x := (wEnv fuel .query).run s) fun z ↦ ?_
    rw [Rpm.Free.runTrace_query, Rpm.Free.runTrace_query, map_bind, map_bind, map_bind]
    refine bind_congr (x := (wEnv fuel (.rows _)).run z.2) fun z' ↦ ?_
    rw [ih (z.1.2.map (words.getD z.1.1 fun _ ↦ [])) words z'.2, Functor.map_map, Functor.map_map,
      Functor.map_map, Functor.map_map]
    rfl

/-! ## Causality -/

/-- **A script's run keeps the matrices committed before it**, and adds its own after them. -/
theorem iopRun_words_prefix {α : Type} (S : Script α) (s : RunState) :
    ∃ extra, (S.iopRun s).2.words = s.words ++ extra := by
  induction S generalizing s with
  | ret a => exact ⟨[], (List.append_nil _).symm⟩
  | send x k ih => exact ih _
  | sample k ih => exact ih _ _
  | grind k ih => exact ih _
  | commit word k ih =>
    obtain ⟨e, he⟩ := ih { s with words := s.words ++ [word] }
    exact ⟨word :: e, by rw [Script.iopRun, he, List.append_assoc]; rfl⟩
  | query k ih => exact ih _ _

/-- The matrix a script's run commits first is at the index of the matrices before it. -/
theorem iopRun_commit_getD {α : Type} (word : Word) (k : Script α) (s : RunState) :
    ((Script.commit word k).iopRun s).2.words.getD s.words.length (fun _ ↦ []) = word := by
  obtain ⟨e, he⟩ := iopRun_words_prefix k { s with words := s.words ++ [word] }
  rw [Script.iopRun, he]
  simp [List.getD_eq_getElem?_getD]

/-- **The leaves `stepPlanted` reads at a commitment** are those the move records, if the matrix
it reads is the committed one. -/
theorem stepPlanted_commit (wordsOf : History → List Word) (word : Word)
    (d : LazyDriver (List (List E)))
    (h : d.stopped = false →
      (wordsOf (d.heard ++ [⟨.commit (), ()⟩])).getD d.trees.length (fun _ ↦ []) = word) :
    stepPlanted wordsOf (.commit ()) d = moveNotes (.commit word) d := by
  obtain ⟨program, sponge, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  cases stopped <;> cases awaiting <;> cases program <;>
    first
      | rfl
      | exact congrArg (fun w ↦ [leafContents _ w]) (h rfl)

/-- **What a move of the environment leaves of the driver**: its history with the move and its
answer, and, unless the run is stopped, a run that was not stopped before and one more tree after
a commitment, as many otherwise. -/
theorem wEnv_step (fuel : Nat) {A : Type} (q : Move Word) (s : LazyDriver A × QState) :
    ∀ z ∈ support ((wEnv fuel q).run s),
      z.2.1.heard = s.1.heard ++ [⟨(viewEntry ⟨q, z⟩).1, (viewEntry ⟨q, z⟩).2.1⟩] ∧
        (z.2.1.stopped = false → s.1.stopped = false ∧
          z.2.1.trees.length = s.1.trees.length +
            match q with
            | .commit _ => 1
            | _ => 0) := by
  have key : ∀ (P : q.Answer × LazyDriver A → Prop),
      QReturns ((driveLazy lazyOps fuel (fun _ ↦ (0, [])) q).run s.1) (fun z _ ↦ P z) →
      ∀ z ∈ support ((wEnv fuel q).run s), P (z.1, z.2.1) := by
    intro P hx z hz
    rw [wEnv_run, support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    obtain ⟨_, -, h⟩ := hx s.2 r hr
    exact h
  have hstop : ∀ (q' : Move Unit) (r : q'.Answer) (n : Nat),
      (s.1.stop.hear q' r).stopped = false → s.1.stopped = false ∧
        (s.1.stop.hear q' r).trees.length = s.1.trees.length + n :=
    fun _ _ _ h ↦ absurd h (by simp [LazyDriver.stop, LazyDriver.hear])
  intro z hz
  cases q with
  | send x =>
    refine key (fun z ↦ z.2.heard = s.1.heard ++ [⟨.send x, z.1⟩] ∧ (z.2.stopped = false →
      s.1.stopped = false ∧ z.2.trees.length = s.1.trees.length + 0)) ?_ z hz
    simp only [driveLazy, StateT.run]
    split
    · exact .bind_any fun _ ↦ .pure ⟨rfl, fun h ↦ ⟨h, rfl⟩⟩
    · exact .pure ⟨rfl, hstop _ _ _⟩
  | sample =>
    refine key (fun z ↦ z.2.heard = s.1.heard ++ [⟨.sample, z.1⟩] ∧ (z.2.stopped = false →
      s.1.stopped = false ∧ z.2.trees.length = s.1.trees.length + 0)) ?_ z hz
    simp only [driveLazy, StateT.run]
    split
    · exact .bind_any fun _ ↦ .pure ⟨rfl, fun h ↦ ⟨h, rfl⟩⟩
    · exact .pure ⟨rfl, hstop _ _ _⟩
  | grind =>
    refine key (fun z ↦ z.2.heard = s.1.heard ++ [⟨.grind, z.1⟩] ∧ (z.2.stopped = false →
      s.1.stopped = false ∧ z.2.trees.length = s.1.trees.length + 0)) ?_ z hz
    simp only [driveLazy, StateT.run]
    split
    · refine .bind_any fun r ↦ ?_
      split
      · exact .pure ⟨rfl, fun h ↦ absurd h (by simp [LazyDriver.hear])⟩
      · exact .bind_any fun _ ↦ .pure ⟨rfl, fun h ↦ ⟨h, rfl⟩⟩
    · exact .pure ⟨rfl, hstop _ _ _⟩
  | commit word =>
    refine key (fun z ↦ z.2.heard = s.1.heard ++ [⟨.commit (), z.1⟩] ∧ (z.2.stopped = false →
      s.1.stopped = false ∧ z.2.trees.length = s.1.trees.length + 1)) ?_ z hz
    simp only [driveLazy, StateT.run]
    split
    · exact .bind_any fun _ ↦ .bind_any fun _ ↦ .bind_any fun _ ↦ .bind_any fun _ ↦
        .pure ⟨rfl, fun h ↦ ⟨h, List.length_append⟩⟩
    · exact .pure ⟨rfl, hstop _ _ _⟩
  | query =>
    refine key (fun z ↦ z.2.heard = s.1.heard ++ [⟨.query, z.1⟩] ∧ (z.2.stopped = false →
      s.1.stopped = false ∧ z.2.trees.length = s.1.trees.length + 0)) ?_ z hz
    simp only [driveLazy, StateT.run]
    split
    · split
      · exact .pure ⟨rfl, hstop _ _ _⟩
      · exact .pure ⟨rfl, fun h ↦ ⟨h, rfl⟩⟩
    · exact .pure ⟨rfl, hstop _ _ _⟩
  | rows opened =>
    refine key (fun z ↦ z.2.heard = s.1.heard ++ [⟨.rows opened, z.1⟩] ∧ (z.2.stopped = false →
      s.1.stopped = false ∧ z.2.trees.length = s.1.trees.length + 0)) ?_ z hz
    simp only [driveLazy, StateT.run]
    split
    · split
      · exact .pure ⟨rfl, hstop _ _ _⟩
      · exact .bind_any fun _ ↦ .pure ⟨rfl, fun h ↦ ⟨h, rfl⟩⟩
    · exact .pure ⟨rfl, hstop _ _ _⟩

/-- **The leaves recorded along a trace of a script are those read off its history.** The script
runs from the matrices `words` in the environment from the state `s`; `wordsOf` gives, for every
history that continues the driver's, the matrices of the script's run against the answers of the
continuation; and the driver, unless stopped, holds a tree for each matrix. -/
theorem notesAlong_eq (fuel : Nat) (wordsOf : History → List Word) {α : Type} (S : Script α)
    (words : List Word) (s : EnvState)
    (hw : ∀ τ, ∃ m, wordsOf (s.1.heard ++ τ) =
      (S.iopRun ⟨words, challengesOf τ, openingsOf τ, m⟩).2.words)
    (hlen : s.1.stopped = false → s.1.trees.length = words.length) :
    ∀ y ∈ support ((S.moves id words).runTrace (wEnv fuel) s),
      notesAlong s y.1 = plantedAlong wordsOf s (viewTrace y.1) := by
  induction S generalizing words s with
  | ret a =>
    intro y hy
    rw [show (Script.ret a).moves id words = Rpm.Free.pure a from rfl, Rpm.Free.runTrace_pure,
      support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rfl
  | send x k ih =>
    intro y hy
    rw [show (Script.send x k).moves id words =
        Rpm.Free.query (.send x) fun _ ↦ k.moves id words from rfl,
      Rpm.Free.runTrace_query, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rw [support_map] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨hheard, hstop⟩ := wEnv_step fuel _ s z hz
    refine ih words z.2 (fun τ ↦ ?_) (fun h ↦ ?_) y' hy'
    · obtain ⟨m, hm⟩ := hw (⟨.send x, ()⟩ :: τ)
      refine ⟨m ++ [.scalar x], ?_⟩
      rw [hheard, List.append_assoc]
      exact hm
    · obtain ⟨h1, h2⟩ := hstop h
      rw [h2]
      exact hlen h1
  | sample k ih =>
    intro y hy
    rw [show (Script.sample k).moves id words =
        Rpm.Free.query .sample fun c ↦ (k c).moves id words from rfl,
      Rpm.Free.runTrace_query, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rw [support_map] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨hheard, hstop⟩ := wEnv_step fuel _ s z hz
    refine ih z.1 words z.2 (fun τ ↦ ?_) (fun h ↦ ?_) y' hy'
    · obtain ⟨m, hm⟩ := hw (⟨.sample, z.1⟩ :: τ)
      refine ⟨m, ?_⟩
      rw [hheard, List.append_assoc]
      exact hm
    · obtain ⟨h1, h2⟩ := hstop h
      rw [h2]
      exact hlen h1
  | grind k ih =>
    intro y hy
    rw [show (Script.grind k).moves id words =
        Rpm.Free.query .grind fun _ ↦ k.moves id words from rfl,
      Rpm.Free.runTrace_query, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rw [support_map] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨hheard, hstop⟩ := wEnv_step fuel _ s z hz
    refine ih words z.2 (fun τ ↦ ?_) (fun h ↦ ?_) y' hy'
    · obtain ⟨m, hm⟩ := hw (⟨.grind, ()⟩ :: τ)
      refine ⟨m, ?_⟩
      rw [hheard, List.append_assoc]
      exact hm
    · obtain ⟨h1, h2⟩ := hstop h
      rw [h2]
      exact hlen h1
  | commit word k ih =>
    intro y hy
    rw [show (Script.commit word k).moves id words =
        Rpm.Free.query (.commit word) fun _ ↦ k.moves id (words ++ [word]) from rfl,
      Rpm.Free.runTrace_query, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rw [support_map] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨hheard, hstop⟩ := wEnv_step fuel _ s z hz
    have hrest := ih (words ++ [word]) z.2 (fun τ ↦ ?_) (fun h ↦ ?_) y' hy'
    · have hstep : stepPlanted wordsOf (.commit ()) s.1 = moveNotes (.commit word) s.1 := by
        refine stepPlanted_commit wordsOf word s.1 fun h ↦ ?_
        obtain ⟨m, hm⟩ := hw [⟨.commit (), ()⟩]
        rw [hm, hlen h]
        exact iopRun_commit_getD word k ⟨words, [], [], m⟩
      change moveNotes (.commit word) s.1 ++ notesAlong z.2 y'.1 =
        stepPlanted wordsOf (.commit ()) s.1 ++ plantedAlong wordsOf z.2 (viewTrace y'.1)
      rw [hrest, hstep]
    · obtain ⟨m, hm⟩ := hw (⟨.commit (), ()⟩ :: τ)
      refine ⟨m, ?_⟩
      rw [hheard, List.append_assoc]
      exact hm
    · obtain ⟨h1, h2⟩ := hstop h
      rw [h2, List.length_append]
      exact congrArg (· + 1) (hlen h1)
  | query k ih =>
    intro y hy
    rw [show (Script.query k).moves id words = Rpm.Free.query .query fun opening ↦
        Rpm.Free.query (.rows (opening.2.map (words.getD opening.1 fun _ ↦ []))) fun _ ↦
          (k (opening.2.map (words.getD opening.1 fun _ ↦ []))).moves id words from rfl,
      Rpm.Free.runTrace_query, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rw [support_map] at hy
    obtain ⟨y1, hy1, rfl⟩ := hy
    rw [Rpm.Free.runTrace_query, mem_support_bind_iff] at hy1
    obtain ⟨z', hz', hy1⟩ := hy1
    rw [support_map] at hy1
    obtain ⟨y2, hy2, rfl⟩ := hy1
    obtain ⟨hheard, hstop⟩ := wEnv_step fuel _ s z hz
    obtain ⟨hheard', hstop'⟩ := wEnv_step fuel _ z.2 z' hz'
    refine ih (z.1.2.map (words.getD z.1.1 fun _ ↦ [])) words z'.2 (fun τ ↦ ?_) (fun h ↦ ?_)
      y2 hy2
    · obtain ⟨m, hm⟩ := hw (⟨.query, z.1⟩ ::
        ⟨.rows (z.1.2.map (words.getD z.1.1 fun _ ↦ [])), ()⟩ :: τ)
      refine ⟨m ++ [.rows (z.1.2.map (words.getD z.1.1 fun _ ↦ []))], ?_⟩
      rw [hheard', hheard, List.append_assoc, List.append_assoc]
      exact hm
    · obtain ⟨h1, h2⟩ := hstop' h
      obtain ⟨h3, h4⟩ := hstop h1
      rw [h2, h4]
      exact hlen h3

end LeanPcs.Zk

end
