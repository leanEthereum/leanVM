module

public import LeanVM.Pcs.Zk.Simulator

/-!
# The words' step, until a bad history

`words_untilBad_proved`: hybrid `H2'` on the distinguisher's words and on the simulator's output
`true` with probabilities within that of `TrimBad` in the run on the distinguisher's words. It is
`Common.Interactive.adaptive_equiv_untilBad` applied to the prover's strategy `iopStrategy`, with
`fixedAnswer_equiv` its hypothesis.

* **The random-oracle run as a monad morphism** (`romRun`): the run of a computation of the game
  from a state of the simulator and of the two random oracles. A record of leaves does nothing
  (`romRun_note`) and the prover's coins are VCVio's (`romRun_liftCoins`).
* **The environment** (`iopEnv`): `driveLazy` in the random-oracle run, on the moves of the IOP
  view, its state the driver's, the simulator's and the oracles'. The script's moves run in the
  game are its IOP view's run in it (`romRun_moves`), and the driver's history is the run's
  transcript (`heard_runTrace`).
* **The opening** (`romRun_lazyProve`): the out-of-domain points and the seed, the coins, the
  strategy in the environment, and the verifier's run (`proveEnd`).
* **The engine** (`untilBad_both`), then the opening (`lazyProve_untilBad`) and the world.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover
open OracleComp OracleSpec
open Rpm.Free (EverBad Trace)
open Common.Interactive (FixedAnswerEquiv)
open scoped ENNReal

/-! ## The random-oracle run as a monad morphism -/

/-- The state of the random-oracle run: the indifferentiability simulator's, and the cache of the
two random oracles. -/
abbrev RomState : Type := RomSim × RomCache

/-- **The random-oracle run of a computation of the Merkle-lazy game**, from a state. -/
noncomputable def romRun {α : Type} (x : OracleComp LSpec α) : StateT RomState ProbComp α :=
  fun s ↦ (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((simulateQ (lazyImpl plainBase) x).run s.1).run s.2

theorem romRun_run {α : Type} (x : OracleComp LSpec α) (s : RomState) :
    (romRun x).run s =
      (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((simulateQ (lazyImpl plainBase) x).run s.1).run s.2 :=
  rfl

theorem romRun_pure {α : Type} (a : α) : romRun (pure a : OracleComp LSpec α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [romRun_run, simulateQ_pure, StateT.run_pure, map_pure]

theorem romRun_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    romRun (x >>= f) = romRun x >>= fun a ↦ romRun (f a) := by
  refine StateT.ext fun s ↦ ?_
  simp only [romRun_run, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]

theorem romRun_map {α β : Type} (f : α → β) (x : OracleComp LSpec α) :
    romRun (f <$> x) = f <$> romRun x := by
  rw [map_eq_bind_pure_comp, romRun_bind, map_eq_bind_pure_comp]
  exact congrArg _ (funext fun a ↦ romRun_pure _)

/-- The Merkle-lazy world is the random-oracle run of the game from the first state. -/
theorem lazyWorld_eq (late : Bool) (pick : Picker) (distinguisher : ZeroKnowledgeDistinguisher) :
    lazyWorld late pick distinguisher =
      (romRun (lazyGame late pick distinguisher)).run'
        (Common.SimState.init Common.KState.zero, ∅) := by
  simp only [lazyWorld, runRom, StateT.run'_eq, romRun_run, StateT.run_map, Functor.map_map]

/-- A record of leaves does nothing in the random-oracle run. -/
theorem romRun_note (leaves : List Bytes) : romRun (lazyOps.note leaves) = pure () := by
  refine StateT.ext fun s ↦ ?_
  simp [romRun_run, lazyOps, lazyImpl, plainBase]

/-- A coin of the game in the random-oracle run. -/
theorem romRun_coin (n : Nat) (s : RomState) :
    (romRun (askL (.coin n))).run s = (·, s) <$> ($[0..n] : ProbComp _) := by
  rw [romRun_run, simulateQ_coin_run, Functor.map_map]

/-- **Coins of the game are VCVio's coins** in the random-oracle run, the state untouched. -/
theorem romRun_liftCoins {α : Type} (c : Rpm.Coins α) (s : RomState) :
    (romRun (lazyOps.lift (Rpm.liftCoins c))).run s = (·, s) <$> c.toProbComp := by
  induction c with
  | pure a => simp [lazyOps, Rpm.liftCoins, romRun_pure]
  | query n k ih =>
    have h : lazyOps.lift (Rpm.liftCoins (.query n k)) =
        askL (.coin n) >>= fun r ↦ lazyOps.lift (Rpm.liftCoins (k r)) := by
      simp [lazyOps, Rpm.liftCoins]
    rw [h, romRun_bind, StateT.run_bind, romRun_coin, bind_map_left, Rpm.Coins.toProbComp_query,
      map_bind]
    exact bind_congr fun r ↦ ih r

/-! ## Values a computation of the game returns -/

/-- **Every value the computation returns in the random-oracle run satisfies `P`**, from every
state. -/
def Returns {α : Type} (x : OracleComp LSpec α) (P : α → Prop) : Prop :=
  ∀ s, ∀ z ∈ support ((romRun x).run s), P z.1

theorem Returns.pure {α : Type} {a : α} {P : α → Prop} (h : P a) :
    Returns (Pure.pure a : OracleComp LSpec α) P := fun s z hz ↦ by
  rw [romRun_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  exact hz ▸ h

theorem Returns.bind {α β : Type} {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {Q : α → Prop} {P : β → Prop} (hx : Returns x Q) (hf : ∀ a, Q a → Returns (f a) P) :
    Returns (x >>= f) P := fun s z hz ↦ by
  rw [romRun_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨r, hr, hz⟩ := hz
  exact hf r.1 (hx s r hr) r.2 z hz

theorem Returns.trivial {α : Type} (x : OracleComp LSpec α) : Returns x fun _ ↦ True :=
  fun _ _ _ ↦ True.intro

theorem Returns.bind_any {α β : Type} {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {P : β → Prop} (hf : ∀ a, Returns (f a) P) : Returns (x >>= f) P :=
  (Returns.trivial x).bind fun a _ ↦ hf a

/-- A list mapped in the game has the length of the list. -/
theorem Returns.mapM_length {α β : Type} (f : α → OracleComp LSpec β) (l : List α) :
    Returns (l.mapM f) fun r ↦ r.length = l.length := by
  induction l with
  | nil =>
    rw [List.mapM_nil]
    exact .pure rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact .bind_any fun b ↦ ih.bind fun bs hbs ↦ .pure (by rw [List.length_cons, hbs,
      List.length_cons])

/-- **The out-of-domain points have `n` coordinates.** -/
theorem oodPointsWith_returns (shape : Shape) (root : Digest256) :
    Returns (oodPointsWith lazyOps.perm shape root) fun points ↦
      points.1.length = shape.n ∧ points.2.length = shape.n := by
  unfold oodPointsWith
  exact (Returns.mapM_length _ _).bind fun first h1 ↦ (Returns.mapM_length _ _).bind
    fun second h2 ↦ .pure ⟨by rw [h1, List.length_range], by rw [h2, List.length_range]⟩

/-! ## The environment of the prover's moves -/

/-- **A computation of the game with a state `D`, in the random-oracle run**: its state `D` with
the run's. -/
noncomputable def flat {D α : Type} (x : StateT D (OracleComp LSpec) α) :
    StateT (D × RomState) ProbComp α :=
  fun s ↦ (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> (romRun (x.run s.1)).run s.2

theorem flat_run {D α : Type} (x : StateT D (OracleComp LSpec) α) (s : D × RomState) :
    (flat x).run s = (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> (romRun (x.run s.1)).run s.2 :=
  rfl

theorem flat_pure {D α : Type} (a : α) :
    flat (pure a : StateT D (OracleComp LSpec) α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [flat_run, StateT.run_pure, romRun_pure, map_pure]

theorem flat_bind {D α β : Type} (x : StateT D (OracleComp LSpec) α)
    (f : α → StateT D (OracleComp LSpec) β) : flat (x >>= f) = flat x >>= fun a ↦ flat (f a) := by
  refine StateT.ext fun s ↦ ?_
  simp only [flat_run, StateT.run_bind, romRun_bind, map_bind, bind_map_left]

/-- **Moves interpreted in the game, then run in the random-oracle model**, are the moves
interpreted in the environment that runs each move there. -/
theorem romRun_interp {Q D α : Type} {A : Q → Type}
    (answer : (q : Q) → StateT D (OracleComp LSpec) (A q)) (c : Rpm.Free Q A α) (d : D)
    (s : RomState) :
    (romRun ((c.interp answer).run d)).run s =
      (fun r ↦ ((r.1, r.2.1), r.2.2)) <$> (c.interp fun q ↦ flat (answer q)).run (d, s) := by
  rw [← Rpm.Free.map_interp answer (fun x ↦ flat x) flat_pure flat_bind c, flat_run,
    Functor.map_map]
  exact (id_map _).symm

section Env

variable (fuel : Nat) (fallback : History → Nat × List Nat) {A : Type}

/-- **The environment of the prover's moves in the IOP view**: `driveLazy` in the random-oracle
run. Its state is the driver's, the indifferentiability simulator's and the cache of the two
random oracles. A commitment shows nothing: the record of the matrix's leaves does nothing in this
run. -/
noncomputable def iopEnv : (q : Move Unit) → StateT (LazyDriver A × RomState) ProbComp q.Answer
  | .send x => flat (driveLazy lazyOps fuel fallback (.send x))
  | .sample => flat (driveLazy lazyOps fuel fallback .sample)
  | .grind => flat (driveLazy lazyOps fuel fallback .grind)
  | .commit _ => flat (driveLazy lazyOps fuel fallback (.commit fun _ ↦ []))
  | .query => flat (driveLazy lazyOps fuel fallback .query)
  | .rows opened => flat (driveLazy lazyOps fuel fallback (.rows opened))

/-- The Merkle-lazy environment reads no committed matrix in the random-oracle run. -/
theorem romRun_driveLazy_commit (word word' : Word) (d : LazyDriver A) :
    romRun ((driveLazy lazyOps fuel fallback (.commit word)).run d) =
      romRun ((driveLazy lazyOps fuel fallback (.commit word')).run d) := by
  obtain ⟨program, sponge, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  cases stopped <;> cases awaiting <;> cases program <;> rfl

/-- **The Merkle-lazy environment, in the random-oracle run, is that of the IOP view**, a
committed matrix not shown. -/
theorem flat_driveLazy :
    (fun q : Move Word ↦ flat (driveLazy (A := A) lazyOps fuel fallback q)) =
      Move.comap (fun _ ↦ ()) (iopEnv fuel fallback) := by
  funext q
  cases q with
  | commit word =>
    refine StateT.ext fun s ↦ ?_
    exact congrArg (fun x ↦ (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> x.run s.2)
      (romRun_driveLazy_commit fuel fallback word (fun _ ↦ []) s.1)
  | _ => rfl

/-- **A script's moves in the Merkle-lazy environment, in the random-oracle run, are its IOP
view's in `iopEnv`.** -/
theorem romRun_moves {α : Type} (S : Script α) (words : List Word) (d : LazyDriver A)
    (s : RomState) :
    (romRun (((S.moves id words).interp (driveLazy lazyOps fuel fallback)).run d)).run s =
      (fun r ↦ ((r.1, r.2.1), r.2.2)) <$>
        ((S.toIop words).interp (iopEnv fuel fallback)).run (d, s) := by
  rw [romRun_interp, flat_driveLazy, interp_moves_comap, Script.toIop]

/-- A move of the environment appends itself, with its answer, to the driver's history. -/
theorem iopEnv_heard (q : Move Unit) (s : LazyDriver A × RomState) :
    ∀ z ∈ support ((iopEnv fuel fallback q).run s), z.2.1.heard = s.1.heard ++ [⟨q, z.1⟩] := by
  have key : ∀ {q' : Move Word} (x : StateT (LazyDriver A) (OracleComp LSpec) q'.Answer)
      (P : q'.Answer × LazyDriver A → Prop), Returns (x.run s.1) P →
      ∀ z ∈ support ((flat x).run s), P (z.1, z.2.1) := by
    intro q' x P hx z hz
    rw [flat_run, support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact hx s.2 r hr
  cases q with
  | send x =>
    refine key (q' := .send x) _ (fun z ↦ z.2.heard = s.1.heard ++ [⟨.send x, z.1⟩]) ?_
    simp only [driveLazy, StateT.run]
    split
    · exact .bind_any fun _ ↦ .pure rfl
    · exact .pure rfl
  | sample =>
    refine key (q' := .sample) _ (fun z ↦ z.2.heard = s.1.heard ++ [⟨.sample, z.1⟩]) ?_
    simp only [driveLazy, StateT.run]
    split
    · exact .bind_any fun _ ↦ .pure rfl
    · exact .pure rfl
  | grind =>
    refine key (q' := .grind) _ (fun z ↦ z.2.heard = s.1.heard ++ [⟨.grind, z.1⟩]) ?_
    simp only [driveLazy, StateT.run]
    split
    · refine .bind_any fun r ↦ ?_
      split
      · exact .pure rfl
      · exact .bind_any fun _ ↦ .pure rfl
    · exact .pure rfl
  | commit shown =>
    refine key (q' := .commit fun _ ↦ []) _
      (fun z ↦ z.2.heard = s.1.heard ++ [⟨.commit (), z.1⟩]) ?_
    simp only [driveLazy, StateT.run]
    split
    · exact .bind_any fun _ ↦ .bind_any fun _ ↦ .bind_any fun _ ↦ .bind_any fun _ ↦ .pure rfl
    · exact .pure rfl
  | query =>
    refine key (q' := .query) _ (fun z ↦ z.2.heard = s.1.heard ++ [⟨.query, z.1⟩]) ?_
    simp only [driveLazy, StateT.run]
    split
    · split <;> exact .pure rfl
    · exact .pure rfl
  | rows opened =>
    refine key (q' := .rows opened) _
      (fun z ↦ z.2.heard = s.1.heard ++ [⟨.rows opened, z.1⟩]) ?_
    simp only [driveLazy, StateT.run]
    split
    · split
      · exact .pure rfl
      · exact .bind_any fun _ ↦ .pure rfl
    · exact .pure rfl

/-- **The driver's history is the run's transcript**: after a run of moves in the environment,
the history is the one before with the transcript of the run. -/
theorem heard_runTrace {α : Type} (c : Rpm.Free (Move Unit) Move.Answer α)
    (s : LazyDriver A × RomState) :
    ∀ y ∈ support (c.runTrace (iopEnv fuel fallback) s),
      (Trace.finalState s y.1).1.heard = s.1.heard ++ Trace.transcript y.1 := by
  induction c generalizing s with
  | pure a =>
    intro y hy
    rw [Rpm.Free.runTrace_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact (List.append_nil _).symm
  | query q k ih =>
    intro y hy
    rw [Rpm.Free.runTrace_query, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rw [support_map] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    rw [Trace.finalState_cons, ih z.1 z.2 y' hy', iopEnv_heard fuel fallback q s z hz,
      Trace.transcript_cons, List.append_assoc, List.singleton_append]

end Env

end LeanPcs.Zk

end
