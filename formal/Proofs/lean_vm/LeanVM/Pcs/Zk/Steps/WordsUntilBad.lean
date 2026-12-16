module

public import LeanVM.Pcs.Zk.Simulator
public import LeanVM.Pcs.Zk.Steps.FixedAnswer

/-!
# The words' step, until a bad history

`words_untilBad`: hybrid `H2'` on the distinguisher's words and on the simulator's output
`true` with probabilities within that of `TrimBad` in the run on the distinguisher's words. It is
`Common.Interactive.adaptive_equiv_untilBad` applied to the prover's strategy `iopStrategy`, with
`fixedAnswer_equiv` its hypothesis (`WordsEquiv`, which `words_untilBad_of` takes).

* **The random-oracle run as a monad morphism** (`romRun`): the run of a computation of the game
  from a state of the simulator and of the two random oracles. A record of leaves does nothing
  (`romRun_note`) and the prover's coins are VCVio's (`romRun_liftCoins`).
* **The environment** (`iopEnv`): `driveLazy` in the random-oracle run, on the moves of the IOP
  view, its state the driver's, the simulator's and the oracles'. The script's moves run in the
  game are its IOP view's run in it (`romRun_moves`), and the driver's history is the run's
  transcript (`heard_runTrace`).
* **The opening** (`romRun_lazyProve`): the out-of-domain points and the seed, the coins, the
  strategy in the environment, and the verifier's run (`proveEnd`).
* **Agreement until bad** (`UntilBad`): two computations, followed by any other, give every event
  probabilities within that of a bad event of the first. It goes through a common draw before
  (`UntilBad.bind`) and a common continuation after (`UntilBad.bind_right`), and the engine gives
  it for two strategies in one environment (`untilBad_engine`).
* **The step**: the two openings agree until bad (`openRun_untilBad`). The out-of-domain points
  and the seed are a common draw. If the words take the commitment's values at the points, the two
  words have one leakage (`leakage_fakeWords`) and the engine applies; otherwise the bad event
  holds. Then the two worlds (`lazyWorld_untilBad`): the opening between the distinguisher's
  phases.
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

/-- The run from a state, unfolded. -/
theorem romRun_run {α : Type} (x : OracleComp LSpec α) (s : RomState) :
    (romRun x).run s =
      (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((simulateQ (lazyImpl plainBase) x).run s.1).run s.2 :=
  rfl

/-- The run of a value. -/
theorem romRun_pure {α : Type} (a : α) : romRun (pure a : OracleComp LSpec α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [romRun_run, simulateQ_pure, StateT.run_pure, map_pure]

/-- The run of a sequence is the sequence of the runs. -/
theorem romRun_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    romRun (x >>= f) = romRun x >>= fun a ↦ romRun (f a) := by
  refine StateT.ext fun s ↦ ?_
  simp only [romRun_run, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]

/-- The run of a mapped computation. -/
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

/-- A value that satisfies `P`. -/
theorem Returns.pure {α : Type} {a : α} {P : α → Prop} (h : P a) :
    Returns (Pure.pure a : OracleComp LSpec α) P := fun s z hz ↦ by
  rw [romRun_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  exact hz ▸ h

/-- A sequence returns values satisfying `P` if its second part does, after each value of the
first. -/
theorem Returns.bind {α β : Type} {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {Q : α → Prop} {P : β → Prop} (hx : Returns x Q) (hf : ∀ a, Q a → Returns (f a) P) :
    Returns (x >>= f) P := fun s z hz ↦ by
  rw [romRun_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨r, hr, hz⟩ := hz
  exact hf r.1 (hx s r hr) r.2 z hz

/-- Every value satisfies `True`. -/
theorem Returns.trivial {α : Type} (x : OracleComp LSpec α) : Returns x fun _ ↦ True :=
  fun _ _ _ ↦ True.intro

/-- A sequence returns values satisfying `P` if its second part does, after any value. -/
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

/-- The run from a state, unfolded. -/
theorem flat_run {D α : Type} (x : StateT D (OracleComp LSpec) α) (s : D × RomState) :
    (flat x).run s = (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> (romRun (x.run s.1)).run s.2 :=
  rfl

/-- The run of a value. -/
theorem flat_pure {D α : Type} (a : α) :
    flat (pure a : StateT D (OracleComp LSpec) α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [flat_run, StateT.run_pure, romRun_pure, map_pure]

/-- The run of a sequence is the sequence of the runs. -/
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

/-! ## Two runs within a bad event of the first -/

/-- **Two computations agree until `bad`**: followed by any computation, they give every event
probabilities within the probability of `bad` in the first, both ways. -/
def UntilBad {γ : Type} (x x' : ProbComp γ) (bad : γ → Prop) : Prop :=
  ∀ (β : Type) (post : γ → ProbComp β) (p : β → Prop),
    Pr{let b ← x >>= post}[p b] ≤ Pr{let b ← x' >>= post}[p b] + Pr{let r ← x}[bad r] ∧
      Pr{let b ← x' >>= post}[p b] ≤ Pr{let b ← x >>= post}[p b] + Pr{let r ← x}[bad r]

/-- A computation agrees with itself. -/
theorem UntilBad.refl {γ : Type} (x : ProbComp γ) (bad : γ → Prop) : UntilBad x x bad :=
  fun _ _ _ ↦ ⟨le_self_add, le_self_add⟩

/-- Computations agree until an event that the first always meets. -/
theorem UntilBad.of_bad {γ : Type} {x : ProbComp γ} (x' : ProbComp γ) {bad : γ → Prop}
    (h : ∀ r ∈ support x, bad r) : UntilBad x x' bad := fun β post p ↦ by
  rw [prEvent_eq_one_of_forall_mem_support x bad h]
  exact ⟨(prEvent_le_one _).trans le_add_self, (prEvent_le_one _).trans le_add_self⟩

/-- Agreement until bad after a common draw, from agreement after each of its values. -/
theorem UntilBad.bind {α γ : Type} (mx : ProbComp α) {f g : α → ProbComp γ} {bad : γ → Prop}
    (h : ∀ a ∈ support mx, UntilBad (f a) (g a) bad) : UntilBad (mx >>= f) (mx >>= g) bad := by
  intro β post p
  simp only [bind_assoc]
  exact ⟨prEvent_bind_le_add_of_forall_le_of_support mx _ _ _ p p bad
      fun a ha ↦ (h a ha β post p).1,
    prEvent_bind_le_add_of_forall_le_of_support mx _ _ _ p p bad fun a ha ↦ (h a ha β post p).2⟩

/-- Agreement until bad before a common continuation that keeps the bad event. -/
theorem UntilBad.bind_right {γ δ : Type} {x x' : ProbComp γ} {bad : γ → Prop}
    (h : UntilBad x x' bad) (k : γ → ProbComp δ) {bad' : δ → Prop}
    (hk : ∀ r ∈ support x, bad r → ∀ y ∈ support (k r), bad' y) :
    UntilBad (x >>= k) (x' >>= k) bad' := by
  intro β post p
  have hb : Pr{let r ← x}[bad r] ≤ Pr{let y ← x >>= k}[bad' y] :=
    prEvent_le_prEvent_bind_of_support x k bad bad' fun r hr hbad ↦
      prEvent_eq_one_of_forall_mem_support _ _ (hk r hr hbad)
  obtain ⟨h1, h2⟩ := h β (fun r ↦ k r >>= post) p
  rw [bind_assoc, bind_assoc]
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

/-- **Adaptive lifting until bad, both ways** (`Common.Interactive.adaptive_equiv_untilBad`).
Strategies whose cuts at the first bad history are fixed-answer equivalent, run in an environment
whose state holds the transcript of the run (`heardOf`), agree until the transcript turns bad. -/
theorem untilBad_engine {Ω Q σ : Type} {A : Q → Type} (μ : ProbComp Ω)
    (P P' : Ω → Rpm.Free Q A Unit) (bad : Rpm.Free.Transcript Q A → Prop)
    (h : FixedAnswerEquiv μ (fun ρ ↦ (P ρ).trim bad) μ (fun ρ ↦ (P' ρ).trim bad))
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) (heardOf : σ → Rpm.Free.Transcript Q A)
    (hheard : ∀ c : Rpm.Free Q A Unit, ∀ y ∈ support (c.runTrace env s),
      heardOf (Trace.finalState s y.1) = Trace.transcript y.1) :
    UntilBad (μ >>= fun ρ ↦ ((P ρ).interp env).run s) (μ >>= fun ρ ↦ ((P' ρ).interp env).run s)
      fun z ↦ EverBad bad (heardOf z.2) := by
  intro β post p
  have hbad : Pr{let ρ ← μ; let y ← (P ρ).runTrace env s}[EverBad bad (Trace.transcript y.1)] =
      Pr{let z ← μ >>= fun ρ ↦ ((P ρ).interp env).run s}[EverBad bad (heardOf z.2)] := by
    simp only [Rpm.Free.interp_run_eq_map_runTrace, map_bind, Functor.map_map]
    exact prEvent_bind_congr_of_support μ _ _ fun ρ _ ↦
      prEvent_congr_of_support _ _ _ fun y hy ↦ by rw [hheard (P ρ) y hy]
  have h1 := Common.Interactive.adaptive_equiv_untilBad bad h env s post p
  have h2 := Common.Interactive.adaptive_equiv_untilBad bad h.symm env s post p
  rw [← Common.Interactive.prEvent_everBad_eq bad h env s, hbad] at h1
  rw [hbad] at h2
  simp only [bind_assoc, map_bind] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-! ## The opening in the random-oracle run -/

/-- The run of a mapped computation, from a state. -/
theorem romRun_run_map {α β : Type} (f : α → β) (x : OracleComp LSpec α) (s : RomState) :
    (romRun (f <$> x)).run s = (fun r ↦ (f r.1, r.2)) <$> (romRun x).run s := by
  rw [romRun_map, StateT.run_map]

/-- The driver's first state in an opening: the verifier's program on the three claims, the
sponge on the seed, the lazy tree of level `0`, no byte and no move. -/
def startDriver (shape : Shape) (levels : List Level) (first : Level) (commitment : Commitment)
    (claim : PcsClaim shape.n) (firstLevels : Array (Array Digest256))
    (oodPoints : List E × List E) (seed : KeccakState) : LazyDriver (List (List E)) :=
  ⟨verifyWhir levels (inputClaims commitment claim oodPoints), ⟨seed, [], none⟩,
    [(⟨first.logDomain, fun _ ↦ [], firstLevels⟩, shape.lanes)], [], [], [], false, false, false⟩

/-- **The end of a Merkle-lazy opening**: the verifier's program run on the proof of the driver's
last state; the proof if it ends with a nonzero pad weight at every code switch. -/
def proveEnd (shape : Shape) (levels : List Level) (first : Level) (commitment : Commitment)
    (claim : PcsClaim shape.n) (oodPoints : List E × List E) (seed : KeccakState)
    (driver : LazyDriver (List (List E))) : OracleComp LSpec (Option Proof) :=
  match driver.proof with
  | none => pure none
  | some proof => do
    match ← pcsRunWithHash lazyOps.hash lazyOps.perm
        (verifyWhir levels (inputClaims commitment claim oodPoints))
        ⟨⟨seed, [], none⟩, proof, [(commitment.root, first.logDomain, shape.lanes, shape.lanes)],
          {}⟩ with
    | some (betas, _) => pure (if betas.all (·.any (· ≠ 0)) then some proof else none)
    | none => pure none

/-- **The Merkle-lazy opening in the random-oracle run**, the coins drawn in it: the out-of-domain
points and the seed, the prover's coins, its strategy (`iopStrategy`) in the environment `iopEnv`
from the first state, and the verifier's run (`proveEnd`). -/
theorem romRun_lazyProve (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (firstLevels : Array (Array Digest256)) (usedWords : List E × List E → Vector K (2 ^ shape.n))
    {first : Level} {rest : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some (first :: rest)) (s : RomState) :
    (romRun (lazyProve lazyOps shape commitment claim firstLevels none usedWords)).run s =
      (romRun (oodPointsWith lazyOps.perm shape commitment.root)).run s >>= fun o ↦
        (romRun (claimSeedWith lazyOps.perm shape commitment claim)).run o.2 >>= fun sd ↦
          ((proverCoins shape).toProbComp >>= fun coins ↦
            ((iopStrategy shape (first :: rest) first commitment claim o.1 (usedWords o.1)
              coins).interp (iopEnv proverFuel (expectedOpening (first :: rest)))).run
              (startDriver shape (first :: rest) first commitment claim firstLevels o.1 sd.1,
                sd.2)) >>= fun z ↦
            (fun r ↦ ((r.1, (⟨o.1, z.2.1.heard⟩ : ProveView)), r.2)) <$>
              (romRun (proveEnd shape (first :: rest) first commitment claim o.1 sd.1
                z.2.1)).run z.2.2 := by
  unfold lazyProve
  simp only [Option.mapM_none, pure_bind, hlevels, romRun_bind, StateT.run_bind, bind_assoc]
  refine bind_congr fun o ↦ bind_congr fun sd ↦ ?_
  simp only [romRun_liftCoins, bind_map_left, romRun_note, StateT.run_pure, pure_bind,
    romRun_moves]
  refine bind_congr fun coins ↦ bind_congr fun z ↦ ?_
  refine Eq.trans ?_
    (romRun_run_map (fun proof ↦ (proof, (⟨o.1, z.2.1.heard⟩ : ProveView))) _ _)
  refine congrArg (fun x ↦ (romRun x).run z.2.2) ?_
  unfold proveEnd
  rcases z.2.1.proof with _ | proof
  · exact (map_pure _ _).symm
  · rw [map_bind]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | ⟨betas, _⟩ <;> exact (map_pure _ _).symm

/-! ## The words' step -/

/-- **The hypothesis of the words' step**: the statement of `fixedAnswer_equiv`. -/
def WordsEquiv : Prop :=
  ∀ {shape : Shape}, shape.Valid → ∀ {first : Level} {rest : List Level},
    ladder shape.n shape.logInvRate = some (first :: rest) →
    ∀ (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E),
      oodPoints.1.length = shape.n ∧ oodPoints.2.length = shape.n →
      ∀ words words' : Vector K (2 ^ shape.n),
        leakage shape claim.point oodPoints words = leakage shape claim.point oodPoints words' →
        FixedAnswerEquiv (proverCoins shape).toProbComp
          (fun coins ↦ (iopStrategy shape (first :: rest) first commitment claim oodPoints words
            coins).trim (BadHistory (first :: rest)))
          (proverCoins shape).toProbComp
          (fun coins ↦ (iopStrategy shape (first :: rest) first commitment claim oodPoints words'
            coins).trim (BadHistory (first :: rest)))

/-- **The Merkle-lazy opening on the words `pick` gives**, the coins drawn in it, in the
random-oracle run from a state. -/
noncomputable def openRun (pick : Picker) (shape : Shape) (words : Vector K (2 ^ shape.n))
    (commitment : Commitment) (claim : PcsClaim shape.n) (firstLevels : Array (Array Digest256))
    (s : RomState) : ProbComp ((Option Proof × ProveView) × RomState) :=
  (romRun (lazyProve lazyOps shape commitment claim firstLevels none
    (pick shape words commitment claim))).run s

/-- **The bad event of the words' step on the view of an opening**: the words do not take the
commitment's values at the recomputed out-of-domain points, or the history of the prover's moves
turns bad. -/
def ViewBad (shape : Shape) (words : Vector K (2 ^ shape.n)) (commitment : Commitment)
    (view : ProveView) : Prop :=
  decide ((multilinearEval (words.toList.map ofK) view.oodPoints.1,
      multilinearEval (words.toList.map ofK) view.oodPoints.2) = commitment.oodValues) = false ∨
    EverBad (BadHistory ((ladder shape.n shape.logInvRate).getD [])) view.heard

/-- **The openings on the distinguisher's words and on the simulator's agree until bad**, at a
valid shape and a claim of the words' value. -/
theorem openRun_untilBad (hequiv : WordsEquiv) {shape : Shape} (hvalid : shape.Valid)
    (words : Vector K (2 ^ shape.n)) (commitment : Commitment) (claim : PcsClaim shape.n)
    (hvalue : claim.value = multilinearEval (words.toList.map ofK) claim.point.toList)
    (firstLevels : Array (Array Digest256)) (s : RomState) :
    UntilBad (openRun realPick shape words commitment claim firstLevels s)
      (openRun fakePick shape words commitment claim firstLevels s)
      fun r ↦ ViewBad shape words commitment r.1.2 := by
  rcases hlevels : ladder shape.n shape.logInvRate with _ | _ | ⟨first, rest⟩
  -- Without levels the opening reads no words.
  iterate 2
    rw [show openRun fakePick shape words commitment claim firstLevels s =
      openRun realPick shape words commitment claim firstLevels s by
        simp only [openRun, lazyProve, hlevels]]
    exact .refl _ _
  -- The out-of-domain points and the seed are a common draw.
  · rw [openRun, openRun, romRun_lazyProve _ _ _ _ _ hlevels, romRun_lazyProve _ _ _ _ _ hlevels]
    refine .bind _ fun o ho ↦ .bind _ fun sd _ ↦ ?_
    have hood := oodPointsWith_returns shape commitment.root s o ho
    have hview : ∀ (z : Unit × LazyDriver (List (List E)) × RomState)
        (y : (Option Proof × ProveView) × RomState),
        y ∈ support ((fun r ↦ ((r.1, (⟨o.1, z.2.1.heard⟩ : ProveView)), r.2)) <$>
          (romRun (proveEnd shape (first :: rest) first commitment claim o.1 sd.1
            z.2.1)).run z.2.2) → y.1.2 = ⟨o.1, z.2.1.heard⟩ := by
      intro z y hy
      rw [support_map] at hy
      obtain ⟨r, _, rfl⟩ := hy
      rfl
    by_cases hcons : (multilinearEval (words.toList.map ofK) o.1.1,
        multilinearEval (words.toList.map ofK) o.1.2) = commitment.oodValues
    -- The words take the commitment's values: one leakage, and the engine applies.
    · have hleak : leakage shape claim.point o.1 words = (claim.value, commitment.oodValues) := by
        rw [← hcons, hvalue]
        rfl
      have hfake : leakage shape claim.point o.1 (realPick shape words commitment claim o.1) =
          leakage shape claim.point o.1 (fakePick shape words commitment claim o.1) := by
        rw [fakePick, ← hleak]
        exact (leakage_fakeWords shape claim.point o.1 words).symm
      refine (untilBad_engine _ _ _ _
        (hequiv hvalid hlevels commitment claim o.1 hood _ _ hfake) _ _ (fun st ↦ st.1.heard)
        fun c y hy ↦ ?_).bind_right _ fun z _ hbad y hy ↦ ?_
      · rw [heard_runTrace _ _ c _ y hy]
        rfl
      · rw [hview z y hy]
        refine .inr ?_
        rw [hlevels]
        exact hbad
    -- They do not: the bad event holds.
    · refine .of_bad _ fun y hy ↦ ?_
      rw [mem_support_bind_iff] at hy
      obtain ⟨z, _, hy⟩ := hy
      rw [hview z y hy]
      exact .inl (decide_eq_false hcons)

/-- **The Merkle-lazy worlds on the distinguisher's words and on the simulator's agree until
`TrimBad`.** -/
theorem lazyWorld_untilBad (hequiv : WordsEquiv) (distinguisher : ZeroKnowledgeDistinguisher) :
    UntilBad (lazyWorld true realPick distinguisher) (lazyWorld true fakePick distinguisher)
      fun r ↦ TrimBad r.2 := by
  simp only [lazyWorld_eq, StateT.run'_eq, lazyGame, lazyWorldWith, romRun_bind, StateT.run_bind,
    map_bind]
  refine .bind _ fun c _ ↦ ?_
  by_cases hvalid : c.1.shape.Valid
  · simp only [hvalid, ↓reduceIte, romRun_bind, romRun_pure, StateT.run_bind, StateT.run_pure,
      pure_bind, map_bind, map_pure]
    refine .bind _ fun fl _ ↦ .bind _ fun o _ ↦ .bind _ fun pd _ ↦ ?_
    refine (openRun_untilBad hequiv hvalid c.1.words
      ⟨firstRoot c.1.shape fl.1, (multilinearEval (c.1.words.toList.map ofK) o.1.1,
        multilinearEval (c.1.words.toList.map ofK) o.1.2)⟩
      ⟨pd.1.1, multilinearEval (c.1.words.toList.map ofK) pd.1.1.toList⟩ rfl fl.1
      pd.2).bind_right _ fun a _ hbad y hy ↦ ?_
    rw [mem_support_bind_iff] at hy
    obtain ⟨b, _, hy⟩ := hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hbad
  · simp only [hvalid, ↓reduceIte, romRun_pure, StateT.run_pure, map_pure]
    exact .refl _ _

/-- **`H2'` on the distinguisher's words and on the simulator's agree until a bad event**, from
the fixed-answer equivalence of the prover's strategies cut at the first bad history. -/
theorem words_untilBad_of (hequiv : WordsEquiv) (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← hybrid2' realPick distinguisher}[b = true] ≤
        Pr{let b ← hybrid2' fakePick distinguisher}[b = true] +
          Pr{let r ← lazyWorld true realPick distinguisher}[TrimBad r.2] ∧
      Pr{let b ← hybrid2' fakePick distinguisher}[b = true] ≤
        Pr{let b ← hybrid2' realPick distinguisher}[b = true] +
          Pr{let r ← lazyWorld true realPick distinguisher}[TrimBad r.2] := by
  have h := lazyWorld_untilBad hequiv distinguisher Bool (fun r ↦ pure r.1) (· = true)
  simpa only [hybrid2', bind_pure_comp] using h

/-- **`H2'` on the distinguisher's words and on the simulator's agree until a bad event**: the two
output `true` with probabilities within that of `TrimBad` in the run on the distinguisher's words,
both ways. -/
theorem words_untilBad (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← hybrid2' realPick distinguisher}[b = true] ≤
        Pr{let b ← hybrid2' fakePick distinguisher}[b = true] +
          Pr{let r ← lazyWorld true realPick distinguisher}[TrimBad r.2] ∧
      Pr{let b ← hybrid2' fakePick distinguisher}[b = true] ≤
        Pr{let b ← hybrid2' realPick distinguisher}[b = true] +
          Pr{let r ← lazyWorld true realPick distinguisher}[TrimBad r.2] :=
  words_untilBad_of
    (fun hvalid _ _ hlevels commitment claim oodPoints hood words words' hleak ↦
      fixedAnswer_equiv hvalid hlevels commitment claim oodPoints hood words words' hleak)
    distinguisher

end LeanPcs.Zk

end
