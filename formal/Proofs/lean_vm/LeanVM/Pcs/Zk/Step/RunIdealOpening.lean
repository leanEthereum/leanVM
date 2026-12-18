module

public import LeanVM.Pcs.Zk.Step.RunIdealSteps
public import LeanVM.Pcs.Zk.Step.HashedLe
public import LeanVM.Pcs.Complete.Moves

/-!
# The opening from a fresh start

`opening_step_proved`, step S5 of the run against the ideal opening (`RunIdealSteps.lean`'s
`opening_step`), from three steps stated here:

| step | statement | what it says |
| --- | --- | --- |
| S5a | `opening_run_le` | the run in the environment is the driver's run in the oracles |
| S5b | `opening_le_idealDriver` | the driver's run against the ideal driver's |
| S5c | `idealDriver_coins_le` | the ideal driver's challenges of level `0` are the ideal ones |

**The ideal driver** (`driveIdeal`) answers the script's moves as `driveLazy` does, with no
oracle: a challenge is a uniform draw, a proof of work always finds a nonce and draws the
challenge it leaves, a commitment keeps the height of its tree, and an opening is at the
program's positions.

S5b is the opening's case of a comparison of the two drivers on any script, `DriverLeIdeal`,
stated here as a proposition: from a sponge whose next duplex inputs are new and answered by `F`
(`SpFresh`), every answer of the driver is a fresh uniform state, so the histories of the two
runs have one law, but for a failed proof of work and the coincidences of capacities
(`hybridErr`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (prodRound)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The sponge's next inputs -/

/-- **Every input of `π` with the last nine lanes of a state is new and answered by `F`.** -/
def FreshAll (s : RomSim) (c : RomCache) (state : KeccakState) : Prop :=
  ∀ x : Common.SState,
    (∀ i, 16 ≤ i → i < 25 → Keccak.lane (SState.ofRpm x) i = Keccak.lane state i) → FreshF s c x

/-- **The next duplex inputs of a sponge are new and answered by `F`**: all inputs with the last
nine lanes of its state if no scalar waits, and those that hold the first waiting scalar
otherwise, which every later duplex input does. -/
def SpFresh (s : RomSim) (c : RomCache) (sp : Sponge) : Prop :=
  match sp.pending with
  | [] => FreshAll s c sp.state
  | (x, _) :: _ => FreshStartAt s c sp.state x

/-! ## The ideal driver -/

/-- **The ideal environment of a script's moves**, as `driveLazy` with no oracle, on the same
state, of which it reads the program, the flags, the history, the heights of the trees and the
challenge that a proof of work left. A challenge is a uniform draw, or the challenge that the
last proof of work left; a proof of work always passes and leaves a uniform challenge; a
commitment keeps the height of its tree; a query names the program's positions. -/
noncomputable def driveIdeal (fallback : History → Nat × List Nat) {A : Type} :
    (q : Move Word) → StateT (LazyDriver A) ProbComp q.Answer
  | .send x => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .read k =>
      pure ((), LazyDriver.hear { d with program := k x } (.send x) ())
    | _, _, _ => pure ((), d.stop.hear (.send x) ())
  | .sample => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .sample k => match d.sponge.ground with
      | some c => pure (c, LazyDriver.hear
          { d with program := k c, sponge := { d.sponge with ground := none } } .sample c)
      | none => do
        let c ← $ᵗ E
        pure (c, LazyDriver.hear { d with program := k c } .sample c)
    | _, _, _ => pure ((1 : E), d.stop.hear .sample (1 : E))
  | .grind => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .grind _ k => do
      let c ← $ᵗ E
      pure ((), LazyDriver.hear
        { d with program := k, sponge := { d.sponge with ground := some c } } .grind ())
    | _, _, _ => pure ((), d.stop.hear .grind ())
  | .commit word => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .commit height _ row k =>
      pure ((), LazyDriver.hear
        { d with program := k, trees := d.trees ++ [(⟨height, word, #[]⟩, row)] } (.commit word) ())
    | _, _, _ => pure ((), d.stop.hear (.commit word) ())
  | .query => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .query i ps _ => match d.trees[i]? with
      | none => pure (fallback d.heard, d.stop.hear .query (fallback d.heard))
      | some (tree, _) =>
        pure ((i, ps.map (· % 2 ^ tree.height)),
          LazyDriver.hear { d with awaiting := true } .query (i, ps.map (· % 2 ^ tree.height)))
    | _, _, _ => pure (fallback d.heard, d.stop.hear .query (fallback d.heard))
  | .rows opened => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, true, .query i _ k => match d.trees[i]? with
      | none => pure ((), d.stop.hear (.rows opened) ())
      | some _ => pure ((), LazyDriver.hear
          { d with program := k opened, awaiting := false } (.rows opened) ())
    | _, _, _ => pure ((), d.stop.hear (.rows opened) ())

/-- **Two states of the driver agree on what the ideal driver reads**: the program, the flags
of an awaited opening and of a stop, the history, the challenge that a proof of work left, and
the heights of the trees. -/
def Agree {A : Type} (d d' : LazyDriver A) : Prop :=
  d.program = d'.program ∧ d.awaiting = d'.awaiting ∧ d.stopped = d'.stopped ∧
    d.heard = d'.heard ∧ d.sponge.ground = d'.sponge.ground ∧
    d.trees.map (·.1.height) = d'.trees.map (·.1.height)

/-- **The error of the comparison of the two drivers**, from states of size `N`, for a driver
within a budget of `b` calls: the answer to a new input has the capacity of one of the at most
`N + b` edges, answers of `F` or rooted states, `(3 N + 3 b + 4) / 2^512` a call; and a search of
`proverFuel` nonces for a proof of work of at most 17 bits finds none, `1 / 2^320` a search. -/
noncomputable def hybridErr (N b : Nat) : ℝ :=
  (b : ℝ) * (3 * N + 3 * b + 4) / 2 ^ 512 + (b : ℝ) / 2 ^ 320

/-- **The driver against the ideal driver, on any script.** From states of the oracles of size
`N` at which the next duplex inputs of the driver's sponge are new and answered by `F`
(`SpFresh`), for a driver that has not failed, whose program's proofs of work are of at most
`Whir.queryGrindingBits` bits and which is within a budget of `b` calls (`DriverOk`), and a
state that agrees with the driver's for the ideal driver (`Agree`): an event of the history of
the script's moves, or a failed proof of work, is at most as likely in the driver's run in the
oracles as the event in the ideal driver's run, plus `hybridErr N b`.

Its proof, by induction on the script with the driver's state, the oracles' states and the
budget, a move at a time (`driveLazy_send`, `driveLazy_sample`, `driveLazy_grind`,
`driveLazy_commit`, `driveLazy_query_some`, `driveLazy_rows`, `driveLazy_stopped`):

* A duplex call at an input that is `FreshF` is answered by a uniform state (`simStep_fresh`,
  `FreshF.freshAt`), `F`'s. After it every input with the last nine lanes of the answer is
  `FreshF` (`FreshAll`), unless one of the at most `N + b` edges or answers of `F` has those
  lanes, or the answer is not rooted and an older rooted state has its capacity
  (`prEvent_cap_eq`); where the answer is rooted, it is the first rooted state of its capacity,
  and an input that keeps its last rate lane pads no message, the last byte of the block being
  zero (`Common.shakePadBytes`), so `simKey` is `F`'s (`simKey_of_unpad_none`).
* Calls of `H` and programmed points keep `FreshF`. A scalar absorbed with none waiting turns
  `FreshAll` into `FreshStartAt` at it, and later scalars keep it.
* A challenge: `challengeOf` of a uniform state is uniform on `E` (`Rom.sum_challengeOf_div`),
  as the ideal driver's draw.
* A proof of work (`findNonceM`, `searchM`): the inputs of the nonces are distinct and `FreshF`,
  and stay so after a try unless its answer has their capacity; a try passes with probability
  `2^-bits`, lane `3` of a uniform state (`Rom.avg_missProb_eq`); the challenge of the passing
  answer is uniform given lane `3`, as the ideal driver's draw; none of `proverFuel` tries
  passes with probability at most `missProb 17 ^ proverFuel ≤ 2^-320`
  (`Rom.missProb_pow_four_le`). The nonce found is asked again at edges (`simStep_hit`).
* The budget: `interp_cost`, `step`; each call adds at most one edge, one answer of `F` and one
  rooted state. -/
def DriverLeIdeal : Prop :=
  ∀ (N b : Nat) (c : Rpm.Free (Move Word) Move.Answer Unit) (d d' : LazyDriver (List E))
    (s : RomSim) (cch : RomCache) (Ev : History → Prop),
    Agree d d' → d.failed = false → Sized3 N s cch → SpFresh s cch d.sponge →
    (d.stopped = true ∨ LeanVM.Protocol.EndToEnd.Sound.Moves (· ≤ Whir.queryGrindingBits) True
      (fun _ ↦ True) (fun _ ↦ False) d.program) →
    DriverOk b d →
    Pr{let w ← runS ((c.interp (driveLazy lazyOps proverFuel fun _ ↦ (0, []))).run d) s cch}[
        Ev w.1.1.2.heard ∨ w.1.1.2.failed = true] ≤
      Pr{let w ← (c.interp (driveIdeal fun _ ↦ (0, []))).run d'}[Ev w.2.heard] +
        ENNReal.ofReal (hybridErr N b)

/-! ## The steps -/

set_option warningAsError false in
/-- **The run of a script in the environment is the driver's run in the oracles**: an event of
the history of the driver, which is its history at the start and then the script's moves, and
of whether a proof of work failed. -/
theorem opening_run_le {choice : ZeroKnowledgeChoice}
    (c : Rpm.Free (Move Word) Move.Answer Unit) (st : GState choice.n)
    (Ev : History → Bool → Prop) :
    Pr{let b ← (fun y ↦ Ev (st.1.driver.heard ++ iopPart y.1.transcript)
          (Rpm.Free.Trace.finalState st y.1).1.driver.failed) <$>
        (iopMoves c).runTrace (gameEnv plainBase choice) st}[b] ≤
      Pr{let w ← runS ((c.interp (driveLazy lazyOps proverFuel fun _ ↦ (0, []))).run st.1.driver)
          st.2.1 st.2.2}[Ev w.1.1.2.heard w.1.1.2.failed] := by
  -- TODO(ZK, WP-F2, step S5a): by induction on the script, the state generalized: `iopMoves`,
  -- `Rpm.Free.runTrace_query`, `Rpm.Free.interp_query`, the move of the environment as the run
  -- of `driveLazy` (`gameEnv_run` of `RunIdealHit.lean`, the definition of `gameMove` at
  -- `.iop`, `runS_bind`, `runS_map`), and `prEvent_bind_mono_of_forall_le_of_support`. Every
  -- move joins the history with its answer: for each `w` in the support of
  -- `runS ((driveLazy … q).run d) s c`, `w.1.1.2.heard = d.heard ++ [⟨q, w.1.1.1⟩]`, by cases on
  -- the move and the branches of `driveLazy` (each ends in `LazyDriver.hear`), and
  -- `iopPart (⟨.iop q, r⟩ :: τ) = ⟨q, r⟩ :: iopPart τ`.
  sorry

set_option warningAsError false in
/-- **The opening's run against the ideal driver's.** After the batching challenge `ε`, from
states of size `N` at which the opening of a table starts fresh, an event of the history of the
script's moves, or a failed proof of work, is at most as likely in the driver's run in the
oracles as the event in the ideal driver's run from the same state, plus `openErr N` and the
term of the proofs of work. -/
theorem opening_le_idealDriver {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N : Nat} (s : RomSim) (cch : RomCache)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E choice.n) (v : E)
    (z : List E) (seed state : KeccakState) (ε : E) (table : Vector K (2 ^ (choice.n + 2)))
    (rest : E → Rpm.Free (Move Word) Move.Answer Unit)
    (hrest : tableMoves (zkLevels choice.n choice.logInvRate) (choice.n + 2) choice.logInvRate
      (Zk.point p).toList z table = .query .sample rest)
    (hz : z.length = choice.n + 2) (hs : Sized3 N s cch)
    (hfresh : FreshStartAt s cch state
      ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0))
    (Ev : History → Prop) :
    Pr{let w ← runS (((rest ε).interp (driveLazy lazyOps proverFuel fun _ ↦ (0, []))).run
          (sampledDriver (openDriver choice.n choice.logInvRate levels commitment p v z seed) ε
            state)) s cch}[Ev w.1.1.2.heard ∨ w.1.1.2.failed = true] ≤
      Pr{let w ← ((rest ε).interp (driveIdeal fun _ ↦ (0, []))).run
          (sampledDriver (openDriver choice.n choice.logInvRate levels commitment p v z seed) ε
            state)}[Ev w.2.heard] +
        ENNReal.ofReal (openErr N) + ENNReal.ofReal grindError := by
  -- TODO(ZK, WP-F2, step S5b): from `DriverLeIdeal`, which is to be proved first.
  -- * The script's first move after `ε` is to send the scalar of `hfresh`
  --   (`tableMoves_eq_sample_send`, `ladder_zkValid`), and the driver's program reads it: the
  --   program of `openDriver` is `verifyWhir`, a `sample` then, the first fold being of six
  --   rounds, a `read` (as `tableMoves_eq_sample_send`, by `rfl` once the first level is taken
  --   apart). No scalar waits in the sponge of `sampledDriver`, so the scalar is absorbed with no
  --   call (`driveLazy_send`, `absorb`), and `hfresh` is `SpFresh` of the sponge after it. The
  --   ideal driver's first move changes the program and the history alike (`Agree`).
  -- * The program's proofs of work are of at most `Whir.queryGrindingBits` bits
  --   (`LeanPcs.Complete.moves_verifyWhir`, `LeanPcs.Complete.exists_ladder`), and it is within
  --   a budget of `1 + 7 * Calls.levelCost lazyCosts ≤ 2^81` calls (`Calls.verifyWhir_cost`, as
  --   in `lazyProve_cost`, `lazyProve_budget`); both pass to the program after `ε` and after the
  --   scalar (`Moves`, `PCost` at `sample` and `read`).
  -- * `hybridErr N (2^81) ≤ openErr N + grindError`.
  sorry

set_option warningAsError false in
/-- **The ideal driver's challenges of level `0` are the ideal ones.** In the ideal driver's run
of the script of an opening after the batching challenge `ε`, the challenges of level `0` of the
history are in a set `B` with probability at most that of six uniform fold challenges and
positions of the law `zkQueries` being in `B` with `ε` (`idealCoins`). -/
theorem idealDriver_coins_le {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) (levels : Array (Array Digest320))
    (commitment : Commitment) (p : Vector E choice.n) (v : E) (z : List E)
    (seed state : KeccakState) (ε : E) (table : Vector K (2 ^ (choice.n + 2)))
    (rest : E → Rpm.Free (Move Word) Move.Answer Unit)
    (hrest : tableMoves (zkLevels choice.n choice.logInvRate) (choice.n + 2) choice.logInvRate
      (Zk.point p).toList z table = .query .sample rest)
    (hz : z.length = choice.n + 2) (B : Vector E choice.n → List E → Level0Coins → Prop) :
    Pr{let w ← ((rest ε).interp (driveIdeal fun _ ↦ (0, []))).run
        (sampledDriver (openDriver choice.n choice.logInvRate levels commitment p v z seed) ε
          state)}[B p z (coinsOf w.2.heard)] ≤
      Pr{let b ← idealCoins choice.logInvRate B p z ε}[b] := by
  -- TODO(ZK, WP-F2, step S5c): no oracle. The script follows the verifier's program
  -- (`proveWhir_weakFollows`, `WeakFollows`), so no move stops the driver before the program
  -- ends, and the history of `sampledDriver` is the challenge `ε`. Along the first level
  -- (`whirLevels`, `foldRounds`, `groundFoldRounds`, `ladder_zkValid`: six rounds, and the level
  -- is not the last): each round is two scalars, a proof of work if its bits are not zero, and a
  -- challenge, which is a uniform draw of its own in both cases (the draw the proof of work
  -- left, or a new one); then a commitment, the challenges of the out-of-domain point, a
  -- scalar, a proof of work, the challenges that `sampleQueries` reads, each a uniform draw (the
  -- first the one the proof of work left), a challenge, and the query of the committed matrix
  -- `0`, answered by the positions that `sampleQueries` gives modulo the height of the planted
  -- tree (`zkHeight`): `zkQueries`' law (`sampleRun`). So `coinsOf` of the history is `ε`, the
  -- six challenges and those positions; the later queries are of other matrices, or answered
  -- `(0, [])` by a stopped driver, and add no position.
  sorry

/-! ## The opening -/

/-- The history of the opening's run after the batching challenge is that challenge. -/
theorem sampledDriver_heard (n logInvRate : Nat) (levels : Array (Array Digest320))
    (commitment : Commitment) (p : Vector E n) (v : E) (z : List E) (seed state : KeccakState)
    (ε : E) :
    (sampledDriver (openDriver n logInvRate levels commitment p v z seed) ε state).heard =
      [⟨.sample, ε⟩] := rfl

/-- **The opening from a fresh start**: the statement of `opening_step`, from the steps of this
file. -/
theorem opening_step_proved {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N : Nat} (st : GState choice.n)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E choice.n) (v : E)
    (z : List E) (seed state : KeccakState) (ε : E) (table : Vector K (2 ^ (choice.n + 2)))
    (rest : E → Rpm.Free (Move Word) Move.Answer Unit)
    (hrest : tableMoves (zkLevels choice.n choice.logInvRate) (choice.n + 2) choice.logInvRate
      (Zk.point p).toList z table = .query .sample rest)
    (hz : z.length = choice.n + 2)
    (hd : st.1.driver = sampledDriver
      (openDriver choice.n choice.logInvRate levels commitment p v z seed) ε state)
    (hs : Sized3 N st.2.1 st.2.2)
    (hfresh : FreshStartAt st.2.1 st.2.2 state
      ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0))
    (B : Vector E choice.n → List E → Level0Coins → Prop) :
    Pr{let b ← (fun y ↦ B p z (coinsOf (⟨.sample, ε⟩ :: iopPart y.1.transcript)) ∨
          (Rpm.Free.Trace.finalState st y.1).1.driver.failed = true) <$>
        (iopMoves (rest ε)).runTrace (gameEnv plainBase choice) st}[b] ≤
      Pr{let b ← idealCoins choice.logInvRate B p z ε}[b] +
        ENNReal.ofReal (openErr N) + ENNReal.ofReal grindError := by
  have hheard : st.1.driver.heard = [⟨.sample, ε⟩] := by
    rw [hd]
    exact sampledDriver_heard _ _ _ _ _ _ _ _ _ _
  have h1 := opening_run_le (choice := choice) (rest ε) st
    fun h f ↦ B p z (coinsOf h) ∨ f = true
  rw [hheard, hd] at h1
  have h2 := opening_le_idealDriver hvalid st.2.1 st.2.2 levels commitment p v z seed state ε
    table rest hrest hz hs hfresh fun h ↦ B p z (coinsOf h)
  have h3 := idealDriver_coins_le hvalid levels commitment p v z seed state ε table rest hrest hz B
  exact h1.trans (h2.trans (add_le_add (add_le_add h3 le_rfl) le_rfl))

end LeanPcs.Zk

end
