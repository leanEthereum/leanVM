module

public import LeanVM.Pcs.Zk.Step.RunIdealDefs

/-!
# The run against the ideal opening: the steps

The steps from which `run_le_ideal` is proved (`RunIdeal.lean`), one for each move of the run and
one for the masks. Each is a statement about one step of the environment (`gameEnv plainBase`)
from any state with the properties it names, so they do not depend on one another.

| step | statement | what it says |
| --- | --- | --- |
| S0 | `choice_step` | the distinguisher's choice leaves states of bounded size with `SimInv` |
| S1 | `plant_step` | the planted point is at most as likely as a uniform point |
| S2 | `announce_step` | the point is computed again alike, and the opening starts |
| S3 | `sample_step` | the batching challenge is not zero, and what a fresh start needs |
| S4 | `hit_le` | no edge holds the first round message, the masks drawn |
| S5 | `opening_step` | from a fresh start the challenges of level `0` are the ideal ones |
| S5q | `zkQueries_length` | the ideal law of the positions gives at most `2^9 - 3` |

`SimInv` is kept by every computation (S3's part in S0, S1, S2 and `sample_step`); its general
form is `simInv_kept`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The invariant of the simulator -/

set_option warningAsError false in
/-- **Every computation keeps the invariant of the simulator** but for a coincidence of a fresh
answer: from states of size `N` with the invariant, a computation of cost at most `M` loses it
with probability at most `invErr N M`. -/
theorem simInv_kept {α : Type} (X : OracleComp LSpec α) {N M : Nat} {s : RomSim} {c : RomCache}
    (hX : Common.QueryCostAtMost X callCost M) (hs : Sized3 N s c) (hinv : SimInv s c) :
    Pr{let w ← runS X s c}[¬SimInv w.1.2 w.2] ≤ ENNReal.ofReal (invErr N M) := by
  -- TODO(ZK, WP-F2, step S3): by induction on `X` (`OracleComp.inductionOn`, as
  -- `sized_of_mem_support_runS`), a call at a time (`runS_bind`, `prEvent_bind_le_prEvent_add`):
  -- a coin, a call of `H` (`runS_hash`), a programmed point (`runS_program`) and a record
  -- (`runS_note`) touch neither the edges, the rooted states nor the answers of `F`. A call of
  -- `π` or `π⁻¹` is `simStep` (`runS_permQuery`), by cases as `simStep_support`:
  -- `simStep_hit`, `simStep_inverse_hit` change nothing; `simStep_inverse_new` adds an edge from
  -- a uniform state, seed-like or squeeze-like with probability at most `2 / 2^1024`;
  -- a new input of `π` gets an answer whose capacity is uniform (`simStep_of_chain_none`,
  -- `simStep_of_unpad_none`, `simStep_of_unpad_some`, `Common.roStep_of_none`; `F` holds no
  -- answer at an input that is no edge, by the first clause), equal to that of one of the at
  -- most `N + M` answered edges or `N + M + 1` rooted states with probability at most
  -- `(2 N + 2 M + 1) / 2^512` (`prEvent_cap_eq`), and, where the input is squeeze-like and the
  -- answer is `F`'s, of zero challenge with probability `1 / 2^192` (`Rom.sum_challengeOf_div`).
  -- The third clause: a squeeze-like input whose capacity only rooted states of its last rate
  -- lane share pads no message, the last byte of the block being zero and that of a padded
  -- message `0x80` or `0x9F` (`Common.shakePadBytes`), so `simKey` is `F`'s
  -- (`simKey_of_unpad_none`). The sizes: `sized_query`, and one rooted state more a call.
  sorry

/-! ## S0: the distinguisher's choice -/

set_option warningAsError false in
/-- **The distinguisher's choice.** Let an event after the choice have probability at most `β`
plus `Q₂ / 2^192` whenever the choice leaves states of size `Q₁` with the invariant of the
simulator and chooses its point in at most `Q₂` calls, `Q₁ + Q₂ ≤ Q`. Then after the choice of a
distinguisher of at most `Q` calls the event has probability at most `β`, `Q / 2^192` and the
coincidences of capacities: a call of the choice is paid once, by the invariant if the choice
makes it and by the event if it is left for the point. -/
theorem choice_step {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q)
    (K : ZeroKnowledgeChoice × (RomSim × RomCache) → ProbComp Prop) (β : ℝ≥0∞)
    (h : ∀ (c : ZeroKnowledgeChoice × (RomSim × RomCache)) (Q₁ Q₂ : Nat), Q₁ + Q₂ ≤ Q →
      Sized3 Q₁ c.2.1 c.2.2 → SimInv c.2.1 c.2.2 →
      (∀ commitment, Common.QueryCostAtMost (lazyOps.lift (c.1.choosePoint commitment)) callCost
        Q₂) →
      Pr{let b ← K c}[b] ≤ β + ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192)) :
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.SState.zero, ∅) >>=
        K}[b] ≤
      β + ENNReal.ofReal ((Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512) := by
  -- TODO(ZK, WP-F2, step S0): `choiceRun` is `runS (lazyOps.lift distinguisher)` from the first
  -- states (`inRom_run`), which are of size `0` (`sized_init`) and have the invariant, no edge
  -- and no answer. By induction on the distinguisher (`Rpm.Free`, as `lift_bind_cost`), with the
  -- budget left `B` and the size `N`, `N + B ≤ Q`, the statement generalized to
  -- `β + B / 2^192 + B (2 Q + 3) / 2^512`: at `pure choice`, `hD` gives the cost of
  -- `choosePoint` (`lift_bind_cost`, `lift_liftCoins_cost` for the pattern) and `h` applies with
  -- `Q₂ = B`; a coin changes nothing; a call of `π` or `π⁻¹` loses the invariant with probability
  -- at most `invErr N 1` (`simInv_kept`), at most `1 / 2^192 + (2 Q + 3) / 2^512`, and the
  -- induction goes on with `B - 1` and `N + 1` (`prEvent_bind_le_prEvent_add_of_support`,
  -- `sized_query`, one rooted state more).
  sorry

/-! ## S1: a planted tree -/

/-- **What `plant` leaves**, from the state `st`, for the answer and the state `w` and the point
`u`: both points of the answer are `u`, only the planted levels of the game's own state change,
the simulator holds the point of the planted root, the states have grown by at most `plantCost`
and have the invariant of the simulator. -/
def PlantPost (choice : ZeroKnowledgeChoice) (N : Nat) (st : GState choice.n)
    (w : (List E × List E) × GState choice.n) (u : Fin (choice.n + 2) → E) : Prop :=
  w.1.1 = List.ofFn u ∧ w.1.2 = List.ofFn u ∧ w.2.1 = { st.1 with levels := w.2.1.levels } ∧
    PointAt choice.n choice.logInvRate w.2.2.1
      (plantedRoot choice.n choice.logInvRate w.2.1.levels) (List.ofFn u) ∧
    Sized3 (N + plantCost) w.2.2.1 w.2.2.2 ∧ SimInv w.2.2.1 w.2.2.2

set_option warningAsError false in
/-- **The planted point against a uniform point.** From states of size `N` with the invariant of
the simulator, an event computed after `plant` is at most as likely as an event computed after a
uniform point, plus `plantErr N`, if it is so for each answer of `plant` with what `plant` leaves
(`PlantPost`), up to `η`, and up to `η'` more at the points outside `P`, which is paid only as
often as a uniform point is outside `P`. -/
theorem plant_step {choice : ZeroKnowledgeChoice} (hvalid : ZkValid choice.n choice.logInvRate)
    {N : Nat} (st : GState choice.n) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (K : (List E × List E) × GState choice.n → ProbComp Prop)
    (G : (Fin (choice.n + 2) → E) → ProbComp Prop) (P : (Fin (choice.n + 2) → E) → Prop)
    (η η' : ℝ≥0∞)
    (h : ∀ w ∈ support ((gameEnv plainBase choice .plant).run st), ∀ u, PlantPost choice N st w u →
      (P u → Pr{let b ← K w}[b] ≤ Pr{let b ← G u}[b] + η) ∧
        (¬P u → Pr{let b ← K w}[b] ≤ Pr{let b ← G u}[b] + η + η')) :
    Pr{let b ← (gameEnv plainBase choice .plant).run st >>= K}[b] ≤
      Pr{let b ← ($ᵗ (Fin (choice.n + 2) → E)) >>= G}[b] + η +
        Pr{let u ← $ᵗ (Fin (choice.n + 2) → E)}[¬P u] * η' + ENNReal.ofReal (plantErr N) := by
  -- TODO(ZK, WP-F2, step S1): the step is `runS (plantStep n logInvRate)` (`inRomS_run`,
  -- `inRom_run`, `gameMove_plant_run`): `runS_plantLevels`, then the point twice
  -- (`oodPointWith_eq`), as in `attempt_refused_le_exact`.
  -- * What holds on the whole support: the second point is the first, each input being an edge
  --   after the first pass (`runS_settled`'s argument with `simStep_hit`,
  --   `forwardLookup_cons_of_ne`, the inputs distinct by `oodState_inj`), of `n + 2`
  --   coordinates; `PointAt` by the same edges; the size (`sized_of_mem_support_runS`, a cost of
  --   at most `2^(h + 1) + 2 (n + 2) ≤ plantCost`, `levelHeight_first`, and one rooted state a
  --   call); only `levels` changes (`gameMove_plant_run`).
  -- * `SimInv` is lost with probability at most `invErr N plantCost` (`simInv_kept`).
  -- * The root is a fresh answer of `H` (`plantRun_root_le`, `h (N + 2^h + 1) / 2^320`), and
  --   then all inputs of its point are new (`Ready`) but with probability
  --   `(2 N + 2^h + 1) / 2^320`: as `prEvent_not_ready_le`, counted once and not for each
  --   coordinate, an edge or an answered point of `H` or `F` being the input, or the `simKey`,
  --   of at most one root and coordinate (`oodState_inj`, `simKey_inj`, `oodState_cap`).
  -- * From new inputs, by induction on the coordinates as `prEvent_not_settled_le`
  --   (`simStep_fresh`, `ready_settled_next`): each answer is uniform, so its coordinate is
  --   uniform on `E` (`oodCoord` reads 24 bytes of the answer, `elementOfBytes` a bijection of
  --   them), and the next inputs stay new unless its capacity is zero (`prEvent_cap_eq`). So for
  --   every `u` the point is `u`, all inputs new, with probability at most `|E|^-(n + 2)`.
  -- * The sum over the answers `w` of `plant`, each with its `u`: `h` where `PlantPost` holds,
  --   and at most one elsewhere (`prEvent_bind_eq_tsum`, or `prEvent_bind_le_prEvent_add` on the
  --   bad events and a comparison of the law of the point with the uniform one).
  sorry

/-! ## S2: the announcement -/

/-- **What `announce` leaves**, from the state `st` that holds the point `z` of the planted
root: the states have grown by at most the distinguisher's calls and `openCost` and have the
invariant of the simulator; if the point does not hide the data the opening's run is untouched;
otherwise the claimed value is the data's, the point hides the data, the out-of-domain point is
`z` again, and the opening's run starts from a seed that the simulator holds. -/
def AnnouncePost (choice : ZeroKnowledgeChoice) (N Q₂ : Nat) (st : GState choice.n) (z : List E)
    (o : E) (w : Option (Vector E choice.n × E × List E) × GState choice.n) : Prop :=
  Sized3 (N + Q₂ + openCost) w.2.2.1 w.2.2.2 ∧ SimInv w.2.2.1 w.2.2.2 ∧
    match w.1 with
    | none => w.2.1.driver = st.1.driver
    | some (p, v, z') =>
      v = evalWords choice.data p.toList ∧ Zk.hides p = true ∧ z' = z ∧
        ∃ seed, w.2.1.driver = openDriver choice.n choice.logInvRate st.1.levels
            ⟨plantedRoot choice.n choice.logInvRate st.1.levels, o⟩ p v z seed ∧
          SeedAt w.2.2.1 seed

set_option warningAsError false in
/-- **The announcement.** From states of size `N` with the invariant of the simulator that hold
the point `z` of the planted root, for a distinguisher that chooses its point in at most `Q₂`
calls, `announce` leaves what `AnnouncePost` says but with probability `announceErr N Q₂`. -/
theorem announce_step {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N Q₂ : Nat} (st : GState choice.n)
    (z : List E) (o : E) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hz : PointAt choice.n choice.logInvRate st.2.1
      (plantedRoot choice.n choice.logInvRate st.1.levels) z)
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂) :
    Pr{let w ← (gameEnv plainBase choice (.announce o)).run st}[
        ¬AnnouncePost choice N Q₂ st z o w] ≤ ENNReal.ofReal (announceErr N Q₂) := by
  -- TODO(ZK, WP-F2, step S2): the step is `runS` of `gameMove_announce_run` (`inRomS_run`,
  -- `inRom_run`): the distinguisher's `choosePoint`, then `openStep` if the point hides the data.
  -- * On the whole support: the claimed value and `hides` by definition; the driver
  --   (`gameMove_announce_run`); the size (`sized_of_mem_support_runS`, `hcalls`, the cost of
  --   `openStep` at most `n + 2` and the blocks of `claimBytes` and one, `Calls.lean`); the seed
  --   is the answer of the last call of `claimSeedWith`, at `seedInput`, whose lanes from the
  --   sixth on are zero, and it is an edge after the call (`simStep_hit` or the new edge).
  -- * `SimInv` is lost with probability at most `invErr N (Q₂ + openCost)` (`simInv_kept`).
  -- * `PointAt` is kept by `choosePoint` but for an inverse answer that is one of the `n + 2`
  --   inputs (by induction on the computation with its cost, as `simInv_kept`: only
  --   `simStep_inverse_new` adds an edge at an input that is one already, with probability at
  --   most `(n + 2) / 2^1600`, `Common.card_sState`); and from `PointAt` the point is computed
  --   again as `z`, nothing changed (`oodPointWith_eq`, `runS_settled`'s argument).
  sorry

/-! ## S3: the batching challenge -/

/-- **What the opening's first `sample` leaves**, from the state `st`: the challenge is that of
a state `state` of the sponge and is not zero, the opening's run is `sampledDriver`, the states
have one entry more and the invariant of the simulator, and the opening starts fresh
(`FreshStartAt`) at every scalar that no edge has in the first three lanes of its input. -/
def SamplePost (choice : ZeroKnowledgeChoice) (N : Nat) (st : GState choice.n)
    (w : E × GState choice.n) : Prop :=
  ∃ state : KeccakState, w.1 = challengeOf state ∧ w.1 ≠ 0 ∧
    w.2.1 = { st.1 with driver := sampledDriver st.1.driver w.1 state } ∧
    Sized3 (N + 1) w.2.2.1 w.2.2.2 ∧ SimInv w.2.2.1 w.2.2.2 ∧
    ∀ g, (∀ e ∈ w.2.2.1.edges, headOf e.1 ≠ g) → FreshStartAt w.2.2.1 w.2.2.2 state g

set_option warningAsError false in
/-- **The batching challenge.** From states of size `N` with the invariant of the simulator, the
opening's run at its start from a seed that the simulator holds, the script's first `sample`
leaves what `SamplePost` says but with probability `invErr N 1`. -/
theorem sample_step {choice : ZeroKnowledgeChoice} {N : Nat} (st : GState choice.n)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E choice.n) (v : E)
    (z : List E) (seed : KeccakState)
    (hd : st.1.driver = openDriver choice.n choice.logInvRate levels commitment p v z seed)
    (hseed : SeedAt st.2.1 seed) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2) :
    Pr{let w ← (gameEnv plainBase choice (.iop .sample)).run st}[¬SamplePost choice N st w] ≤
      ENNReal.ofReal (invErr N 1) := by
  -- TODO(ZK, WP-F2, step S3): the step is `driveLazy_sample` from `openDriver` (its program is
  -- `verifyWhir`, a `sample` first): one `squeeze`, a `duplex` at the input `x'` of the seed
  -- with no scalar waiting (`runS_perm`). So the challenge, the driver and the size are as said
  -- on the whole support, and `SimInv` is lost with probability at most `invErr N 1`
  -- (`simInv_kept`). With `SimInv` after the call, where `x'` is an edge to the state `state`:
  -- * `x'` is squeeze-like, and by the second clause at the seed's edge the rooted states of its
  --   capacity have its last rate lane; so by the third clause `F` answered it, and by the
  --   fourth its challenge is not zero.
  -- * For `x` with the last nine lanes of `state` and no edge: by the second clause at `x'`, a
  --   rooted state of the capacity of `x` has the last rate lane of `x`, so `x` pads no message
  --   (the last byte of the block is zero) and `simKey` is `F` at `x` (`simKey_of_unpad_none`),
  --   which holds no answer by the first clause: `FreshF`.
  sorry

/-! ## S4: no edge holds the first round message -/

set_option warningAsError false in
/-- **No edge holds the first round message at the opening's first challenge**, the masks drawn:
from states of size `N`, for a distinguisher that chooses its point in at most `Q₂` calls, the
run of the strategy of the honest table has a step with `Hit` with probability at most
`hitErr N Q₂`. -/
theorem hit_le {choice : ZeroKnowledgeChoice} (hvalid : ZkValid choice.n choice.logInvRate)
    {N Q₂ : Nat} (s : RomSim) (c : RomCache) (hs : Sized3 N s c)
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂) :
    Pr{let b ← masksLaw (choice.n + 2) >>= fun l ↦
        (fun y ↦ Rpm.Free.Trace.Any (Hit choice.data l) (GameState.start choice.n, (s, c)) y.1) <$>
          (gameStrategy (realPick choice.n choice.data) choice.logInvRate l).runTrace
            (gameEnv plainBase choice) (GameState.start choice.n, (s, c))}[b] ≤
      ENNReal.ofReal (hitErr N Q₂) := by
  -- TODO(ZK, WP-F2, step S4): `Common.Interactive.prEvent_any_le_potential` with the secret the
  -- masks, `hit` this `Hit`, and the guesses of a step answered `ε` to `sample` the pairs of `ε`
  -- and `headOf` of the edges after it: `w` is their number over `2^192` at such a step after a
  -- history of at most `zkAttempts` answers to `plant`, at most one to `announce` and none to a
  -- move of the script, and zero elsewhere; `hw` is `firstCoeffHit_le`
  -- (`Common.Interactive.prEvent_exists_mem_list_le`, as in the proof of
  -- `secret_unpredictable`), the other histories being reached by no masks of `masksLaw`
  -- (`length_of_mem_support_masksLaw`) or giving no first coefficient (`firstCoeff`). The
  -- potential `Φ τ st`: zero after such a step or past those counts; otherwise
  -- `hitErr N Q₂` if the states have size `N + plantCost · plants + (Q₂ + openCost) · announces`,
  -- and `⊤` if not. `hΦ`: `plant` costs at most `plantCost` and `announce` at most
  -- `Q₂ + openCost` (`sized_of_mem_support_runS`, as in `plant_step` and `announce_step`), and
  -- the step of `sample` adds one edge, so the edges are at most `N + 2 plantCost + Q₂ +
  -- openCost + 1 ≤ N + Q₂ + 2^34`. `firstCoeff_unpredictable` is the same theorem with a budget
  -- of the state alone, which the count of the answers to `plant` is not.
  sorry

/-! ## S5: the opening -/

set_option warningAsError false in
/-- **The opening from a fresh start.** After the batching challenge `ε`, from states of size
`N` at which the opening of a table starts fresh (`FreshStartAt` at the state of the sponge and
the first scalar the prover sends), the challenges of level `0` of the script's moves are in a
set `B`, or a proof of work finds no nonce, with probability at most that of six uniform fold
challenges and positions of the law `zkQueries` being in `B` with `ε` (`idealCoins`), plus
`openErr N` and the term of the proofs of work. -/
theorem opening_step {choice : ZeroKnowledgeChoice} (hvalid : ZkValid choice.n choice.logInvRate)
    {N : Nat} (st : GState choice.n) (levels : Array (Array Digest320)) (commitment : Commitment)
    (p : Vector E choice.n) (v : E) (z : List E) (seed state : KeccakState) (ε : E)
    (table : Vector K (2 ^ (choice.n + 2)))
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
  -- TODO(ZK, WP-F2, step S5): the run is the script after its first `sample` against
  -- `driveLazy` (`interp_iop_run`, with the trace: the driver's `heard` is `⟨.sample, ε⟩` and
  -- then the script's moves of the transcript, every move joining it), which follows the
  -- verifier's program (`proveWhir_weakFollows`, `Coupled.walk`'s induction): `driveLazy_send`,
  -- `driveLazy_grind`, `driveLazy_sample`, `driveLazy_commit`, `driveLazy_query_some`,
  -- `driveLazy_rows`. The sponge, a call of `π` at a time (`runS_perm`):
  -- * The first duplex input that holds a scalar of the prover has `(prodRound …).headD 0` in
  --   its first three lanes (`tableMoves_eq_sample_send`, `duplexInput`, `pendingLanes`) and the
  --   last nine lanes of `state`: new and answered by `F` by `hfresh` (`FreshF`), whatever nonce
  --   is tried; such an input is answered by a uniform state (`simStep_fresh`,
  --   `FreshF.freshAt`), and the others of the search stay so unless the capacity of the answer
  --   is that of `state` (`ready_settled_next`'s argument, `prEvent_cap_eq`). Calls of `H` and
  --   programmed points keep `FreshF`, which reads the edges, the rooted states and `F` only.
  -- * Every later duplex input has the last nine lanes of a uniform answer: it is an edge, or an
  --   answered point of `F`, or shares its capacity with an older rooted state, with probability
  --   at most three times the size over `2^512`; with the rooted state the answer itself, it
  --   pads no message, the last byte of the block being zero, so `simKey` is `F`'s. The sizes:
  --   `Sized3`, a cost of at most `2^34` for the opening (`Calls.lean`), fewer than `2^32` calls.
  -- * A search (`findNonceM`, `searchM`) asks `proverFuel` new inputs: each passes a proof of
  --   work of `bits ≤ 17` bits (`Ladder.lean`, `Whir.queryGrindingBits`) with probability
  --   `2^-bits`, lane `3` of a uniform state, so none does with probability at most
  --   `(1 - 2^-17)^(2^25)`; the nonce found is asked again (`simStep_hit`), and its challenge
  --   (`challengeOf`) is uniform given lane `3` (`Rom.sum_challengeOf_div`,
  --   `prEvent_challengeOf_inK` for the pattern). Fewer than `2^6` searches: `grindError`.
  -- * So the six fold challenges are uniform, and the challenges that `sampleQueries` reads are
  --   uniform: the answer to the `query` of the committed matrix `0` is `zkQueries`' law (the
  --   positions modulo the height of the planted tree, `driveLazy_query_some`), the level not
  --   being the last (`ladder_zkValid`), before any check of the verifier's program. A stopped
  --   run answers a later `query` by `(0, [])`, which adds no position.
  sorry

set_option warningAsError false in
/-- **The ideal law of the opened positions gives at most `2^9 - 3` positions**, on an admitted
layout. -/
theorem zkQueries_length {n logInvRate : Nat} (hvalid : ZkValid n logInvRate) :
    ∀ positions ∈ support (zkQueries n logInvRate), positions.length + 3 ≤ 2 ^ 9 := by
  -- TODO(ZK, WP-F2, step S5q): `sampleQueriesAux depth fuel remaining` run by `sampleRun` gives
  -- at most `remaining` positions, by induction on the fuel (each challenge gives
  -- `min (192 / depth) remaining` of them); and `first.whir.queries + 3 ≤ 2^9`
  -- (`ladder_zkValid`).
  sorry

end LeanPcs.Zk

end
