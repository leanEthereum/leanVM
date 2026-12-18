module

public import LeanVM.Pcs.Zk.Step.RunIdealDefs
public import LeanVM.Pcs.Zk.Step.RunIdealQueries
public import LeanVM.Pcs.Zk.Step.RunIdealChoice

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

/-- **Every computation keeps the invariant of the simulator** but for a coincidence of a fresh
answer: from states of size `N` with the invariant, a computation of cost at most `M` loses it
with probability at most `invErr N M`. -/
theorem simInv_kept {α : Type} (X : OracleComp LSpec α) {N M : Nat} {s : RomSim} {c : RomCache}
    (hX : Common.QueryCostAtMost X callCost M) (hs : Sized3 N s c) (hinv : SimInv s c) :
    Pr{let w ← runS X s c}[¬SimInv w.1.2 w.2] ≤ ENNReal.ofReal (invErr N M) :=
  simInv_kept_proved X hX hs hinv

/-! ## S0: the distinguisher's choice -/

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
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.KState320.zero, ∅) >>=
        K}[b] ≤
      β + ENNReal.ofReal ((Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512) :=
  choice_step_proved hD K β h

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

/-! ## S4: no edge holds the first round message -/

/-! ## S5: the opening -/

/-- **The ideal law of the opened positions gives at most `2^9 - 3` positions**, on an admitted
layout. -/
theorem zkQueries_length {n logInvRate : Nat} (hvalid : ZkValid n logInvRate) :
    ∀ positions ∈ support (zkQueries n logInvRate), positions.length + 3 ≤ 2 ^ 9 :=
  zkQueries_length_proved hvalid

end LeanPcs.Zk

end
