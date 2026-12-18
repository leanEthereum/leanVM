module

public import LeanVM.Pcs.Zk.Step.FirstCoeff
public import LeanVM.Pcs.Zk.Step.IdealOpening
public import LeanVM.Pcs.Zk.Step.FreshOod

/-!
# The run against the ideal opening: the definitions

What the comparison of the Merkle-lazy run on the honest table with the ideal opening
(`run_le_ideal`, `RunIdeal.lean`) is stated with, and its steps (`RunIdealSteps.lean`).

* **The events of the run** (`runHas`) and **the error terms** (`freshError`, `grindError`).
* **The states of the two random oracles**: their size with the simulator's rooted states
  (`Sized3`); the invariant of the simulator that the opening's first challenge needs (`SimInv`);
  the out-of-domain point of a root as edges of the simulator (`PointAt`); the seed of an opening
  as an edge (`SeedAt`); and the fresh start of an opening (`FreshStartAt`): every input of `π`
  that holds the first round message's constant coefficient beside the sponge's capacity is new
  and answered by `F` (`FreshF`).
* **The challenges of level `0` that a history is within** (`coinsOf`, `within_coinsOf`), and the
  law of the opened positions when every challenge is fresh (`zkQueries`).
* **The events of the strategy's histories** (`EvAtt`, `EvTail`), and an edge that holds the first
  round message at the opening's first challenge (`Hit`).
* **The error terms of the steps** (`invErr`, `plantErr`, `announceErr`, `hitErr`, `openErr`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events of the run -/

/-- **Whether the strategy's run has an event**, after the distinguisher's choice and the state
it leaves: on an admitted layout the masks are drawn and the strategy on the table that `pick`
gives runs in the environment; the event is of the choice, the history of the run and the game's
own last state. Never on another layout. -/
noncomputable def runHas (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (event : (choice : ZeroKnowledgeChoice) → GHistory choice.n → GameState choice.n → Prop)
    (c : ZeroKnowledgeChoice × (RomSim × RomCache)) : ProbComp Prop :=
  if ZkValid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦
      (fun y ↦ event c.1 y.1.transcript
          (Rpm.Free.Trace.finalState (GameState.start c.1.n, c.2) y.1).1) <$>
        (gameStrategy (pick c.1.n c.1.data) c.1.logInvRate masks).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)
  else pure False

/-! ## The error terms -/

/-- **The freshness term**, for a distinguisher of at most `Q` calls. Its first part pays two
events, each of probability at most the calls of the permutation before the opening's first
round message over `2^192`: the batching challenge is zero, the challenge of a fresh answer to a
call that the distinguisher may have made; and an input of the permutation asked before holds
the first round message's constant coefficient, uniform given the committed value. Its second
part pays the coincidences of fresh answers where the first part is below one: the root of the
first planted tree, of 320 bits, in an input asked before (`2^5` times the calls so far over
`2^320`, at most `16 / 2^128`); two answers of one capacity of 512 bits (the square of the calls
over `2^512`, at most `1 / 2^128`); and the terms of the opening and of the second attempt. -/
noncomputable def freshError (Q : Nat) : ℝ := ((Q : ℝ) + 2 ^ 40) / 2 ^ 191 + 20 / 2 ^ 128

/-- **A proof of work of the opening finds no nonce**: each of the `proverFuel = 2^25` nonces of
a search gives a fresh answer, which passes a proof of work of at most 17 bits with probability
at least `2^-17`; a search fails with probability at most `(1 - 2^-17)^(2^25) ≤ 2^-369`, and an
opening makes fewer than `2^6` searches. -/
noncomputable def grindError : ℝ := 1 / 2 ^ 200

/-! ## The states of the two random oracles -/

/-- The state of the environment of the game's moves: the game's own, the simulator's and the
cache of the two random oracles. -/
abbrev GState (n : Nat) : Type := GameState n × (RomSim × RomCache)

/-- **The states have size at most `N`, the rooted states counted**: `Sized`, and the simulator
holds at most `N + 1` rooted states. -/
def Sized3 (N : Nat) (s : RomSim) (c : RomCache) : Prop := Sized N s c ∧ s.chains.length ≤ N + 1

theorem Sized3.mono {N N' : Nat} {s : RomSim} {c : RomCache} (h : Sized3 N s c) (hN : N ≤ N') :
    Sized3 N' s c :=
  ⟨h.1.mono hN, h.2.trans (by omega)⟩

/-- The scalar in the first three lanes of an input of `π`: where a duplex input holds the first
scalar that waits to be absorbed. -/
def headOf (x : Common.KState320) : E :=
  E.ofLimbs (K.ofLane (Keccak.lane (state320Equiv.symm x) 0))
    (K.ofLane (Keccak.lane (state320Equiv.symm x) 1))
    (K.ofLane (Keccak.lane (state320Equiv.symm x) 2))

/-- An input of `π` whose first sixteen lanes are zero, as the duplex input of a sponge with no
scalar waiting. -/
def SqueezeLike (x : Common.KState320) : Prop := ∀ i < 16, Keccak.lane (state320Equiv.symm x) i = 0

/-- An input of `π` whose lanes from the sixth on are zero, as the seed input of an opening. -/
def SeedLike (x : Common.KState320) : Prop :=
  ∀ i, 5 ≤ i → i < 25 → Keccak.lane (state320Equiv.symm x) i = 0

/-- The last lane of the rate of SHAKE256 of a state, which a duplex input keeps. -/
def lastRate (x : Common.KState320) : UInt64 := Keccak.lane (state320Equiv.symm x) 16

/-- **The invariant of the simulator that the opening's first challenge needs.**

* `F` holds an answer only at inputs that are edges.
* The answer to an input that is seed-like or squeeze-like shares its capacity only with rooted
  states that have its last rate lane: the inputs that continue its sponge are asked of `F`.
* A squeeze-like edge whose capacity only such rooted states share was answered by `F`.
* No answer of `F` to a squeeze-like input has a zero challenge.

Every call keeps the first clause. The others fail only by a coincidence of a fresh answer: two
capacities equal, an inverse answer that is seed-like or squeeze-like, a zero challenge
(`simInv_kept`). -/
def SimInv (s : RomSim) (c : RomCache) : Prop :=
  (∀ x : Common.KState320, c (.inr x) ≠ none → Common.forwardLookup s.edges x ≠ none) ∧
  (∀ x y : Common.KState320, Common.forwardLookup s.edges x = some y → SqueezeLike x ∨ SeedLike x →
    ∀ r ∈ s.chains, r.1.2 = y.2 → lastRate r.1 = lastRate y) ∧
  (∀ x y : Common.KState320, Common.forwardLookup s.edges x = some y → SqueezeLike x →
    (∀ r ∈ s.chains, r.1.2 = x.2 → lastRate r.1 = lastRate x) → c (.inr x) = some y) ∧
  ∀ x y : Common.KState320, c (.inr x) = some y → SqueezeLike x →
    challengeOf (state320Equiv.symm y) ≠ 0

/-- **The out-of-domain point of a root is held by the simulator**: the point has `n + 2`
coordinates, and the input of each is an edge whose answer gives the coordinate. -/
def PointAt (n logInvRate : Nat) (s : RomSim) (root : Digest320) (z : List E) : Prop :=
  z.length = n + 2 ∧ ∀ b < n + 2, ∃ y,
    Common.forwardLookup s.edges (oodState ⟨n + 2, logInvRate⟩ root b) = some y ∧
      oodCoord (state320Equiv.symm y) = z.getD b 0

/-- **The seed of an opening is held by the simulator**: the answer to a seed-like edge. -/
def SeedAt (s : RomSim) (seed : KeccakState) : Prop :=
  ∃ x, SeedLike x ∧ Common.forwardLookup s.edges x = some (state320Equiv seed)

/-- **A new input of `π` that `F` answers**: it is no edge of the simulator, the simulator asks
`F` at it, and `F` holds no answer there. Calls of `H` and programmed points keep it. -/
def FreshF (s : RomSim) (c : RomCache) (x : Common.KState320) : Prop :=
  Common.forwardLookup s.edges x = none ∧ simKey s x = .inr x ∧ c (.inr x) = none

/-- Such an input is new. -/
theorem FreshF.freshAt {s : RomSim} {c : RomCache} {x : Common.KState320} (h : FreshF s c x) :
    FreshAt s c x :=
  ⟨h.1, by rw [h.2.1]; exact h.2.2⟩

/-- **The fresh start of an opening**, at the state `state` of the sponge after the batching
challenge and the scalar `g` that the prover sends first: every input of `π` with the last nine
lanes of `state` and `g` in its first three lanes is new and answered by `F` (`FreshF`). The
inputs of the first duplex call that holds a message of the prover are such, whatever nonce is
tried. -/
def FreshStartAt (s : RomSim) (c : RomCache) (state : KeccakState) (g : E) : Prop :=
  ∀ x : Common.KState320,
    (∀ i, 16 ≤ i → i < 25 → Keccak.lane (state320Equiv.symm x) i = Keccak.lane state i) →
      headOf x = g → FreshF s c x

/-- **The state of the opening's run after the batching challenge** `ε`, drawn from the state
`state` of the sponge: the program goes on from `ε`, the sponge holds `state`, and the history
is the challenge. -/
def sampledDriver (d : LazyDriver (List E)) (ε : E) (state : KeccakState) : LazyDriver (List E) :=
  match d.program with
  | .sample k => LazyDriver.hear { d with program := k ε, sponge := ⟨state, [], none⟩ } .sample ε
  | _ => d

/-! ## The challenges a history is within -/

/-- **The challenges of level `0` of a history**: its first challenge, its next six, and the
positions of its openings of the committed matrix `0`. -/
def coinsOf (history : History) : Level0Coins where
  epsilon := (challengesOf history).headD 0
  alphas := ((challengesOf history).drop 1).take Whir.initialFold
  queries := history.flatMap fun
    | ⟨.query, opening⟩ =>
      if (show Nat × List Nat from opening).1 = 0 then (show Nat × List Nat from opening).2 else []
    | _ => []

/-- **A history is within its own challenges.** -/
theorem within_coinsOf (history : History) : Within (coinsOf history) history := by
  refine ⟨fun c hc ↦ ?_, fun j c hj hc ↦ ?_, fun ps hmem x hx ↦ ?_⟩
  · show c = (challengesOf history).headD 0
    cases hl : challengesOf history with
    | nil => rw [hl] at hc; exact absurd hc (by simp)
    | cons a t =>
      rw [hl] at hc
      simpa using hc.symm
  · show (((challengesOf history).drop 1).take Whir.initialFold)[j]? = some c
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop, Nat.add_comm]
    exact hc
  · show x ∈ history.flatMap _
    exact List.mem_flatMap.mpr ⟨_, hmem, by simpa using hx⟩

/-- **A program of the verifier that only samples, run on uniform challenges**; none if it does
anything else. -/
noncomputable def sampleRun {α : Type} : VerifierProgram α → ProbComp (Option α)
  | .ret a => pure (some a)
  | .sample k => ($ᵗ E) >>= fun c ↦ sampleRun (k c)
  | _ => pure none

/-- **The law of the opened positions of level `0` when every challenge is fresh**: the
verifier's sampling of the queries of the first level on uniform challenges, in the tree of
level `0`. -/
noncomputable def zkQueries (n logInvRate : Nat) : ProbComp (List Nat) :=
  match (zkLevels n logInvRate).head? with
  | none => pure []
  | some first =>
    (fun r : Option (List Nat) ↦ (r.getD []).map (· % 2 ^ zkHeight n logInvRate)) <$>
      sampleRun (sampleQueries (n + 2 - first.whir.fold + first.whir.logInvRate)
        first.whir.queries)

/-- **The ideal challenges of level `0`**, at a point `p`, an out-of-domain point `z` and a
batching challenge `ε`: whether six uniform fold challenges and positions of the law `zkQueries`
are in `B`. -/
noncomputable def idealCoins {n : Nat} (logInvRate : Nat)
    (B : Vector E n → List E → Level0Coins → Prop) (p : Vector E n) (z : List E) (ε : E) :
    ProbComp Prop :=
  ($ᵗ (Fin Whir.initialFold → E)) >>= fun a ↦
    zkQueries n logInvRate >>= fun positions ↦ pure (B p z ⟨ε, List.ofFn a, positions⟩)

/-! ## The events of the strategy's histories -/

/-- **A bad opening after an accepted answer to `plant`** with the out-of-domain point `z`: the
history starts with an answer to `announce` that claims a value that is not the data's, or gives
another out-of-domain point, or the challenges of level `0` of the script's moves are in `B`. -/
def EvAtt {n : Nat} (data : Vector K (2 ^ n)) (B : Vector E n → List E → Level0Coins → Prop)
    (z : List E) : GHistory n → Prop
  | ⟨.announce _, some (p, v, z')⟩ :: τ =>
    v ≠ evalWords data p.toList ∨ z ≠ z' ∨ B p z' (coinsOf (iopPart τ))
  | _ => False

/-- **A bad history of the strategy**: an answer to `plant` gives two points, or one that has not
`n + 2` coordinates; or the opening after the accepted one is bad (`EvAtt`). -/
def EvTail {n : Nat} (data : Vector K (2 ^ n)) (B : Vector E n → List E → Level0Coins → Prop) :
    GHistory n → Prop
  | ⟨.plant, z⟩ :: τ =>
    (z.1 ≠ z.2 ∨ z.1.length ≠ n + 2) ∨
      if (z.2.all fun x ↦ !inK x) = true then EvAtt data B z.1 τ else EvTail data B τ
  | _ => False

/-- The challenge that a move of the game is answered by, if it is the script's `sample`. -/
def sampleOf {n : Nat} : (q : GMove n) → q.Answer → Option E
  | .iop .sample, ε => some ε
  | _, _ => none

/-- **An edge holds the first round message at the opening's first challenge**: the step is the
answer `ε` to the script's `sample`, and an edge of the simulator after it has, in the first
three lanes of its input, the first round message's constant coefficient that the masks give on
the history at `ε` (`FirstCoeffHit`). -/
def Hit {n : Nat} (data : Vector K (2 ^ n)) (l : List (Vector K (2 ^ (n + 2))))
    (τ : GHistory n) (q : GMove n) (_ : GState n) (r : q.Answer) (st' : GState n) : Prop :=
  ∃ ε, sampleOf q r = some ε ∧ ∃ e ∈ st'.2.1.edges, FirstCoeffHit data l τ q (ε, headOf e.1)

/-! ## The error terms of the steps -/

/-- **The invariant of the simulator is lost**, in `M` calls from states of size `N`: a fresh
answer of `F` has a zero challenge, `1 / 2^192` a call; or its capacity is that of an earlier
answer or rooted state, or an inverse answer is seed-like or squeeze-like, at most
`(2 N + 2 M + 3) / 2^512` a call. -/
noncomputable def invErr (N M : Nat) : ℝ :=
  (M : ℝ) / 2 ^ 192 + (M : ℝ) * (2 * N + 2 * M + 3) / 2 ^ 512

/-- The cost of `plant` on an admitted layout is at most this: the hashes of a tree of at most
`2^30` leaves and the calls of the out-of-domain point, twice. -/
def plantCost : Nat := 2 ^ 32

/-- The cost of `announce` beside the distinguisher's is at most this: the out-of-domain point
and the seed of the claim. -/
def openCost : Nat := 2 ^ 10

/-- **The error of `plant`** from states of size `N`: the root of the planted tree is not fresh,
or an input of its out-of-domain point is not new (`2^5 (N + 2^31 + 1) / 2^320` together); and
the invariant of the simulator is lost. -/
noncomputable def plantErr (N : Nat) : ℝ := ((N : ℝ) + 2 ^ 32) / 2 ^ 315 + invErr N plantCost

/-- **The error of `announce`** from states of size `N`, for a distinguisher that chooses its
point in at most `Q₂` calls: an inverse answer is an input of the out-of-domain point, `32` of
them among `2^1600` states, a call; and the invariant of the simulator is lost. -/
noncomputable def announceErr (N Q₂ : Nat) : ℝ :=
  (Q₂ : ℝ) * 32 / 2 ^ 600 + invErr N (Q₂ + openCost)

/-- **An edge holds the first round message**: the edges at the opening's first challenge, at
most `N + Q₂ + 2^34` from states of size `N`, over `2^192`. -/
noncomputable def hitErr (N Q₂ : Nat) : ℝ := ((N : ℝ) + Q₂ + 2 ^ 34) / 2 ^ 192

/-- **The error of the opening after its first challenge** from states of size `N`: an input of
`π` is not new, its capacity that of an earlier input, at one of the calls of the opening, of
which the driver's budget allows fewer than `2^81`. -/
noncomputable def openErr (N : Nat) : ℝ := ((N : ℝ) + 2 ^ 40) / 2 ^ 380

end LeanPcs.Zk

end
