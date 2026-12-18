module

public import LeanVM.Pcs.Zk.WithHash
public import Common.Shake
public import Common.Probability
public import Common.QueryCost

/-!
# The zero-knowledge real world in the two-oracle random-oracle model

The real world of `LeanPcs.ZeroKnowledge` (`realWorld`) is a game of the two-oracle transfer
(`Common.transfer2`, at the SHAKE padding) whose adversary part is the whole game: the
distinguisher's three phases and the honest prover in the zero-knowledge layout, with its Merkle
hashing (the leaves and nodes of its trees and of the verifier's run inside `prove`) a call of
SHAKE256-320 of its own (`Prover.Zk.commitH`, `Prover.Zk.proveH`), and every other call of `π`
(the out-of-domain point, the claim's seed, the duplex, the grinds, the distinguisher's) a call of
`π`.

* `realWorldWith`, `zkGame`: the real world with SHAKE256-320 a call, on lanes (`ZSpec`);
  `zkAdversary`, the same on bytes, the transfer's adversary.
* `romWorld`: hybrid `H1`, the transfer's random-oracle world: `zkAdversary` with the
  indifferentiability simulator (`Common.advS2`) answering its calls of `π` and `π⁻¹`, against two
  independent random oracles, `H` for SHAKE256-320 and `F` for the simulator's other answers.
* `real_close_rom`: the real world and `romWorld` output `true` with probabilities within
  `(Q + 2^82)² / 2^508`, both ways, for a distinguisher of at most `Q` calls.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The real world with SHAKE256-320 a call -/

/-- **The real world, its tree hash and permutation given**, in any monad: the distinguisher and
the coins run through `lift`, the honest prover with the tree hash `H` and the permutation `π`. -/
def realWorldWith {m : Type → Type} [Monad m] (H : Bytes → m Digest320)
    (π : KeccakState → m KeccakState) (lift : ∀ {α : Type}, Rpm.Comp α → m α)
    (distinguisher : ZeroKnowledgeDistinguisher) : m Bool := do
  let choice ← lift distinguisher
  if ZkValid choice.n choice.logInvRate then
    let masks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2))))
    match ← Prover.Zk.commitH H π choice.logInvRate choice.data masks with
    | none => pure false
    | some committed =>
      let (p, decide) ← lift (choice.choosePoint committed.commitment)
      lift (decide (← Prover.Zk.proveH H π committed p proverFuel))
  else
    pure false

/-- **The statement's real world** is `realWorldWith` at SHAKE256-320 over the model's `π`. -/
theorem realWorld_eq_with (distinguisher : ZeroKnowledgeDistinguisher) :
    realWorld distinguisher =
      realWorldWith (shake256_320With Rpm.queryPermutation) Rpm.queryPermutation (fun c ↦ c)
        distinguisher := by
  simp only [realWorld, realWorldWith, Prover.Zk.commit_eq_commitH, Prover.Zk.prove_eq_proveH]
  rfl

/-- **The game's oracles on lanes**: coins, SHAKE256-320 on bytes, `π` and `π⁻¹`. -/
abbrev ZSpec := unifSpec + ((Bytes →ₒ Digest320) + Common.permutationOracleSpec KeccakState)

/-- A call of SHAKE256-320. -/
def callH (data : Bytes) : OracleComp ZSpec Digest320 := liftM (ZSpec.query (.inr (.inl data)))

/-- A call `π x`. -/
def callPi (x : KeccakState) : OracleComp ZSpec KeccakState :=
  liftM (ZSpec.query (.inr (.inr (.forward x))))

/-- A query of the statement's model as one of `ZSpec`. -/
def askZ : (q : Rpm.Query) → OracleComp ZSpec q.Answer
  | .coin n => liftM (ZSpec.query (.inl n))
  | .permutation (.forward x) => liftM (ZSpec.query (.inr (.inr (.forward x))))
  | .permutation (.inverse y) => liftM (ZSpec.query (.inr (.inr (.inverse y))))

/-- A computation of the statement's model as one of `ZSpec`. -/
def liftZ {α : Type} (c : Rpm.Comp α) : OracleComp ZSpec α := c.interp askZ

/-- **The real world with SHAKE256-320 a call**, on lanes. -/
def zkGame (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp ZSpec Bool :=
  realWorldWith callH callPi liftZ distinguisher

/-! ## On bytes: the transfer's adversary -/

/-- The adversary's oracles in `common` (coins, SHAKE256-320, `π` and `π⁻¹`), on bytes. -/
abbrev RSpec := Common.dSpec Bytes Common.SDigest Common.SState

/-- The two random oracles of `common`, on bytes, with coins. -/
abbrev HFSpec := unifSpec + Common.hfSpec Bytes Common.SDigest Common.SState

/-- The two random oracles of `common`, on bytes: the hash and the permutation calls. -/
abbrev HFS := Common.hfSpec Bytes Common.SDigest Common.SState

/-- `ZSpec`'s queries on `common`'s byte oracles: a digest and a state read on lanes. -/
def toRSpec : QueryImpl ZSpec (OracleComp RSpec)
  | .inl n => liftM (RSpec.query (.inl n))
  | .inr (.inl data) => Digest320.ofRpm <$>
      (liftM (RSpec.query (.inr (.inl data))) : OracleComp RSpec Common.SDigest)
  | .inr (.inr q) => SState.ofRpm <$>
      (liftM (RSpec.query (.inr (.inr (permQueryToS q)))) : OracleComp RSpec Common.SState)

/-- **The transfer's adversary**: the whole real world, on bytes. -/
def zkAdversary (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp RSpec Bool :=
  simulateQ toRSpec (zkGame distinguisher)

/-- **Hybrid `H1`**: the real world in the two-oracle random-oracle model. The transfer's adversary
runs with the indifferentiability simulator (`Common.simulator2`) answering its calls of `π` and
`π⁻¹`; its Merkle hashing is the random oracle `H`; the simulator answers from `H` at the end of a
padded sponge path and from the random function `F` elsewhere. -/
noncomputable def romWorld (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp Bool :=
  Common.romRun2 (Common.advS2 Common.shakePadding Common.SState.zero (zkAdversary distinguisher))

/-! ## The calls -/

/-- **The cost of a call of `ZSpec`** in permutation calls: a coin nothing, a call of
SHAKE256-320 the blocks of its padded message, a call of `π` or `π⁻¹` one. -/
def zCost : ZSpec.Domain → Nat
  | .inl _ => 0
  | .inr (.inl data) => (Common.shakePadding.pad data).length
  | .inr (.inr _) => 1

/-- **The honest prover's calls** in the layout (an interface for the count): `commit` on at most
`zkAttempts` masks makes at most `2^81` permutation calls, and so does `prove`, a call of
SHAKE256-320 counted by the blocks of its padded message. -/
structure HonestCalls : Prop where
  commit : ∀ (n logInvRate : Nat), ZkValid n logInvRate → ∀ (data : Vector K (2 ^ n))
    (masks : List (Vector K (2 ^ (n + 2)))), masks.length ≤ zkAttempts →
    Common.QueryCostAtMost (Prover.Zk.commitH callH callPi logInvRate data masks) zCost (2 ^ 81)
  prove : ∀ (n logInvRate : Nat), ZkValid n logInvRate →
    ∀ (committed : Prover.Committed ⟨n + 2, logInvRate⟩) (p : Vector E n),
    Common.QueryCostAtMost (Prover.Zk.proveH callH callPi committed p proverFuel) zCost (2 ^ 81)

/-! ## The transfer -/

/-- **From the real world to `H1`**: for a distinguisher of at most `Q` calls of `π` and `π⁻¹`, the
real world against the lazily sampled permutation and `romWorld` output `true` with probabilities
within `(Q + 2^82)² / 2^508`, both ways. -/
def RealCloseRom : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) ≤
        Pr{let b ← romWorld distinguisher}[b = true] + ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let b ← romWorld distinguisher}[b = true] ≤
        ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
          ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508

set_option warningAsError false in
/-- The real world and `romWorld` are close (`RealCloseRom`). -/
theorem real_close_rom : RealCloseRom := by
  -- TODO(ZK, WP-T and WP-C): `Common.transfer2` at `Common.shakePadding` (its `Lawful` instance,
  -- the bound `q² / 2^508`), the lanes bridge of `shake256_320With` (as `keccak256With_rpm`), the
  -- game's cost `Q + 2^82` from the honest prover's calls, as the previous `real_close_rom2`.
  sorry

end LeanPcs.Zk

end
