module

public import Security.LeanPcsZeroKnowledge
public import LeanVM.Pcs.Zk.WithHash
public import LeanVM.Protocol.Rpm.RpmRelabel
public import Common.Probability

/-!
# The zero-knowledge real world in the two-oracle random-oracle model

The real world of `LeanPcs.ZeroKnowledge` (`realWorld`) is a game of the two-oracle transfer
(`Common.keccak256_transfer2`) whose adversary part is the whole game: the distinguisher's three
phases and the honest prover, with its Merkle hashing (the leaves and nodes of its trees and of the
verifier's run inside `prove`) a call of Keccak-256 of its own (`Prover.commitWithHash`,
`Prover.proveWithHash`), and every other call of `π` (the out-of-domain points, the claim's IV, the
duplex, the grinds, the distinguisher's) a call of `π`.

* `zkGame`: the real world with Keccak-256 a call, on lanes (`ZSpec`); `zkAdversary`, the same on
  bytes, the transfer's adversary.
* `romWorld`: hybrid `H1`, the transfer's random-oracle world: `zkAdversary` with the
  indifferentiability simulator (`Common.advS2`) answering its calls of `π` and `π⁻¹`, against
  two independent random oracles, `H` for Keccak-256 and `F` for the simulator's other answers.
* `HonestCalls`: the honest prover's calls, at most `2^81` permutation calls for `commit` and for
  `prove` at a valid shape, a call of Keccak-256 counted by the blocks of its padded message.
* `real_close_rom2`: the real world and `romWorld` output `true` with probabilities within
  `(Q + 2^82)² / 2^508`, both ways, for a distinguisher of at most `Q` calls.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The real world with Keccak-256 a call -/

/-- **The real world, its hash and permutation given**, in any monad: the distinguisher and the
coins run through `lift`, the honest prover with the Merkle hash `H` and the permutation `F`. -/
def realWorldWith {m : Type → Type} [Monad m] (H : Bytes → m Digest256)
    (F : KeccakState → m KeccakState) (lift : ∀ {α : Type}, Rpm.Comp α → m α)
    (distinguisher : ZeroKnowledgeDistinguisher) : m Bool := do
  let choice ← lift distinguisher
  if choice.shape.Valid then
    let randomness ← lift (Rpm.liftCoins (sampleCommitRandomness choice.shape))
    match ← Prover.commitWithHash H F choice.shape choice.words randomness with
    | none => pure false
    | some committed =>
      let (point, decide) ← lift (choice.choosePoint committed.commitment)
      let coins ← lift (Rpm.liftCoins (sampleProveRandomness choice.shape))
      lift (decide (← Prover.proveWithHash H F committed point coins proverFuel))
  else
    pure false

/-- **The statement's real world** is `realWorldWith` at Keccak-256 over the model's `π`. -/
theorem realWorld_eq_with (distinguisher : ZeroKnowledgeDistinguisher) :
    realWorld distinguisher =
      realWorldWith (keccak256With Rpm.queryPermutation) Rpm.queryPermutation (fun c ↦ c)
        distinguisher := by
  sorry

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

include hpure hbind in
/-- **A monad morphism commutes with `realWorldWith`.** -/
theorem realWorldWith_natural (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)
    (lift : ∀ {α : Type}, Rpm.Comp α → m α) (distinguisher : ZeroKnowledgeDistinguisher) :
    φ (realWorldWith H F lift distinguisher) =
      realWorldWith (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) (fun c ↦ φ (lift c)) distinguisher := by
  sorry

end Natural

/-- **The game's oracles on lanes**: coins, Keccak-256 on bytes, `π` and `π⁻¹`. -/
abbrev ZSpec := unifSpec + ((Bytes →ₒ Digest256) + Common.permutationOracleSpec KeccakState)

/-- A call of Keccak-256. -/
def callH (data : Bytes) : OracleComp ZSpec Digest256 := liftM (ZSpec.query (.inr (.inl data)))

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

/-- **The real world with Keccak-256 a call**, on lanes. -/
def zkGame (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp ZSpec Bool :=
  realWorldWith callH callPi liftZ distinguisher

/-! ## On bytes: the transfer's adversary -/

/-- `ZSpec`'s queries on `common`'s byte oracles (`LeanVM.RpmVcv.RSpec`): a digest and a state
read on lanes. -/
def toRSpec : QueryImpl ZSpec (OracleComp LeanVM.RpmVcv.RSpec)
  | .inl n => liftM (LeanVM.RpmVcv.RSpec.query (.inl n))
  | .inr (.inl data) => Digest256.ofRpm <$>
      (liftM (LeanVM.RpmVcv.RSpec.query (.inr (.inl data))) :
        OracleComp LeanVM.RpmVcv.RSpec Common.DigestBytes)
  | .inr (.inr q) => LeanVM.RpmVcv.relP q

/-- **The transfer's adversary**: the whole real world, on bytes. -/
def zkAdversary (distinguisher : ZeroKnowledgeDistinguisher) :
    OracleComp LeanVM.RpmVcv.RSpec Bool :=
  simulateQ toRSpec (zkGame distinguisher)

/-- **The transfer game** of the real world: nothing before, the whole game as the adversary,
nothing after. -/
def zkTransferGame (distinguisher : ZeroKnowledgeDistinguisher) :
    OracleComp LeanVM.RpmVcv.D2Spec Bool :=
  Common.rpmGame2 (pure ()) (fun _ ↦ zkAdversary distinguisher) (fun _ a ↦ pure a)

/-- **Hybrid `H1`**: the real world in the two-oracle random-oracle model. The transfer's adversary
runs with the indifferentiability simulator (`Common.simulator2`) answering its calls of `π` and
`π⁻¹`; its Merkle hashing is the random oracle `H`; the simulator answers from `H` at the end of a
padded sponge path and from the random function `F` elsewhere. -/
noncomputable def romWorld (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp Bool :=
  Common.romRun2 (Common.advS2 Common.keccakPadding Common.KState.zero (zkAdversary distinguisher))

/-! ## The calls -/

/-- **The cost of a call of `ZSpec`** in permutation calls: a coin nothing, a call of Keccak-256
the blocks of its padded message, a call of `π` or `π⁻¹` one. -/
def zCost : ZSpec.Domain → Nat
  | .inl _ => 0
  | .inr (.inl data) => (Common.keccakPadding.pad data).length
  | .inr (.inr _) => 1

/-- **The honest prover's calls** at a valid shape (an interface for the count): `commit` with its
coins makes at most `2^81` permutation calls, and so does `prove` with its coins on the commitment
of words with such coins. -/
structure HonestCalls : Prop where
  commit : ∀ shape : Shape, shape.Valid → ∀ (words : Vector K (2 ^ shape.n)),
    ∀ randomness ∈ support (sampleCommitRandomness shape).toProbComp,
      Common.QueryCostAtMost (Prover.commitWithHash callH callPi shape words randomness) zCost (2 ^ 81)
  prove : ∀ shape : Shape, shape.Valid → ∀ committed : Prover.Committed shape,
    committed.randomness ∈ support (sampleCommitRandomness shape).toProbComp →
    ∀ (point : Vector E shape.n), ∀ coins ∈ support (sampleProveRandomness shape).toProbComp,
      Common.QueryCostAtMost (Prover.proveWithHash callH callPi committed point coins proverFuel) zCost
        (2 ^ 81)

/-- **The transfer game's permutation calls**: the distinguisher's `Q` and the honest prover's
`2^82`. -/
theorem zkTransferGame_cost (calls : HonestCalls) {distinguisher : ZeroKnowledgeDistinguisher}
    {Q : Nat} (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (zkTransferGame distinguisher)
      (Common.queryCost2 (Dg := Common.DigestBytes) Common.keccakPadding) (Q + 2 ^ 82) := by
  sorry

/-! ## The transfer -/

/-- **The real world is the transfer game's real world**, in distribution. -/
theorem realWorld_evalDistEq (distinguisher : ZeroKnowledgeDistinguisher) :
    Common.runWithRandomPermutation (Rpm.toOracleComp (realWorld distinguisher)) =ᵈ
      Common.realGame2 Common.keccakPadding Common.KState.zero (zkTransferGame distinguisher) := by
  sorry

/-- **From the real world to `H1`** (`real_close_rom2`): for a distinguisher of at most `Q` calls
of `π` and `π⁻¹` and an honest prover of at most `2^82` (`HonestCalls`), the real world against the
lazily sampled permutation and `romWorld` output `true` with probabilities within
`(Q + 2^82)² / 2^508`, both ways. -/
theorem real_close_rom2 (calls : HonestCalls) (distinguisher : ZeroKnowledgeDistinguisher)
    (Q : Nat) (hD : distinguisher.CallsAtMost Q) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) ≤
        Pr{let b ← romWorld distinguisher}[b = true] + ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let b ← romWorld distinguisher}[b = true] ≤
        ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
          ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 := by
  sorry

end LeanPcs.Zk

end
