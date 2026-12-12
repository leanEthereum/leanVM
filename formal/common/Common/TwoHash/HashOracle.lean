module

public import Common.TwoHash.Scheme

public import Common.TwoHash.Defs
@[expose] public section

/-!
# The model with a hash oracle, a proof device

The proofs reason with the hash as one more oracle on the tagged inputs (`XofInput`), answered by
the sponge over the same permutation at the cost of its permutation calls (`KSpecH`, `rpmGameH`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Common.TwoHash


open Common.TwoHash.Lane LeanVM.Semantics LeanVM.Protocol
open LeanVM.Semantics.Keccak (lane)
open LeanVM.Protocol.KeccakHash
  (rate padFirst padLast littleEndianLane absorbBlockWith wordBytes digestBytes keccak256With)

/-- The answer of the hash oracle: one block for Keccak-256, `i + 1` blocks for SHAKE256. -/
@[reducible] def XofAnswer : XofInput → Type
  | .inl _ => RateBytes
  | .inr (_, i) => Fin (i + 1) → RateBytes

abbrev xofSpec : OracleSpec XofInput := XofAnswer

/-- The answer of the hash oracle made of a list of blocks (missing blocks read as zero). -/
def XofAnswer.ofList : (m : XofInput) → List RateBytes → XofAnswer m
  | .inl _, blocks => blocks.headD (Vector.replicate 136 0)
  | .inr (_, i), blocks => fun j : Fin (i + 1) ↦ blocks.getD j.val (Vector.replicate 136 0)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `squeezeWith` with its number of blocks in the type, the blocks by index. -/
def squeezeV : (more : ℕ) → KeccakState → m (Fin (more + 1) → RateBytes)
  | 0, state => pure fun _ ↦ rateBytes state
  | more + 1, state => do
    let next ← π state
    let rest ← squeezeV more next
    pure (Fin.cons (rateBytes state) rest)

/-- The hash over a permutation `π` of the lanes, read block by block. -/
def xofHashLanes : (msg : XofInput) → m (XofAnswer msg)
  | .inl msg => do
    let state ← absorbWith π padFirst (msg.length / rate) (Vector.replicate 25 0) msg
    pure (rateBytes state)
  | .inr (msg, i) => do
    let state ← absorbWith π shakePadFirst (msg.length / rate) (Vector.replicate 25 0) msg
    squeezeV π i state

theorem squeezeWith_eq [LawfulMonad m] : ∀ (more : ℕ) (state : KeccakState),
    squeezeWith π more state = List.ofFn <$> squeezeV π more state
  | 0, state => by simp [squeezeWith, squeezeV]
  | more + 1, state => by
    simp only [squeezeWith, squeezeV, map_bind, map_pure, List.ofFn_cons]
    refine bind_congr fun next ↦ ?_
    rw [squeezeWith_eq more next, bind_map_left]

end With

/-- The first `L` bytes of a list of blocks (missing bytes read as zero). -/
def readBlocks (L : ℕ) (blocks : List RateBytes) : Vector UInt8 L :=
  Vector.ofFn fun j : Fin L ↦ (blocks.flatMap Vector.toList).getD j.val 0

/-- The oracles of the model with a hash oracle: coins, the hash on tagged inputs, `π` and `π⁻¹`. -/
abbrev KSpecH := unifSpec + (xofSpec + permutationOracleSpec KeccakState)

def permCallsH : KSpecH.Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => m.calls
  | .inr (.inr _) => 1

/-- The answers: the hash is the sponge over the lazily sampled permutation behind `π` and `π⁻¹`. -/
noncomputable def kImplH : QueryImpl KSpecH (StateT (PermutationEdges KeccakState) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.inl m) => xofHashLanes (fun x ↦ lazyRandomPermutation (.forward x)) m
  | .inr (.inr q) => lazyRandomPermutation q

noncomputable def runKH {α : Type} (G : OracleComp KSpecH α) : ProbComp α :=
  (simulateQ kImplH G).run' []

section SufCma

variable {R₁ R₂ K Seed PK SK Req Resp F : Type} (e₁ : DigestBytes ≃ R₁) (len : K → ℕ)
  (rd : K → List UInt8 → R₂)

/-- The two hashes as the hash oracle: the block's digest, or the first `len k` bytes of blocks. -/
def hashKH : QueryImpl (TwoHashSpec R₁ R₂ K) (OracleComp KSpecH)
  | .inl m => (fun block : RateBytes ↦ e₁ block.digest) <$>
      (liftM (KSpecH.query (.inr (.inl (.inl m)))) : OracleComp KSpecH RateBytes)
  | .inr (m, k) => (fun blocks : Fin ((len k - 1) / 136 + 1) → RateBytes ↦
        rd k (readBlocks (len k) (List.ofFn blocks)).toList) <$>
      (liftM (KSpecH.query (.inr (.inl (.inr (m, (len k - 1) / 136))))) :
        OracleComp KSpecH (Fin ((len k - 1) / 136 + 1) → RateBytes))

def signingOracleKH (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp) (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) :=
  QueryImpl.withLogging fun r ↦ simulateQ (hashKH e₁ len rd) (S.sign sk r)

/-- The RPM game with the hash oracle: an adversary that also queries the hash. -/
noncomputable def rpmGameH (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) : OracleComp KSpecH Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ (hashKH e₁ len rd) (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ (QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
      signingOracleKH e₁ len rd S sk) (main pk)).run
  let verified ← simulateQ (hashKH e₁ len rd) (S.verify pk forgery)
  return S.win log forgery && verified

noncomputable def rpmExperimentH (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) : ProbComp Bool :=
  runKH (rpmGameH e₁ len rd S main)

end SufCma

end Common.TwoHash
