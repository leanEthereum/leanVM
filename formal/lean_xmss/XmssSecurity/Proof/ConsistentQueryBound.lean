module

public import Common.FreshTable
public import Common.QueryCost
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.EvalDist.Monad.UniformTable
public import VCVio.OracleComp.QueryTracking.ExpectedQueryCount
public import VCVio.OracleComp.ProbComp
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.Constructions.SampleableType
public import Common.LoopWalk
public import Common.Message
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.ENNReal.Operations
public import VCVio.ProgramLogic.Relational.Basic
public import Mathlib.Data.BitVec
public import VCVio.OracleComp.QueryTracking.Unpredictability
public import VCVio.OracleComp.QueryTracking.SubSpec

/-! # The packed signature model and its oracle computation -/

@[expose] public section

/-!
## Computations resolved by a cache

`Resolves cache computation value` says the cache answers every query along the computation's run,
which then returns `value`. A lazy random-oracle run only grows its cache (`cache_le_of_run`) and
its final cache resolves the computation to its output (`resolves_of_run`); a larger cache still
resolves it (`Resolves.mono`).
-/

open OracleComp OracleSpec

namespace DeterministicSigning

variable {D R : Type} [DecidableEq D]

/-- All queries along this execution have the stated answers in the cache. -/
inductive Resolves (cache : QueryCache (D →ₒ R)) {α : Type} : OracleComp (D →ₒ R) α → α → Prop
  | pure (value : α) : Resolves cache (pure value) value
  | query (input : D) (answer : R) (hanswer : cache input = some answer)
      (next : R → OracleComp (D →ₒ R) α) (value : α)
      (tail : Resolves cache (next answer) value) :
      Resolves cache (liftM ((D →ₒ R).query input) >>= next) value

omit [DecidableEq D] in
theorem Resolves.mono {α : Type} {left right : QueryCache (D →ₒ R)}
    {computation : OracleComp (D →ₒ R) α} {value : α}
    (h : Resolves left computation value) (hle : left ≤ right) : Resolves right computation value := by
  induction h with
  | pure value => exact .pure value
  | query input answer hanswer next value _ ih => exact .query input answer (hle hanswer) next value ih

variable [SampleableType R]

theorem cache_le_of_run {α : Type} (computation : OracleComp (D →ₒ R) α)
    (before : QueryCache (D →ₒ R)) (result : α × QueryCache (D →ₒ R))
    (h : result ∈ support ((simulateQ randomOracle computation).run before)) : before ≤ result.2 := by
  induction computation using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at h
      subst result
      exact le_rfl
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at h
      obtain ⟨step, hstep, htail⟩ := h
      exact (QueryImpl.withCaching_cache_le _ input before step hstep).trans (ih step.1 step.2 result htail)

theorem query_caches (input : D) (before : QueryCache (D →ₒ R))
    (result : R × QueryCache (D →ₒ R))
    (h : result ∈ support ((randomOracle (spec := D →ₒ R) input).run before)) :
    result.2 input = some result.1 := by
  cases hc : before input with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, support_map] at h
      obtain ⟨answer, _, rfl⟩ := h
      exact QueryCache.cacheQuery_self _ _ _
  | some answer =>
      rw [QueryImpl.withCaching_run_some _ hc, mem_support_pure_iff] at h
      subst result
      exact hc

theorem resolves_of_run {α : Type} (computation : OracleComp (D →ₒ R) α)
    (before : QueryCache (D →ₒ R)) (result : α × QueryCache (D →ₒ R))
    (h : result ∈ support ((simulateQ randomOracle computation).run before)) :
    Resolves result.2 computation result.1 := by
  induction computation using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at h
      subst result
      exact .pure value
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at h
      obtain ⟨step, hstep, htail⟩ := h
      have hle := cache_le_of_run (next step.1) step.2 result htail
      exact .query input step.1 (hle (query_caches input before step hstep)) next result.1
        (ih step.1 step.2 result htail)

end DeterministicSigning
end

/-! ## Eval dist eq -/
@[expose] public section

/-! Elaboration aids for equality in distribution (`=ᵈ`). -/

universe v

/-- Elaborate both sides of `=ᵈ` against a common type, as `=` does, so a side whose monad is
only known from the other (a `do` block or `pure` in a `calc` step) elaborates. -/
macro_rules | `($a =ᵈ $b) => `(binrel% EvalDistEq $a $b)

/-- Syntactically equal computations are equal in distribution. -/
theorem EvalDistEq.of_eq {m : Type → Type v} [Monad m] [EvalDistSemantics m] {α : Type}
    {mx my : m α} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.rfl

/-- Overwriting one cell of a uniform table with an independent uniform value leaves the table
uniform, before any continuation. -/
theorem evalDistEq_uniformSample_bind_update {D R α : Type} [Finite D] [DecidableEq D] [Finite R]
    [Nonempty R] [SampleableType R] [SampleableType (D → R)] (t : D) (f : (D → R) → ProbComp α) :
    ($ᵗ R >>= fun u => $ᵗ (D → R) >>= fun g => f (Function.update g t u)) =ᵈ
      ($ᵗ (D → R) >>= f) := by
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  let : MeasurableSpace R := ⊤
  let : MeasurableSpace α := ⊤
  exact evalDist_bind_bind_update ($ᵗ R) ($ᵗ (D → R)) SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample t f

/-- Restricting a uniform table along an injection gives a uniform table. -/
theorem evalDistEq_uniformSample_map_comp_injective {A B R : Type} [Finite A] [Finite B]
    [Finite R] [Nonempty R] [SampleableType (A → R)] [SampleableType (B → R)]
    {e : A → B} (he : Function.Injective e) :
    ((fun g : B → R => g ∘ e) <$> ($ᵗ (B → R))) =ᵈ ($ᵗ (A → R)) :=
  let : MeasurableSpace R := ⊤
  EvalDistEq.of_evalDist_eq (evalDist_map_table_comp_injective ($ᵗ (A → R)) ($ᵗ (B → R))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample he)

open MeasureTheory in
/-- Continuation events within `ε` of each other at every possible output of a common prefix
stay within `ε` after the prefix. -/
theorem OracleComp.prEvent_bind_congr_le_add {ι : Type} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec] {α β : Type} {mx : OracleComp spec α}
    {my oc : α → OracleComp spec β} {q : β → Prop} {ε : ENNReal}
    (h : ∀ x ∈ support mx, Pr{let y ← my x}[q y] ≤ Pr{let y ← oc x}[q y] + ε) :
    Pr{let y ← mx >>= my}[q y] ≤ Pr{let y ← mx >>= oc}[q y] + ε := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  calc ∫⁻ x, Pr{let y ← my x}[q y] ∂𝒟[mx]
      ≤ ∫⁻ x, (Pr{let y ← oc x}[q y] + ε) ∂𝒟[mx] :=
        lintegral_mono_ae (OracleComp.ae_evalDist_of_forall_mem_support mx h)
    _ = (∫⁻ x, Pr{let y ← oc x}[q y] ∂𝒟[mx]) + ε * 𝒟[mx] Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ ≤ (∫⁻ x, Pr{let y ← oc x}[q y] ∂𝒟[mx]) + ε := by
        gcongr
        exact mul_le_of_le_one_right' prob_le_one
end

@[expose] public section

/-!
## The expected query count as a sum

VCVio's `OracleComp.expectedSimulatedQueryCount` (an integral against the output measure) read as a
sum over the outcomes of a `ProbComp` run, the form the proofs' other expectations
(`expectedSimulatedCost`, `expectedFinal`) take.
-/

open OracleSpec OracleComp ENNReal MeasureTheory

namespace XmssSecurity

/-- The expectation of a value over a `ProbComp` is the sum over its outcomes. -/
theorem lintegral_id_evalDist_map_eq_tsum {α : Type} (computation : ProbComp α) (f : α → ℝ≥0∞) :
    ∫⁻ r, r ∂𝒟[f <$> computation] = ∑' x, Pr{let y ← computation}[y = x] * f x := by
  let : MeasurableSpace α := ⊤
  rw [lintegral_evalDist_map computation .of_discrete measurable_id']
  exact lintegral_evalDist_eq_tsum computation f

variable {ι : Type} {spec : OracleSpec ι} {α β state : Type}
  (implementation : QueryImpl spec (StateT state ProbComp))
  (predicate : spec.Domain → Prop) [DecidablePred predicate]

theorem expectedSimulatedQueryCount_query_bind_tsum (input : spec.Domain)
    (next : spec.Range input → OracleComp spec α) (initialState : state) :
    expectedSimulatedQueryCount implementation predicate
        (liftM (spec.query input) >>= next) initialState =
      (if predicate input then 1 else 0) +
        ∑' result, Pr{let x ← (implementation input).run initialState}[x = result] *
          expectedSimulatedQueryCount implementation predicate (next result.1) result.2 := by
  rw [expectedSimulatedQueryCount_query_bind, lintegral_id_evalDist_map_eq_tsum]

/-- The expected count of a bind: the head's plus the expected continuation's. -/
theorem expectedSimulatedQueryCount_bind_tsum (head : OracleComp spec α)
    (continuation : α → OracleComp spec β) (initialState : state) :
    expectedSimulatedQueryCount implementation predicate (head >>= continuation) initialState =
      expectedSimulatedQueryCount implementation predicate head initialState +
        ∑' result, Pr{let x ← (simulateQ implementation head).run initialState}[x = result] *
          expectedSimulatedQueryCount implementation predicate (continuation result.1) result.2 := by
  rw [expectedSimulatedQueryCount_bind, lintegral_id_evalDist_map_eq_tsum]

end XmssSecurity
end

@[expose] public section

/-! The WOTS chain walk: the first-order form of the statement's monadic `chainWalk`, used by the proof's pure cache replays and extraction arguments. -/

namespace XmssSecurity.Wots

/-- Walk `steps` edges of a domain-separated hash chain starting at `position`. -/
def walk {α : Type} (step : Nat → α → α) : Nat → Nat → α → α
  | _, 0, value => value
  | position, steps + 1, value => step (position + steps) (walk step position steps value)

end XmssSecurity.Wots
end

@[expose] public section

/-!
## The leanXMSS model

The scheme of `LeanXmss/Scheme.lean` (`doc/lean_xmss`) with precomputed keys: one Merkle tree of
height 32 over the `2^32` one-time keys. Every hash input is byte for byte the one of `LeanXmss`.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-! ## The instance: parameters, types, and hash-input layout -/

def digestBits : Nat := 144
def hashOutputBits : Nat := 256
def publicParameterBits : Nat := 144
def randomnessBits : Nat := 144
/-- Encoding attempts per signature, `A_max`. -/
def signingAttemptLimit : Nat := 2 ^ 32
/-- The height `h` of the tree. -/
def treeHeight : Nat := 32
/-- Leaf indices `idx < 2^32`, the one-time keys. -/
def lifetime : Nat := 2 ^ treeHeight
def winternitzBits : Nat := 2
def chainLength : Nat := 2 ^ winternitzBits
def numChains : Nat := 72
def targetSum : Nat := 147


abbrev Digest := BitVec digestBits
abbrev HashOutput := BitVec hashOutputBits
abbrev Message := HashSig.Message
abbrev PublicParameter := BitVec publicParameterBits
abbrev Randomness := BitVec randomnessBits
/-- `idx < 2^32`, a one-time key. -/
abbrev LeafIndex := Fin lifetime
abbrev ChainIndex := Fin numChains
abbrev Digit := Fin chainLength
/-- A chain step; the tweak carries the step and the chain. -/
abbrev ChainStep := Fin (chainLength - 1)
/-- A level of the stored tree, `0` the leaves and `h` the root. -/
abbrev MerkleHeight := Fin (treeHeight + 1)
/-- A level of the authentication path, below the root; the tweak carries `level + 1`. -/
abbrev MerkleLevel := Fin treeHeight
/-- A node within a level. Level `ℓ` only uses the values below `2^(h - ℓ)`. -/
abbrev MerkleNode := Fin lifetime
abbrev Encoding := ChainIndex → Digit
abbrev HashInput := List UInt8

/-- Keep the first 144 output bits, the low bits of the little-endian bit vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- `pk = (root, P)`. -/
structure PublicKey where
  root : Digest
  parameter : PublicParameter

/-- The public parameter and the root, cached chain starts, chain values and tree nodes. -/
structure SecretKey where
  parameter : PublicParameter
  root : Digest
  chainStart : LeafIndex → ChainIndex → Digest
  chainValue : LeafIndex → ChainIndex → Digit → Digest
  treeValue : MerkleHeight → MerkleNode → Digest

/-- The randomizer, the chain values and the path. The leaf index travels with the request and the
forgery. -/
structure Signature where
  randomness : Randomness
  chainValue : ChainIndex → Digest
  authPath : Fin treeHeight → Digest
deriving DecidableEq

/-- Serialize a bit vector into a fixed number of bytes, least significant byte first. -/
def bytesLE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- Serialize a bit vector into a fixed number of bytes, most significant byte first. -/
def bytesBE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * (byteCount - 1 - index.val)) 8)

/-- The address of a hash call, FIPS 205's compressed address at layer and tree `0`: its type, its
key pair and two words. -/
structure TweakFields where
  type : BitVec 8
  keyPair : BitVec 32
  word2 : BitVec 32
  word3 : BitVec 32

/-- The 22 address bytes `0^8 || 0^64 || type || keyPair || word2 || word3`, big endian. -/
def fieldBytes (fields : TweakFields) : List UInt8 :=
  bytesBE 1 0 ++ bytesBE 8 0 ++ bytesBE 1 fields.type ++ bytesBE 4 fields.keyPair ++
    bytesBE 4 fields.word2 ++ bytesBE 4 fields.word3

/-- Convert the four integer fields to their fixed widths. -/
def tweakFields (type keyPair word2 word3 : Nat) : TweakFields :=
  ⟨BitVec.ofNat 8 type, BitVec.ofNat 32 keyPair, BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩

/-- The verification's addressed hash domains, FIPS 205's types `0` (a chain step), `1` (a leaf)
and `2` (a tree node). -/
inductive HashDomain where
  | chain (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
  | leaf (leafIndex : LeafIndex)
  | merkle (level : MerkleLevel) (node : MerkleNode)
deriving DecidableEq

/-- Serialize a typed hash domain into the fields of an address. -/
def hashDomainFields : HashDomain → TweakFields
  | .chain leafIndex chain step => tweakFields 0 leafIndex chain step
  | .leaf leafIndex => tweakFields 1 leafIndex 0 0
  | .merkle level node => tweakFields 2 0 (level.val + 1) node

/-- The exact 22 address bytes of a hash domain. -/
def tweakBytes (domain : HashDomain) : List UInt8 :=
  fieldBytes (hashDomainFields domain)

/-- The random-oracle input of every tweakable hash call: `P || A || payload`. -/
def tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (message : HashInput) : HashInput :=
  bytesLE 18 parameter ++ tweakBytes domain ++ message

/-! ### The target-sum code

`v = 72` digits of `w = 2` bits, all `2v = 144` bits of the digest; the code is the words of digit sum `T = 147`. -/

namespace TargetSum

/-- The digit sum of a word. -/
def sum (x : Encoding) : Nat := ∑ i, (x i).val

/-- Membership in the code `C`: digit sum `T`. -/
def Valid (x : Encoding) : Prop := sum x = targetSum

instance : DecidablePred Valid :=
  fun x => inferInstanceAs (Decidable (sum x = targetSum))

/-- Offset of a two-bit digit, FIPS 205's `base_2b`: digit `i` is bits `6 - 2 (i mod 4)` and
`7 - 2 (i mod 4)` of byte `⌊i / 4⌋`. -/
def digitOffset (i : ChainIndex) : Nat := 8 * (i.val / 4) + 6 - 2 * (i.val % 4)

/-- `x_i`, the two bits of the digest at the digit's offset. -/
def digestEncoding (digest : Digest) : Encoding :=
  fun i => (digest.extractLsb' (digitOffset i) winternitzBits).toFin

/-- A digest is a codeword when its `v` digits sum to `T`. -/
def decodeDigest (digest : Digest) : Option Encoding :=
  if Valid (digestEncoding digest) then some (digestEncoding digest) else none

/- A test of `Valid` on a digest's digits is decided by their sum, which the elaborator must not
evaluate when it reduces a decoding. -/
attribute [irreducible] sum

end TargetSum

/-! ## The algorithms

`Concrete` contains the hash and verification routines; `Seeded` contains key generation and signing. Hashing routines work in any monad with access to `HashSpec`. The experiment samples the master seed and charges every hash call, including repeated calls. Out-of-range branches only make the definitions total; honest algorithms never reach them. -/

/-- A hash query takes an arbitrary byte string and returns 32 bytes. -/
abbrev HashSpec := HashInput →ₒ HashOutput

/-- Private uniform sampling and the shared hash oracle. Only hash calls count toward the query budget. -/
abbrev OracleWorld := unifSpec + HashSpec

/-- Enter a query log into a cache, in order. -/
def extendHashCacheWithLog (initialCache : QueryCache HashSpec) :
    QueryLog HashSpec → QueryCache HashSpec
  | [] => initialCache
  | ⟨input, output⟩ :: tail =>
      extendHashCacheWithLog (initialCache.cacheQuery input output) tail

/-- The cache a query log records. -/
def hashCacheOfLog (log : QueryLog HashSpec) : QueryCache HashSpec :=
  extendHashCacheWithLog ∅ log

namespace Concrete

/-- The signed context: the 26 ASCII bytes `leanXMSS:n18:h32:w4v72T147`. -/
def encodingContext : HashInput :=
  [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0x3a, 0x6e, 0x31, 0x38, 0x3a, 0x68, 0x33, 0x32,
    0x3a, 0x77, 0x34, 0x76, 0x37, 0x32, 0x54, 0x31, 0x34, 0x37]

/-- `F = 0 || 26 || ctx`, FIPS 205's pure framing of the context, 28 bytes. -/
def encodingFrame : HashInput :=
  [0, UInt8.ofNat encodingContext.length] ++ encodingContext

/-- The digest's input `rho || P || root || F || m || BE_32(idx)`, 122 bytes. Unaddressed, it is
separated from every addressed input by its length. -/
def encodingHashInput (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) : HashInput :=
  bytesLE 18 randomness ++ bytesLE 18 parameter ++ bytesLE 18 root ++ encodingFrame ++
    message.bytes.toList ++ bytesBE 4 (BitVec.ofNat 32 leafIndex.val)

/-- A value's 18 bytes. -/
def valueBytes (value : Digest) : HashInput :=
  bytesLE 18 value

/-- `pk_0 || ... || pk_{v-1}`. -/
def leafPayload (endpoints : ChainIndex → Digest) : HashInput :=
  (List.ofFn endpoints).flatMap valueBytes

/-- The two children of a Merkle node. -/
def nodePayload (left right : Digest) : HashInput :=
  valueBytes left ++ valueBytes right

/-- Run the `n` computations in index order and collect their results. -/
def sequenceFin {α : Type _} {m : Type → Type} [Monad m] {n : Nat}
    (computation : Fin n → m α) : m (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | n + 1 => do
      let head ← computation 0
      let tail ← sequenceFin fun index : Fin n => computation index.succ
      return Fin.cases head tail

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- One query to the random oracle `H`. -/
def oracleHash (input : HashInput) : m HashOutput :=
  HasQuery.query (spec := HashSpec) (m := m) input

/-- `Th(P, A, M) = Truncate_n(H(P || A || M))`. -/
def tweakableHash
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) : m Digest := do
  let output ← oracleHash (tweakableHashInput parameter domain payload)
  return truncateHash output

/-- The digest `D` of `IncEnc(P, root, m, rho, idx)`. -/
def encodingHash (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) : m Digest := do
  let output ← oracleHash (encodingHashInput parameter root leafIndex message randomness)
  return truncateHash output

/-- One chain step, at the address of chain `i` and step `step`. -/
def chainHash (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) : m Digest :=
  tweakableHash parameter (.chain leafIndex chain step) (valueBytes value)

/-- `X_{0,idx}`, the hash of the `v` public values. -/
def leafHash (parameter : PublicParameter) (leafIndex : LeafIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHash parameter (.leaf leafIndex) (leafPayload endpoints)

/-- `X_{level+1,node}` from its two children. -/
def nodeHash (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (left right : Digest) : m Digest :=
  tweakableHash parameter (.merkle level node) (nodePayload left right)

/-! ### Verification -/

/-- `A_level`, or `0` above the tree. -/
def signaturePath (signature : Signature) (level : Nat) : Digest :=
  if hlevel : level < treeHeight then signature.authPath ⟨level, hlevel⟩ else 0

/-- `Chain_{i,idx}(P, start, steps, value)`: the step onto position `start + steps + 1` carries step `start + steps` and chain `i` in its address. -/
def chainWalk (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex) :
    Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | position, steps + 1, value => do
      let previous ← chainWalk parameter leafIndex chain position steps value
      if hposition : position + steps < chainLength - 1 then
        chainHash parameter leafIndex chain ⟨position + steps, hposition⟩ previous
      else
        pure 0

/-- The verifier's half of a chain: walk the remaining `2^w - 1 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (digit : Digit) (value : Digest) : m Digest :=
  chainWalk parameter leafIndex chain digit.val (chainLength - 1 - digit.val) value

/-- `pk'_{idx,i}` for every chain. -/
def recoverEndpoints (parameter : PublicParameter) (leafIndex : LeafIndex)
    (encoding : Encoding) (signature : Signature) :
    m (ChainIndex → Digest) :=
  sequenceFin fun chain =>
    recoverChain parameter leafIndex chain (encoding chain) (signature.chainValue chain)

/-- The index of the Merkle node on the path of `leafIndex` one level above `level`. -/
def nodeIndex (leafIndex : LeafIndex) (level : Nat) : MerkleNode :=
  ⟨leafIndex.val / 2 ^ (level + 1), by
    have hle := Nat.div_le_self leafIndex.val (2 ^ (level + 1))
    exact hle.trans_lt leafIndex.isLt⟩

/-- `Z_{level+1}` from `Z_level` and `A_level`, in the order bit `level` of the leaf index dictates. -/
def authenticationNodeHash (parameter : PublicParameter) (leafIndex : LeafIndex)
    (level : Nat) (current sibling : Digest) : m Digest :=
  if hlevel : level < treeHeight then
    if leafIndex.val.testBit level then
      nodeHash parameter ⟨level, hlevel⟩ (nodeIndex leafIndex level) sibling current
    else
      nodeHash parameter ⟨level, hlevel⟩ (nodeIndex leafIndex level) current sibling
  else
    pure 0

/-- `Z_levels`, folded up from the leaf `Z_0`. -/
def authenticationRoot (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signature : Signature) : Nat → Digest → m Digest
  | 0, leaf => pure leaf
  | levels + 1, leaf => do
      let current ← authenticationRoot parameter leafIndex signature levels leaf
      authenticationNodeHash parameter leafIndex levels current (signaturePath signature levels)

/-- Fold the leaf up to the root and compare it with the public key. -/
def verifyAfterLeaf
    (publicKey : PublicKey) (leafIndex : LeafIndex) (signature : Signature) (leaf : Digest) : m Bool := do
  let root ← authenticationRoot publicKey.parameter leafIndex signature treeHeight leaf
  return decide (root = publicKey.root)

/-- `Ver(pk, idx, m, sigma)`. -/
def verify (publicKey : PublicKey) (leafIndex : LeafIndex)
    (message : Message) (signature : Signature) : m Bool := do
  let digest ← encodingHash publicKey.parameter publicKey.root leafIndex message signature.randomness
  let some encoding := TargetSum.decodeDigest digest | return false
  let endpoints ← recoverEndpoints publicKey.parameter leafIndex encoding signature
  let leaf ← leafHash publicKey.parameter leafIndex endpoints
  verifyAfterLeaf publicKey leafIndex signature leaf

/-! ### Precomputed chains and tree -/

/-- `pk_{idx,i} = Chain(P, 0, 2^w - 1, sk_{idx,i})` for every chain. -/
def oneTimePublicKey (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) : m (ChainIndex → Digest) :=
  sequenceFin fun chain =>
    chainWalk parameter leafIndex chain 0 (chainLength - 1) (secret leafIndex chain)

/-- `X_{0,idx}` from the secrets. -/
def leafAt (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) : m Digest := do
  let endpoints ← oneTimePublicKey parameter secret leafIndex
  leafHash parameter leafIndex endpoints

/-- A natural read as a node index. -/
def merkleNodeOfNat (value : Nat) : MerkleNode :=
  ⟨value % lifetime,
    Nat.mod_lt _ (by simp [lifetime])⟩

/-- `2j` or `2j + 1`. -/
def childNode (node : MerkleNode) (right : Bool) : MerkleNode :=
  merkleNodeOfNat (2 * node.val + if right then 1 else 0)

/-- `X_{levels,node}`, the Merkle tree over the one-time leaves. -/
def treeNode (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    Nat → MerkleNode → m Digest
  | 0, node => leafAt parameter secret node
  | levels + 1, node => do
      let left ← treeNode parameter secret levels (childNode node false)
      let right ← treeNode parameter secret levels (childNode node true)
      if hlevel : levels < treeHeight then
        nodeHash parameter ⟨levels, hlevel⟩ node left right
      else
        pure 0

/-- The public root is node `0` of level `h`. -/
def rootNode : MerkleNode :=
  ⟨0, by simp [lifetime]⟩

/-- The honest computation of key generation: the tree's root. -/
def honestKeygen (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    m Digest :=
  treeNode parameter secret treeHeight rootNode

/-- Answer a hash query from a recorded query cache, and by 0 for an unrecorded input. -/
def replayHash (cache : QueryCache HashSpec) : QueryImpl HashSpec Id :=
  fun input => (cache input).getD 0

/-- Compute the stored chain values and nodes by replaying the key-generation query log. -/
def precomputedSecretKey (parameter : PublicParameter) (root : Digest)
    (secret : LeafIndex → ChainIndex → Digest) (cache : QueryCache HashSpec) :
    SecretKey where
  parameter := parameter
  root := root
  chainStart := secret
  chainValue := fun leafIndex chain digit =>
    evalWithAnswerFn (replayHash cache)
      (chainWalk parameter leafIndex chain 0 digit.val (secret leafIndex chain) :
        OracleComp HashSpec Digest)
  treeValue := fun height node =>
    evalWithAnswerFn (replayHash cache)
      (treeNode parameter secret height.val node : OracleComp HashSpec Digest)

/-! ### Signing -/

/-- `floor(idx / 2^level) xor 1`, the sibling on the path. -/
def authenticationPathNode (leafIndex : LeafIndex) (level : MerkleLevel) : MerkleNode :=
  merkleNodeOfNat (Nat.xor (leafIndex.val / 2 ^ level.val) 1)

/-- The signature once the encoding is found. -/
def precomputedSignWithEncoding (secretKey : SecretKey) (leafIndex : LeafIndex)
    (randomness : Randomness) (encoding : Encoding) : Signature :=
  { randomness := randomness
    chainValue := fun chain => secretKey.chainValue leafIndex chain (encoding chain)
    authPath := fun level => secretKey.treeValue level.castSucc (authenticationPathNode leafIndex level) }

/-- A randomizer read big-endian: its 18 little-endian bytes reversed. -/
def reverseRandomness (randomness : Randomness) : Randomness :=
  HashSig.ofLittleEndianBytes 18 (HashSig.littleEndianBytes 18 randomness).reverse

/-- Trial `trial` from the base `base`: `base + trial` with both read big-endian, modulo
`2^144`. -/
def trialRandomness (base : Randomness) (trial : Nat) : Randomness :=
  reverseRandomness (reverseRandomness base + BitVec.ofNat randomnessBits trial)

/-- One attempt: hash once, and sign if the digest encodes. -/
def precomputedSignAttempt (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) : m (Option Signature) := do
  let digest ← encodingHash secretKey.parameter secretKey.root leafIndex message randomness
  let some encoding := TargetSum.decodeDigest digest | return none
  return some (precomputedSignWithEncoding secretKey leafIndex randomness encoding)

attribute [irreducible] verifyAfterLeaf treeNode

end Concrete

end XmssSecurity
end

@[expose] public section

/-!
## The model's signing requests and forgeries

The requests, forgeries and signing transcripts of the model's SUF-CMA game (`Proof/ConsistentQueryBound.lean`) for the scheme in `Scheme.lean`.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-! ## The security experiment -/

/-- A signing request contains a 32-bit leaf index and a 32-byte message. -/
structure SignRequest where
  leafIndex : LeafIndex
  message : Message
deriving DecidableEq

/-- A claimed forgery: a leaf index, a message, and a signature. -/
structure Forgery where
  leafIndex : LeafIndex
  message : Message
  signature : Signature

/-- The request a forgery claims to answer. -/
def Forgery.request (forgery : Forgery) : SignRequest :=
  ⟨forgery.leafIndex, forgery.message⟩

/-- The signing oracle answers a request with either a signature or `none` if the signer fails. -/
abbrev SigningSpec := SignRequest →ₒ Option Signature

namespace SigningTranscript

/-- A signing transcript is valid exactly when no leaf index occurs twice. Thus the adversary may make adaptive signing requests, but may not request two signatures at the same leaf index. -/
def Valid (log : QueryLog SigningSpec) : Prop :=
  (log.map fun entry => entry.1.leafIndex).Nodup

instance (log : QueryLog SigningSpec) : Decidable (Valid log) :=
  inferInstanceAs (Decidable ((log.map fun entry => entry.1.leafIndex).Nodup))

/-- The signer returned the claimed forgery exactly when the transcript contains the same leaf index, message, and signature. A different signature for a signed message is therefore a valid strong forgery. -/
def Contains (log : QueryLog SigningSpec) (forgery : Forgery) : Prop :=
  ∃ entry ∈ log, entry.1 = forgery.request ∧ entry.2 = some forgery.signature

instance (log : QueryLog SigningSpec) (forgery : Forgery) : Decidable (Contains log forgery) :=
  inferInstanceAs
    (Decidable (∃ entry ∈ log, entry.1 = forgery.request ∧ entry.2 = some forgery.signature))

end SigningTranscript

end XmssSecurity
end

@[expose] public section

namespace XmssSecurity

def verificationChainHashes : Nat := numChains * (chainLength - 1) - targetSum

namespace TargetSum

open scoped BigOperators

def PointwiseLE (x y : Encoding) : Prop := ∀ i, x i ≤ y i

def Incomparable (x y : Encoding) : Prop := ¬PointwiseLE x y ∧ ¬PointwiseLE y x

def verificationWork (x : Encoding) : Nat :=
  ∑ i, (chainLength - 1 - (x i).val)

/-- The verifier's domain-separated WOTS chain positions for one encoding. -/
abbrev SuffixPosition (x : Encoding) :=
  Σ i : ChainIndex, Fin (chainLength - 1 - (x i).val)

/-- Every valid encoding makes the verifier walk exactly `verificationChainHashes` WOTS chain edges. -/
theorem verificationWork_eq (x : Encoding) (hx : Valid x) :
    verificationWork x = verificationChainHashes := by
  unfold Valid sum at hx
  unfold verificationWork verificationChainHashes
  rw [Finset.sum_tsub_distrib Finset.univ]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact congrArg (numChains * (chainLength - 1) - ·) hx
  · intro i _
    exact Nat.le_pred_of_lt (x i).isLt

theorem card_suffixPosition (x : Encoding) (hx : Valid x) :
    Fintype.card (SuffixPosition x) = verificationChainHashes := by
  rw [Fintype.card_sigma]
  simpa [verificationWork] using verificationWork_eq x hx

noncomputable def enumerateSuffixPositions (x : Encoding) (hx : Valid x) :
    SuffixPosition x ≃ Fin verificationChainHashes :=
  Fintype.equivFinOfCardEq (card_suffixPosition x hx)

/-! A digest is its `v = 72` two-bit digits: `digestEncoding` is injective, and a digest decodes to
its digits when they are a codeword (`decodeDigest_eq_some_iff`). -/

theorem digestEncoding_injective : Function.Injective digestEncoding := by
  intro left right hencoding
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have hbelow144 : bit < 144 := by simpa [digestBits] using hbit
  let chain : ChainIndex := ⟨4 * (bit / 8) + (3 - bit % 8 / 2), by
    change 4 * (bit / 8) + (3 - bit % 8 / 2) < 72
    omega⟩
  let offsetBit := bit % winternitzBits
  have hoffsetBit : offsetBit < winternitzBits := Nat.mod_lt bit (by decide)
  have hoffset : digitOffset chain + offsetBit = bit := by
    unfold digitOffset
    change 8 * ((4 * (bit / 8) + (3 - bit % 8 / 2)) / 4) + 6 -
      2 * ((4 * (bit / 8) + (3 - bit % 8 / 2)) % 4) + bit % 2 = bit
    omega
  have hextract :
      left.extractLsb' (digitOffset chain) winternitzBits =
        right.extractLsb' (digitOffset chain) winternitzBits := by
    apply BitVec.toFin_injective
    exact congrFun hencoding chain
  have hlocalBit := congrArg (fun value => value.getLsbD offsetBit) hextract
  simpa [BitVec.getLsbD_extractLsb', hoffsetBit, hoffset] using hlocalBit

theorem decodeDigest_eq_some_iff {digest : Digest} {x : Encoding} :
    decodeDigest digest = some x ↔ digestEncoding digest = x ∧ Valid x := by
  unfold decodeDigest
  by_cases hvalid : Valid (digestEncoding digest)
  · rw [ite_eq_left hvalid]
    simp only [Option.some.injEq]
    exact ⟨fun h => ⟨h, h ▸ hvalid⟩, fun h => h.1⟩
  · rw [ite_eq_right hvalid]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hdigits, hx⟩
    exact hvalid (hdigits ▸ hx)

theorem decodeDigest_zero_eq_none : decodeDigest (0 : Digest) = none := by
  cases hdecode : decodeDigest (0 : Digest) with
  | none => rfl
  | some encoding =>
      exfalso
      have hview := decodeDigest_eq_some_iff.mp hdecode
      rw [← hview.1] at hview
      have hsum : sum (digestEncoding (0 : Digest)) = 0 := by
        unfold sum
        apply Finset.sum_eq_zero
        intro chain _
        simp [digestEncoding]
      unfold Valid at hview
      rw [hsum] at hview
      exact (by decide : (0 : Nat) ≠ targetSum) hview.2

/-- A valid target-sum encoding determines one exact 144-bit digest. -/
theorem digest_eq_of_decodeDigest_eq_some {left right : Digest} {x : Encoding}
    (hleft : decodeDigest left = some x) (hright : decodeDigest right = some x) :
  left = right := by
  apply digestEncoding_injective
  rw [(decodeDigest_eq_some_iff.mp hleft).1, (decodeDigest_eq_some_iff.mp hright).1]

/-- Two distinct encoding-hash inputs decoding to the same valid encoding form a target collision. -/
theorem hash_collision_of_same_decodedEncoding {α : Type} (hash : α → Digest)
    {left right : α} {x : Encoding} (hne : left ≠ right)
    (hleft : decodeDigest (hash left) = some x)
    (hright : decodeDigest (hash right) = some x) :
    left ≠ right ∧ hash left = hash right :=
  ⟨hne, digest_eq_of_decodeDigest_eq_some hleft hright⟩

theorem eq_of_pointwiseLE_of_valid {x y : Encoding} (hx : Valid x) (hy : Valid y)
    (hxy : PointwiseLE x y) : x = y := by
  by_contra hne
  have hlt : ∃ i ∈ Finset.univ, (x i).val < (y i).val := by
    by_contra h
    push Not at h
    apply hne
    funext i
    exact Fin.ext (Nat.le_antisymm (hxy i) (h i (Finset.mem_univ i)))
  have hsum : sum x < sum y := by
    unfold sum
    apply Finset.sum_lt_sum
    · intro i _
      exact hxy i
    · exact hlt
  exact (Nat.ne_of_lt hsum) (hx.trans hy.symm)

theorem incomparable_of_valid_of_ne {x y : Encoding} (hx : Valid x) (hy : Valid y)
    (hne : x ≠ y) : Incomparable x y := by
  constructor
  · exact fun hxy => hne (eq_of_pointwiseLE_of_valid hx hy hxy)
  · exact fun hyx => hne (eq_of_pointwiseLE_of_valid hy hx hyx).symm

/-- A different valid encoding moves backward on at least one chain. -/
theorem exists_forged_lt_signed {signedEncoding forgedEncoding : Encoding}
    (hsigned : Valid signedEncoding) (hforged : Valid forgedEncoding)
    (hne : signedEncoding ≠ forgedEncoding) :
    ∃ i, forgedEncoding i < signedEncoding i := by
  have hnot := (incomparable_of_valid_of_ne hsigned hforged hne).1
  simpa only [PointwiseLE, not_forall, not_le] using hnot

end TargetSum

end XmssSecurity
end

/-! ## Bad event -/
@[expose] public section

/-!
## A 256-bit oracle answer as a high part and a digest

A random-oracle answer is 256 bits, and the scheme keeps its low 144 bits (`truncateHash`).
`hashOutputEquivDigestPair` splits an answer into an independent 112-bit high part and that digest:
a uniform answer gives two independent uniform parts
(`evalDist_split_uniformHashOutput_eq_independent`) and a uniform digest
(`evalDist_truncate_uniformHashOutput`). Choosing the digest first and then a uniform high half
(`sampledHashOutputWithDigest`) is distributed as a uniform answer with its truncation
(`evalDist_sampledHashOutputWithDigest_eq_uniform`), which lets a proof program a digest in place
of an oracle answer. Exactly `2^112` answers truncate to a given digest (`card_matchingOutputs`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-- The bits of an oracle answer above its digest. -/
def highBits : Nat := hashOutputBits - digestBits

/-- The part of an oracle answer above its digest. -/
abbrev HighPart := BitVec highBits

theorem hashOutputBits_eq : hashOutputBits = highBits + digestBits := by
  decide

/-- A 256-bit oracle output viewed as its high part and a digest; `truncateHash` keeps the digest. -/
def splitHashOutput (output : HashOutput) : BitVec (highBits + digestBits) :=
  output.cast hashOutputBits_eq

end XmssSecurity

namespace XmssSecurity.Rom

theorem card_hashOutput : Fintype.card HashOutput = 2 ^ hashOutputBits := by
  simp

def joinDigest (high : HighPart) (low : Digest) : HashOutput :=
  (high ++ low).cast hashOutputBits_eq.symm

def highDigest (output : HashOutput) : HighPart :=
  (splitHashOutput output).extractLsb' digestBits highBits

def digestFiberEquiv (target : Digest) :
    HighPart ≃ {output : HashOutput // truncateHash output = target} where
  toFun high := ⟨joinDigest high target, by
    change BitVec.extractLsb' 0 digestBits (high ++ target) = target
    exact BitVec.extractLsb'_append_eq_right⟩
  invFun output := highDigest output.val
  left_inv high := by
    change BitVec.extractLsb' digestBits highBits (high ++ target) = high
    exact BitVec.extractLsb'_append_eq_left
  right_inv output := by
    apply Subtype.ext
    calc
      joinDigest (highDigest output.val) target =
          joinDigest (highDigest output.val) (truncateHash output.val) := by
        rw [output.property]
      _ = (splitHashOutput output.val).cast hashOutputBits_eq.symm :=
        congrArg (BitVec.cast hashOutputBits_eq.symm)
          (BitVec.extractLsb'_append_extractLsb' (x := splitHashOutput output.val))
      _ = output.val := by simp [splitHashOutput]

/-- A 256-bit random-oracle answer is equivalently an independent high part and the 144-bit digest used by XMSS. -/
def hashOutputEquivDigestPair : HashOutput ≃ HighPart × Digest where
  toFun output := (highDigest output, truncateHash output)
  invFun halves := joinDigest halves.1 halves.2
  left_inv output := by
    calc
      joinDigest (highDigest output) (truncateHash output) =
          (splitHashOutput output).cast hashOutputBits_eq.symm :=
        congrArg (BitVec.cast hashOutputBits_eq.symm)
          (BitVec.extractLsb'_append_extractLsb' (x := splitHashOutput output))
      _ = output := by simp [splitHashOutput]
  right_inv halves := by
    apply Prod.ext
    · change BitVec.extractLsb' digestBits highBits (halves.1 ++ halves.2) = halves.1
      exact BitVec.extractLsb'_append_eq_left
    · change BitVec.extractLsb' 0 digestBits (halves.1 ++ halves.2) = halves.2
      exact BitVec.extractLsb'_append_eq_right

noncomputable def independentDigestHalves : ProbComp (HighPart × Digest) := do
  let high ← $ᵗ HighPart
  let low ← $ᵗ Digest
  return (high, low)

/-- Splitting a uniform 256-bit answer gives an independent uniform high part and digest. -/
theorem evalDist_split_uniformHashOutput_eq_independent :
    (hashOutputEquivDigestPair <$> ($ᵗ HashOutput)) =ᵈ independentDigestHalves := by
  calc
    (hashOutputEquivDigestPair <$> ($ᵗ HashOutput)) =ᵈ ($ᵗ (HighPart × Digest)) :=
      SampleableType.map_uniformSample_evalDistEq_of_bijective
        hashOutputEquivDigestPair.bijective
    _ =ᵈ independentDigestHalves := by
      unfold independentDigestHalves
      rw [SampleableType.uniformSample_prod_eq_bind]

/-- Truncating a uniform 256-bit answer gives a uniform XMSS digest. -/
theorem evalDist_truncate_uniformHashOutput :
    (truncateHash <$> ($ᵗ HashOutput)) =ᵈ ($ᵗ Digest) := by
  calc
    (truncateHash <$> ($ᵗ HashOutput)) =ᵈ
        (Prod.snd <$> (hashOutputEquivDigestPair <$> ($ᵗ HashOutput))) := by
      simp [Functor.map_map, hashOutputEquivDigestPair]
    _ =ᵈ (Prod.snd <$> independentDigestHalves) :=
      evalDist_split_uniformHashOutput_eq_independent.map _
    _ =ᵈ ($ᵗ Digest) := by
      unfold independentDigestHalves
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply, bind_pure]
      exact OracleComp.EvalDistEq.bind_const _ _

/-- Sample a 256-bit oracle answer whose low XMSS digest is fixed while its high part remains uniform. -/
noncomputable def sampleHashOutputWithDigest (target : Digest) :
    ProbComp HashOutput :=
  (fun high => hashOutputEquivDigestPair.symm (high, target)) <$>
    ($ᵗ HighPart)

@[simp]
noncomputable def sampledHashOutputWithDigest :
    ProbComp (Digest × HashOutput) := do
  let low ← $ᵗ Digest
  let output ← sampleHashOutputWithDigest low
  return (low, output)

/-- A programmed answer together with its chosen low digest has the same joint distribution as a uniform answer together with its truncation. -/
theorem evalDist_sampledHashOutputWithDigest_eq_uniform :
    sampledHashOutputWithDigest =ᵈ ((fun output : HashOutput => (truncateHash output, output)) <$>
        ($ᵗ HashOutput)) := by
  calc
    (sampledHashOutputWithDigest) =ᵈ
        ($ᵗ HighPart >>= fun high =>
          $ᵗ Digest >>= fun low =>
            pure (low, hashOutputEquivDigestPair.symm (high, low))) := by
      unfold sampledHashOutputWithDigest sampleHashOutputWithDigest
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ ((fun halves : HighPart × Digest =>
          (halves.2, hashOutputEquivDigestPair.symm halves)) <$>
        independentDigestHalves) := by
      simp [independentDigestHalves, map_eq_bind_pure_comp, bind_assoc]
    _ =ᵈ ((fun halves : HighPart × Digest =>
          (halves.2, hashOutputEquivDigestPair.symm halves)) <$>
        (hashOutputEquivDigestPair <$> ($ᵗ HashOutput))) :=
      evalDist_split_uniformHashOutput_eq_independent.symm.map _
    _ =ᵈ ((fun output : HashOutput => (truncateHash output, output)) <$>
        ($ᵗ HashOutput)) := by
      have hfunction :
          (fun halves : HighPart × Digest =>
            (halves.2, hashOutputEquivDigestPair.symm halves)) ∘
              hashOutputEquivDigestPair =
            (fun output : HashOutput => (truncateHash output, output)) := by
        funext output
        apply Prod.ext
        · rfl
        · exact hashOutputEquivDigestPair.symm_apply_apply output
      rw [Functor.map_map]
      exact .of_eq (congrArg (· <$> ($ᵗ HashOutput)) hfunction)


/-- A programmed low digest and its independent high half may be replaced by one ordinary random-oracle output inside any continuation. -/
theorem evalDist_sampledHashOutputWithDigest_bind_eq_uniform_bind {α : Type _}
    (continuation : Digest × HashOutput → ProbComp α) :
    (sampledHashOutputWithDigest >>= continuation) =ᵈ
      ($ᵗ HashOutput >>= fun output =>
        continuation (truncateHash output, output)) := by
  calc
    (sampledHashOutputWithDigest >>= continuation) =ᵈ
        (((fun output : HashOutput => (truncateHash output, output)) <$>
          ($ᵗ HashOutput)) >>= continuation) :=
      evalDist_sampledHashOutputWithDigest_eq_uniform.bind_left _

    _ =ᵈ ($ᵗ HashOutput >>= fun output =>
          continuation (truncateHash output, output)) := by
      simp [map_eq_bind_pure_comp, bind_assoc]

def matchingOutputs (target : Digest) : Finset HashOutput :=
  Finset.univ.filter (truncateHash · = target)

theorem card_matchingOutputs (target : Digest) :
    (matchingOutputs target).card = 2 ^ highBits := by
  rw [show matchingOutputs target = Finset.univ.filter (truncateHash · = target) from rfl]
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr (digestFiberEquiv target)).symm.trans (by simp)

end XmssSecurity.Rom
end

@[expose] public section

/-!
## The model's SUF-CMA game

`romImpl` answers hash queries by the lazy random oracle and forwards uniform sampling. A `Scheme`
has key generation, a signer and a verifier; an `Adversary` gets the public key, the random oracle
and the logged `signingOracle`. `forgeAdvantage` is the probability, from an empty cache, that the
adversary's forgery verifies with a valid transcript that does not contain it, and `countedRomImpl`
counts each hash call.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

namespace Concrete

abbrev messageBytes (message : Message) : HashInput := message.bytes.toList

end Concrete

/-- The random-oracle semantics: hash queries are answered lazily and consistently by uniform sampling and cached; uniform-sampling queries are forwarded unchanged. -/
noncomputable def romImpl : QueryImpl OracleWorld (StateT (QueryCache HashSpec) ProbComp) :=
  unifFwdImpl HashSpec +
    (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))

/-- A hash computation lifted into the world runs on the random oracle alone. -/
theorem simulate_lift_hash {α : Type} (oa : OracleComp HashSpec α) :
    simulateQ romImpl (liftM oa : OracleComp OracleWorld α) = simulateQ randomOracle oa :=
  QueryImpl.simulateQ_add_liftM_right _ _ oa

/-- The interface of a synchronized signature scheme in the random-oracle experiment. -/
structure Scheme (Key : Type) where
  keygen : OracleComp OracleWorld (PublicKey × Key)
  sign : Key → LeafIndex → Message → OracleComp OracleWorld (Option Signature)
  verify : PublicKey → LeafIndex → Message → Signature → OracleComp OracleWorld Bool

/-- A classical adaptive adversary. After receiving the public key, it may query the shared random oracle, request signatures, and finally return a claimed forgery. -/
structure Adversary where
  main : PublicKey → OracleComp (OracleWorld + SigningSpec) Forgery

/-- The signing oracle used in the game. It records every request and response while forwarding the request to the scheme's signer. -/
def signingOracle {Key : Type} (scheme : Scheme Key) (sk : Key) :
    QueryImpl SigningSpec (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) :=
  QueryImpl.withLogging fun request => scheme.sign sk request.leafIndex request.message

/-- Forward the shared random oracle and uniform sampling to the adversary unchanged, alongside the logged signing oracle. -/
def forwardOracles :
    QueryImpl OracleWorld (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) :=
  fun input => liftM (OracleWorld.query input)

noncomputable def Seeded.gameRest {Key : Type} (randomizedScheme : Scheme Key) (adversary : Adversary)
    (pk : PublicKey) (sk : Key) : OracleComp OracleWorld Bool := do
  let ((forgery, log) : Forgery × QueryLog SigningSpec) ←
    (simulateQ (forwardOracles + signingOracle randomizedScheme sk) (adversary.main pk)).run
  let verified ← randomizedScheme.verify pk forgery.leafIndex forgery.message forgery.signature
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

/-- Key generation, followed by the adversary and final verification. -/
noncomputable def gameCore {Key : Type} (scheme : Scheme Key) (adversary : Adversary) :
    OracleComp OracleWorld Bool := do
  let (pk, sk) ← scheme.keygen
  Seeded.gameRest scheme adversary pk sk

/-- Success probability from an empty random-oracle cache. -/
noncomputable def forgeAdvantage {Key : Type} (scheme : Scheme Key) (adversary : Adversary) : ℝ≥0∞ :=
  Pr{let x ← (simulateQ romImpl (gameCore scheme adversary)).run' ∅}[x = true]

/-- Count one per hash call, including cache hits, and zero per uniform sample. -/
noncomputable def countedRomImpl :=
  romImpl.withAddCost (fun | .inl _ => (0 : Nat) | .inr _ => 1)

end XmssSecurity
end

@[expose] public section

/-!
## A hash query bound along the lazy random oracle's runs

`countHashQueries` counts a computation's hash queries, and `HashQueryBound computation cache q`
says that every run of it under the lazy random oracle from `cache` makes at most `q` of them. The
bound splits over a bind (`hashQueryBound_bind`, `hashQueryBound_query_bind`): the head's runs stay
within `q`, and each continuation within what is left from the cache the head ends in. Sampling
costs nothing (`hashQueryBound_of_sampling_bind`).
-/

namespace XmssSecurity

open OracleComp OracleSpec

noncomputable def countHashQueries {α : Type} (computation : OracleComp OracleWorld α) :
    OracleComp OracleWorld (α × Nat) :=
  Common.QueryCount.counted (fun input : OracleWorld.Domain => input matches .inr _) computation

def HashQueryBound {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (q : Nat) : Prop :=
  ∀ result ∈ support ((simulateQ romImpl (countHashQueries computation)).run' cache), result.2 ≤ q

theorem countHashQueries_pure {α : Type} (value : α) :
    countHashQueries (pure value) = pure (value, 0) := rfl

theorem countHashQueries_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α) :
    countHashQueries (liftM (OracleWorld.query input) >>= next) = (do
      let answer ← liftM (OracleWorld.query input)
      let result ← countHashQueries (next answer)
      pure (result.1, (if (fun input : OracleWorld.Domain => input matches .inr _) input then 1 else 0) + result.2)) := rfl

theorem countHashQueries_bind {α β : Type} (first : OracleComp OracleWorld α)
    (next : α → OracleComp OracleWorld β) :
    countHashQueries (first >>= next) = (do
      let a ← countHashQueries first
      let b ← countHashQueries (next a.1)
      pure (b.1, a.2 + b.2)) :=
  Common.QueryCount.counted_bind (fun input : OracleWorld.Domain => input matches .inr _) first next

theorem probComp_support_nonempty {α : Type} (computation : ProbComp α) :
    (support computation).Nonempty := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact ⟨value, by simp⟩
  | query_bind input next ih =>
      obtain ⟨value, hv⟩ := ih default
      exact ⟨value, (mem_support_bind_iff _ _ _).mpr ⟨default, mem_support_query input default, hv⟩⟩

theorem hashQueryBound_iff_run {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (q : Nat) :
    HashQueryBound computation cache q ↔
      ∀ result ∈ support ((simulateQ romImpl (countHashQueries computation)).run cache), result.1.2 ≤ q := by
  simp only [HashQueryBound, StateT.run'_eq, support_map, Set.forall_mem_image]

theorem hashQueryBound_bind {α β : Type} (first : OracleComp OracleWorld α)
    (next : α → OracleComp OracleWorld β) (cache : QueryCache HashSpec) (q : Nat)
    (hbound : HashQueryBound (first >>= next) cache q)
    (result : (α × Nat) × QueryCache HashSpec)
    (hresult : result ∈ support ((simulateQ romImpl (countHashQueries first)).run cache)) :
    result.1.2 ≤ q ∧ HashQueryBound (next result.1.1) result.2 (q - result.1.2) := by
  rw [hashQueryBound_iff_run] at hbound ⊢
  simp only [countHashQueries_bind, simulateQ_bind, StateT.run_bind,
    bind_pure_comp, simulateQ_map, StateT.run_map] at hbound
  have hsum : ∀ tail ∈ support ((simulateQ romImpl (countHashQueries (next result.1.1))).run result.2),
      result.1.2 + tail.1.2 ≤ q := by
    intro tail htail
    apply hbound ((tail.1.1, result.1.2 + tail.1.2), tail.2)
    rw [mem_support_bind_iff]
    refine ⟨result, hresult, ?_⟩
    rw [support_map]
    exact ⟨tail, htail, rfl⟩
  obtain ⟨tail, htail⟩ := probComp_support_nonempty
    ((simulateQ romImpl (countHashQueries (next result.1.1))).run result.2)
  exact ⟨(Nat.le_add_right _ _).trans (hsum tail htail), fun tail ht => by have := hsum tail ht; omega⟩

theorem countHashQueries_lift_prob {α : Type} (computation : ProbComp α) :
    countHashQueries (liftM computation : OracleComp OracleWorld α) =
      (fun value => (value, 0)) <$> (liftM computation : OracleComp OracleWorld α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, countHashQueries_pure, map_pure]
  | query_bind input next ih =>
      rw [liftM_bind]
      change countHashQueries (liftM (OracleWorld.query (.inl input)) >>= _) = _
      simp only [countHashQueries_query_bind, ih, map_bind, bind_pure_comp, Functor.map_map]
      rfl

theorem hashQueryBound_of_sampling_bind {α β : Type} (first : ProbComp α)
    (next : α → OracleComp OracleWorld β) (cache : QueryCache HashSpec) (q : Nat)
    (hbound : HashQueryBound ((liftM first : OracleComp OracleWorld α) >>= next) cache q)
    (value : α) (hvalue : value ∈ support first) : HashQueryBound (next value) cache q := by
  have hrun : ((value, 0), cache) ∈
      support ((simulateQ romImpl (countHashQueries (liftM first : OracleComp OracleWorld α))).run cache) := by
    rw [countHashQueries_lift_prob, simulateQ_map, StateT.run_map, romImpl,
      QueryImpl.simulateQ_add_liftM_left, unifFwdImpl.simulateQ_run]
    simp only [Functor.map_map, support_map]
    exact ⟨value, hvalue, rfl⟩
  exact (hashQueryBound_bind _ next cache q hbound _ hrun).2

theorem simulateQ_countHashQueries {α : Type} (computation : OracleComp OracleWorld α) :
    simulateQ romImpl (countHashQueries computation) = (simulateQ countedRomImpl computation).run := by
  rw [countHashQueries, Common.QueryCount.simulate_withCost]
  congr 2
  funext input
  cases input <;> simp [countedRomImpl, QueryImpl.withAddCost_apply]

theorem countHashQueries_forget {α : Type} (computation : OracleComp OracleWorld α) :
    Prod.fst <$> countHashQueries computation = computation :=
  Common.QueryCount.counted_forget _ computation

theorem HashQueryBound.mono {α : Type} {computation : OracleComp OracleWorld α}
    {cache : QueryCache HashSpec} {q r : Nat} (hbound : HashQueryBound computation cache q)
    (hle : q ≤ r) : HashQueryBound computation cache r :=
  fun result hr => (hbound result hr).trans hle

theorem hashQueryBound_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α) (cache : QueryCache HashSpec) (q : Nat)
    (hbound : HashQueryBound (liftM (OracleWorld.query input) >>= next) cache q)
    (result : OracleWorld.Range input × QueryCache HashSpec)
    (hr : result ∈ support ((romImpl input).run cache)) :
    (if (fun input : OracleWorld.Domain => input matches .inr _) input then 1 else 0) ≤ q ∧
      HashQueryBound (next result.1) result.2 (q - (if (fun input : OracleWorld.Domain => input matches .inr _) input then 1 else 0)) := by
  apply hashQueryBound_bind _ next cache q hbound
    ((result.1, if (fun input : OracleWorld.Domain => input matches .inr _) input then 1 else 0), result.2)
  rw [← bind_pure (liftM (OracleWorld.query input)), countHashQueries_query_bind]
  simp only [countHashQueries_pure, map_pure, Nat.add_zero, bind_pure_comp,
    simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map]
  exact ⟨result, hr, by cases input <;> rfl⟩

end XmssSecurity
end
