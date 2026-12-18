module

public import Security.LeanPcsZeroKnowledge
public import LeanVM.Pcs.Zk.WithHash
public import LeanVM.Protocol.Rpm.RpmRelabel
public import Common.Probability
public import LeanVM.Pcs.Calls
import Common.Lemmas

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
  `prove` at a valid shape, a call of Keccak-256 counted by the blocks of its padded message; it
  holds (`honestCalls`, from `LeanVM.Pcs.Calls`'s `2^33`).
* `real_close_rom2`: the real world and `romWorld` output `true` with probabilities within
  `(Q + 2^82)² / 2^508`, both ways, for a distinguisher of at most `Q` calls; `real_close_rom2'`
  without the hypothesis.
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
    match ← LeanPcs.Prover.commitWithHash H F choice.shape choice.words randomness with
    | none => pure false
    | some committed =>
      let (point, decide) ← lift (choice.choosePoint committed.commitment)
      let coins ← lift (Rpm.liftCoins (sampleProveRandomness choice.shape))
      lift (decide (← LeanPcs.Prover.proveWithHash H F committed point coins proverFuel))
  else
    pure false

/-- **The statement's real world** is `realWorldWith` at Keccak-256 over the model's `π`. -/
theorem realWorld_eq_with (distinguisher : ZeroKnowledgeDistinguisher) :
    realWorld distinguisher =
      realWorldWith (keccak256With Rpm.queryPermutation) Rpm.queryPermutation (fun c ↦ c)
        distinguisher := by
  simp only [realWorld, realWorldWith, LeanPcs.Prover.commit_eq_withHash,
    LeanPcs.Prover.prove_eq_withHash]
  rfl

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
  simp only [realWorldWith, hbind]
  refine bind_congr fun choice ↦ ?_
  split
  · simp only [hbind, LeanPcs.Prover.commitWithHash_natural φ hpure hbind]
    refine bind_congr fun _ ↦ bind_congr fun c ↦ ?_
    rcases c with _ | committed
    · exact hpure _
    · simp only [hbind]
      refine bind_congr fun ⟨point, decide⟩ ↦ ?_
      simp only [LeanPcs.Prover.proveWithHash_natural φ hpure hbind]
  · exact hpure _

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
      Common.QueryCostAtMost (LeanPcs.Prover.commitWithHash callH callPi shape words randomness)
        zCost (2 ^ 81)
  prove : ∀ shape : Shape, shape.Valid → ∀ committed : LeanPcs.Prover.Committed shape,
    committed.randomness ∈ support (sampleCommitRandomness shape).toProbComp →
    ∀ (point : Vector E shape.n), ∀ coins ∈ support (sampleProveRandomness shape).toProbComp,
      Common.QueryCostAtMost
        (LeanPcs.Prover.proveWithHash callH callPi committed point coins proverFuel) zCost (2 ^ 81)

/-! ### Costs through the pieces -/

/-- **A phase of the distinguisher, then a continuation**: the phase's budget `B` and what it
leaves for the continuation, with `E` more. -/
theorem liftZ_bind_cost {α β : Type} (c : Rpm.Comp α) (B E : Nat) (next : α → Nat → Prop)
    (hc : c.QueryCostWithin Rpm.permutationCallCost B next) (f : α → OracleComp ZSpec β)
    (hf : ∀ a r, next a r → Common.QueryCostAtMost (f a) zCost (r + E)) :
    Common.QueryCostAtMost (liftZ c >>= f) zCost (B + E) := by
  induction c generalizing B with
  | pure a => simpa [liftZ] using hf a B hc
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hc
    have e : liftZ (Rpm.Free.query q k) >>= f = askZ q >>= fun r ↦ liftZ (k r) >>= f := by
      simp only [liftZ, Rpm.Free.interp_query, bind_assoc]
    rw [e]
    rcases q with n | x | y <;>
    · simp only [askZ]
      rw [Common.isWeightBound_query_bind_iff]
      refine ⟨?_, fun u ↦ (ih u _ (hk u)).mono ?_⟩ <;>
        simp only [zCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- The last phase of the distinguisher. -/
theorem liftZ_cost {α : Type} (c : Rpm.Comp α) (B : Nat)
    (hc : c.QueryCostAtMost Rpm.permutationCallCost B) :
    Common.QueryCostAtMost (liftZ c) zCost B := by
  induction c generalizing B with
  | pure a => trivial
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hc
    have e : liftZ (Rpm.Free.query q k) = askZ q >>= fun r ↦ liftZ (k r) := by
      simp only [liftZ, Rpm.Free.interp_query]
    rw [e]
    rcases q with n | x | y <;>
    · simp only [askZ]
      rw [Common.isWeightBound_query_bind_iff]
      refine ⟨?_, fun u ↦ (ih u _ (hk u)).mono ?_⟩ <;>
        simp only [zCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- **Coins, then a continuation**: the coins cost nothing, and the continuation runs on a
possible draw. -/
theorem liftZ_liftCoins_bind_cost {α β : Type} (c : Rpm.Coins α) (f : α → OracleComp ZSpec β)
    (E : Nat) (hf : ∀ a ∈ support c.toProbComp, Common.QueryCostAtMost (f a) zCost E) :
    Common.QueryCostAtMost (liftZ (Rpm.liftCoins c) >>= f) zCost E := by
  induction c with
  | pure a => simpa [liftZ, Rpm.liftCoins] using hf a (by simp)
  | query n k ih =>
    have e : liftZ (Rpm.liftCoins (Rpm.Free.query n k)) >>= f =
        liftM (ZSpec.query (.inl n)) >>= fun i ↦ liftZ (Rpm.liftCoins (k i)) >>= f := by
      simp only [liftZ, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
        Rpm.Free.interp_bind, Rpm.Free.interp_ask, askZ, bind_assoc]
      rfl
    rw [e, Common.isWeightBound_query_bind_iff]
    refine ⟨Nat.zero_le _, fun i ↦ ?_⟩
    refine ih i fun a ha ↦ hf a ?_
    simp only [Rpm.Coins.toProbComp_query, mem_support_bind_iff]
    exact ⟨i, by simp, ha⟩

/-- A commitment keeps its coins. -/
theorem randomness_of_mem_support {shape : Shape} {words : Vector K (2 ^ shape.n)}
    {randomness : LeanPcs.Prover.LaneRandomness K} {committed : LeanPcs.Prover.Committed shape}
    (h : some committed ∈
      support (LeanPcs.Prover.commitWithHash callH callPi shape words randomness)) :
    committed.randomness = randomness := by
  unfold LeanPcs.Prover.commitWithHash at h
  split at h
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    rw [Option.some.inj h]
  · simp at h

/-- **The game's permutation calls** on lanes: the distinguisher's `Q` and the honest prover's
`2^82`. -/
theorem zkGame_cost (calls : HonestCalls) {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (zkGame distinguisher) zCost (Q + 2 ^ 82) := by
  unfold zkGame realWorldWith
  refine liftZ_bind_cost distinguisher Q (2 ^ 82) _ hD _ fun choice rest hrest ↦ ?_
  split
  · next hvalid =>
    refine liftZ_liftCoins_bind_cost _ _ _ fun r hr ↦ ?_
    refine (Calls.cost_bind_of_support (b := rest + 2 ^ 81)
      (calls.commit _ hvalid choice.words r hr) fun c hc ↦ ?_).mono (by omega)
    rcases c with _ | committed
    · trivial
    · refine liftZ_bind_cost _ rest (2 ^ 81) _ (hrest committed.commitment) _
        fun ⟨point, decide⟩ left hleft ↦ ?_
      refine liftZ_liftCoins_bind_cost _ _ _ fun coins hcoins ↦ ?_
      have hrand := randomness_of_mem_support hc
      refine ((calls.prove _ hvalid committed (hrand ▸ hr) point coins hcoins).bind
        (b := left) fun proof ↦ liftZ_cost _ _ (hleft proof)).mono (by omega)
  · trivial

/-- Costs through a simulation that answers each query within its cost. -/
theorem cost_simulateQ {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {α : Type}
    (impl : QueryImpl spec (OracleComp spec')) (w : ι → Nat) (w' : ι' → Nat)
    (h : ∀ t, Common.QueryCostAtMost (impl t) w' (w t)) {X : OracleComp spec α} {n : Nat}
    (hX : Common.QueryCostAtMost X w n) : Common.QueryCostAtMost (simulateQ impl X) w' n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    simp only [simulateQ_query_bind, OracleQuery.input_query, monadLift_self]
    exact ((h t).bind fun u ↦ ih u (hX.2 u)).mono (by omega)

/-- A query of `ZSpec` read on bytes costs as much. -/
theorem cost_toRSpec (t : ZSpec.Domain) :
    Common.QueryCostAtMost (toRSpec t)
      (Common.queryCost (Dg := Common.DigestBytes) (St := Common.KState) Common.keccakPadding)
      (zCost t) := by
  rcases t with n | data | q
  · exact Common.isWeightBound_query (spec := LeanVM.RpmVcv.RSpec) _ (.inl n)
  · exact Common.isWeightBound_map _
      (Common.isWeightBound_query (spec := LeanVM.RpmVcv.RSpec) _ (.inr (.inl data)))
  · exact Common.isWeightBound_map _ (Common.isWeightBound_query
      (spec := LeanVM.RpmVcv.RSpec) _ (.inr (.inr (permQueryToRpm q))))

/-- A query of the adversary costs as much in the transfer game. -/
theorem cost_advEmbed (t : LeanVM.RpmVcv.RSpec.Domain) :
    Common.QueryCostAtMost (Common.advEmbed (E := Common.KRest) (C := Common.KCap) t)
      (Common.queryCost2 (Dg := Common.DigestBytes) Common.keccakPadding)
      (Common.queryCost (Dg := Common.DigestBytes) (St := Common.KState) Common.keccakPadding t) :=
    by
  rcases t with k | m | q
  · exact Common.isWeightBound_query (spec := LeanVM.RpmVcv.D2Spec) _ (.inl k)
  · exact Common.isWeightBound_query (spec := LeanVM.RpmVcv.D2Spec) _ (.inr (.inl m))
  · exact Common.isWeightBound_query (spec := LeanVM.RpmVcv.D2Spec) _ (.inr (.inr (.inl q)))

/-- **The transfer game's permutation calls**: the distinguisher's `Q` and the honest prover's
`2^82`. -/
theorem zkTransferGame_cost (calls : HonestCalls) {distinguisher : ZeroKnowledgeDistinguisher}
    {Q : Nat} (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (zkTransferGame distinguisher)
      (Common.queryCost2 (Dg := Common.DigestBytes) Common.keccakPadding) (Q + 2 ^ 82) := by
  have hA : Common.QueryCostAtMost (zkAdversary distinguisher)
      (Common.queryCost (Dg := Common.DigestBytes) (St := Common.KState) Common.keccakPadding)
      (Q + 2 ^ 82) :=
    cost_simulateQ toRSpec zCost _ cost_toRSpec (zkGame_cost calls hD)
  have hE := cost_simulateQ Common.advEmbed _ _ cost_advEmbed hA
  simpa [zkTransferGame, Common.rpmGame2] using hE

/-! ## The transfer -/

/-- `ZSpec`'s queries in the model: Keccak-256 the sponge over `π`. -/
def toModel : QueryImpl ZSpec (OracleComp Common.RandomPermutationOracles)
  | .inl n => liftM (Common.RandomPermutationOracles.query (.inl n))
  | .inr (.inl data) => keccak256With Common.queryPermutation data
  | .inr (.inr q) => liftM (Common.RandomPermutationOracles.query (.inr q))

/-- **The statement's real world, read in VCVio, is the game with Keccak-256 the sponge.** -/
theorem toOracleComp_realWorld (distinguisher : ZeroKnowledgeDistinguisher) :
    Rpm.toOracleComp (realWorld distinguisher) = simulateQ toModel (zkGame distinguisher) := by
  rw [realWorld_eq_with, zkGame,
    realWorldWith_natural (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl) Rpm.toOracleComp_bind,
    realWorldWith_natural (fun x ↦ simulateQ toModel x) (fun _ ↦ simulateQ_pure _ _)
      (fun _ _ ↦ simulateQ_bind _ _ _)]
  have hL : (fun {α : Type} (c : Rpm.Comp α) ↦ simulateQ toModel (liftZ c)) =
      fun {α : Type} (c : Rpm.Comp α) ↦ Rpm.toOracleComp c := by
    funext α c
    rw [liftZ, Rpm.Free.map_interp askZ (m := OracleComp ZSpec)
      (n := OracleComp Common.RandomPermutationOracles) (fun x ↦ simulateQ toModel x)
      (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _), Rpm.toOracleComp]
    congr 1
    funext q
    rcases q with n | x | y <;> simp [askZ, toModel, Rpm.askOracle]
  have hH : (fun x ↦ simulateQ toModel (callH x)) = keccak256With Common.queryPermutation := by
    funext x; simp [callH, toModel]
  have hF : (fun x ↦ simulateQ toModel (callPi x)) = Common.queryPermutation := by
    funext x; simp [callPi, toModel, Common.queryPermutation]
  rw [hL, hH, hF]
  simp only [Rpm.toOracleComp_keccak256With, Rpm.toOracleComp_queryPermutation]

open LeanVM.RpmVcv in
/-- **The game on bytes is the game on lanes**, in distribution, the permutation's edges read on
lanes. -/
theorem relabel {α : Type} (X : OracleComp ZSpec α) (s : Common.PermutationEdges Common.KState) :
    Prod.map id LeanVM.RpmVcv.projLog <$>
        (simulateQ (LeanVM.RpmVcv.RR ∘ₛ Common.advEmbed ∘ₛ toRSpec) X).run s =ᵈ
      (simulateQ (Common.lazyRandomPermutationOracles ∘ₛ toModel) X).run
        (LeanVM.RpmVcv.projLog s) := by
  refine Common.map_run_simulateQ_evalDistEq_of_inv _ _ (fun _ ↦ True) LeanVM.RpmVcv.projLog
    (fun _ _ _ _ _ ↦ trivial) (fun t s' _ ↦ ?_) X s trivial
  rcases t with n | data | q
  · simp [toRSpec, toModel, Common.advEmbed, Common.toOne, Common.realImpl,
      Common.lazyRandomPermutationOracles]
  · have hl : (RR ∘ₛ Common.advEmbed ∘ₛ toRSpec) (.inr (.inl data)) =
        Digest256.ofRpm <$> Common.spongeWith Common.keccakPadding Common.KState.zero
          (fun x ↦ Common.lazyRandomPermutation (.forward x)) data := by
      simp [toRSpec, Common.advEmbed, Common.toOne, Common.realImpl]
    have hP : (fun x ↦ simulateQ Common.lazyRandomPermutationOracles (Common.queryPermutation x)) =
        lazyPermutationForward := by
      funext x
      simp [Common.queryPermutation, lazyPermutationForward, Common.lazyRandomPermutationOracles]
    have hr : (Common.lazyRandomPermutationOracles ∘ₛ toModel) (.inr (.inl data)) =
        keccak256With lazyPermutationForward data := by
      rw [QueryImpl.apply_compose, toModel, ← hP]
      exact keccak256With_natural (fun x ↦ simulateQ Common.lazyRandomPermutationOracles x)
        (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _) _ data
    rw [hl, hr, perm_eq_lanePerm, keccak256With_rpm]
    exact (StRel.map (absorbAll_rel _ _ lazyPerm_fwd_rel _ _) _).map _ s'
  · have hl : (RR ∘ₛ Common.advEmbed ∘ₛ toRSpec) (.inr (.inr q)) =
        KState.ofRpm <$> Common.lazyRandomPermutation (permQueryToRpm q) := by
      simp [toRSpec, relP, Common.advEmbed, Common.toOne, Common.realImpl]
    have hr : (Common.lazyRandomPermutationOracles ∘ₛ toModel) (.inr (.inr q)) =
        Common.lazyRandomPermutation q := by
      simp [toModel, Common.lazyRandomPermutationOracles]
    have h := lazyPerm_relabel stateEquiv q s'
    rw [show mapQ stateEquiv q = permQueryToRpm q by cases q <;> rfl] at h
    rw [hl, hr, StateT.run_map, Functor.map_map]
    exact h

/-- **The real world is the transfer game's real world**, in distribution. -/
theorem realWorld_evalDistEq (distinguisher : ZeroKnowledgeDistinguisher) :
    Common.runWithRandomPermutation (Rpm.toOracleComp (realWorld distinguisher)) =ᵈ
      Common.realGame2 Common.keccakPadding Common.KState.zero (zkTransferGame distinguisher) := by
  have h1 : Rpm.toOracleComp (realWorld distinguisher) = simulateQ toModel (zkGame distinguisher) :=
    toOracleComp_realWorld distinguisher
  rw [h1, Common.runWithRandomPermutation, LeanVM.RpmVcv.realGame2_eq, zkTransferGame,
    Common.rpmGame2, ← QueryImpl.simulateQ_compose]
  simp only [simulateQ_pure, pure_bind, bind_pure, zkAdversary, ← QueryImpl.simulateQ_compose]
  have h := (relabel (zkGame distinguisher) []).map Prod.fst
  rw [show LeanVM.RpmVcv.projLog [] = [] from rfl] at h
  simp only [Functor.map_map] at h
  simpa [StateT.run'_eq] using h.symm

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
  obtain ⟨h1, h2⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ zkAdversary distinguisher)
    (fun _ a ↦ pure a) (fun _ _ ↦ trivial) (Q + 2 ^ 82) (zkTransferGame_cost calls hD) (· = true)
  have hr : ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) =
      Pr{let b ← (Common.realGame2 Common.keccakPadding Common.KState.zero
        (zkTransferGame distinguisher))}[b = true] := by
    rw [Rpm.Pr_run]
    exact (realWorld_evalDistEq distinguisher).prEvent_eq _
  have hi : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.keccakPadding Common.KState.zero
        ((fun _ ↦ zkAdversary distinguisher) x) >>= fun a ↦
          (fun _ a ↦ (pure a : OracleComp LeanVM.RpmVcv.HFSpec Bool)) x a) =
      romWorld distinguisher := by
    simp only [simulateQ_pure, pure_bind, bind_pure, romWorld]
  rw [hi] at h1 h2
  rw [hr]
  exact ⟨h1, h2⟩

/-! ## The honest prover's calls -/

/-- `ZSpec`'s Keccak-256 costs the blocks of its padded message, `π` one. -/
theorem hashCost_zCost : Calls.HashCost zCost callH callPi where
  hash data := by
    have h := Common.isWeightBound_query (spec := ZSpec) zCost (.inr (.inl data))
    simp only [zCost, Common.keccakPad_length] at h
    exact h
  perm x := Common.isWeightBound_query (spec := ZSpec) zCost (.inr (.inr (.forward x)))

/-- **The honest prover's calls**: at most `2^33` for `commit` and for `prove`. -/
theorem honestCalls : HonestCalls where
  commit shape h words randomness _ :=
    (Calls.commitWithHash_le hashCost_zCost h words randomness).mono (by norm_num)
  prove shape h committed _ point coins _ :=
    (Calls.proveWithHash_le hashCost_zCost h committed point coins).mono (by norm_num)

/-- **From the real world to `H1`**: `real_close_rom2` with the honest prover's calls counted. -/
theorem real_close_rom2' (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) ≤
        Pr{let b ← romWorld distinguisher}[b = true] + ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let b ← romWorld distinguisher}[b = true] ≤
        ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
          ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 :=
  real_close_rom2 honestCalls distinguisher Q hD

end LeanPcs.Zk

end
