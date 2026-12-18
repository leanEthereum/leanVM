module

public import LeanVM.Pcs.Zk.WithHash
public import LeanVM.Pcs.Zk.Lanes320
public import Common.Probability
public import Common.QueryCost

/-!
# The zero-knowledge real world in the two-oracle random-oracle model

The real world of `LeanPcs.ZeroKnowledge` (`realWorld`) is a game of the two-oracle transfer of
leanPCS's hash (`Common.transfer2_320`) whose adversary part is the whole game: the
distinguisher's three phases and the honest prover in the zero-knowledge layout, with its Merkle
hashing (the leaves and nodes of its trees and of the verifier's run inside `prove`) a call of
SHAKE256-320 of its own (`Prover.Zk.commitH`, `Prover.Zk.proveH`), and every other call of `π`
(the out-of-domain point, the claim's seed, the duplex, the grinds, the distinguisher's) a call of
`π`. The transfer's random oracle `H` takes an input with the suffix byte of its padding, so a
call of SHAKE256-320 on `data` is a call of `H` on `hKey data`, the data then SHAKE's suffix byte.

* `hKey`, `hMsg`: the input of `H` for a call of SHAKE256-320, and the message of an input.

* `realWorldWith`, `zkGame`: the real world with SHAKE256-320 a call, on lanes (`ZSpec`);
  `zkAdversary`, the same on bytes, the transfer's adversary.
* `romWorld`: hybrid `H1`, the transfer's random-oracle world: `zkAdversary` with the
  indifferentiability simulator (`Common.advS2`) answering its calls of `π` and `π⁻¹`, against two
  independent random oracles, `H` for SHAKE256-320 and `F` for the simulator's other answers.
* `real_close_rom_of_calls`: the real world and `romWorld` output `true` with probabilities within
  `(Q + 2^82)² / 2^508`, both ways, for a distinguisher of at most `Q` calls, given the honest
  prover's calls (`HonestCalls`); `real_close_rom` is it without the hypothesis.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.Natural (shake256_320With_natural)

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

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

include hpure hbind in
/-- **A monad morphism commutes with `realWorldWith`.** -/
theorem realWorldWith_natural (H : Bytes → m Digest320) (π : KeccakState → m KeccakState)
    (lift : ∀ {α : Type}, Rpm.Comp α → m α) (distinguisher : ZeroKnowledgeDistinguisher) :
    φ (realWorldWith H π lift distinguisher) =
      realWorldWith (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) (fun c ↦ φ (lift c)) distinguisher := by
  simp only [realWorldWith, hbind]
  refine bind_congr fun choice ↦ ?_
  split
  · simp only [hbind]
    refine bind_congr fun masks ↦ ?_
    simp only [Prover.Zk.commitH_natural φ hpure hbind]
    refine bind_congr fun c ↦ ?_
    rcases c with _ | committed
    · exact hpure _
    · simp only [hbind]
      refine bind_congr fun ⟨p, decide⟩ ↦ ?_
      simp only [Prover.Zk.proveH_natural φ hpure hbind]
  · exact hpure _

end Natural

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

/-- **The input of the transfer's hash for a call of SHAKE256-320 on `data`**: the data, then
SHAKE's suffix byte. -/
def hKey (data : Bytes) : Bytes := data ++ [shakeTag]

/-- The message of an input of the transfer's hash: the input without its suffix byte. -/
def hMsg (key : Bytes) : Bytes := key.dropLast

@[simp] theorem hMsg_hKey (data : Bytes) : hMsg (hKey data) = data := List.dropLast_concat

/-- Two calls of SHAKE256-320 have the same input of the hash only on the same data. -/
theorem hKey_injective : Function.Injective hKey := fun _ _ h ↦ List.append_cancel_right h

@[simp] theorem hKey_inj {a b : Bytes} : hKey a = hKey b ↔ a = b := hKey_injective.eq_iff

/-- The adversary's oracles in `common` (coins, the hash, `π` and `π⁻¹`), on bytes. -/
abbrev RSpec := Common.dSpec Bytes Common.DigestBytes320 Common.KState320

/-- The two random oracles of `common`, on bytes, with coins. -/
abbrev HFSpec := unifSpec + Common.hfSpec Bytes Common.DigestBytes320 Common.KState320

/-- The two random oracles of `common`, on bytes: the hash and the permutation calls. -/
abbrev HFS := Common.hfSpec Bytes Common.DigestBytes320 Common.KState320

/-- `ZSpec`'s queries on `common`'s byte oracles: a call of SHAKE256-320 is the hash on the data
with SHAKE's suffix byte (`hKey`), and a digest and a state are read on lanes. -/
def toRSpec : QueryImpl ZSpec (OracleComp RSpec)
  | .inl n => liftM (RSpec.query (.inl n))
  | .inr (.inl data) => digest320Equiv.symm <$>
      (liftM (RSpec.query (.inr (.inl (hKey data)))) : OracleComp RSpec Common.DigestBytes320)
  | .inr (.inr q) => state320Equiv.symm <$>
      (liftM (RSpec.query (.inr (.inr (RpmVcv.mapQ state320Equiv q)))) :
        OracleComp RSpec Common.KState320)

/-- **The transfer's adversary**: the whole real world, on bytes. -/
def zkAdversary (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp RSpec Bool :=
  simulateQ toRSpec (zkGame distinguisher)

/-- The game's oracles in `common`'s two-oracle model, on bytes. -/
abbrev D2Spec := Common.dSpec2 Bytes Common.DigestBytes320 Common.KState320

/-- **The transfer game** of the real world: nothing before, the whole game as the adversary,
nothing after. -/
def zkTransferGame (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp D2Spec Bool :=
  Common.rpmGame2 (pure ()) (fun _ ↦ zkAdversary distinguisher) (fun _ a ↦ pure a)

/-- **Hybrid `H1`**: the real world in the two-oracle random-oracle model. The transfer's adversary
runs with the indifferentiability simulator (`Common.simulator2`) answering its calls of `π` and
`π⁻¹`; its Merkle hashing is the random oracle `H`, on the data with SHAKE's suffix byte; the
simulator answers from `H` at the end of a padded sponge path and from the random function `F`
elsewhere. -/
noncomputable def romWorld (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp Bool :=
  Common.romRun2 (Common.advS2 Common.padding320 Common.KState320.zero (zkAdversary distinguisher))

/-! ## The calls -/

/-- **The cost of a call of `ZSpec`** in permutation calls: a coin nothing, a call of
SHAKE256-320 the blocks of its padded message, a call of `π` or `π⁻¹` one. -/
def zCost : ZSpec.Domain → Nat
  | .inl _ => 0
  | .inr (.inl data) => (Common.padding320.pad (hKey data)).length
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

/-! ## Costs through the pieces -/

/-- A bind's cost, the continuation's from the first's possible outputs. -/
theorem cost_bind_of_support {ι : Type} {spec : OracleSpec ι} {w : spec.Domain → Nat}
    {α β : Type} {oa : OracleComp spec α} {ob : α → OracleComp spec β} {a b : Nat}
    (ha : Common.QueryCostAtMost oa w a)
    (hb : ∀ x ∈ support oa, Common.QueryCostAtMost (ob x) w b) :
    Common.QueryCostAtMost (oa >>= ob) w (a + b) := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x => simpa using (hb x (by simp)).mono (Nat.le_add_left b a)
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at ha
    rw [bind_assoc, Common.isWeightBound_query_bind_iff]
    refine ⟨ha.1.trans (Nat.le_add_right a b), fun u ↦ ?_⟩
    refine (ih u (ha.2 u) fun x hx ↦ hb x ?_).mono (by omega)
    simp only [mem_support_bind_iff]
    exact ⟨u, by simp, hx⟩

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

/-- `count` draws give `count` values. -/
theorem length_of_mem_support_draws {A : Type} (draw : Rpm.Coins A) (count : Nat) :
    ∀ l ∈ support (draws count draw).toProbComp, l.length = count := by
  induction count with
  | zero =>
    intro l hl
    simp [draws] at hl
    simp [hl]
  | succ c ih =>
    intro l hl
    have hb : ∀ {α β : Type} (c : Rpm.Coins α) (f : α → Rpm.Coins β),
        (c >>= f).toProbComp = c.toProbComp >>= fun a ↦ (f a).toProbComp :=
      fun c f ↦ Rpm.Free.interp_bind _ c f
    simp only [draws, List.replicate_succ, List.mapM_cons, id_eq, hb,
      mem_support_bind_iff] at hl
    obtain ⟨a, -, l', hl', hl2⟩ := hl
    have e : (pure (a :: l') : Rpm.Coins (List A)).toProbComp = pure (a :: l') := rfl
    rw [e, support_pure, Set.mem_singleton_iff] at hl2
    subst hl2
    simpa using ih l' hl'

/-- **The game's permutation calls** on lanes: the distinguisher's `Q` and the honest prover's
`2^82`. -/
theorem zkGame_cost (calls : HonestCalls) {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (zkGame distinguisher) zCost (Q + 2 ^ 82) := by
  unfold zkGame realWorldWith
  refine liftZ_bind_cost distinguisher Q (2 ^ 82) _ hD _ fun choice rest hrest ↦ ?_
  split
  · next hvalid =>
    refine liftZ_liftCoins_bind_cost _ _ _ fun masks hmasks ↦ ?_
    have hlen : masks.length ≤ zkAttempts :=
      (length_of_mem_support_draws _ _ masks hmasks).le
    refine (cost_bind_of_support (b := rest + 2 ^ 81)
      (calls.commit _ _ hvalid choice.data masks hlen) fun c hc ↦ ?_).mono (by omega)
    rcases c with _ | committed
    · trivial
    · refine liftZ_bind_cost _ rest (2 ^ 81) _ (hrest committed.commitment) _
        fun ⟨p, decide⟩ left hleft ↦ ?_
      refine ((calls.prove _ _ hvalid committed p).bind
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
      (Common.queryCost (Dg := Common.DigestBytes320) (St := Common.KState320) Common.padding320)
      (zCost t) := by
  rcases t with n | data | q
  · exact Common.isWeightBound_query (spec := RSpec) _ (.inl n)
  · exact Common.isWeightBound_map _
      (Common.isWeightBound_query (spec := RSpec) _ (.inr (.inl (hKey data))))
  · exact Common.isWeightBound_map _ (Common.isWeightBound_query
      (spec := RSpec) _ (.inr (.inr (RpmVcv.mapQ state320Equiv q))))

/-- A query of the adversary costs as much in the transfer game. -/
theorem cost_advEmbed (t : RSpec.Domain) :
    Common.QueryCostAtMost (Common.advEmbed (E := Common.KRest320) (C := Common.KCap) t)
      (Common.queryCost2 (Dg := Common.DigestBytes320) Common.padding320)
      (Common.queryCost (Dg := Common.DigestBytes320) (St := Common.KState320)
        Common.padding320 t) := by
  rcases t with k | m | q
  · exact Common.isWeightBound_query (spec := D2Spec) _ (.inl k)
  · exact Common.isWeightBound_query (spec := D2Spec) _ (.inr (.inl m))
  · exact Common.isWeightBound_query (spec := D2Spec) _ (.inr (.inr (.inl q)))

/-- **The transfer game's permutation calls**: the distinguisher's `Q` and the honest prover's
`2^82`. -/
theorem zkTransferGame_cost (calls : HonestCalls) {distinguisher : ZeroKnowledgeDistinguisher}
    {Q : Nat} (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (zkTransferGame distinguisher)
      (Common.queryCost2 (Dg := Common.DigestBytes320) Common.padding320) (Q + 2 ^ 82) := by
  have hA : Common.QueryCostAtMost (zkAdversary distinguisher)
      (Common.queryCost (Dg := Common.DigestBytes320) (St := Common.KState320) Common.padding320)
      (Q + 2 ^ 82) :=
    cost_simulateQ toRSpec zCost _ cost_toRSpec (zkGame_cost calls hD)
  have hE := cost_simulateQ Common.advEmbed _ _ cost_advEmbed hA
  simpa [zkTransferGame, Common.rpmGame2] using hE

/-! ## The transfer -/

/-- `ZSpec`'s queries in the model: SHAKE256-320 the sponge over `π`. -/
def toModel : QueryImpl ZSpec (OracleComp Common.RandomPermutationOracles)
  | .inl n => liftM (Common.RandomPermutationOracles.query (.inl n))
  | .inr (.inl data) => shake256_320With Common.queryPermutation data
  | .inr (.inr q) => liftM (Common.RandomPermutationOracles.query (.inr q))

/-- **The statement's real world, read in VCVio, is the game with SHAKE256-320 the sponge.** -/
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
  have hH : (fun x ↦ simulateQ toModel (callH x)) = shake256_320With Common.queryPermutation := by
    funext x; simp [callH, toModel]
  have hF : (fun x ↦ simulateQ toModel (callPi x)) = Common.queryPermutation := by
    funext x; simp [callPi, toModel, Common.queryPermutation]
  have hS : (fun x ↦ Rpm.toOracleComp (shake256_320With Rpm.queryPermutation x)) =
      shake256_320With Common.queryPermutation := by
    funext x
    rw [shake256_320With_natural (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl)
      Rpm.toOracleComp_bind]
    simp only [Rpm.toOracleComp_queryPermutation]
  rw [hL, hH, hF, hS]
  simp only [Rpm.toOracleComp_queryPermutation]

/-- The real world of `common`'s two-oracle model: `H` the sponge over the lazily sampled
permutation, `π`, `π⁻¹` and `F = π` the permutation. -/
noncomputable abbrev RR :
    QueryImpl D2Spec (StateT (Common.PermutationEdges Common.KState320) ProbComp) :=
  Common.realImpl Common.padding320 Common.KState320.zero ∘ₛ Common.toOne

theorem realGame2_eq {δ : Type} (D : OracleComp D2Spec δ) :
    Common.realGame2 Common.padding320 Common.KState320.zero D = (simulateQ RR D).run' [] :=
  pcsKit.realGame2_eq D

open LeanVM.RpmVcv in
/-- **The game on bytes is the game on lanes**, in distribution, the permutation's edges read on
lanes. -/
theorem relabel {α : Type} (X : OracleComp ZSpec α)
    (s : Common.PermutationEdges Common.KState320) :
    Prod.map id (logMap state320Equiv.symm) <$>
        (simulateQ (RR ∘ₛ Common.advEmbed ∘ₛ toRSpec) X).run s =ᵈ
      (simulateQ (Common.lazyRandomPermutationOracles ∘ₛ toModel) X).run
        (logMap state320Equiv.symm s) := by
  refine Common.map_run_simulateQ_evalDistEq_of_inv _ _ (fun _ ↦ True)
    (logMap state320Equiv.symm) (fun _ _ _ _ _ ↦ trivial) (fun t s' _ ↦ ?_) X s trivial
  rcases t with n | data | q
  · simp [toRSpec, toModel, Common.advEmbed, Common.toOne, Common.realImpl,
      Common.lazyRandomPermutationOracles]
  · have hl : (RR ∘ₛ Common.advEmbed ∘ₛ toRSpec) (.inr (.inl data)) =
        digest320Equiv.symm <$> Common.spongeWith Common.padding320 Common.KState320.zero
          (fun x ↦ Common.lazyRandomPermutation (.forward x)) (hKey data) := by
      simp [toRSpec, Common.advEmbed, Common.toOne, Common.realImpl]
    have hP : (fun x ↦ simulateQ Common.lazyRandomPermutationOracles (Common.queryPermutation x)) =
        fun x ↦ Common.lazyRandomPermutation (S := KeccakState) (.forward x) := by
      funext x
      simp [Common.queryPermutation, Common.lazyRandomPermutationOracles]
    have hr : (Common.lazyRandomPermutationOracles ∘ₛ toModel) (.inr (.inl data)) =
        shake256_320With (fun x ↦ Common.lazyRandomPermutation (S := KeccakState) (.forward x))
          data := by
      rw [QueryImpl.apply_compose, toModel, ← hP]
      exact shake256_320With_natural (fun x ↦ simulateQ Common.lazyRandomPermutationOracles x)
        (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _) _ data
    rw [hl, hr, ← pcsHashWith_shake, pcsHashWith_eq_kit]
    exact (StRel.map (StRel.map (absorbAll_rel _ _ (fun y ↦ fwd_rel_equiv state320Equiv y) _ _)
      _) _) s'
  · have hl : (RR ∘ₛ Common.advEmbed ∘ₛ toRSpec) (.inr (.inr q)) =
        state320Equiv.symm <$> Common.lazyRandomPermutation (mapQ state320Equiv q) := by
      simp [toRSpec, Common.advEmbed, Common.toOne, Common.realImpl]
    have hr : (Common.lazyRandomPermutationOracles ∘ₛ toModel) (.inr (.inr q)) =
        Common.lazyRandomPermutation q := by
      simp [toModel, Common.lazyRandomPermutationOracles]
    rw [hl, hr, StateT.run_map, Functor.map_map]
    exact lazyPerm_relabel state320Equiv q s'

/-- **The real world is the transfer game's real world**, in distribution. -/
theorem realWorld_evalDistEq (distinguisher : ZeroKnowledgeDistinguisher) :
    Common.runWithRandomPermutation (Rpm.toOracleComp (realWorld distinguisher)) =ᵈ
      Common.realGame2 Common.padding320 Common.KState320.zero
        (zkTransferGame distinguisher) := by
  have h1 : Rpm.toOracleComp (realWorld distinguisher) = simulateQ toModel (zkGame distinguisher) :=
    toOracleComp_realWorld distinguisher
  rw [h1, Common.runWithRandomPermutation, realGame2_eq, zkTransferGame, Common.rpmGame2,
    ← QueryImpl.simulateQ_compose]
  simp only [simulateQ_pure, pure_bind, bind_pure, zkAdversary, ← QueryImpl.simulateQ_compose]
  have h := (relabel (zkGame distinguisher) []).map Prod.fst
  rw [show LeanVM.RpmVcv.logMap state320Equiv.symm [] = [] from rfl] at h
  simp only [Functor.map_map] at h
  simpa [StateT.run'_eq] using h.symm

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

/-- **From the real world to `romWorld`**, with the honest prover's calls counted (`HonestCalls`):
`RealCloseRom`. -/
theorem real_close_rom_of_calls (calls : HonestCalls) : RealCloseRom := by
  intro distinguisher Q hD
  obtain ⟨h1, h2⟩ := Common.transfer2_320 (pure ()) (fun _ ↦ zkAdversary distinguisher)
    (fun _ a ↦ pure a) (fun _ _ ↦ trivial) (Q + 2 ^ 82) (zkTransferGame_cost calls hD) (· = true)
  have hr : ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) =
      Pr{let b ← (Common.realGame2 Common.padding320 Common.KState320.zero
        (zkTransferGame distinguisher))}[b = true] := by
    rw [Rpm.Pr_run]
    exact (realWorld_evalDistEq distinguisher).prEvent_eq _
  have hi : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.padding320 Common.KState320.zero
        ((fun _ ↦ zkAdversary distinguisher) x) >>= fun a ↦
          (fun _ a ↦ (pure a : OracleComp HFSpec Bool)) x a) =
      romWorld distinguisher := by
    simp only [simulateQ_pure, pure_bind, bind_pure, romWorld]
  rw [hi] at h1 h2
  rw [hr]
  exact ⟨h1, h2⟩

end LeanPcs.Zk

end
