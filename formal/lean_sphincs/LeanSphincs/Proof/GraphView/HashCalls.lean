module

public import LeanSphincs.Proof.GraphView.Secrets
public import LeanSphincs.Proof.Seed.Coupling
public import LeanSphincs.Proof.Classification.Tree

@[expose] public section

section

/-! Exact hash-call counts (`hashCalls`) of the honest seeded computations on a fixed answer function. A
SHAKE256 derivation counts as one call: the `v` chain starts of a one-time key, the `2^a` secrets of a
FORS tree, the surrogates of the top layer. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.Prefix

variable [Params] [ShakeTable]
open Concrete

attribute [local irreducible] encodingAttemptLimit digestAttemptLimit Seeded.treeNode Seeded.treeNodes
  Seeded.forsNode Seeded.forsKey Seeded.forsOpen Seeded.treePath Seeded.signLayer chainWalk
set_option backward.isDefEq.respectTransparency false

def hashCalls {α : Type} (f : QueryImpl HashSpec Id) (computation : OracleComp HashSpec α) : Nat :=
  (queriedInputs f computation).length

omit [ShakeTable] in
@[simp] theorem hashCalls_pure {α : Type} (f : QueryImpl HashSpec Id) (value : α) :
    hashCalls f (pure value) = 0 := rfl

omit [ShakeTable] in
theorem hashCalls_bind {α β : Type} (f : QueryImpl HashSpec Id)
    (computation : OracleComp HashSpec α) (next : α → OracleComp HashSpec β) :
    hashCalls f (computation >>= next) = hashCalls f computation +
      hashCalls f (next (evalWithAnswerFn f computation)) := by
  simp only [hashCalls, queriedInputs_bind, List.length_append]

omit [ShakeTable] in
@[simp] theorem hashCalls_oracleHash (f : QueryImpl HashSpec Id) (input : HashInput) :
    hashCalls f (oracleHash input : OracleComp HashSpec HashOutput) = 1 := by
  have h := queriedInputs_query_bind f input pure
  rw [bind_pure, queriedInputs_pure] at h
  simp [hashCalls, oracleHash, h]

omit [ShakeTable] in
@[simp] theorem hashCalls_tweakableHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    hashCalls f (tweakableHash parameter domain payload : OracleComp HashSpec Digest) = 1 := by
  simp only [hashCalls, queriedInputs_tweakableHash, List.length_singleton]

@[simp] theorem hashCalls_deriveSecrets (f : QueryImpl HashSpec Id) (read : ShakeRead)
    (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    hashCalls f (deriveSecrets read parameter domain seed : OracleComp HashSpec ShakeOutput) = 1 := by
  rw [deriveSecrets_table, tableQuery, map_eq_bind_pure_comp, bind_assoc, hashCalls_bind]
  simp only [pure_bind, Function.comp_apply, hashCalls_pure, Nat.add_zero]
  exact hashCalls_oracleHash f _

@[simp] theorem hashCalls_deriveKeys (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    hashCalls f (deriveKeys seed : OracleComp HashSpec ShakeOutput) = 1 :=
  hashCalls_deriveSecrets f .keys keyTag .keys seed

omit [ShakeTable] in
theorem hashCalls_sequenceFin {α : Type} {n : Nat} (f : QueryImpl HashSpec Id)
    (computation : Fin n → OracleComp HashSpec α) :
    hashCalls f (sequenceFin computation) = ∑ i, hashCalls f (computation i) := by
  induction n with
  | zero => simp [sequenceFin]
  | succ n ih =>
      simp only [sequenceFin, hashCalls_bind, hashCalls_pure, Nat.add_zero, ih,
        Fin.sum_univ_succ]

theorem hashCalls_chainWalk (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) (hsteps : start + steps ≤ chainLength - 1) :
    hashCalls f (chainWalk parameter lay tree leaf chain start steps value : OracleComp HashSpec Digest) = steps := by
  induction steps generalizing start value with
  | zero => simp only [chainWalk, hashCalls_pure]
  | succ steps ih =>
      rw [chainWalk, hashCalls_bind, dite_eq_left (by omega), hashCalls_tweakableHash, ih _ _ (by omega)]

theorem hashCalls_otsSecrets (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    hashCalls f (Seeded.otsSecrets parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) = 1 := by
  simp only [Seeded.otsSecrets, hashCalls_bind, hashCalls_deriveSecrets, hashCalls_pure,
    Nat.add_zero]

/-- A one-time key costs `1 + v (w - 1)` calls: `1 + 36 · 15 = 541`. -/
theorem hashCalls_oneTimePublicKey (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    hashCalls f (Seeded.oneTimePublicKey parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) =
      1 + numChains * (chainLength - 1) := by
  simp only [Seeded.oneTimePublicKey, hashCalls_sequenceFin, hashCalls_bind, hashCalls_otsSecrets]
  have walk (chain : ChainIndex) (value : Digest) :
      hashCalls f (chainWalk parameter lay tree leaf chain 0 (chainLength - 1) value :
        OracleComp HashSpec Digest) = chainLength - 1 :=
    hashCalls_chainWalk f parameter lay tree leaf chain 0 (chainLength - 1) value (by omega)
  simp only [walk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The hash calls of a one-time leaf with one node of its tree: `1 + v (w - 1) + 1 + 1 = 543`. -/
def leafCost : Nat := 1 + numChains * (chainLength - 1) + 2

omit [ShakeTable] in
theorem leafCost_ge : 98 ≤ leafCost := by
  unfold leafCost
  have := numChains_ge
  have := Nat.mul_le_mul numChains_ge (Nat.le_sub_one_of_lt chainLength_ge)
  omega

theorem hashCalls_treeNode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (level nodeIdx : Nat) :
    hashCalls f (Seeded.treeNode parameter lay tree seed level nodeIdx : OracleComp HashSpec Digest) =
      leafCost * 2 ^ level - 1 := by
  induction level generalizing nodeIdx with
  | zero =>
      simp only [Seeded.treeNode, hashCalls_bind, hashCalls_oneTimePublicKey, leafHash,
        hashCalls_tweakableHash, leafCost, pow_zero, Nat.mul_one]
      omega
  | succ level ih =>
      simp only [Seeded.treeNode, hashCalls_bind, ih, hashCalls_tweakableHash]
      have hpos : 0 < 2 ^ level := Nat.two_pow_pos level
      have hge := leafCost_ge
      have hmul : 98 * 2 ^ level ≤ leafCost * 2 ^ level := Nat.mul_le_mul_right _ hge
      rw [pow_succ, ← Nat.mul_assoc]
      omega

theorem hashCalls_treeNodes (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (level nodeIdx : Nat) :
    hashCalls f (Seeded.treeNodes parameter lay tree seed level nodeIdx :
      OracleComp HashSpec (Digest × (Nat → Nat → Digest))) =
      leafCost * 2 ^ level - 1 := by
  induction level generalizing nodeIdx with
  | zero =>
      simp only [Seeded.treeNodes, hashCalls_bind, hashCalls_oneTimePublicKey, leafHash,
        hashCalls_tweakableHash, hashCalls_pure, leafCost, pow_zero, Nat.mul_one]
      omega
  | succ level ih =>
      simp only [Seeded.treeNodes, hashCalls_bind, ih, hashCalls_tweakableHash, hashCalls_pure]
      have hpos : 0 < 2 ^ level := Nat.two_pow_pos level
      have hge := leafCost_ge
      have hmul : 98 * 2 ^ level ≤ leafCost * 2 ^ level := Nat.mul_le_mul_right _ hge
      rw [pow_succ, ← Nat.mul_assoc]
      omega

theorem hashCalls_forsSecrets (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (κ : FTree) (seed : MasterSeed) :
    hashCalls f (Seeded.forsSecrets parameter index κ seed : OracleComp HashSpec (FLeaf → Digest)) =
      1 := by
  simp only [Seeded.forsSecrets, hashCalls_bind, hashCalls_deriveSecrets, hashCalls_pure,
    Nat.add_zero]

theorem hashCalls_forsNode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (κ : FTree) (secrets : FLeaf → Digest) (level node : Nat)
    (hlevel : level ≤ forsHeight) :
    hashCalls f (Seeded.forsNode parameter index κ secrets level node : OracleComp HashSpec Digest) =
      2 ^ (level + 1) - 1 := by
  induction level generalizing node with
  | zero => simp only [Seeded.forsNode, forsLeafHash, hashCalls_tweakableHash, Nat.zero_add, pow_one]
  | succ level ih =>
      rw [Seeded.forsNode, hashCalls_bind, hashCalls_bind, dite_eq_left (by omega), hashCalls_tweakableHash,
        ih _ (by omega), ih _ (by omega)]
      have hp : 0 < 2 ^ (level + 1) := Nat.two_pow_pos _
      rw [pow_succ 2 (level + 1)]
      omega

theorem hashCalls_forsRoot (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (κ : FTree) (seed : MasterSeed) :
    hashCalls f (Seeded.forsRoot parameter index κ seed : OracleComp HashSpec Digest) =
      1 + (2 ^ (forsHeight + 1) - 1) := by
  rw [Seeded.forsRoot, hashCalls_bind, hashCalls_forsSecrets, hashCalls_forsNode f _ _ _ _ _ _ le_rfl]

theorem hashCalls_forsKey (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (seed : MasterSeed) :
    hashCalls f (Seeded.forsKey parameter index seed : OracleComp HashSpec ForsKey) =
      forsTrees * (1 + (2 ^ (forsHeight + 1) - 1)) + 1 := by
  rw [Seeded.forsKey, hashCalls_bind, hashCalls_sequenceFin, forsRootsHash, hashCalls_tweakableHash]
  simp only [hashCalls_forsRoot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

omit [ShakeTable] in
theorem hashCalls_encode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) (counter : Counter) :
    hashCalls f (encode parameter lay tree leaf message counter : OracleComp HashSpec (Option Encoding)) = 1 := by
  simp only [encode, hashCalls_bind, hashCalls_oracleHash, hashCalls_pure, Nat.add_zero]

/-- The cost of running the computations from index `0` up, stopping after the first failure. -/
def seqCost : {n : Nat} → (Fin n → Bool) → (Fin n → Nat) → Nat
  | 0, _, _ => 0
  | _ + 1, ok, cost => cost 0 + if ok 0 then seqCost (fun i => ok i.succ) (fun i => cost i.succ) else 0

omit [ShakeTable] in
theorem hashCalls_sequenceDep (f : QueryImpl HashSpec Id) : ∀ {n : Nat} {α : Fin n → Type}
    (computation : (i : Fin n) → OracleComp HashSpec (Option (α i))),
    hashCalls f (sequenceDep computation) =
      seqCost (fun i => (evalWithAnswerFn f (computation i)).isSome) (fun i => hashCalls f (computation i))
  | 0, _, _ => rfl
  | n + 1, α, computation => by
      simp only [sequenceDep, hashCalls_bind, seqCost]
      cases hhead : evalWithAnswerFn f (computation 0) with
      | none => simp only [hashCalls_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      | some head =>
          simp only [hashCalls_bind, Option.isSome_some, ↓reduceIte,
            hashCalls_sequenceDep f (α := fun i => α i.succ) fun i => computation i.succ]
          cases evalWithAnswerFn f (sequenceDep (α := fun i => α i.succ) fun i => computation i.succ) <;>
            simp only [hashCalls_pure, Nat.add_zero]

omit [ShakeTable] in
theorem hashCalls_sequenceLayers {α : Layer → Type} (f : QueryImpl HashSpec Id)
    (computation : (lay : Layer) → OracleComp HashSpec (Option (α lay))) :
    hashCalls f (sequenceLayers computation) =
      seqCost (fun lay => (evalWithAnswerFn f (computation lay)).isSome)
        (fun lay => hashCalls f (computation lay)) :=
  hashCalls_sequenceDep f computation

omit [ShakeTable] in
theorem hashCalls_messageDigestCall (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (root : Digest) (message : Message) (randomness : Randomness) :
    hashCalls f (messageDigestCall parameter root message randomness : OracleComp HashSpec HashOutput) = 1 := by
  simp [messageDigestCall]

omit [ShakeTable] in
theorem hashCalls_messageDigest (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (root : Digest) (message : Message) (randomness : Randomness) :
    hashCalls f (messageDigest parameter root message randomness : OracleComp HashSpec MessageDigest) =
      digestCalls := by
  simp only [messageDigest, hashCalls_bind, hashCalls_sequenceFin, hashCalls_messageDigestCall, hashCalls_pure,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_zero]

omit [ShakeTable] in
theorem hashCalls_signAttempt (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (message : Message) (randomness : Randomness) :
    hashCalls f (Seeded.signAttempt sk message randomness : OracleComp HashSpec (Option Index)) = 1 := by
  rw [Seeded.signAttempt, hashCalls_bind, hashCalls_messageDigestCall]
  split <;> rfl

end leanSphincs.Security.Prefix

end

section

/-! Counting the hash queries of lifted hash computations: on a fixed answer function, counting returns
the value together with its `hashCalls`. Private randomizer draws count zero. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.Prefix

variable [Params]
open Concrete QueryCap

attribute [local irreducible] encodingAttemptLimit digestAttemptLimit Seeded.finishSign
  Seeded.signAttempt
set_option backward.isDefEq.respectTransparency false

theorem counted_lift_hash {α : Type} (computation : OracleComp HashSpec α) :
    counted SourceHash (liftM computation : OracleComp OracleWorld α) =
    (liftM (counted (fun _ => True) computation) : OracleComp OracleWorld (α × Nat)) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, counted_pure]
  | query_bind input next ih =>
      simp only [liftM_bind]
      change counted SourceHash (liftM (OracleWorld.query (.inr input)) >>= fun output => liftM (next output)) = _
      simp only [counted_query_bind, SourceHash, ite_true, ih, liftM_bind, liftM_pure]
      rfl

theorem eval_counted_hash {α : Type} (f : QueryImpl HashSpec Id) (computation : OracleComp HashSpec α) :
    evalWithAnswerFn f (counted (fun _ => True) computation) =
      (evalWithAnswerFn f computation, hashCalls f computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      simp only [counted_query_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
        show evalWithAnswerFn f (liftM (HashSpec.query input)) = f input from simulateQ_spec_query f input,
        ih, ite_true]
      simp only [hashCalls, queriedInputs_query_bind, List.length_cons, Nat.add_comm]

theorem fixedHashWorld_counted_lift_hash {α : Type} (f : QueryImpl HashSpec Id)
    (computation : OracleComp HashSpec α) :
    simulateQ (fixedHashWorld f) (counted SourceHash (liftM computation : OracleComp OracleWorld α)) =
      PMF.pure (evalWithAnswerFn f computation, hashCalls f computation) := by
  rw [counted_lift_hash, fixedHashWorld_lift_hash, eval_counted_hash]

end leanSphincs.Security.Prefix

end

section

/-! The exact hash cost of key generation: `c · 2^b + (h_top - b) + [b < h_top]` calls, with
`b = keptHeight topLayer`, `h_top` the height of the top layer and `c = leafCost = 543`: the kept subtree,
the spine with the key derivation, and one derivation of the surrogates when the layer is pruned. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.Prefix

variable [Params] [ShakeTable]
open Concrete Completeness SeedModel

attribute [local irreducible] Seeded.treeNode Seeded.treeNodes Seeded.spineNode Seeded.treeRoot
set_option backward.isDefEq.respectTransparency false

def surrogatesCost (lay : Layer) : Nat := if keptHeight lay < layerHeight lay then 1 else 0

omit [ShakeTable] in
theorem surrogatesCost_of_ne_top (lay : Layer) (h : lay.val ≠ 0) : surrogatesCost lay = 0 := by
  unfold surrogatesCost
  rw [keptHeight_of_ne_top lay h]
  exact ite_eq_right (lt_irrefl _)

theorem hashCalls_surrogates (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (lay : Layer) :
    hashCalls f (Seeded.surrogates parameter seed lay : OracleComp HashSpec (Nat → Digest)) =
      surrogatesCost lay := by
  unfold Seeded.surrogates surrogatesCost
  split
  · simp only [hashCalls_bind, hashCalls_deriveSecrets, hashCalls_pure, Nat.add_zero]
  · rfl

omit [ShakeTable] in
theorem hashCalls_spineNode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (sibling : Nat → Digest) (keptRoot : Digest) (steps : Nat) :
    hashCalls f (Seeded.spineNode parameter lay tree sibling keptRoot steps :
      OracleComp HashSpec Digest) = steps := by
  induction steps with
  | zero => simp only [Seeded.spineNode, hashCalls_pure]
  | succ steps ih => rw [Seeded.spineNode, hashCalls_bind, ih, hashCalls_tweakableHash]

theorem hashCalls_treeRoot (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) :
    hashCalls f (Seeded.treeRoot parameter lay tree seed : OracleComp HashSpec Digest) =
      surrogatesCost lay + (leafCost * 2 ^ keptHeight lay - 1) +
        (layerHeight lay - keptHeight lay) := by
  rw [Seeded.treeRoot, hashCalls_bind, hashCalls_surrogates, hashCalls_bind, hashCalls_treeNode,
    hashCalls_spineNode, Nat.add_assoc]

def keygenHashCost : Nat :=
  leafCost * 2 ^ keptHeight topLayer + (layerHeight topLayer - keptHeight topLayer) +
    surrogatesCost topLayer

theorem hashCalls_keygenFromSeed (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    hashCalls f (Seeded.keygenFromSeed seed) = keygenHashCost := by
  unfold keygenHashCost
  simp only [Seeded.keygenFromSeed, hashCalls_bind, hashCalls_deriveKeys, hashCalls_surrogates,
    hashCalls_treeNodes, hashCalls_spineNode, hashCalls_pure, Nat.add_zero]
  have : 0 < leafCost * 2 ^ keptHeight topLayer :=
    Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) leafCost_ge) (Nat.two_pow_pos _)
  omega

end leanSphincs.Security.Prefix

end

section

/-! The fixed-function cost world (`fixedWorldCost`: private draws are free, hash queries cost one
each), and how mapping the base monad commutes with query logging and with lifting. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.Prefix

variable [Params]
open Concrete Completeness SeedModel
open SeedCoupling
open QueryCap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000
attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

noncomputable def fixedWorldCost (f : QueryImpl HashSpec Id) :
    QueryImpl OracleWorld (AddWriterT Nat PMF) :=
  (fixedHashWorld f).withAddCost (fun | .inl _ => 0 | .inr _ => 1)

theorem map_logging_query {I J : Type} {spec : OracleSpec I} {target : OracleSpec J}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (outer : QueryImpl target m) (inner : QueryImpl spec (OracleComp target)) (input : I) :
    (outer.writerTMapBase inner.withLogging) input =
      (QueryImpl.withLogging (spec := spec) (fun t => simulateQ outer (inner t))) input := by
  apply WriterT.ext
  simp only [QueryImpl.writerTMapBase, QueryImpl.run_withLogging_apply]
  change simulateQ outer (inner input >>= fun output =>
    pure (output, (show QueryLog spec from [⟨input, output⟩]))) = _
  simp only [simulateQ_bind, simulateQ_pure]

theorem map_lift_query {I J : Type} {spec : OracleSpec I} {target : OracleSpec J}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    {log : Type} [EmptyCollection log] [Append log]
    (outer : QueryImpl target m) (inner : QueryImpl spec (OracleComp target)) (input : I) :
    (outer.writerTMapBase (inner.liftTarget (WriterT log (OracleComp target)))) input =
      (liftM (simulateQ outer (inner input)) : WriterT log m (spec.Range input)) := by
  apply WriterT.ext
  change simulateQ outer ((fun output => (output, (∅ : log))) <$> inner input) = _
  rw [simulateQ_map]
  rfl

end leanSphincs.Security.Prefix

end
