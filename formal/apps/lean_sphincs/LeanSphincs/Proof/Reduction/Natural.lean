module

public import LeanSphincs.Proof.Scheme.Table

@[expose] public section

/-!
# The honest algorithms are natural in the hash oracles

Key generation and signing are written for any monad with the two hash-query capabilities. A monad
morphism that preserves them (`SchemeHom`) sends each algorithm to itself, and `tableImpl` is one.
-/

open OracleComp OracleSpec

namespace leanSphincs.Security.Natural

variable [Params]

open Concrete Seeded

-- the attempt limits are `2 ^ 32`; unfolding them unfolds the loops that many times
attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- A monad morphism that preserves the two hash-query capabilities. -/
structure SchemeHom (m n : Type → Type) [Monad m] [Monad n]
    [HasQuery HashSpec m] [HasQuery ShakeCallSpec m] [HasQuery HashSpec n]
    [HasQuery ShakeCallSpec n] where
  map : {α : Type} → m α → n α
  map_pure : ∀ {α : Type} (a : α), map (pure a) = pure a
  map_bind : ∀ {α β : Type} (x : m α) (f : α → m β), map (x >>= f) = map x >>= fun a => map (f a)
  map_hash : ∀ input, map (HasQuery.query (spec := HashSpec) (m := m) input) =
    HasQuery.query (spec := HashSpec) (m := n) input
  map_shake : ∀ call, map (HasQuery.query (spec := ShakeCallSpec) (m := m) call) =
    HasQuery.query (spec := ShakeCallSpec) (m := n) call

namespace SchemeHom

variable {m n : Type → Type} [Monad m] [Monad n]
  [HasQuery HashSpec m] [HasQuery ShakeCallSpec m] [HasQuery HashSpec n] [HasQuery ShakeCallSpec n]
  (φ : SchemeHom m n)

/-! ### Control flow -/

theorem map_ite {α : Type} (c : Prop) [Decidable c] (a b : m α) :
    φ.map (if c then a else b) = if c then φ.map a else φ.map b := by
  split <;> rfl

theorem map_dite {α : Type} (c : Prop) [Decidable c] (a : c → m α) (b : ¬c → m α) :
    φ.map (dite c a b) = dite c (fun h => φ.map (a h)) (fun h => φ.map (b h)) := by
  split <;> rfl

theorem map_sequenceFin {α : Type} {k : Nat} (computation : Fin k → m α) :
    φ.map (sequenceFin computation) = sequenceFin fun i => φ.map (computation i) := by
  induction k with
  | zero => simp only [sequenceFin, φ.map_pure]
  | succ k ih => simp only [sequenceFin, φ.map_bind, φ.map_pure, ih]

theorem map_sequenceDep : ∀ {k : Nat} {α : Fin k → Type} (computation : (i : Fin k) → m (Option (α i))),
    φ.map (sequenceDep computation) = sequenceDep fun i => φ.map (computation i)
  | 0, _, _ => by simp only [sequenceDep, φ.map_pure]
  | k + 1, α, computation => by
      simp only [sequenceDep, φ.map_bind]
      congr 1
      funext head
      cases head with
      | none => simp only [φ.map_pure]
      | some head =>
          simp only [φ.map_bind, map_sequenceDep (α := fun i => α i.succ) fun i => computation i.succ]
          congr 1
          funext tail
          cases tail <;> simp only [φ.map_pure]

theorem map_sequenceLayers {α : Layer → Type} (computation : (lay : Layer) → m (Option (α lay))) :
    φ.map (sequenceLayers computation) = sequenceLayers fun lay => φ.map (computation lay) :=
  φ.map_sequenceDep computation

/-! ### The hash wrappers -/

theorem map_oracleHash (input : HashInput) :
    φ.map (oracleHash input) = oracleHash input := φ.map_hash input

theorem map_tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    φ.map (tweakableHash parameter domain payload) = tweakableHash parameter domain payload := by
  simp only [tweakableHash, φ.map_bind, φ.map_pure, map_oracleHash]

theorem map_deriveSecrets (read : ShakeRead) (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    φ.map (deriveSecrets read parameter domain seed) = deriveSecrets read parameter domain seed :=
  φ.map_shake _

theorem map_deriveKeys (seed : MasterSeed) : φ.map (deriveKeys seed) = deriveKeys seed := by
  simp only [deriveKeys, map_deriveSecrets]

theorem map_deriveRandomizer (prf : HashOutput) (parameter : PublicParameter) (message : Message) :
    φ.map (deriveRandomizer prf parameter message) = deriveRandomizer prf parameter message := by
  simp only [deriveRandomizer, φ.map_bind, φ.map_pure, map_oracleHash]

theorem map_chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (start steps : Nat) (value : Digest) :
    φ.map (chainWalk parameter lay tree leaf chainIdx start steps value) =
      chainWalk parameter lay tree leaf chainIdx start steps value := by
  induction steps with
  | zero => simp only [chainWalk, φ.map_pure]
  | succ steps ih => simp only [chainWalk, φ.map_bind, ih, map_dite, map_tweakableHash, φ.map_pure]

theorem map_leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    φ.map (leafHash parameter lay tree leaf endpoints) = leafHash parameter lay tree leaf endpoints := by
  simp only [leafHash, map_tweakableHash]

theorem map_encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) :
    φ.map (encode parameter lay tree leaf message counter) =
      encode parameter lay tree leaf message counter := by
  simp only [encode, φ.map_bind, φ.map_pure, map_oracleHash]

theorem map_forsLeafHash (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (secret : Digest) :
    φ.map (forsLeafHash parameter index κ leaf secret) = forsLeafHash parameter index κ leaf secret := by
  simp only [forsLeafHash, map_tweakableHash]

theorem map_forsRootsHash (parameter : PublicParameter) (index : Index) (roots : FTree → Digest) :
    φ.map (forsRootsHash parameter index roots) = forsRootsHash parameter index roots := by
  simp only [forsRootsHash, map_tweakableHash]

theorem map_messageDigestCall (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    φ.map (messageDigestCall parameter root message randomness) =
      messageDigestCall parameter root message randomness :=
  φ.map_oracleHash _

theorem map_messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    φ.map (messageDigest parameter root message randomness) =
      messageDigest parameter root message randomness := by
  simp only [messageDigest, φ.map_bind, φ.map_pure, map_sequenceFin, map_messageDigestCall]

/-! ### The one-time signature and the tree -/

theorem map_otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    φ.map (otsSecrets parameter lay tree leaf seed) = otsSecrets parameter lay tree leaf seed := by
  simp only [otsSecrets, φ.map_bind, φ.map_pure, map_deriveSecrets]

theorem map_oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    φ.map (oneTimePublicKey parameter lay tree leaf seed) =
      oneTimePublicKey parameter lay tree leaf seed := by
  simp only [oneTimePublicKey, φ.map_bind, map_otsSecrets, map_sequenceFin, map_chainWalk]

theorem map_otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput) (attempts counter : Nat) :
    φ.map (otsSignFrom parameter lay tree leaf seed message attempts counter) =
      otsSignFrom parameter lay tree leaf seed message attempts counter := by
  induction attempts generalizing counter with
  | zero => simp only [otsSignFrom, φ.map_pure]
  | succ attempts ih =>
      simp only [otsSignFrom, φ.map_bind, map_encode]
      congr 1
      funext result
      cases result with
      | none => exact ih (counter + 1)
      | some encoding =>
          simp only [φ.map_bind, φ.map_pure, map_otsSecrets, map_sequenceFin, map_chainWalk]

theorem map_otsSign (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput) :
    φ.map (otsSign parameter lay tree leaf seed message) =
      otsSign parameter lay tree leaf seed message :=
  φ.map_otsSignFrom parameter lay tree leaf seed message _ 0

theorem map_treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (level nodeIdx : Nat) :
    φ.map (treeNode parameter lay tree seed level nodeIdx) =
      treeNode parameter lay tree seed level nodeIdx := by
  induction level generalizing nodeIdx with
  | zero => simp only [treeNode, φ.map_bind, map_oneTimePublicKey, map_leafHash]
  | succ level ih => simp only [treeNode, φ.map_bind, ih, map_tweakableHash]

theorem map_treeNodes (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (level nodeIdx : Nat) :
    φ.map (treeNodes parameter lay tree seed level nodeIdx) =
      treeNodes parameter lay tree seed level nodeIdx := by
  induction level generalizing nodeIdx with
  | zero => simp only [treeNodes, φ.map_bind, φ.map_pure, map_oneTimePublicKey, map_leafHash]
  | succ level ih => simp only [treeNodes, φ.map_bind, φ.map_pure, ih, map_tweakableHash]

theorem map_surrogates (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer) :
    φ.map (surrogates parameter seed lay) = surrogates parameter seed lay := by
  simp only [surrogates, map_ite, φ.map_bind, map_deriveSecrets, φ.map_pure]

theorem map_spineNode (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (sibling : Nat → Digest) (keptRoot : Digest) (steps : Nat) :
    φ.map (spineNode parameter lay tree sibling keptRoot steps) =
      spineNode parameter lay tree sibling keptRoot steps := by
  induction steps with
  | zero => simp only [spineNode, φ.map_pure]
  | succ steps ih =>
      simp only [spineNode, φ.map_bind, ih, map_tweakableHash]

theorem map_treeRoot (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (seed : MasterSeed) :
    φ.map (treeRoot parameter lay tree seed) = treeRoot parameter lay tree seed := by
  simp only [treeRoot, φ.map_bind, map_surrogates, map_treeNode, map_spineNode]

theorem map_treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) :
    φ.map (treePath parameter lay tree seed leaf) = treePath parameter lay tree seed leaf := by
  simp only [treePath, φ.map_bind, map_surrogates, map_sequenceFin, map_ite, map_treeNode,
    φ.map_pure]

/-! ### FORS -/

theorem map_forsSecrets (parameter : PublicParameter) (index : Index) (κ : FTree)
    (seed : MasterSeed) :
    φ.map (forsSecrets parameter index κ seed) = forsSecrets parameter index κ seed := by
  simp only [forsSecrets, φ.map_bind, φ.map_pure, map_deriveSecrets]

theorem map_forsNode (parameter : PublicParameter) (index : Index) (κ : FTree)
    (secrets : FLeaf → Digest) (level node : Nat) :
    φ.map (forsNode parameter index κ secrets level node) =
      forsNode parameter index κ secrets level node := by
  induction level generalizing node with
  | zero => simp only [forsNode, map_forsLeafHash]
  | succ level ih =>
      simp only [forsNode, φ.map_bind, ih, map_dite, map_tweakableHash, φ.map_pure]

theorem map_forsRoot (parameter : PublicParameter) (index : Index) (κ : FTree) (seed : MasterSeed) :
    φ.map (forsRoot parameter index κ seed) = forsRoot parameter index κ seed := by
  simp only [forsRoot, φ.map_bind, map_forsSecrets, map_forsNode]

theorem map_forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) :
    φ.map (forsKey parameter index seed) = forsKey parameter index seed := by
  simp only [forsKey, φ.map_bind, map_sequenceFin, map_forsRoot, map_forsRootsHash]

theorem map_treeOpen (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) :
    φ.map (treeOpen parameter index κ leaf seed) = treeOpen parameter index κ leaf seed := by
  simp only [treeOpen, φ.map_bind, φ.map_pure, map_forsSecrets, map_sequenceFin, map_forsNode]

theorem map_forsOpen (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (seed : MasterSeed) :
    φ.map (forsOpen parameter index leaves seed) = forsOpen parameter index leaves seed := by
  simp only [forsOpen, map_sequenceFin, map_treeOpen]

/-! ### Key generation and signing -/

theorem map_keygenFromSeed (seed : MasterSeed) :
    φ.map (keygenFromSeed seed) = keygenFromSeed seed := by
  simp only [keygenFromSeed, φ.map_bind, φ.map_pure, map_deriveKeys, map_surrogates, map_treeNodes,
    map_spineNode]

theorem map_signAttempt (secretKey : SecretKey) (message : Message) (randomness : Randomness) :
    φ.map (signAttempt secretKey message randomness) = signAttempt secretKey message randomness := by
  simp only [signAttempt, φ.map_bind, φ.map_pure, map_ite, map_messageDigestCall]

theorem map_keyMessage (parameter : PublicParameter) (seed : MasterSeed)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    φ.map (keyMessage parameter seed lay tree leaf) =
      keyMessage parameter seed lay tree leaf := by
  simp only [keyMessage, map_dite, φ.map_bind, φ.map_pure, map_treeRoot, map_forsKey]

theorem map_layerMessage (secretKey : SecretKey) (index : Index) (lay : Layer) :
    φ.map (layerMessage secretKey index lay) = layerMessage secretKey index lay :=
  φ.map_keyMessage _ _ _ _ _

theorem map_layerPath (secretKey : SecretKey) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    φ.map (layerPath secretKey lay tree leaf) = layerPath secretKey lay tree leaf := by
  simp only [layerPath, map_ite, φ.map_pure, map_treePath]

theorem map_signLayer (secretKey : SecretKey) (index : Index) (lay : Layer) :
    φ.map (signLayer secretKey index lay) = signLayer secretKey index lay := by
  simp only [signLayer, φ.map_bind, map_layerMessage, map_otsSign]
  congr 1
  funext message
  congr 1
  funext result
  cases result with
  | none => simp only [φ.map_pure]
  | some pair => simp only [φ.map_bind, φ.map_pure, map_layerPath]

theorem map_signDigestLoop (secretKey : SecretKey) (message : Message)
    (attempts : Nat) (randomness : Randomness) :
    φ.map (signDigestLoop secretKey message attempts randomness) =
      signDigestLoop secretKey message attempts randomness := by
  induction attempts generalizing randomness with
  | zero => simp only [signDigestLoop, φ.map_pure]
  | succ attempts ih =>
      simp only [signDigestLoop, φ.map_bind, map_signAttempt]
      congr 1
      funext result
      cases result with
      | none => exact ih (randomness + 1)
      | some index => simp only [φ.map_pure]

theorem map_sign (secretKey : SecretKey) (message : Message) :
    φ.map (sign secretKey message) = sign secretKey message := by
  simp only [sign, φ.map_bind, map_deriveRandomizer, map_signDigestLoop]
  congr 1
  funext base
  congr 1
  funext landed
  cases landed with
  | none => simp only [φ.map_pure]
  | some pair =>
      simp only [φ.map_bind, map_messageDigest, map_forsOpen, map_sequenceLayers, map_signLayer]
      congr 1
      funext digest
      congr 1
      funext opening
      congr 1
      funext layers
      cases layers <;> simp only [φ.map_pure]

end SchemeHom

/-! ### The table interpretation -/

/-- The two hash oracles in the one-oracle world: a SHAKE256 query is `tableQuery`. -/
noncomputable def tableImpl [ShakeTable] : QueryImpl HashesSpec (OracleComp HashSpec)
  | .inl input => liftM (HashSpec.query input)
  | .inr input => tableQuery input

noncomputable def tableHom [ShakeTable] : SchemeHom (OracleComp HashesSpec) (OracleComp HashSpec) where
  map := fun x => simulateQ tableImpl x
  map_pure := fun a => simulateQ_pure _ a
  map_bind := fun x f => simulateQ_bind _ x f
  map_hash := fun input => simulateQ_spec_query tableImpl (.inl input)
  map_shake := fun call => by
    show simulateQ tableImpl (shakePrefix call.2 <$>
      (liftM (HashesSpec.query (.inr call.1)) : OracleComp HashesSpec ShakeOutput)) =
        shakePrefix call.2 <$> tableQuery call.1
    rw [simulateQ_map, simulateQ_spec_query]
    rfl

theorem simulateQ_tableImpl_keygenFromSeed [ShakeTable] (seed : MasterSeed) :
    simulateQ tableImpl (Seeded.keygenFromSeed seed : OracleComp HashesSpec (PublicKey × Seeded.SecretKey)) =
      (Seeded.keygenFromSeed seed : OracleComp HashSpec (PublicKey × Seeded.SecretKey)) :=
  tableHom.map_keygenFromSeed seed

theorem simulateQ_tableImpl_sign [ShakeTable] (sk : Seeded.SecretKey) (message : Message) :
    simulateQ tableImpl (Seeded.sign sk message : OracleComp HashesSpec (Option Signature)) =
      (Seeded.sign sk message : OracleComp HashSpec (Option Signature)) :=
  tableHom.map_sign sk message

end leanSphincs.Security.Natural
