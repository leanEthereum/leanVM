module

public import LeanSphincs.Proof.Classification.Verifier
public import LeanSphincs.Proof.Scheme.Domains
public import VCVio.OracleComp.QueryTracking.QueryBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Every hash input of the honest algorithms and of the verifier has at most `n + 22 + n v` bytes
(`bound`), so longer adversarial inputs can be simulated privately. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.Short

variable [Params] [ShakeTable]

open Concrete

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- The longest honest input: `n + 22` bytes and the `n v` bytes of the chain ends of a WOTS+C key. -/
def bound : Nat := hashBytes + 22 + hashBytes * numChains

omit [ShakeTable] in
theorem bound_ge : 560 ≤ bound := by
  unfold bound
  rw [hashBytes_eq, numChains_eq]
  decide

def IsShort (input : HashInput) : Prop := input.length ≤ bound

instance : DecidablePred IsShort := fun input => inferInstanceAs (Decidable (input.length ≤ bound))

/-- Every hash query of the computation is short. -/
def Only {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  oa.IsQueryBoundP (fun input => ¬IsShort input) 0

omit [ShakeTable] in
theorem Only.pure' {α : Type} (value : α) : Only (pure value : OracleComp HashSpec α) := trivial

omit [ShakeTable] in
theorem Only.bind {α β : Type} {oa : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    (h : Only oa) (hnext : ∀ value, Only (next value)) : Only (oa >>= next) := by
  have := isQueryBoundP_bind (n := 0) (m := 0) h (fun value _ => hnext value)
  simpa [Only] using this

omit [ShakeTable] in
theorem Only.ite {α : Type} (condition : Prop) [Decidable condition]
    {left right : OracleComp HashSpec α} (hleft : Only left) (hright : Only right) :
    Only (if condition then left else right) := by
  split
  · exact hleft
  · exact hright

omit [ShakeTable] in
theorem Only.query {input : HashInput} (h : IsShort input) :
    Only (oracleHash input : OracleComp HashSpec HashOutput) := by
  simp only [Only, oracleHash, HasQuery.query]
  rw [isQueryBoundP_query_iff]
  intro hlong
  exact absurd h hlong

omit [ShakeTable] in
theorem tweakableHashInput_length (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    (tweakableHashInput parameter domain payload).length = hashBytes + 22 + payload.length := by
  simp only [tweakableHashInput, tweakBytes, List.length_append, fieldBytes_length, bytesLE_length]

omit [ShakeTable] in
theorem keygenHashInput_length (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : (keygenHashInput parameter domain seed).length = hashBytes + 54 :=
  keygenHashInput_length' parameter domain seed

omit [ShakeTable] in
theorem Only.tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (h : payload.length ≤ hashBytes * numChains) :
    Only (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash
  refine Only.bind (Only.query ?_) (fun _ => Only.pure' _)
  simp only [IsShort, bound, tweakableHashInput_length]
  omega

omit [ShakeTable] in
theorem Only.tweakableHash32 (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (h : payload.length ≤ 2 * hashBytes + 4) :
    Only (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) :=
  Only.tweakableHash parameter domain payload (by
    have := Nat.mul_le_mul_left hashBytes numChains_ge
    have := hashBytes_eq
    omega)

theorem Only.deriveSecrets (read : ShakeRead) (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    Only (leanSphincs.deriveSecrets read parameter domain seed : OracleComp HashSpec ShakeOutput) := by
  rw [deriveSecrets_table, tableQuery, map_eq_bind_pure_comp, bind_assoc]
  refine Only.bind (Only.query ?_) (fun _ => ?_)
  · have := bound_ge; have := hashBytes_eq
    simp only [IsShort, keygenHashInput_length]
    omega
  · rw [pure_bind]
    exact Only.pure' _

theorem Only.deriveKeys (seed : MasterSeed) :
    Only (leanSphincs.deriveKeys seed : OracleComp HashSpec ShakeOutput) :=
  Only.deriveSecrets .keys keyTag .keys seed

omit [ShakeTable] in
theorem Only.sequenceFin {α : Type} {n : Nat} (computation : Fin n → OracleComp HashSpec α)
    (h : ∀ i, Only (computation i)) : Only (Concrete.sequenceFin computation) := by
  induction n with
  | zero => exact Only.pure' _
  | succ n ih =>
      rw [Concrete.sequenceFin]
      exact Only.bind (h 0) (fun _ => Only.bind (ih _ (fun i => h i.succ)) (fun _ => Only.pure' _))

omit [ShakeTable] in
theorem bytes16_length (value : Digest) : (bytesLE hashBytes value).length = hashBytes :=
  bytesLE_length _ _

omit [ShakeTable] in
theorem nodePayload_length (left right : Digest) :
    (nodePayload left right).length = 2 * hashBytes := by
  simp only [nodePayload, List.length_append, bytesLE_length]
  omega

omit [ShakeTable] in
theorem flatMap_bytes_length' {n : Nat} (values : Fin n → BitVec (8 * hashBytes)) :
    ((List.ofFn values).flatMap (bytesLE hashBytes)).length = hashBytes * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.flatMap_cons, List.length_append, bytesLE_length,
        ih (fun i => values i.succ)]
      ring

omit [ShakeTable] in
theorem flatMap_bytes_length {n : Nat} (values : Fin n → Digest) :
    ((List.ofFn values).flatMap (bytesLE hashBytes)).length = hashBytes * n :=
  flatMap_bytes_length' values

omit [ShakeTable] in
theorem leafPayload_length (endpoints : ChainIndex → Digest) :
    (leafPayload endpoints).length = hashBytes * numChains := by
  rw [leafPayload, flatMap_bytes_length]

omit [ShakeTable] in
theorem rootsPayload_length (roots : FTree → Digest) :
    (rootsPayload roots).length = hashBytes * forsTrees := by
  rw [rootsPayload, flatMap_bytes_length]

omit [ShakeTable] in
theorem Only.chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : Nat) :
    ∀ steps value, Only (Concrete.chainWalk parameter lay tree leaf chainIdx start steps value :
      OracleComp HashSpec Digest)
  | 0, value => Only.pure' _
  | steps + 1, value => by
      rw [Concrete.chainWalk]
      refine Only.bind (Only.chainWalk parameter lay tree leaf chainIdx start steps value) ?_
      intro previous
      split
      · exact Only.tweakableHash32 _ _ _ (by rw [bytes16_length]; omega)
      · exact Only.pure' _

omit [ShakeTable] in
theorem Only.sequenceDep : ∀ {n : Nat} {α : Fin n → Type}
    {computation : (i : Fin n) → OracleComp HashSpec (Option (α i))}, (∀ i, Only (computation i)) →
      Only (sequenceDep computation)
  | 0, _, _, _ => Only.pure' _
  | _ + 1, α, computation, h => by
      unfold leanSphincs.Concrete.sequenceDep
      refine Only.bind (h 0) (fun head => ?_)
      rcases head with _ | head
      · exact Only.pure' _
      · refine Only.bind (Only.sequenceDep (α := fun i => α i.succ) fun i => h i.succ) (fun tail => ?_)
        rcases tail with _ | tail <;> exact Only.pure' _

omit [ShakeTable] in
theorem Only.leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    Only (Concrete.leafHash parameter lay tree leaf endpoints : OracleComp HashSpec Digest) :=
  Only.tweakableHash _ _ _ (by rw [leafPayload_length])

/-- A layer's message is `n` bytes: the FORS key or a root. -/
def ShortMessage (message : HashInput) : Prop := message.length ≤ hashBytes

omit [ShakeTable] in
theorem shortMessage_root (root : Digest) : ShortMessage (rootPayload root) := by
  unfold ShortMessage rootPayload; rw [bytesLE_length]

omit [ShakeTable] in
theorem Only.encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : ShortMessage message) (counter : Counter) :
    Only (Concrete.encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) := by
  unfold Concrete.encode
  unfold ShortMessage at hmsg
  exact Only.bind (Only.tweakableHash32 _ _ _ (by simp [bytesBE_length]; omega))
    (fun _ => Only.pure' _)

omit [ShakeTable] in
theorem Only.otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : ShortMessage message) (counter : Counter)
    (values : ChainIndex → Digest) :
    Only (Concrete.otsLeaf parameter lay tree leaf message counter values :
      OracleComp HashSpec (Option Digest)) := by
  unfold Concrete.otsLeaf
  refine Only.bind (Only.encode _ _ _ _ _ hmsg _) ?_
  intro encoding
  cases encoding with
  | none => exact Only.pure' _
  | some encoding =>
      exact Only.bind (Only.sequenceFin _ fun chainIdx => Only.chainWalk _ _ _ _ _ _ _ _)
        (fun _ => Only.bind (Only.leafHash _ _ _ _ _) (fun _ => Only.pure' _))

omit [ShakeTable] in
theorem Only.treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (path : Nat → Digest) :
    ∀ levels value, Only (Concrete.treeFold parameter lay tree leaf path levels value :
      OracleComp HashSpec Digest)
  | 0, value => Only.pure' _
  | levels + 1, value => by
      rw [Concrete.treeFold]
      refine Only.bind (Only.treeFold parameter lay tree leaf path levels value) ?_
      intro current
      split <;> exact Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)

omit [ShakeTable] in
theorem Only.forsLeafHash (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (secret : Digest) :
    Only (Concrete.forsLeafHash parameter index κ leaf secret : OracleComp HashSpec Digest) :=
  Only.tweakableHash32 _ _ _ (by rw [bytes16_length]; omega)

omit [ShakeTable] in
theorem Only.forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) :
    ∀ levels value, Only (Concrete.forsFold parameter index κ leaf path levels value :
      OracleComp HashSpec Digest)
  | 0, value => Only.pure' _
  | levels + 1, value => by
      rw [Concrete.forsFold]
      refine Only.bind (Only.forsFold parameter index κ leaf path levels value) ?_
      intro current
      dsimp only
      split_ifs
      · exact Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)
      · exact Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)
      · exact Only.pure' _

omit [ShakeTable] in
theorem Only.forsRootsHash (parameter : PublicParameter) (index : Index) (roots : FTree → Digest) :
    Only (Concrete.forsRootsHash parameter index roots : OracleComp HashSpec ForsKey) :=
  Only.tweakableHash _ _ _ (by rw [rootsPayload_length]; exact Nat.mul_le_mul_left _ Params.forsTrees_le)

omit [ShakeTable] in
theorem Only.forsRecover (parameter : PublicParameter) (index : Index)
    (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    Only (Concrete.forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  unfold Concrete.forsRecover Concrete.treeRecover
  exact Only.bind (Only.sequenceFin _ fun κ => Only.bind (Only.forsLeafHash _ _ _ _ _) (fun _ =>
    Only.forsFold _ _ _ _ _ _ _)) (fun _ => Only.forsRootsHash _ _ _)

omit [ShakeTable] in
theorem Only.messageDigestCall (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    Only (Concrete.messageDigestCall parameter root message randomness :
      OracleComp HashSpec HashOutput) := by
  unfold Concrete.messageDigestCall
  apply Only.query
  have := bound_ge; have := hashBytes_eq
  simp only [IsShort, messageDigestInput_length']
  omega

omit [ShakeTable] in
theorem Only.messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    Only (Concrete.messageDigest parameter root message randomness :
      OracleComp HashSpec MessageDigest) := by
  unfold Concrete.messageDigest
  exact Only.bind (Only.sequenceFin _ fun _ => Only.messageDigestCall _ _ _ _) (fun _ => Only.pure' _)

attribute [local irreducible] Concrete.treeFold Concrete.chainWalk
  Concrete.otsLeaf Concrete.forsRecover Concrete.messageDigest

omit [ShakeTable] in
theorem Only.verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    ∀ (n : Nat) (message : HashInput), ShortMessage message →
      Only (Concrete.verifyLayers parameter index signature n message :
        OracleComp HashSpec (Option Digest))
  | 0, _, _ => Only.pure' _
  | n + 1, message, hmsg => by
      rw [Concrete.verifyLayers]
      split
      · refine Only.bind (Only.otsLeaf _ _ _ _ _ hmsg _ _) ?_
        intro value
        cases value with
        | none => exact Only.pure' _
        | some value =>
            refine Only.bind (Only.treeFold _ _ _ _ _ _ value) (fun root => ?_)
            split
            · exact Only.pure' _
            · exact Only.verifyLayers parameter index signature n _ (shortMessage_root root)
      · exact Only.pure' _

omit [ShakeTable] in
theorem Only.verify (publicKey : PublicKey) (message : Message) (signature : Signature) :
    Only (Concrete.verify publicKey message signature : OracleComp HashSpec Bool) := by
  rw [verify_eq_layers]
  refine Only.bind (Only.messageDigest _ _ _ _) ?_
  intro digest
  refine Only.bind (Only.forsRecover _ _ _ _) ?_
  intro key
  refine Only.bind (Only.verifyLayers _ _ _ _ _ (shortMessage_root key)) ?_
  intro value
  cases value <;> exact Only.pure' _

namespace Seeded
open leanSphincs.Seeded

theorem Only.otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    Only (otsSecrets parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) :=
  Short.Only.bind (Short.Only.deriveSecrets _ _ _ _) (fun _ => Short.Only.pure' _)

theorem Only.oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    Only (oneTimePublicKey parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) :=
  Short.Only.bind (Only.otsSecrets _ _ _ _ _) (fun _ =>
    Short.Only.sequenceFin _ fun _ => Short.Only.chainWalk _ _ _ _ _ _ _ _)

theorem Only.otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput) (hmsg : ShortMessage message) :
    ∀ attempts counter, Short.Only (otsSignFrom parameter lay tree leaf seed message attempts counter :
      OracleComp HashSpec (Option (Counter × (ChainIndex → Digest))))
  | 0, _ => Short.Only.pure' _
  | attempts + 1, counter => by
      rw [leanSphincs.Seeded.otsSignFrom]
      refine Short.Only.bind (Short.Only.encode _ _ _ _ _ hmsg _) ?_
      intro encoding
      cases encoding with
      | none => exact Only.otsSignFrom parameter lay tree leaf seed message hmsg attempts (counter + 1)
      | some encoding =>
          exact Short.Only.bind (Only.otsSecrets _ _ _ _ _) (fun _ =>
            Short.Only.bind (Short.Only.sequenceFin _ fun _ => Short.Only.chainWalk _ _ _ _ _ _ _ _)
              (fun _ => Short.Only.pure' _))

theorem Only.treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, Short.Only (treeNode parameter lay tree seed level nodeIdx :
      OracleComp HashSpec Digest)
  | 0, nodeIdx => by
      rw [leanSphincs.Seeded.treeNode]
      exact Short.Only.bind (Only.oneTimePublicKey _ _ _ _ _) (fun _ => Short.Only.leafHash _ _ _ _ _)
  | level + 1, nodeIdx => by
      rw [leanSphincs.Seeded.treeNode]
      exact Short.Only.bind (Only.treeNode parameter lay tree seed level _) (fun _ =>
        Short.Only.bind (Only.treeNode parameter lay tree seed level _) (fun _ =>
          Short.Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)))

theorem Only.treeNodes (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, Short.Only (treeNodes parameter lay tree seed level nodeIdx :
      OracleComp HashSpec (Digest × (Nat → Nat → Digest)))
  | 0, nodeIdx => by
      rw [leanSphincs.Seeded.treeNodes]
      exact Short.Only.bind (Only.oneTimePublicKey _ _ _ _ _) (fun _ =>
        Short.Only.bind (Short.Only.leafHash _ _ _ _ _) (fun _ => Short.Only.pure' _))
  | level + 1, nodeIdx => by
      rw [leanSphincs.Seeded.treeNodes]
      exact Short.Only.bind (Only.treeNodes parameter lay tree seed level _) (fun _ =>
        Short.Only.bind (Only.treeNodes parameter lay tree seed level _) (fun _ =>
          Short.Only.bind (Short.Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega))
            (fun _ => Short.Only.pure' _)))

theorem Only.forsSecrets (parameter : PublicParameter) (index : Index) (κ : FTree)
    (seed : MasterSeed) :
    Short.Only (forsSecrets parameter index κ seed : OracleComp HashSpec (FLeaf → Digest)) :=
  Short.Only.bind (Short.Only.deriveSecrets _ _ _ _) (fun _ => Short.Only.pure' _)

omit [ShakeTable] in
theorem Only.forsNode (parameter : PublicParameter) (index : Index) (κ : FTree)
    (secrets : FLeaf → Digest) :
    ∀ level node, Short.Only (forsNode parameter index κ secrets level node : OracleComp HashSpec Digest)
  | 0, node => by
      rw [leanSphincs.Seeded.forsNode]
      exact Short.Only.forsLeafHash _ _ _ _ _
  | level + 1, node => by
      rw [leanSphincs.Seeded.forsNode]
      refine Short.Only.bind (Only.forsNode parameter index κ secrets level _) (fun _ =>
        Short.Only.bind (Only.forsNode parameter index κ secrets level _) (fun _ => ?_))
      split
      · exact Short.Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)
      · exact Short.Only.pure' _

theorem Only.forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) :
    Short.Only (forsKey parameter index seed : OracleComp HashSpec ForsKey) := by
  unfold leanSphincs.Seeded.forsKey leanSphincs.Seeded.forsRoot
  exact Short.Only.bind (Short.Only.sequenceFin _ fun κ =>
      Short.Only.bind (Only.forsSecrets parameter index κ seed) (fun _ => Only.forsNode _ _ _ _ _ _))
    (fun _ => Short.Only.forsRootsHash _ _ _)

theorem Only.forsOpen (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (seed : MasterSeed) :
    Short.Only (forsOpen parameter index leaves seed : OracleComp HashSpec (FTree → TreeOpening)) := by
  unfold leanSphincs.Seeded.forsOpen leanSphincs.Seeded.treeOpen
  exact Short.Only.sequenceFin _ fun _ =>
    Short.Only.bind (Only.forsSecrets _ _ _ _) (fun _ =>
      Short.Only.bind (Short.Only.sequenceFin _ fun _ => Only.forsNode _ _ _ _ _ _)
        (fun _ => Short.Only.pure' _))

theorem Only.surrogates (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer) :
    Short.Only (surrogates parameter seed lay : OracleComp HashSpec (Nat → Digest)) := by
  unfold leanSphincs.Seeded.surrogates
  split
  · exact Short.Only.bind (Short.Only.deriveSecrets _ _ _ _) (fun _ => Short.Only.pure' _)
  · exact Short.Only.pure' _

omit [ShakeTable] in
theorem Only.spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (sibling : Nat → Digest) (keptRoot : Digest) :
    ∀ steps, Short.Only (spineNode parameter lay tree sibling keptRoot steps :
      OracleComp HashSpec Digest)
  | 0 => by
      rw [leanSphincs.Seeded.spineNode]
      exact Short.Only.pure' _
  | steps + 1 => by
      rw [leanSphincs.Seeded.spineNode]
      refine Short.Only.bind (Only.spineNode parameter lay tree sibling keptRoot steps) (fun _ => ?_)
      exact Short.Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)

theorem Only.treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : Short.Only (treeRoot parameter lay tree seed : OracleComp HashSpec Digest) :=
  Short.Only.bind (Only.surrogates _ _ _) (fun _ =>
    Short.Only.bind (Only.treeNode _ _ _ _ _ _) (fun _ => Only.spineNode _ _ _ _ _ _))

theorem Only.treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) :
    Short.Only (treePath parameter lay tree seed leaf :
      OracleComp HashSpec (Fin (layerHeight lay) → Digest)) :=
  Short.Only.bind (Only.surrogates _ _ _) (fun _ =>
    Short.Only.sequenceFin _ fun level => by
      split
      · exact Only.treeNode _ _ _ _ _ _
      · exact Short.Only.pure' _)

theorem Only.keygenFromSeed (seed : MasterSeed) :
    Short.Only (keygenFromSeed seed : OracleComp HashSpec (PublicKey × SecretKey)) := by
  unfold leanSphincs.Seeded.keygenFromSeed
  exact Short.Only.bind (Short.Only.deriveKeys _) (fun _ =>
    Short.Only.bind (Only.surrogates _ _ _) (fun _ =>
      Short.Only.bind (Only.treeNodes _ _ _ _ _ _) (fun _ =>
        Short.Only.bind (Only.spineNode _ _ _ _ _ _) (fun _ => Short.Only.pure' _))))

theorem Only.layerPath (secretKey : SecretKey) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    Short.Only (layerPath secretKey lay tree leaf :
      OracleComp HashSpec (Fin (layerHeight lay) → Digest)) := by
  unfold leanSphincs.Seeded.layerPath
  split
  · exact Short.Only.pure' _
  · exact Only.treePath _ _ _ _ _

omit [ShakeTable] in
theorem Only.signAttempt (secretKey : SecretKey) (message : Message) (randomness : Randomness) :
    Short.Only (signAttempt secretKey message randomness : OracleComp HashSpec (Option Index)) := by
  unfold leanSphincs.Seeded.signAttempt
  exact Short.Only.bind (Short.Only.messageDigestCall _ _ _ _) (fun _ =>
    Short.Only.ite _ (Short.Only.pure' _) (Short.Only.pure' _))

attribute [local irreducible] leanSphincs.Seeded.treeNode leanSphincs.Seeded.forsNode
  leanSphincs.Seeded.otsSignFrom leanSphincs.Seeded.forsKey
  leanSphincs.Seeded.treePath

theorem Only.signLayer (secretKey : SecretKey) (index : Index) (lay : Layer) :
    Short.Only (signLayer secretKey index lay : OracleComp HashSpec (Option (LayerSignature lay))) := by
  unfold leanSphincs.Seeded.signLayer leanSphincs.Seeded.layerMessage leanSphincs.Seeded.keyMessage
    leanSphincs.Seeded.otsSign
  dsimp only
  generalize treeIndexAt index lay = tree
  generalize leafIndexAt index lay = leaf
  have hrest : ∀ message, ShortMessage message →
      Short.Only (do
        let some (counter, values) ← leanSphincs.Seeded.otsSignFrom secretKey.parameter lay tree leaf
          secretKey.seed message encodingAttemptLimit 0 | return none
        let path ← leanSphincs.Seeded.layerPath secretKey lay tree leaf
        return some (⟨counter, values, path⟩ : LayerSignature lay) :
        OracleComp HashSpec (Option (LayerSignature lay))) := by
    intro message hmsg
    refine Short.Only.bind (Only.otsSignFrom _ _ _ _ _ _ hmsg _ _) (fun result => ?_)
    rcases result with _ | ⟨counter, values⟩
    · exact Short.Only.pure' _
    · exact Short.Only.bind (Only.layerPath _ _ _ _) (fun _ => Short.Only.pure' _)
  split
  · simp only [bind_assoc, pure_bind]
    exact Short.Only.bind (Only.treeRoot _ _ _ _) (fun root => hrest _ (shortMessage_root root))
  · simp only [bind_assoc, pure_bind]
    exact Short.Only.bind (Only.forsKey _ _ _) (fun key => hrest _ (shortMessage_root key))

end Seeded

attribute [local irreducible] leanSphincs.Seeded.signLayer leanSphincs.Seeded.forsOpen

theorem Only.finishSign (secretKey : leanSphincs.Seeded.SecretKey) (message : Message)
    (randomness : Randomness) :
    Only (Seeded.finishSign secretKey message randomness :
      OracleComp HashSpec (Option Signature)) := by
  unfold Seeded.finishSign
  refine Only.bind (Only.messageDigest _ _ _ _) (fun digest => ?_)
  dsimp only
  generalize digestIndex digest = index
  generalize digestLeaves digest = leaves
  refine Only.bind (Seeded.Only.forsOpen _ _ _ _) (fun _ => ?_)
  unfold sequenceLayers
  refine Only.bind (Only.sequenceDep fun lay => Seeded.Only.signLayer secretKey index lay) (fun layers => ?_)
  rcases layers with _ | layers <;> exact Only.pure' _

end leanSphincs.Security.Short
