module

public import XmssSecurity.Proof.ForgeryCases
public import Mathlib.Data.Nat.Bitwise
public import XmssSecurity.Proof.ConsistentQueryBound
public import VCVio.ProgramLogic.Relational.Quantitative
public import VCVio.ProgramLogic.Relational.FromUnary

-- XmssSecurity/Proof/ConcreteForgery.lean
section

@[expose] public section

open OracleSpec

namespace XmssSecurity.Concrete

theorem same_signaturePath_iff {left right : Signature} :
    Merkle.SamePathSegment (signaturePath left) (signaturePath right) 0 treeHeight ↔
      left.authPath = right.authPath := by
  constructor
  · intro hpath
    funext level
    have heq := hpath level.val level.isLt
    simpa [signaturePath] using heq
  · intro hpath level hlevel
    simp [signaturePath, hlevel, hpath]

theorem strong_components {signedMessage forgedMessage : Message}
    {signedSignature forgedSignature : Signature}
    (hstrong : signedMessage ≠ forgedMessage ∨ signedSignature ≠ forgedSignature)
    (htop : signedSignature.top = forgedSignature.top) :
    (signedMessage, signedSignature.randomness) ≠
        (forgedMessage, forgedSignature.randomness) ∨
      signedSignature.chainValue ≠ forgedSignature.chainValue ∨
      ¬Merkle.SamePathSegment (signaturePath signedSignature)
        (signaturePath forgedSignature) 0 treeHeight := by
  by_cases hinput :
      (signedMessage, signedSignature.randomness) =
        (forgedMessage, forgedSignature.randomness)
  · by_cases hvalues : signedSignature.chainValue = forgedSignature.chainValue
    · right
      right
      intro hpath
      apply hstrong.elim
      · intro hmessage
        exact hmessage (congrArg Prod.fst hinput)
      · intro hsignature
        apply hsignature
        have hauth := same_signaturePath_iff.mp hpath
        cases signedSignature
        cases forgedSignature
        simp_all
    · exact Or.inr (Or.inl hvalues)
  · exact Or.inl hinput

noncomputable def SameLeafIndexBadEventOccurs
    (cache : QueryCache HashSpec) (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signedMessage forgedMessage : Message)
    (signedEncoding forgedEncoding : Encoding)
    (signedSignature forgedSignature : Signature)
    (hsignedValid : TargetSum.Valid signedEncoding) : BadEvent → Prop :=
  XmssSecurity.SameLeafIndexBadEventOccurs
    (CacheView.encodingHash cache parameter leafIndex)
    (fun chain => CacheView.chainStep cache parameter leafIndex chain)
    (CacheView.leafHash cache parameter leafIndex)
    (CacheView.nodeHash cache parameter leafIndex)
    (signedMessage, signedSignature.randomness)
    (forgedMessage, forgedSignature.randomness)
    signedEncoding forgedEncoding
    signedSignature.chainValue forgedSignature.chainValue
    (signaturePath signedSignature) (signaturePath forgedSignature)
    hsignedValid

/-- Concrete same-leaf-index strong forgeries select one of the 175 cache-level bad events. -/
theorem sameLeafIndex_forgery_has_badEvent
    (cache : QueryCache HashSpec) (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signedMessage forgedMessage : Message)
    (signedEncoding forgedEncoding : Encoding)
    (signedSignature forgedSignature : Signature)
    (hsignedEncoding : TargetSum.decodeDigest
      (CacheView.encodingHash cache parameter leafIndex
        (signedMessage, signedSignature.randomness)) = some signedEncoding)
    (hforgedEncoding : TargetSum.decodeDigest
      (CacheView.encodingHash cache parameter leafIndex
        (forgedMessage, forgedSignature.randomness)) = some forgedEncoding)
    (hroot : Merkle.ascend (CacheView.nodeHash cache parameter leafIndex)
        (signaturePath forgedSignature) 0 treeHeight
        (CacheView.leafHash cache parameter leafIndex
          (recoveredEndpoints
            (fun chain => CacheView.chainStep cache parameter leafIndex chain)
            forgedEncoding forgedSignature.chainValue)) =
      Merkle.ascend (CacheView.nodeHash cache parameter leafIndex)
        (signaturePath signedSignature) 0 treeHeight
        (CacheView.leafHash cache parameter leafIndex
          (recoveredEndpoints
            (fun chain => CacheView.chainStep cache parameter leafIndex chain)
            signedEncoding signedSignature.chainValue)))
    (hstrong : signedMessage ≠ forgedMessage ∨ signedSignature ≠ forgedSignature)
    (htop : signedSignature.top = forgedSignature.top) :
    ∃ event, SameLeafIndexBadEventOccurs cache parameter leafIndex
      signedMessage forgedMessage signedEncoding forgedEncoding
      signedSignature forgedSignature
      (TargetSum.decodeDigest_eq_some_iff.mp hsignedEncoding).2 event :=
  XmssSecurity.sameLeafIndex_forgery_has_badEvent
    (CacheView.encodingHash cache parameter leafIndex)
    (fun chain => CacheView.chainStep cache parameter leafIndex chain)
    (CacheView.leafHash cache parameter leafIndex)
    (CacheView.nodeHash cache parameter leafIndex)
    (signedMessage, signedSignature.randomness)
    (forgedMessage, forgedSignature.randomness)
    signedEncoding forgedEncoding
    signedSignature.chainValue forgedSignature.chainValue
    (signaturePath signedSignature) (signaturePath forgedSignature)
    hsignedEncoding hforgedEncoding hroot (strong_components hstrong htop)

noncomputable def FreshLeafIndexBadEventOccurs
    (cache : QueryCache HashSpec) (parameter : PublicParameter) (leafIndex : LeafIndex)
    (forgedEncoding : Encoding) (forgedSignature : Signature)
    (secret : ChainIndex → Digest) (honestPath : Nat → Digest)
    (hforgedValid : TargetSum.Valid forgedEncoding) : BadEvent → Prop :=
  XmssSecurity.FreshLeafIndexBadEventOccurs
    (fun chain => CacheView.chainStep cache parameter leafIndex chain)
    (CacheView.leafHash cache parameter leafIndex)
    (CacheView.nodeHash cache parameter leafIndex)
    forgedEncoding forgedSignature.chainValue secret
    (signaturePath forgedSignature) honestPath hforgedValid

/-- Concrete fresh-leaf-index forgeries select one of the same 175 cache-level bad events. -/
theorem freshLeafIndex_forgery_has_badEvent
    (cache : QueryCache HashSpec) (parameter : PublicParameter) (leafIndex : LeafIndex)
    (forgedEncoding : Encoding) (forgedSignature : Signature)
    (secret : ChainIndex → Digest) (honestPath : Nat → Digest)
    (hforgedValid : TargetSum.Valid forgedEncoding)
    (hroot : Merkle.ascend (CacheView.nodeHash cache parameter leafIndex)
        (signaturePath forgedSignature) 0 treeHeight
        (CacheView.leafHash cache parameter leafIndex
          (recoveredEndpoints
            (fun chain => CacheView.chainStep cache parameter leafIndex chain)
            forgedEncoding forgedSignature.chainValue)) =
      Merkle.ascend (CacheView.nodeHash cache parameter leafIndex)
        honestPath 0 treeHeight
        (CacheView.leafHash cache parameter leafIndex
          (fun chain => Wots.publicChain
            (CacheView.chainStep cache parameter leafIndex chain) (secret chain)))) :
    ∃ event, FreshLeafIndexBadEventOccurs cache parameter leafIndex forgedEncoding
      forgedSignature secret honestPath hforgedValid event :=
  XmssSecurity.freshLeafIndex_forgery_has_badEvent
    (fun chain => CacheView.chainStep cache parameter leafIndex chain)
    (CacheView.leafHash cache parameter leafIndex)
    (CacheView.nodeHash cache parameter leafIndex)
    forgedEncoding forgedSignature.chainValue secret
    (signaturePath forgedSignature) honestPath hforgedValid hroot

/-! ### The top layer -/

/-- A top layer signature's path as a function of the level. -/
def layerPath (part : LayerSignature) (level : Nat) : Digest :=
  if hlevel : level < treeHeight then part.authPath ⟨level, hlevel⟩ else 0

/-- The honest bottom root of tree `b`, replayed from the cache. -/
def bottomRoot (cache : QueryCache HashSpec) (secretKey : SecretKey) (key : TopIndex) : Digest :=
  CacheReplay.treeNode cache secretKey.parameter secretKey.chainStart treeHeight (bottomRootNode key)

/-- The honest top path of key `b`, replayed from the cache. -/
def honestTopPath (cache : QueryCache HashSpec) (secretKey : SecretKey) (key : TopIndex)
    (level : Nat) : Digest :=
  if hlevel : level < treeHeight then
    CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart level
      (topPathNode key ⟨level, hlevel⟩)
  else 0

/-- The honest top chain values of key `b` at a codeword, replayed from the cache. -/
def honestTopValues (cache : QueryCache HashSpec) (secretKey : SecretKey) (key : TopIndex)
    (encoding : Encoding) : ChainIndex → Digest :=
  fun chain => Wots.signChain (CacheView.topChainStep cache secretKey.parameter key chain)
    (encoding chain) (secretKey.topChainStart key chain)

/-- A top-layer bad event for a forged top signature `forged` of bottom root `root` by key `b`,
whose digest decodes to `forgedEncoding`: against the honest top signature of tree `b` if its
grinding succeeded, otherwise against the top key's secrets. -/
noncomputable def TopBadEventOccurs (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (key : TopIndex) (root : Digest) (forged : LayerSignature) (forgedEncoding : Encoding)
    (event : BadEvent) : Prop :=
  match secretKey.topSigned key with
  | some (randomness, encoding) =>
      ∃ hvalid : TargetSum.Valid encoding,
        XmssSecurity.SameLeafIndexBadEventOccurs
          (CacheView.topEncodingHash cache secretKey.parameter key)
          (fun chain => CacheView.topChainStep cache secretKey.parameter key chain)
          (CacheView.topLeafHash cache secretKey.parameter key)
          (CacheView.topNodeHash cache secretKey.parameter key)
          (bottomRoot cache secretKey key, randomness) (root, forged.randomness)
          encoding forgedEncoding
          (honestTopValues cache secretKey key encoding) forged.chainValue
          (honestTopPath cache secretKey key) (layerPath forged) hvalid event
  | none =>
      ∃ hvalid : TargetSum.Valid forgedEncoding,
        XmssSecurity.FreshLeafIndexBadEventOccurs
          (fun chain => CacheView.topChainStep cache secretKey.parameter key chain)
          (CacheView.topLeafHash cache secretKey.parameter key)
          (CacheView.topNodeHash cache secretKey.parameter key)
          forgedEncoding forged.chainValue (secretKey.topChainStart key)
          (layerPath forged) (honestTopPath cache secretKey key) hvalid event

end XmssSecurity.Concrete
end

end

-- XmssSecurity/Proof/CacheVerify.lean
section

@[expose] public section

/-!
# Verification read from a cache

`verifyFromCache` runs the verifier with every hash answer read from a query cache (`CacheView`):
`bottomRootFromCache` recomputes the bottom root a signature reaches, `verifyTopFromCache` checks it
against the public root through the top layer. `verifyFromCache_eq_true_iff` unfolds acceptance, and
`sameLeafIndex_badEvent_of_verifyFromCache` turns two distinct accepted signatures at one leaf
index, with the same top signature and bottom root, into a `SameLeafIndexBadEventOccurs` event in
the cache.
-/

open OracleSpec

namespace XmssSecurity.Concrete

/-- The bottom root a signature's bottom layer reaches from the message, if its digest decodes. -/
noncomputable def bottomRootFromCache (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) : Option Digest :=
  match TargetSum.decodeDigest
      (CacheView.encodingHash cache publicKey.parameter leafIndex
        (message, signature.randomness)) with
  | none => none
  | some encoding =>
      some (Merkle.ascend (CacheView.nodeHash cache publicKey.parameter leafIndex)
        (signaturePath signature) 0 treeHeight
        (CacheView.leafHash cache publicKey.parameter leafIndex
          (XmssSecurity.recoveredEndpoints
            (fun chain => CacheView.chainStep cache publicKey.parameter leafIndex chain)
            encoding signature.chainValue)))

/-- The top layer's check of a bottom root against the public root. -/
noncomputable def verifyTopFromCache (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (key : TopIndex) (root : Digest) (part : LayerSignature) : Bool :=
  match TargetSum.decodeDigest
      (CacheView.topEncodingHash cache publicKey.parameter key (root, part.randomness)) with
  | none => false
  | some encoding =>
      decide (Merkle.ascend (CacheView.topNodeHash cache publicKey.parameter key)
        (layerPath part) 0 treeHeight
        (CacheView.topLeafHash cache publicKey.parameter key
          (XmssSecurity.recoveredEndpoints
            (fun chain => CacheView.topChainStep cache publicKey.parameter key chain)
            encoding part.chainValue)) = publicKey.root)

noncomputable def verifyFromCache (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) : Bool :=
  match bottomRootFromCache cache publicKey leafIndex message signature with
  | none => false
  | some root => verifyTopFromCache cache publicKey (topKeyOf leafIndex) root signature.top

theorem verifyTopFromCache_eq_true_iff (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (key : TopIndex) (root : Digest) (part : LayerSignature) :
    verifyTopFromCache cache publicKey key root part = true ↔
      ∃ encoding,
        TargetSum.decodeDigest
          (CacheView.topEncodingHash cache publicKey.parameter key (root, part.randomness)) =
            some encoding ∧
        Merkle.ascend (CacheView.topNodeHash cache publicKey.parameter key)
          (layerPath part) 0 treeHeight
          (CacheView.topLeafHash cache publicKey.parameter key
            (XmssSecurity.recoveredEndpoints
              (fun chain => CacheView.topChainStep cache publicKey.parameter key chain)
              encoding part.chainValue)) = publicKey.root := by
  unfold verifyTopFromCache
  split <;> rename_i hdecode
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨encoding, hencoding, _⟩
    rw [hdecode] at hencoding
    cases hencoding
  · simp only [decide_eq_true_eq]
    constructor
    · intro hroot
      exact ⟨_, hdecode, hroot⟩
    · rintro ⟨encoding, hencoding, hroot⟩
      rw [hdecode] at hencoding
      cases hencoding
      exact hroot

theorem verifyFromCache_eq_true_iff (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) :
    verifyFromCache cache publicKey leafIndex message signature = true ↔
      ∃ encoding,
        TargetSum.decodeDigest
          (CacheView.encodingHash cache publicKey.parameter leafIndex
            (message, signature.randomness)) = some encoding ∧
        verifyTopFromCache cache publicKey (topKeyOf leafIndex)
          (Merkle.ascend (CacheView.nodeHash cache publicKey.parameter leafIndex)
            (signaturePath signature) 0 treeHeight
            (CacheView.leafHash cache publicKey.parameter leafIndex
              (XmssSecurity.recoveredEndpoints
                (fun chain => CacheView.chainStep cache publicKey.parameter leafIndex chain)
                encoding signature.chainValue))) signature.top = true := by
  unfold verifyFromCache bottomRootFromCache
  split <;> rename_i hroot
  · split at hroot <;> rename_i hdecode
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨encoding, hencoding, _⟩
      rw [hdecode] at hencoding
      cases hencoding
    · cases hroot
  · split at hroot <;> rename_i hdecode
    · cases hroot
    · cases hroot
      constructor
      · intro htop
        exact ⟨_, hdecode, htop⟩
      · rintro ⟨encoding, hencoding, htop⟩
        rw [hdecode] at hencoding
        cases hencoding
        exact htop

/-- Two distinct accepted openings at one leaf index yield a concrete cache-level bad event. -/
theorem sameLeafIndex_badEvent_of_verifyFromCache
    (cache : QueryCache HashSpec) (publicKey : PublicKey) (leafIndex : LeafIndex)
    (signedMessage forgedMessage : Message)
    (signedSignature forgedSignature : Signature)
    (hsigned : verifyFromCache cache publicKey leafIndex signedMessage signedSignature = true)
    (hforged : verifyFromCache cache publicKey leafIndex forgedMessage forgedSignature = true)
    (hstrong : signedMessage ≠ forgedMessage ∨ signedSignature ≠ forgedSignature)
    (htop : signedSignature.top = forgedSignature.top)
    (hroot : bottomRootFromCache cache publicKey leafIndex forgedMessage forgedSignature =
      bottomRootFromCache cache publicKey leafIndex signedMessage signedSignature) :
    ∃ signedEncoding forgedEncoding,
      ∃ hsignedEncoding : TargetSum.decodeDigest
        (CacheView.encodingHash cache publicKey.parameter leafIndex
          (signedMessage, signedSignature.randomness)) = some signedEncoding,
      ∃ _hforgedEncoding : TargetSum.decodeDigest
        (CacheView.encodingHash cache publicKey.parameter leafIndex
          (forgedMessage, forgedSignature.randomness)) = some forgedEncoding,
      ∃ event, SameLeafIndexBadEventOccurs cache publicKey.parameter leafIndex
        signedMessage forgedMessage signedEncoding forgedEncoding
        signedSignature forgedSignature
        (TargetSum.decodeDigest_eq_some_iff.mp hsignedEncoding).2 event := by
  obtain ⟨signedEncoding, hsignedEncoding, -⟩ :=
    (verifyFromCache_eq_true_iff cache publicKey leafIndex signedMessage signedSignature).mp hsigned
  obtain ⟨forgedEncoding, hforgedEncoding, -⟩ :=
    (verifyFromCache_eq_true_iff cache publicKey leafIndex forgedMessage forgedSignature).mp hforged
  unfold bottomRootFromCache at hroot
  rw [hsignedEncoding, hforgedEncoding] at hroot
  obtain ⟨event, hevent⟩ := Concrete.sameLeafIndex_forgery_has_badEvent
    cache publicKey.parameter leafIndex signedMessage forgedMessage
    signedEncoding forgedEncoding signedSignature forgedSignature
    hsignedEncoding hforgedEncoding (Option.some.inj hroot) hstrong htop
  exact ⟨signedEncoding, forgedEncoding, hsignedEncoding, hforgedEncoding, event, hevent⟩

end XmssSecurity.Concrete
end

end

-- XmssSecurity/Proof/CacheReplayEval.lean
section

@[expose] public section

open OracleComp OracleSpec

namespace XmssSecurity.Concrete.CacheReplay

def answer (cache : QueryCache HashSpec) (input : HashInput) : HashOutput :=
  (cache input).getD 0

def answerFn (cache : QueryCache HashSpec) : QueryImpl HashSpec Id :=
  fun input => answer cache input

@[simp]
theorem truncateHash_answer (cache : QueryCache HashSpec) (input : HashInput) :
    truncateHash (answer cache input) = CacheView.digestAt cache input := by
  cases hcache : cache input with
  | none =>
      simp only [answer, CacheView.digestAt, hcache, Option.getD_none]
      exact truncateHash_zero
  | some output => simp [answer, CacheView.digestAt, hcache]

@[simp]
theorem eval_oracleHash (cache : QueryCache HashSpec) (input : HashInput) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.oracleHash input : OracleComp HashSpec HashOutput) = answer cache input := by
  simp [Concrete.oracleHash, answerFn]


@[simp]
theorem eval_tweakableHash (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) =
      CacheView.tweakableHash cache parameter domain payload := by
  simp [Concrete.tweakableHash, CacheView.tweakableHash]

@[simp]
theorem eval_encodingHash (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.encodingHash parameter leafIndex message randomness : OracleComp HashSpec Digest) =
      CacheView.encodingHash cache parameter leafIndex (message, randomness) := by
  simp [Concrete.encodingHash, CacheView.encodingHash, CacheView.encodingInput,
    CacheView.tweakableHash]

@[simp]
theorem eval_chainWalk (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.chainWalk parameter leafIndex chain position steps value :
        OracleComp HashSpec Digest) =
      Wots.walk (CacheView.chainStep cache parameter leafIndex chain) position steps value := by
  induction steps with
  | zero => simp [Concrete.chainWalk, Wots.walk]
  | succ steps ih =>
      simp only [Concrete.chainWalk, evalWithAnswerFn_bind, ih, Wots.walk]
      by_cases hposition : position + steps < chainLength - 1
      · simp [hposition, Concrete.chainHash, CacheView.chainStep,
          CacheView.chainInput, CacheView.tweakableHash]
      · simp [hposition, CacheView.chainStep]

@[simp]
theorem eval_recoverChain (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (digit : Digit) (value : Digest) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.recoverChain parameter leafIndex chain digit value : OracleComp HashSpec Digest) =
      Wots.recoverChain (CacheView.chainStep cache parameter leafIndex chain) digit value := by
  simp [Concrete.recoverChain, Wots.recoverChain]

@[simp]
theorem eval_sequenceFin {α : Type _} (cache : QueryCache HashSpec) {n : Nat}
    (computation : Fin n → OracleComp HashSpec α) :
    evalWithAnswerFn (answerFn cache) (Concrete.sequenceFin computation) =
      fun index => evalWithAnswerFn (answerFn cache) (computation index) := by
  induction n with
  | zero =>
      funext index
      exact Fin.elim0 index
  | succ n ih =>
      simp only [Concrete.sequenceFin, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ih]
      funext index
      exact Fin.cases rfl (fun _ => rfl) index

@[simp]
theorem eval_recoverEndpoints (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (leafIndex : LeafIndex) (encoding : Encoding)
    (signature : Signature) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.recoverEndpoints parameter leafIndex encoding signature :
        OracleComp HashSpec (ChainIndex → Digest)) =
      XmssSecurity.recoveredEndpoints
        (fun chain => CacheView.chainStep cache parameter leafIndex chain)
        encoding signature.chainValue := by
  funext chain
  simp [Concrete.recoverEndpoints, XmssSecurity.recoveredEndpoints]

@[simp]
theorem eval_leafHash (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (leafIndex : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.leafHash parameter leafIndex endpoints : OracleComp HashSpec Digest) =
      CacheView.leafHash cache parameter leafIndex endpoints := by
  simp [Concrete.leafHash, CacheView.leafHash, CacheView.leafInput,
    CacheView.tweakableHash]

@[simp]
theorem eval_nodeHash (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (left right : Digest) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.nodeHash parameter level node left right : OracleComp HashSpec Digest) =
      CacheView.merkleHash cache parameter level node left right := by
  simp [Concrete.nodeHash, CacheView.merkleHash, CacheView.merkleInput,
    CacheView.tweakableHash]

@[simp]
theorem eval_oneTimePublicKey (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.oneTimePublicKey parameter secret leafIndex :
        OracleComp HashSpec (ChainIndex → Digest)) =
      oneTimePublicKey cache parameter secret leafIndex := by
  funext chain
  simp [Concrete.oneTimePublicKey, oneTimePublicKey]

@[simp]
theorem eval_leafAt (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.leafAt parameter secret leafIndex : OracleComp HashSpec Digest) =
      leafAt cache parameter secret leafIndex := by
  simp [Concrete.leafAt, leafAt]

@[simp]
theorem eval_treeNode (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (levels : Nat) (node : MerkleNode) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.treeNode parameter secret levels node : OracleComp HashSpec Digest) =
      treeNode cache parameter secret levels node := by
  induction levels generalizing node with
  | zero => simp [Concrete.treeNode_zero_eq, treeNode_zero_eq]
  | succ levels ih =>
      rw [Concrete.treeNode_succ_eq]
      simp only [evalWithAnswerFn_bind, ih, treeNode_succ_eq]
      split <;> simp_all

@[simp]
theorem eval_topChainWalk (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.topChainWalk parameter key chain position steps value :
        OracleComp HashSpec Digest) =
      Wots.walk (CacheView.topChainStep cache parameter key chain) position steps value := by
  induction steps with
  | zero => simp [Concrete.topChainWalk, Wots.walk]
  | succ steps ih =>
      simp only [Concrete.topChainWalk, evalWithAnswerFn_bind, ih, Wots.walk]
      by_cases hposition : position + steps < chainLength - 1
      · simp [hposition, Concrete.topChainHash, CacheView.topChainStep,
          CacheView.topChainInput, CacheView.tweakableHash]
      · simp [hposition, CacheView.topChainStep]

@[simp]
theorem eval_topLeafAt (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest) (key : TopIndex) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.topLeafAt parameter topSecret key : OracleComp HashSpec Digest) =
      topLeafAt cache parameter topSecret key := by
  have hkey : evalWithAnswerFn (answerFn cache)
      (Concrete.topOneTimePublicKey parameter topSecret key :
        OracleComp HashSpec (ChainIndex → Digest)) =
      topOneTimePublicKey cache parameter topSecret key := by
    funext chain
    simp [Concrete.topOneTimePublicKey, topOneTimePublicKey]
  simp [Concrete.topLeafAt, topLeafAt, hkey, Concrete.topLeafHash, CacheView.topLeafHash,
    CacheView.topLeafInput, CacheView.tweakableHash]

@[simp]
theorem eval_topTreeNode (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (levels : Nat) (node : TopNode) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.topTreeNode parameter topSecret levels node : OracleComp HashSpec Digest) =
      topTreeNode cache parameter topSecret levels node := by
  induction levels generalizing node with
  | zero =>
      rw [topTreeNode_zero_eq]
      exact eval_topLeafAt cache parameter topSecret node
  | succ levels ih =>
      rw [Concrete.topTreeNode, topTreeNode_succ_eq]
      simp only [evalWithAnswerFn_bind, ih]
      split <;> simp_all [Concrete.topNodeHash, CacheView.topMerkleHash, CacheView.topMerkleInput,
        CacheView.tweakableHash]

/-! The statement stores the precomputed secret key as `evalWithAnswerFn (replayHash cache)` runs of its own oracle algorithms; `answerFn` is the same answer function, so the `eval_*` lemmas above give the first-order `CacheView`/`CacheReplay` forms of the stored tables. -/

theorem answerFn_eq_replayHash (cache : QueryCache HashSpec) :
    answerFn cache = Concrete.replayHash cache := rfl

@[simp]
theorem eval_replayHash_chainWalk (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) :
    evalWithAnswerFn (Concrete.replayHash cache)
      (Concrete.chainWalk parameter leafIndex chain position steps value :
        OracleComp HashSpec Digest) =
      Wots.walk (CacheView.chainStep cache parameter leafIndex chain) position steps value := by
  rw [← answerFn_eq_replayHash]
  exact eval_chainWalk cache parameter leafIndex chain position steps value

@[simp]
theorem eval_replayHash_treeNode (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (levels : Nat) (node : MerkleNode) :
    evalWithAnswerFn (Concrete.replayHash cache)
      (Concrete.treeNode parameter secret levels node : OracleComp HashSpec Digest) =
      treeNode cache parameter secret levels node := by
  rw [← answerFn_eq_replayHash]
  exact eval_treeNode cache parameter secret levels node

@[simp]
theorem eval_replayHash_topChainWalk (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) :
    evalWithAnswerFn (Concrete.replayHash cache)
      (Concrete.topChainWalk parameter key chain position steps value :
        OracleComp HashSpec Digest) =
      Wots.walk (CacheView.topChainStep cache parameter key chain) position steps value := by
  rw [← answerFn_eq_replayHash]
  exact eval_topChainWalk cache parameter key chain position steps value

@[simp]
theorem eval_replayHash_topTreeNode (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (levels : Nat) (node : TopNode) :
    evalWithAnswerFn (Concrete.replayHash cache)
      (Concrete.topTreeNode parameter topSecret levels node : OracleComp HashSpec Digest) =
      topTreeNode cache parameter topSecret levels node := by
  rw [← answerFn_eq_replayHash]
  exact eval_topTreeNode cache parameter topSecret levels node

@[simp]
theorem precomputedSecretKey_chainValue (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (topSecret : TopIndex → ChainIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding)) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (chain : ChainIndex) (digit : Digit) :
    (Concrete.precomputedSecretKey parameter secret topSecret topSigned cache).chainValue leafIndex chain digit =
      Wots.walk (CacheView.chainStep cache parameter leafIndex chain) 0 digit.val
        (secret leafIndex chain) :=
  eval_replayHash_chainWalk cache parameter leafIndex chain 0 digit.val (secret leafIndex chain)

@[simp]
theorem precomputedSecretKey_treeValue (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (topSecret : TopIndex → ChainIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding)) (cache : QueryCache HashSpec)
    (height : MerkleHeight) (node : MerkleNode) :
    (Concrete.precomputedSecretKey parameter secret topSecret topSigned cache).treeValue height node =
      treeNode cache parameter secret height.val node :=
  eval_replayHash_treeNode cache parameter secret height.val node

def signedChainValues (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (leafIndex : LeafIndex) (encoding : Encoding) : ChainIndex → Digest :=
  fun chain => Wots.walk
    (CacheView.chainStep cache secretKey.parameter leafIndex chain) 0
    (encoding chain).val (secretKey.chainStart leafIndex chain)

def authenticationPath (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (leafIndex : LeafIndex) : Fin treeHeight → Digest :=
  fun level => treeNode cache secretKey.parameter secretKey.chainStart level.val
    (Concrete.authenticationPathNode leafIndex level)

/-- The honest top signature of bottom tree `b`, replayed from the cache. -/
def topPartFromCache (cache : QueryCache HashSpec) (secretKey : SecretKey) (key : TopIndex) :
    LayerSignature :=
  match secretKey.topSigned key with
  | some (randomness, encoding) =>
      ⟨randomness, Concrete.honestTopValues cache secretKey key encoding,
        fun level => Concrete.honestTopPath cache secretKey key level.val⟩
  | none => ⟨0, fun _ => 0, fun _ => 0⟩

def signWithEncoding (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (leafIndex : LeafIndex) (randomness : Randomness) (encoding : Encoding) : Signature :=
  ⟨randomness, signedChainValues cache secretKey leafIndex encoding,
    authenticationPath cache secretKey leafIndex, topPartFromCache cache secretKey (topKeyOf leafIndex)⟩

theorem precomputedSignedChainValues_eq (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (topSecret : TopIndex → ChainIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding)) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (encoding : Encoding) :
    (fun chain => (Concrete.precomputedSecretKey parameter secret topSecret topSigned cache).chainValue leafIndex chain (encoding chain)) =
      signedChainValues cache (Concrete.precomputedSecretKey parameter secret topSecret topSigned cache)
        leafIndex encoding := by
  funext chain
  exact precomputedSecretKey_chainValue parameter secret topSecret topSigned cache leafIndex chain (encoding chain)

theorem precomputedAuthenticationPath_eq (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (topSecret : TopIndex → ChainIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding)) (cache : QueryCache HashSpec) (leafIndex : LeafIndex) :
    (fun level : Fin treeHeight => (Concrete.precomputedSecretKey parameter secret topSecret topSigned cache).treeValue
        level.castSucc (Concrete.authenticationPathNode leafIndex level)) =
      authenticationPath cache (Concrete.precomputedSecretKey parameter secret topSecret topSigned cache)
        leafIndex := by
  funext level
  exact precomputedSecretKey_treeValue parameter secret topSecret topSigned cache level.castSucc
    (Concrete.authenticationPathNode leafIndex level)

@[simp]
theorem eval_authenticationRoot (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (leafIndex : LeafIndex) (signature : Signature)
    (levels : Nat) (leaf : Digest) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.authenticationRoot parameter leafIndex signature levels leaf :
        OracleComp HashSpec Digest) =
      Merkle.ascend (CacheView.nodeHash cache parameter leafIndex)
        (Concrete.signaturePath signature) 0 levels leaf := by
  induction levels with
  | zero => simp [Concrete.authenticationRoot, Merkle.ascend]
  | succ levels ih =>
      simp only [Concrete.authenticationRoot, evalWithAnswerFn_bind, ih, Merkle.ascend,
        Nat.zero_add]
      by_cases hlevel : levels < treeHeight
      · by_cases hbit : leafIndex.val.testBit levels = true
        · simp [Concrete.authenticationNodeHash, CacheView.nodeHash, hlevel, hbit,
            Concrete.nodeHash, CacheView.nodeInput, CacheView.authenticationNodePayload,
            CacheView.tweakableHash]
        · simp [Concrete.authenticationNodeHash, CacheView.nodeHash, hlevel, hbit,
            Concrete.nodeHash, CacheView.nodeInput, CacheView.authenticationNodePayload,
            CacheView.tweakableHash]
      · simp [Concrete.authenticationNodeHash, CacheView.nodeHash, hlevel]

@[simp]
theorem eval_topAuthenticationRoot (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (key : TopIndex) (path : Fin treeHeight → Digest)
    (levels : Nat) (leaf : Digest) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.topAuthenticationRoot parameter key path levels leaf :
        OracleComp HashSpec Digest) =
      Merkle.ascend (CacheView.topNodeHash cache parameter key)
        (Concrete.layerPath ⟨0, fun _ => 0, path⟩) 0 levels leaf := by
  induction levels with
  | zero => simp [Concrete.topAuthenticationRoot, Merkle.ascend]
  | succ levels ih =>
      simp only [Concrete.topAuthenticationRoot, evalWithAnswerFn_bind, ih, Merkle.ascend,
        Nat.zero_add]
      by_cases hlevel : levels < treeHeight
      · by_cases hbit : key.val.testBit levels = true
        · simp [CacheView.topNodeHash, hlevel, hbit, Concrete.layerPath, Concrete.topNodeHash,
            CacheView.topNodeInput, CacheView.topAuthenticationNodePayload, CacheView.tweakableHash]
        · simp [CacheView.topNodeHash, hlevel, hbit, Concrete.layerPath, Concrete.topNodeHash,
            CacheView.topNodeInput, CacheView.topAuthenticationNodePayload, CacheView.tweakableHash]
      · simp [CacheView.topNodeHash, hlevel]

@[simp]
theorem eval_verifyTop (cache : QueryCache HashSpec) (publicKey : PublicKey)
    (key : TopIndex) (root : Digest) (part : LayerSignature) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.verifyTop publicKey key root part : OracleComp HashSpec Bool) =
      Concrete.verifyTopFromCache cache publicKey key root part := by
  classical
  have hdigest : evalWithAnswerFn (answerFn cache)
      (Concrete.topEncodingHash publicKey.parameter key root part.randomness :
        OracleComp HashSpec Digest) =
      CacheView.topEncodingHash cache publicKey.parameter key (root, part.randomness) := by
    simp [Concrete.topEncodingHash, CacheView.topEncodingHash, CacheView.topEncodingInput,
      CacheView.tweakableHash]
  have hleaf : ∀ endpoints, evalWithAnswerFn (answerFn cache)
      (Concrete.topLeafHash publicKey.parameter key endpoints : OracleComp HashSpec Digest) =
      CacheView.topLeafHash cache publicKey.parameter key endpoints := by
    intro endpoints
    simp [Concrete.topLeafHash, CacheView.topLeafHash, CacheView.topLeafInput,
      CacheView.tweakableHash]
  have hpath : Concrete.layerPath ⟨0, fun _ => 0, part.authPath⟩ = Concrete.layerPath part := rfl
  unfold Concrete.verifyTop Concrete.verifyTopFromCache
  simp only [evalWithAnswerFn_bind, hdigest]
  cases TargetSum.decodeDigest
    (CacheView.topEncodingHash cache publicKey.parameter key (root, part.randomness)) with
  | none => simp
  | some encoding =>
      simp only [evalWithAnswerFn_bind, eval_sequenceFin, eval_topChainWalk, hleaf,
        eval_topAuthenticationRoot, hpath, evalWithAnswerFn_pure]
      rfl

@[simp]
theorem eval_verifyAfterLeaf (cache : QueryCache HashSpec) (publicKey : PublicKey)
    (leafIndex : LeafIndex) (signature : Signature) (leaf : Digest) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.verifyAfterLeaf publicKey leafIndex signature leaf : OracleComp HashSpec Bool) =
      Concrete.verifyTopFromCache cache publicKey (topKeyOf leafIndex)
        (Merkle.ascend (CacheView.nodeHash cache publicKey.parameter leafIndex)
          (Concrete.signaturePath signature) 0 treeHeight leaf) signature.top := by
  simp [Concrete.verifyAfterLeaf]

@[simp]
theorem eval_verify (cache : QueryCache HashSpec) (publicKey : PublicKey)
    (leafIndex : LeafIndex) (message : Message) (signature : Signature) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.verify publicKey leafIndex message signature : OracleComp HashSpec Bool) =
      Concrete.verifyFromCache cache publicKey leafIndex message signature := by
  classical
  unfold Concrete.verify Concrete.verifyFromCache Concrete.bottomRootFromCache
  simp only [evalWithAnswerFn_bind, eval_encodingHash]
  cases TargetSum.decodeDigest
    (CacheView.encodingHash cache publicKey.parameter leafIndex (message, signature.randomness)) <;> simp

theorem randomOracle_query_caches (input : HashInput)
    (initialCache : QueryCache HashSpec) (output : HashOutput)
    (finalCache : QueryCache HashSpec)
    (hmem : (output, finalCache) ∈
      support ((randomOracle (spec := HashSpec) input).run initialCache)) :
    finalCache input = some output := by
  cases hcache : initialCache input with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hcache, support_map] at hmem
      obtain ⟨sampled, _, hresult⟩ := hmem
      cases hresult
      exact QueryCache.cacheQuery_self initialCache input output
  | some cached =>
      rw [QueryImpl.withCaching_run_some _ hcache, support_pure,
        Set.mem_singleton_iff] at hmem
      cases hmem
      exact hcache

theorem randomOracle_cache_le {α : Type} (computation : OracleComp HashSpec α)
    (initialCache : QueryCache HashSpec) (result : α × QueryCache HashSpec)
    (hmem : result ∈ support ((simulateQ randomOracle computation).run initialCache)) :
    initialCache ≤ result.2 :=
  OracleComp.simulateQ_run_preservesInv randomOracle
    (fun cache => initialCache ≤ cache)
    (by
      intro input cache hcache queryResult hquery
      exact hcache.trans
        (QueryImpl.withCaching_cache_le uniformSampleImpl input cache
          queryResult hquery))
    computation initialCache le_rfl result hmem

/-- Rerunning a lazy random-oracle computation against any extension of a cache produced by a
successful first run is deterministic and leaves the larger cache unchanged. -/
theorem randomOracle_rerun_largerCache_eq_pure_of_mem_support {α : Type}
    (computation : OracleComp HashSpec α)
    (initialCache resultCache largerCache : QueryCache HashSpec) (result : α)
    (hmem : (result, resultCache) ∈
      support ((simulateQ randomOracle computation).run initialCache))
    (hle : resultCache ≤ largerCache) :
    (simulateQ randomOracle computation).run largerCache =
      pure (result, largerCache) := by
  induction computation using OracleComp.inductionOn generalizing
      initialCache resultCache largerCache result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨rfl, _hcache⟩ := hmem
      rfl
  | query_bind input next ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨output, middleCache⟩, hquery, hrest⟩ := hmem
      have hmiddle : middleCache input = some output :=
        randomOracle_query_caches input initialCache output middleCache hquery
      have hmiddleLe : middleCache ≤ resultCache :=
        randomOracle_cache_le (next output) middleCache
          (result, resultCache) hrest
      have hlarger : largerCache input = some output := hle (hmiddleLe hmiddle)
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        QueryImpl.withCaching_run_some _ hlarger]
      simp only [pure_bind]
      exact ih output middleCache resultCache largerCache result hrest hle

/-- Replaying a lazy-oracle execution against its final cache reproduces its result. -/
theorem eval_answerFn_finalCache_eq_of_mem_support {α : Type}
    (computation : OracleComp HashSpec α) (initialCache finalCache : QueryCache HashSpec)
    (result : α)
    (hmem : (result, finalCache) ∈
      support ((simulateQ randomOracle computation).run initialCache)) :
    evalWithAnswerFn (answerFn finalCache) computation = result := by
  induction computation using OracleComp.inductionOn generalizing initialCache finalCache result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact hmem.1.symm
  | query_bind input next ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨output, middleCache⟩, hquery, hrest⟩ := hmem
      have hmiddle : middleCache input = some output :=
        randomOracle_query_caches input initialCache output middleCache hquery
      have hmiddleLe : middleCache ≤ finalCache :=
        randomOracle_cache_le (next output) middleCache (result, finalCache) hrest
      have hfinal : finalCache input = some output := hmiddleLe hmiddle
      simp only [evalWithAnswerFn_bind]
      have hqueryEval :
          evalWithAnswerFn (answerFn finalCache)
            (liftM (OracleSpec.query input) : OracleComp HashSpec HashOutput) = output := by
        simpa [Concrete.oracleHash, answer, hfinal] using
          eval_oracleHash finalCache input
      rw [hqueryEval]
      exact ih output middleCache finalCache result hrest

/-- Replaying an execution against any extension of its final cache reproduces its result. -/
theorem eval_answerFn_largerCache_eq_of_mem_support {α : Type}
    (computation : OracleComp HashSpec α)
    (initialCache resultCache largerCache : QueryCache HashSpec) (result : α)
    (hmem : (result, resultCache) ∈
      support ((simulateQ randomOracle computation).run initialCache))
    (hle : resultCache ≤ largerCache) :
    evalWithAnswerFn (answerFn largerCache) computation = result := by
  induction computation using OracleComp.inductionOn generalizing
      initialCache resultCache result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact hmem.1.symm
  | query_bind input next ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨output, middleCache⟩, hquery, hrest⟩ := hmem
      have hmiddle : middleCache input = some output :=
        randomOracle_query_caches input initialCache output middleCache hquery
      have hmiddleLe : middleCache ≤ resultCache :=
        randomOracle_cache_le (next output) middleCache (result, resultCache) hrest
      have hlarger : largerCache input = some output := hle (hmiddleLe hmiddle)
      simp only [evalWithAnswerFn_bind]
      have hqueryEval :
          evalWithAnswerFn (answerFn largerCache)
            (liftM (OracleSpec.query input) : OracleComp HashSpec HashOutput) = output := by
        simpa [Concrete.oracleHash, answer, hlarger] using
          eval_oracleHash largerCache input
      rw [hqueryEval]
      exact ih output middleCache resultCache result hrest hle

theorem verifyFromCache_eq_of_mem_support
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) (initialCache finalCache : QueryCache HashSpec)
    (result : Bool)
    (hmem : (result, finalCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.verify publicKey leafIndex message signature : OracleComp HashSpec Bool)).run
          initialCache)) :
    Concrete.verifyFromCache finalCache publicKey leafIndex message signature = result := by
  rw [← eval_verify]
  exact eval_answerFn_finalCache_eq_of_mem_support
    (Concrete.verify publicKey leafIndex message signature : OracleComp HashSpec Bool)
    initialCache finalCache result hmem

end XmssSecurity.Concrete.CacheReplay
end

end

-- XmssSecurity/Proof/ChainTrajectory.lean
section

@[expose] public section

/-!
# Chain trajectories

`Concrete.chainTrajectory` walks a chain from a position and returns every value it passes. Replayed
from a cache, its entries are the chain's walk (`Concrete.chainTrajectory_getElem`), and it makes
no query at an address its steps avoid (`Concrete.chainTrajectory_queryBound_zero_of_avoids`).
`ChainOraclePresampling` presamples key generation's chains with it.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

@[simp]
theorem Vector.back_push {α : Type _} {n : Nat} (values : Vector α n) (value : α) :
    (values.push value).back = value := by
  symm
  exact Vector.back_eq_of_push_eq (Vector.push_pop_back (values.push value)).symm

def Concrete.chainTrajectory
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : Nat) : (steps : Nat) → Digest →
      OracleComp HashSpec (Vector Digest (steps + 1))
  | 0, value => pure (Vector.ofFn fun _ => value)
  | steps + 1, value => do
      let values ← chainTrajectory parameter key chain position steps value
      if hvalid : position + steps < chainLength - 1 then
        let next ← Concrete.keyChainHash parameter key chain
          ⟨position + steps, hvalid⟩ values.back
        return values.push next
      else
        return values.push 0

@[simp]
theorem Concrete.chainTrajectory_zero
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : Nat) (value : Digest) :
    Concrete.chainTrajectory parameter key chain position 0 value =
      pure (Vector.ofFn fun _ => value) := rfl

theorem Concrete.chainTrajectory_succ
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) :
    Concrete.chainTrajectory parameter key chain position (steps + 1) value = (do
      let values ← Concrete.chainTrajectory parameter key chain position steps value
      if hvalid : position + steps < chainLength - 1 then
        let next ← Concrete.keyChainHash parameter key chain
          ⟨position + steps, hvalid⟩ values.back
        return values.push next
      else
        return values.push 0) := rfl

@[simp]
theorem Concrete.chainTrajectory_back
    (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (key : ChainKey) (chain : ChainIndex) (position steps : Nat)
    (value : Digest) :
    (evalWithAnswerFn (Concrete.CacheReplay.answerFn cache)
      (Concrete.chainTrajectory parameter key chain position steps value)).back =
      Wots.walk (Concrete.CacheView.keyChainStep cache parameter key chain)
        position steps value := by
  induction steps with
  | zero =>
      rw [Concrete.chainTrajectory_zero, evalWithAnswerFn_pure]
      simp [Wots.walk, Vector.back]
  | succ steps ih =>
      rw [Concrete.chainTrajectory_succ]
      simp only [evalWithAnswerFn_bind, ih, Wots.walk]
      split <;> simp_all [Concrete.keyChainHash, Concrete.CacheView.keyChainStep,
        Concrete.CacheView.keyChainInput, Concrete.CacheView.tweakableHash]

theorem Concrete.chainTrajectory_getElem
    (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (key : ChainKey) (chain : ChainIndex) (position steps offset : Nat)
    (value : Digest) (hoffset : offset < steps + 1) :
    (evalWithAnswerFn (Concrete.CacheReplay.answerFn cache)
      (Concrete.chainTrajectory parameter key chain position steps value))[offset] =
      Wots.walk (Concrete.CacheView.keyChainStep cache parameter key chain)
        position offset value := by
  induction steps generalizing offset with
  | zero =>
      have : offset = 0 := by omega
      subst offset
      rw [Concrete.chainTrajectory_zero, evalWithAnswerFn_pure]
      simp [Wots.walk]
  | succ steps ih =>
      rw [Concrete.chainTrajectory_succ]
      simp only [evalWithAnswerFn_bind]
      split <;> rename_i hvalid
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        by_cases hlower : offset < steps + 1
        · rw [Vector.getElem_push_lt]
          exact ih offset hlower
        · have hlast : offset = steps + 1 := by omega
          subst offset
          rw [Vector.getElem_push_eq, Concrete.chainTrajectory_back]
          simp [Wots.walk, hvalid, Concrete.keyChainHash,
            Concrete.CacheView.keyChainStep, Concrete.CacheView.keyChainInput,
            Concrete.CacheView.tweakableHash]
      · simp only [evalWithAnswerFn_pure]
        by_cases hlower : offset < steps + 1
        · rw [Vector.getElem_push_lt]
          exact ih offset hlower
        · have hlast : offset = steps + 1 := by omega
          subst offset
          rw [Vector.getElem_push_eq]
          simp [Wots.walk, Concrete.CacheView.keyChainStep, hvalid]

theorem Concrete.chainTrajectory_queryBound_zero_of_avoids
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) (targetDomain : HashDomain)
    (havoid : ∀ offset, offset < steps →
      ∀ hvalid : position + offset < chainLength - 1,
        key.chainDomain chain ⟨position + offset, hvalid⟩ ≠ targetDomain) :
    (Concrete.chainTrajectory parameter key chain position steps value).IsQueryBoundP
      (AtHashAddress parameter targetDomain) 0 := by
  induction steps with
  | zero => simp [Concrete.chainTrajectory]
  | succ steps ih =>
      rw [Concrete.chainTrajectory_succ]
      refine OracleComp.isQueryBoundP_bind (m := 0)
        (ih fun offset hoffset => havoid offset (by omega)) ?_
      intro values _
      split
      · exact OracleComp.isQueryBoundP_bind (m := 0)
          (Concrete.tweakableHash_queryBound_atOtherAddress parameter targetDomain
            (key.chainDomain chain ⟨position + steps, by assumption⟩)
            (Concrete.digestBytes values.back) (havoid steps (by omega) _))
          (fun next _ => OracleComp.isQueryBoundP_pure
            (p := AtHashAddress parameter targetDomain) (values.push next) 0)
      · exact OracleComp.isQueryBoundP_pure
          (p := AtHashAddress parameter targetDomain) (values.push 0) 0

end XmssSecurity
end

end

-- XmssSecurity/Proof/ConcreteCorrectness.lean
section

@[expose] public section

open OracleSpec

namespace XmssSecurity.Concrete.CacheReplay

def pathNode (leafIndex : LeafIndex) (level : Nat) : MerkleNode :=
  Concrete.merkleNodeOfNat (leafIndex.val / 2 ^ level)

@[simp]
theorem pathNode_zero (leafIndex : LeafIndex) : pathNode leafIndex 0 = leafIndex := by
  apply Fin.ext
  simp only [pathNode, Concrete.merkleNodeOfNat, pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt leafIndex.isLt

theorem testBit_div_pow (value level : Nat) :
    (value / 2 ^ level).testBit 0 = value.testBit level := by
  simpa only [Nat.zero_add] using (Nat.testBit_add value 0 level).symm

theorem div_pow_succ (value level : Nat) :
    value / 2 ^ (level + 1) = (value / 2 ^ level) / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

private theorem even_parts (value : Nat) (hbit : value.testBit 0 = false) :
    value = 2 * (value / 2) ∧ value ^^^ 1 = 2 * (value / 2) + 1 := by
  have heven : Even value := Nat.even_iff.mpr
    (Nat.mod_two_eq_zero_iff_testBit_zero.mpr hbit)
  constructor
  · have h := Nat.bit_testBit_zero_shiftRight_one value
    rw [hbit, Nat.bit_false, Nat.shiftRight_one] at h
    exact h.symm
  · rw [Nat.xor_one_of_even heven]
    have h := Nat.bit_testBit_zero_shiftRight_one value
    rw [hbit, Nat.bit_false, Nat.shiftRight_one] at h
    exact congrArg (fun current => current + 1) h.symm

private theorem odd_parts (value : Nat) (hbit : value.testBit 0 = true) :
    value = 2 * (value / 2) + 1 ∧ value ^^^ 1 = 2 * (value / 2) := by
  have hodd : Odd value := Nat.odd_iff.mpr
    (Nat.mod_two_eq_one_iff_testBit_zero.mpr hbit)
  constructor
  · have h := Nat.bit_testBit_zero_shiftRight_one value
    rw [hbit, Nat.bit_true, Nat.shiftRight_one] at h
    exact h.symm
  · rw [Nat.xor_one_of_odd hodd]
    have h := Nat.bit_testBit_zero_shiftRight_one value
    rw [hbit, Nat.bit_true, Nat.shiftRight_one] at h
    calc
      value - 1 = (2 * (value / 2) + 1) - 1 :=
        congrArg (fun current => current - 1) h.symm
      _ = 2 * (value / 2) := by omega

theorem nodeIndex_eq_pathNode_succ (leafIndex : LeafIndex) (level : Nat) :
    CacheView.nodeIndex leafIndex level = pathNode leafIndex (level + 1) := by
  apply Fin.ext
  simp only [CacheView.nodeIndex, Concrete.nodeIndex, pathNode, Concrete.merkleNodeOfNat]
  exact (Nat.mod_eq_of_lt
    ((Nat.div_le_self leafIndex.val _).trans_lt leafIndex.isLt)).symm

theorem pathNode_children (leafIndex : LeafIndex) (level : Nat) (hlevel : level < treeHeight) :
    if leafIndex.val.testBit level then
      Concrete.childNode (pathNode leafIndex (level + 1)) false =
          Concrete.authenticationPathNode leafIndex ⟨level, hlevel⟩ ∧
        Concrete.childNode (pathNode leafIndex (level + 1)) true = pathNode leafIndex level
    else
      Concrete.childNode (pathNode leafIndex (level + 1)) false = pathNode leafIndex level ∧
        Concrete.childNode (pathNode leafIndex (level + 1)) true =
          Concrete.authenticationPathNode leafIndex ⟨level, hlevel⟩ := by
  let quotient := leafIndex.val / 2 ^ level
  have hquotient : quotient < lifetime :=
    (Nat.div_le_self leafIndex.val _).trans_lt leafIndex.isLt
  have hparent : (pathNode leafIndex (level + 1)).val = quotient / 2 := by
    simp only [pathNode, Concrete.merkleNodeOfNat]
    rw [div_pow_succ]
    exact Nat.mod_eq_of_lt
      ((Nat.div_le_self (leafIndex.val / 2 ^ level) _).trans_lt hquotient)
  have hcurrent : (pathNode leafIndex level).val = quotient := by
    simp [pathNode, Concrete.merkleNodeOfNat, quotient,
      Nat.mod_eq_of_lt hquotient]
  have hauth :
      (Concrete.authenticationPathNode leafIndex ⟨level, hlevel⟩).val =
        (quotient ^^^ 1) % lifetime := by
    rfl
  have hquotientBit : quotient.testBit 0 = leafIndex.val.testBit level :=
    testBit_div_pow leafIndex.val level
  by_cases hbit : leafIndex.val.testBit level = true
  · simp only [hbit, ↓reduceIte]
    obtain ⟨hcurrentParts, hauthParts⟩ := odd_parts quotient (hquotientBit.trans hbit)
    constructor
    · apply Fin.ext
      rw [hauth]
      simp only [Concrete.childNode, Concrete.merkleNodeOfNat, Bool.false_eq_true,
        ↓reduceIte, hparent]
      exact congrArg (fun value => value % lifetime) hauthParts.symm

    · apply Fin.ext
      rw [hcurrent]
      simp only [Concrete.childNode, Concrete.merkleNodeOfNat, ↓reduceIte, hparent]
      calc
        (2 * (quotient / 2) + 1) % lifetime = quotient % lifetime :=
          congrArg (fun value => value % lifetime) hcurrentParts.symm
        _ = quotient := Nat.mod_eq_of_lt hquotient
  · have hbitFalse : leafIndex.val.testBit level = false := Bool.eq_false_of_not_eq_true hbit
    simp only [hbitFalse, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hcurrentParts, hauthParts⟩ := even_parts quotient
      (hquotientBit.trans hbitFalse)
    constructor
    · apply Fin.ext
      rw [hcurrent]
      simp only [Concrete.childNode, Concrete.merkleNodeOfNat, Bool.false_eq_true,
        ↓reduceIte, hparent]
      calc
        (2 * (quotient / 2) + 0) % lifetime = quotient % lifetime :=
          congrArg (fun value => value % lifetime) (by omega :
            2 * (quotient / 2) + 0 = quotient)
        _ = quotient := Nat.mod_eq_of_lt hquotient
    · apply Fin.ext
      rw [hauth]
      simp only [Concrete.childNode, Concrete.merkleNodeOfNat, ↓reduceIte, hparent]
      exact congrArg (fun value => value % lifetime) hauthParts.symm

theorem authentication_step_eq_treeNode (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (level : Nat) (hlevel : level < treeHeight) :
    CacheView.nodeHash cache parameter leafIndex level
        (treeNode cache parameter secret level (pathNode leafIndex level))
        (treeNode cache parameter secret level
          (Concrete.authenticationPathNode leafIndex ⟨level, hlevel⟩)) =
      treeNode cache parameter secret (level + 1) (pathNode leafIndex (level + 1)) := by
  have hnode := nodeIndex_eq_pathNode_succ leafIndex level
  have hchildren := pathNode_children leafIndex level hlevel
  by_cases hbit : leafIndex.val.testBit level = true
  · simp only [hbit, ↓reduceIte] at hchildren
    rcases hchildren with ⟨hleft, hright⟩
    simp [CacheView.nodeHash, hlevel, CacheView.nodeInput,
      CacheView.authenticationNodePayload, CacheView.merkleHash,
      CacheView.merkleInput, treeNode_succ_eq, hbit, hnode, hleft, hright]
  · have hbitFalse : leafIndex.val.testBit level = false := Bool.eq_false_of_not_eq_true hbit
    simp only [hbitFalse, Bool.false_eq_true, ↓reduceIte] at hchildren
    rcases hchildren with ⟨hleft, hright⟩
    simp [CacheView.nodeHash, hlevel, CacheView.nodeInput,
      CacheView.authenticationNodePayload, CacheView.merkleHash,
      CacheView.merkleInput, treeNode_succ_eq, hbitFalse, hnode, hleft, hright]

theorem recover_signedChainValues (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (leafIndex : LeafIndex) (encoding : Encoding) :
    XmssSecurity.recoveredEndpoints
        (fun chain => CacheView.chainStep cache secretKey.parameter leafIndex chain)
        encoding (signedChainValues cache secretKey leafIndex encoding) =
      oneTimePublicKey cache secretKey.parameter secretKey.chainStart leafIndex := by
  funext chain
  exact Wots.recover_signChain_eq_publicChain
    (CacheView.chainStep cache secretKey.parameter leafIndex chain)
    (encoding chain) (secretKey.chainStart leafIndex chain)

theorem recoveredEndpoints_signWithEncoding (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (leafIndex : LeafIndex) (randomness : Randomness)
    (encoding : Encoding) :
    XmssSecurity.recoveredEndpoints
        (fun chain => CacheView.chainStep cache secretKey.parameter leafIndex chain)
        encoding (signWithEncoding cache secretKey leafIndex randomness encoding).chainValue =
      oneTimePublicKey cache secretKey.parameter secretKey.chainStart leafIndex :=
  recover_signedChainValues cache secretKey leafIndex encoding

theorem leafHash_recovered_signWithEncoding (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (leafIndex : LeafIndex) (randomness : Randomness)
    (encoding : Encoding) :
    CacheView.leafHash cache secretKey.parameter leafIndex
        (XmssSecurity.recoveredEndpoints
          (fun chain => CacheView.chainStep cache secretKey.parameter leafIndex chain)
          encoding (signWithEncoding cache secretKey leafIndex randomness encoding).chainValue) =
      leafAt cache secretKey.parameter secretKey.chainStart leafIndex := by
  rw [recoveredEndpoints_signWithEncoding]
  rfl

theorem authenticationPath_ascends_to_treeNode (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (leafIndex : LeafIndex) (randomness : Randomness)
    (encoding : Encoding) (levels : Nat) (hlevels : levels ≤ treeHeight) :
    Merkle.ascend (CacheView.nodeHash cache secretKey.parameter leafIndex)
        (Concrete.signaturePath
          (signWithEncoding cache secretKey leafIndex randomness encoding))
        0 levels (leafAt cache secretKey.parameter secretKey.chainStart leafIndex) =
      treeNode cache secretKey.parameter secretKey.chainStart levels
        (pathNode leafIndex levels) := by
  induction levels with
  | zero => simp [Merkle.ascend]
  | succ level ih =>
      have hlevel : level < treeHeight := Nat.lt_of_succ_le hlevels
      rw [Merkle.ascend, ih (Nat.le_of_succ_le hlevels)]
      simp only [Nat.zero_add]
      have hpath :
          Concrete.signaturePath
              (signWithEncoding cache secretKey leafIndex randomness encoding) level =
            treeNode cache secretKey.parameter secretKey.chainStart level
              (Concrete.authenticationPathNode leafIndex ⟨level, hlevel⟩) := by
        simp [Concrete.signaturePath, signWithEncoding, authenticationPath, hlevel]
      rw [hpath]
      exact authentication_step_eq_treeNode cache secretKey.parameter
        secretKey.chainStart leafIndex level hlevel

theorem authenticationPath_ascends_to_root (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (leafIndex : LeafIndex) (randomness : Randomness)
    (encoding : Encoding) :
    Merkle.ascend (CacheView.nodeHash cache secretKey.parameter leafIndex)
        (Concrete.signaturePath
          (signWithEncoding cache secretKey leafIndex randomness encoding))
        0 treeHeight (leafAt cache secretKey.parameter secretKey.chainStart leafIndex) =
      Concrete.bottomRoot cache secretKey (topKeyOf leafIndex) := by
  rw [authenticationPath_ascends_to_treeNode cache secretKey leafIndex randomness encoding
    treeHeight le_rfl]
  unfold Concrete.bottomRoot
  congr 1
  apply Fin.ext
  simp only [pathNode, Concrete.bottomRootNode, topKeyOf, Concrete.merkleNodeOfNat]
  exact Nat.mod_eq_of_lt ((Nat.div_le_self leafIndex.val _).trans_lt leafIndex.isLt)

/-! ### The top layer -/

def topPathNodeAt (key : TopIndex) (level : Nat) : TopNode :=
  Concrete.topNodeOfNat (key.val / 2 ^ level)

@[simp]
theorem topPathNodeAt_zero (key : TopIndex) : topPathNodeAt key 0 = key := by
  apply Fin.ext
  simp only [topPathNodeAt, Concrete.topNodeOfNat, pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt key.isLt

theorem topNodeIndex_eq_topPathNodeAt_succ (key : TopIndex) (level : Nat) :
    Concrete.topNodeIndex key level = topPathNodeAt key (level + 1) := by
  apply Fin.ext
  simp only [Concrete.topNodeIndex, topPathNodeAt, Concrete.topNodeOfNat]
  exact (Nat.mod_eq_of_lt ((Nat.div_le_self key.val _).trans_lt key.isLt)).symm

theorem topPathNode_children (key : TopIndex) (level : Nat) (hlevel : level < treeHeight) :
    if key.val.testBit level then
      Concrete.topChildNode (topPathNodeAt key (level + 1)) false =
          Concrete.topPathNode key ⟨level, hlevel⟩ ∧
        Concrete.topChildNode (topPathNodeAt key (level + 1)) true = topPathNodeAt key level
    else
      Concrete.topChildNode (topPathNodeAt key (level + 1)) false = topPathNodeAt key level ∧
        Concrete.topChildNode (topPathNodeAt key (level + 1)) true =
          Concrete.topPathNode key ⟨level, hlevel⟩ := by
  let quotient := key.val / 2 ^ level
  have hquotient : quotient < topLifetime := (Nat.div_le_self key.val _).trans_lt key.isLt
  have hparent : (topPathNodeAt key (level + 1)).val = quotient / 2 := by
    simp only [topPathNodeAt, Concrete.topNodeOfNat]
    rw [div_pow_succ]
    exact Nat.mod_eq_of_lt ((Nat.div_le_self (key.val / 2 ^ level) _).trans_lt hquotient)
  have hcurrent : (topPathNodeAt key level).val = quotient := by
    simp [topPathNodeAt, Concrete.topNodeOfNat, quotient, Nat.mod_eq_of_lt hquotient]
  have hauth : (Concrete.topPathNode key ⟨level, hlevel⟩).val = (quotient ^^^ 1) % topLifetime :=
    rfl
  have hquotientBit : quotient.testBit 0 = key.val.testBit level := testBit_div_pow key.val level
  by_cases hbit : key.val.testBit level = true
  · simp only [hbit, ↓reduceIte]
    obtain ⟨hcurrentParts, hauthParts⟩ := odd_parts quotient (hquotientBit.trans hbit)
    constructor
    · apply Fin.ext
      rw [hauth]
      simp only [Concrete.topChildNode, Concrete.topNodeOfNat, Bool.false_eq_true, ↓reduceIte,
        hparent]
      exact congrArg (fun value => value % topLifetime) hauthParts.symm
    · apply Fin.ext
      rw [hcurrent]
      simp only [Concrete.topChildNode, Concrete.topNodeOfNat, ↓reduceIte, hparent]
      rw [← hcurrentParts]
      exact Nat.mod_eq_of_lt hquotient
  · have hbitFalse : key.val.testBit level = false := Bool.eq_false_of_not_eq_true hbit
    simp only [hbitFalse, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hcurrentParts, hauthParts⟩ := even_parts quotient (hquotientBit.trans hbitFalse)
    constructor
    · apply Fin.ext
      rw [hcurrent]
      simp only [Concrete.topChildNode, Concrete.topNodeOfNat, Bool.false_eq_true, ↓reduceIte,
        hparent, Nat.add_zero]
      rw [← hcurrentParts]
      exact Nat.mod_eq_of_lt hquotient
    · apply Fin.ext
      rw [hauth]
      simp only [Concrete.topChildNode, Concrete.topNodeOfNat, ↓reduceIte, hparent]
      exact congrArg (fun value => value % topLifetime) hauthParts.symm

theorem top_authentication_step_eq_topTreeNode (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (key : TopIndex) (level : Nat) (hlevel : level < treeHeight) :
    CacheView.topNodeHash cache parameter key level
        (topTreeNode cache parameter topSecret level (topPathNodeAt key level))
        (topTreeNode cache parameter topSecret level (Concrete.topPathNode key ⟨level, hlevel⟩)) =
      topTreeNode cache parameter topSecret (level + 1) (topPathNodeAt key (level + 1)) := by
  have hnode := topNodeIndex_eq_topPathNodeAt_succ key level
  have hchildren := topPathNode_children key level hlevel
  by_cases hbit : key.val.testBit level = true
  · simp only [hbit, ↓reduceIte] at hchildren
    rcases hchildren with ⟨hleft, hright⟩
    simp [CacheView.topNodeHash, hlevel, CacheView.topNodeInput,
      CacheView.topAuthenticationNodePayload, CacheView.topMerkleHash,
      CacheView.topMerkleInput, topTreeNode_succ_eq, hbit, hnode, hleft, hright]
  · have hbitFalse : key.val.testBit level = false := Bool.eq_false_of_not_eq_true hbit
    simp only [hbitFalse, Bool.false_eq_true, ↓reduceIte] at hchildren
    rcases hchildren with ⟨hleft, hright⟩
    simp [CacheView.topNodeHash, hlevel, CacheView.topNodeInput,
      CacheView.topAuthenticationNodePayload, CacheView.topMerkleHash,
      CacheView.topMerkleInput, topTreeNode_succ_eq, hbitFalse, hnode, hleft, hright]

theorem honestTopPath_ascends_to_topTreeNode (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (key : TopIndex) (levels : Nat) (hlevels : levels ≤ treeHeight) :
    Merkle.ascend (CacheView.topNodeHash cache secretKey.parameter key)
        (Concrete.honestTopPath cache secretKey key) 0 levels
        (topLeafAt cache secretKey.parameter secretKey.topChainStart key) =
      topTreeNode cache secretKey.parameter secretKey.topChainStart levels
        (topPathNodeAt key levels) := by
  induction levels with
  | zero => simp [Merkle.ascend, topTreeNode_zero_eq]
  | succ level ih =>
      have hlevel : level < treeHeight := Nat.lt_of_succ_le hlevels
      rw [Merkle.ascend, ih (Nat.le_of_succ_le hlevels)]
      simp only [Nat.zero_add, Concrete.honestTopPath, hlevel, ↓reduceDIte]
      exact top_authentication_step_eq_topTreeNode cache secretKey.parameter
        secretKey.topChainStart key level hlevel

/-- The honest top path ascends from the honest top leaf to the public root. -/
theorem honestTopPath_ascends_to_root (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (key : TopIndex) :
    Merkle.ascend (CacheView.topNodeHash cache secretKey.parameter key)
        (Concrete.honestTopPath cache secretKey key) 0 treeHeight
        (topLeafAt cache secretKey.parameter secretKey.topChainStart key) =
      topTreeNode cache secretKey.parameter secretKey.topChainStart treeHeight
        Concrete.rootNode := by
  rw [honestTopPath_ascends_to_topTreeNode cache secretKey key treeHeight le_rfl]
  congr 1
  apply Fin.ext
  simp only [topPathNodeAt, Concrete.topNodeOfNat, Concrete.rootNode]
  have hkey : key.val < 2 ^ treeHeight := key.isLt
  rw [Nat.div_eq_of_lt hkey]
  rfl

theorem recover_honestTopValues (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (key : TopIndex) (encoding : Encoding) :
    XmssSecurity.recoveredEndpoints
        (fun chain => CacheView.topChainStep cache secretKey.parameter key chain)
        encoding (Concrete.honestTopValues cache secretKey key encoding) =
      topOneTimePublicKey cache secretKey.parameter secretKey.topChainStart key := by
  funext chain
  exact Wots.recover_signChain_eq_publicChain
    (CacheView.topChainStep cache secretKey.parameter key chain)
    (encoding chain) (secretKey.topChainStart key chain)

theorem layerPath_topPartFromCache (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (key : TopIndex) (randomness : Randomness) (encoding : Encoding)
    (hsigned : secretKey.topSigned key = some (randomness, encoding)) :
    topPartFromCache cache secretKey key =
        ⟨randomness, Concrete.honestTopValues cache secretKey key encoding,
          fun level => Concrete.honestTopPath cache secretKey key level.val⟩ ∧
      Concrete.layerPath (topPartFromCache cache secretKey key) =
        Concrete.honestTopPath cache secretKey key := by
  have hpart : topPartFromCache cache secretKey key =
      ⟨randomness, Concrete.honestTopValues cache secretKey key encoding,
        fun level => Concrete.honestTopPath cache secretKey key level.val⟩ := by
    unfold topPartFromCache
    rw [hsigned]
  refine ⟨hpart, ?_⟩
  rw [hpart]
  funext level
  by_cases hlevel : level < treeHeight
  · simp [Concrete.layerPath, hlevel]
  · simp [Concrete.layerPath, Concrete.honestTopPath, hlevel]

def publicKeyFromCache (cache : QueryCache HashSpec) (secretKey : SecretKey) : PublicKey :=
  ⟨topTreeNode cache secretKey.parameter secretKey.topChainStart treeHeight Concrete.rootNode,
    secretKey.parameter⟩

attribute [irreducible] publicKeyFromCache

theorem publicKey_eq_publicKeyFromCache (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (root : Digest)
    (hroot : root = topTreeNode cache secretKey.parameter secretKey.topChainStart
      treeHeight Concrete.rootNode) :
    PublicKey.mk root secretKey.parameter = publicKeyFromCache cache secretKey := by
  rw [publicKeyFromCache]
  exact congrArg₂ PublicKey.mk hroot rfl

/-- The honest top signature of tree `b`, whose digest decodes in the cache, verifies on the honest
bottom root. -/
theorem verifyTopFromCache_topPart (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (key : TopIndex) (randomness : Randomness) (encoding : Encoding)
    (hsigned : secretKey.topSigned key = some (randomness, encoding))
    (hdecode : TargetSum.decodeDigest
      (CacheView.topEncodingHash cache secretKey.parameter key
        (Concrete.bottomRoot cache secretKey key, randomness)) = some encoding) :
    Concrete.verifyTopFromCache cache (publicKeyFromCache cache secretKey) key
      (Concrete.bottomRoot cache secretKey key) (topPartFromCache cache secretKey key) = true := by
  have hpk : publicKeyFromCache cache secretKey =
      ⟨topTreeNode cache secretKey.parameter secretKey.topChainStart treeHeight Concrete.rootNode,
        secretKey.parameter⟩ := by
    rw [publicKeyFromCache]
  obtain ⟨hpart, hpath⟩ := layerPath_topPartFromCache cache secretKey key randomness encoding hsigned
  rw [Concrete.verifyTopFromCache_eq_true_iff, hpk, hpath]
  refine ⟨encoding, ?_, ?_⟩
  · rw [hpart]
    exact hdecode
  · rw [hpart]
    simp only
    rw [recover_honestTopValues]
    exact honestTopPath_ascends_to_root cache secretKey key

theorem verifyFromCache_signWithEncoding (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (CacheView.encodingHash cache secretKey.parameter leafIndex (message, randomness)) =
        some encoding)
    (htop : ∃ topRandomness topEncoding,
      secretKey.topSigned (topKeyOf leafIndex) = some (topRandomness, topEncoding) ∧
      TargetSum.decodeDigest
        (CacheView.topEncodingHash cache secretKey.parameter (topKeyOf leafIndex)
          (Concrete.bottomRoot cache secretKey (topKeyOf leafIndex), topRandomness)) =
        some topEncoding) :
    Concrete.verifyFromCache cache (publicKeyFromCache cache secretKey) leafIndex message
      (signWithEncoding cache secretKey leafIndex randomness encoding) = true := by
  obtain ⟨topRandomness, topEncoding, hsigned, htopDecode⟩ := htop
  apply (Concrete.verifyFromCache_eq_true_iff _ _ _ _ _).2
  refine ⟨encoding, ?_, ?_⟩
  · simpa [publicKeyFromCache, signWithEncoding] using hdecode
  · have hparam : (publicKeyFromCache cache secretKey).parameter = secretKey.parameter := by
      simp [publicKeyFromCache]
    rw [hparam, leafHash_recovered_signWithEncoding,
      authenticationPath_ascends_to_root cache secretKey leafIndex randomness encoding]
    exact verifyTopFromCache_topPart cache secretKey (topKeyOf leafIndex) topRandomness topEncoding
      hsigned htopDecode

end XmssSecurity.Concrete.CacheReplay
end

end

-- XmssSecurity/Proof/ConcreteQueryBound.lean
section

@[expose] public section

/-!
# Query bounds for one chain walk and one leaf

Per hash address, how often the bottom layer's pieces query it: a chain walk queries an address at
most once and none off its chain (`Concrete.chainWalk_queryBound_atAddress`,
`Concrete.chainWalk_queryBound_zero_at_other_chain`). A WOTS public key and a leaf query each chain
step address at most once (`Concrete.leafAt_queryBound_chainAddress`), their own leaf address at
most once and no other (`Concrete.leafAt_queryBound_leafAddress`), and no Merkle address.
`Concrete.sequenceFin` combines the chains' bounds, and an encoding hash queries only its own input.
-/

open OracleComp OracleSpec

namespace XmssSecurity

theorem Concrete.chainWalk_queryBound_zero_of_avoids
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) (targetDomain : HashDomain)
    (havoid : ∀ offset, offset < steps →
      ∀ hvalid : position + offset < chainLength - 1,
        HashDomain.chain leafIndex chain ⟨position + offset, hvalid⟩ ≠ targetDomain) :
    (Concrete.chainWalk parameter leafIndex chain position steps value :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter targetDomain) 0 := by
  induction steps with
  | zero => simp [Concrete.chainWalk]
  | succ steps ih =>
      rw [Concrete.chainWalk]
      refine OracleComp.isQueryBoundP_bind (m := 0)
        (ih fun offset hoffset => havoid offset (by omega)) ?_
      intro previous _
      split
      · exact Concrete.tweakableHash_queryBound_atOtherAddress parameter targetDomain
          (.chain leafIndex chain ⟨position + steps, by assumption⟩)
          (Concrete.digestBytes previous) (havoid steps (by omega) _)
      · simp

theorem Concrete.chainWalk_queryBound_atAddress
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) (targetDomain : HashDomain) :
    (Concrete.chainWalk parameter leafIndex chain position steps value :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter targetDomain) 1 := by
  induction steps with
  | zero => simp [Concrete.chainWalk]
  | succ steps ih =>
      rw [Concrete.chainWalk]
      split
      · rename_i hposition
        let calledDomain : HashDomain :=
          .chain leafIndex chain ⟨position + steps, hposition⟩
        by_cases heq : calledDomain = targetDomain
        · subst targetDomain
          have hprefix :
              (Concrete.chainWalk parameter leafIndex chain position steps value :
                OracleComp HashSpec Digest).IsQueryBoundP
                  (AtHashAddress parameter calledDomain) 0 := by
            apply Concrete.chainWalk_queryBound_zero_of_avoids
            intro offset hoffset hvalid hsame
            simp only [calledDomain, HashDomain.chain.injEq, Fin.mk.injEq] at hsame
            omega
          refine OracleComp.isQueryBoundP_bind (m := 1) hprefix ?_
          intro previous _
          exact Concrete.tweakableHash_queryBound_atAddress parameter calledDomain
            (Concrete.digestBytes previous)
        · refine OracleComp.isQueryBoundP_bind (m := 0) ih ?_
          intro previous _
          exact Concrete.tweakableHash_queryBound_atOtherAddress parameter targetDomain
            calledDomain (Concrete.digestBytes previous) heq
      · refine OracleComp.isQueryBoundP_bind (m := 0) ih ?_
        intro previous _
        simp

theorem Concrete.chainWalk_queryBound_zero_at_other_chain
    (parameter : PublicParameter) (leafIndex targetLeafIndex : LeafIndex)
    (chain targetChain : ChainIndex) (targetStep : ChainStep)
    (position steps : Nat) (value : Digest)
    (hne : leafIndex ≠ targetLeafIndex ∨ chain ≠ targetChain) :
    (Concrete.chainWalk parameter leafIndex chain position steps value :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep)) 0 := by
  apply Concrete.chainWalk_queryBound_zero_of_avoids
  intro offset hoffset hvalid heq
  simp only [HashDomain.chain.injEq] at heq
  rcases hne with hleafIndex | hchain
  · exact hleafIndex heq.1
  · exact hchain heq.2.1

theorem Concrete.sequenceFin_queryBound_zero {α : Type} {n : Nat}
    (computation : Fin n → OracleComp HashSpec α)
    (p : HashInput → Prop) [DecidablePred p]
    (hzero : ∀ index, (computation index).IsQueryBoundP p 0) :
    (Concrete.sequenceFin computation).IsQueryBoundP p 0 := by
  induction n with
  | zero => simp [Concrete.sequenceFin]
  | succ n ih =>
      rw [Concrete.sequenceFin]
      refine OracleComp.isQueryBoundP_bind (m := 0) (hzero 0) ?_
      intro head _
      refine OracleComp.isQueryBoundP_bind (m := 0)
        (ih (fun index => computation index.succ) (fun index => hzero index.succ)) ?_
      intro tail _
      simp

theorem Concrete.sequenceFin_queryBound_one {α : Type} {n : Nat}
    (computation : Fin n → OracleComp HashSpec α)
    (p : HashInput → Prop) [DecidablePred p] (target : Fin n)
    (hone : (computation target).IsQueryBoundP p 1)
    (hzero : ∀ index, index ≠ target → (computation index).IsQueryBoundP p 0) :
    (Concrete.sequenceFin computation).IsQueryBoundP p 1 := by
  induction n with
  | zero => exact Fin.elim0 target
  | succ n ih =>
      rw [Concrete.sequenceFin]
      obtain rfl | ⟨tailTarget, rfl⟩ := target.eq_zero_or_eq_succ
      · refine OracleComp.isQueryBoundP_bind (m := 0) hone ?_
        intro head _
        refine OracleComp.isQueryBoundP_bind (m := 0)
          (Concrete.sequenceFin_queryBound_zero
            (fun index : Fin n => computation index.succ) p ?_) ?_
        · intro index
          apply hzero index.succ
          simp
        · intro tail _
          simp
      · have hhead : (computation 0).IsQueryBoundP p 0 := by
          apply hzero
          intro heq
          have hval := congrArg Fin.val heq
          simp at hval
        refine OracleComp.isQueryBoundP_bind (m := 1) hhead ?_
        intro head _
        refine OracleComp.isQueryBoundP_bind (m := 0)
          (ih (fun index => computation index.succ) tailTarget ?_ ?_) ?_
        · exact hone
        · intro index hne
          apply hzero index.succ
          simpa using hne
        · intro tail _
          simp

theorem Concrete.oneTimePublicKey_queryBound_chainAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep) :
    (Concrete.oneTimePublicKey parameter secret leafIndex :
      OracleComp HashSpec (ChainIndex → Digest)).IsQueryBoundP
        (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep)) 1 := by
  rw [Concrete.oneTimePublicKey]
  by_cases hleafIndex : leafIndex = targetLeafIndex
  · subst targetLeafIndex
    apply Concrete.sequenceFin_queryBound_one _ _ targetChain
    · exact Concrete.chainWalk_queryBound_atAddress parameter leafIndex targetChain 0
        (chainLength - 1) (secret leafIndex targetChain)
        (.chain leafIndex targetChain targetStep)
    · intro chain hchain
      exact Concrete.chainWalk_queryBound_zero_at_other_chain parameter leafIndex leafIndex
        chain targetChain targetStep 0 (chainLength - 1) (secret leafIndex chain)
        (Or.inr hchain)
  · exact (Concrete.sequenceFin_queryBound_zero _ _ fun chain =>
      Concrete.chainWalk_queryBound_zero_at_other_chain parameter leafIndex targetLeafIndex
        chain targetChain targetStep 0 (chainLength - 1) (secret leafIndex chain)
        (Or.inl hleafIndex)).mono (by omega)

theorem Concrete.oneTimePublicKey_queryBound_zero_chainAddress_at_other_leafIndex
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep)
    (hne : leafIndex ≠ targetLeafIndex) :
    (Concrete.oneTimePublicKey parameter secret leafIndex :
      OracleComp HashSpec (ChainIndex → Digest)).IsQueryBoundP
        (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep)) 0 := by
  rw [Concrete.oneTimePublicKey]
  exact Concrete.sequenceFin_queryBound_zero _ _ fun chain =>
    Concrete.chainWalk_queryBound_zero_at_other_chain parameter leafIndex targetLeafIndex
      chain targetChain targetStep 0 (chainLength - 1) (secret leafIndex chain)
      (Or.inl hne)

theorem Concrete.leafAt_queryBound_chainAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep) :
    (Concrete.leafAt parameter secret leafIndex : OracleComp HashSpec Digest).IsQueryBoundP
      (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep)) 1 := by
  rw [Concrete.leafAt]
  refine OracleComp.isQueryBoundP_bind (m := 0)
    (Concrete.oneTimePublicKey_queryBound_chainAddress parameter secret leafIndex
      targetLeafIndex targetChain targetStep) ?_
  intro endpoints _
  exact Concrete.tweakableHash_queryBound_atOtherAddress parameter
    (.chain targetLeafIndex targetChain targetStep) (.leaf leafIndex)
    (Concrete.leafPayload endpoints) (by simp)

theorem Concrete.leafAt_queryBound_zero_chainAddress_at_other_leafIndex
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep)
    (hne : leafIndex ≠ targetLeafIndex) :
    (Concrete.leafAt parameter secret leafIndex : OracleComp HashSpec Digest).IsQueryBoundP
      (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep)) 0 := by
  rw [Concrete.leafAt]
  refine OracleComp.isQueryBoundP_bind (m := 0)
    (Concrete.oneTimePublicKey_queryBound_zero_chainAddress_at_other_leafIndex parameter secret
      leafIndex targetLeafIndex targetChain targetStep hne) ?_
  intro endpoints _
  exact Concrete.tweakableHash_queryBound_atOtherAddress parameter
    (.chain targetLeafIndex targetChain targetStep) (.leaf leafIndex)
    (Concrete.leafPayload endpoints) (by simp)

theorem Concrete.chainWalk_queryBound_zero_leafAddress
    (parameter : PublicParameter) (leafIndex targetLeafIndex : LeafIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) :
    (Concrete.chainWalk parameter leafIndex chain position steps value :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter (.leaf targetLeafIndex)) 0 := by
  apply Concrete.chainWalk_queryBound_zero_of_avoids
  simp

theorem Concrete.oneTimePublicKey_queryBound_zero_leafAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex targetLeafIndex : LeafIndex) :
    (Concrete.oneTimePublicKey parameter secret leafIndex :
      OracleComp HashSpec (ChainIndex → Digest)).IsQueryBoundP
        (AtHashAddress parameter (.leaf targetLeafIndex)) 0 := by
  rw [Concrete.oneTimePublicKey]
  exact Concrete.sequenceFin_queryBound_zero _ _ fun chain =>
    Concrete.chainWalk_queryBound_zero_leafAddress parameter leafIndex targetLeafIndex chain
      0 (chainLength - 1) (secret leafIndex chain)

theorem Concrete.leafAt_queryBound_zero_at_other_leaf
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex targetLeafIndex : LeafIndex) (hne : leafIndex ≠ targetLeafIndex) :
    (Concrete.leafAt parameter secret leafIndex : OracleComp HashSpec Digest).IsQueryBoundP
      (AtHashAddress parameter (.leaf targetLeafIndex)) 0 := by
  rw [Concrete.leafAt]
  refine OracleComp.isQueryBoundP_bind (m := 0)
    (Concrete.oneTimePublicKey_queryBound_zero_leafAddress parameter secret leafIndex targetLeafIndex) ?_
  intro endpoints _
  exact Concrete.tweakableHash_queryBound_atOtherAddress parameter (.leaf targetLeafIndex)
    (.leaf leafIndex) (Concrete.leafPayload endpoints) (by simpa using hne)

theorem Concrete.leafAt_queryBound_leafAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex targetLeafIndex : LeafIndex) :
    (Concrete.leafAt parameter secret leafIndex : OracleComp HashSpec Digest).IsQueryBoundP
      (AtHashAddress parameter (.leaf targetLeafIndex)) 1 := by
  by_cases hleafIndex : leafIndex = targetLeafIndex
  · subst targetLeafIndex
    rw [Concrete.leafAt]
    refine OracleComp.isQueryBoundP_bind (m := 1)
      (Concrete.oneTimePublicKey_queryBound_zero_leafAddress parameter secret leafIndex leafIndex) ?_
    intro endpoints _
    exact Concrete.tweakableHash_queryBound_atAddress parameter (.leaf leafIndex)
      (Concrete.leafPayload endpoints)
  · exact (Concrete.leafAt_queryBound_zero_at_other_leaf parameter secret leafIndex
      targetLeafIndex hleafIndex).mono (by omega)

theorem Concrete.chainWalk_queryBound_zero_merkleAddress
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest)
    (targetLevel : MerkleLevel) (targetNode : MerkleNode) :
    (Concrete.chainWalk parameter leafIndex chain position steps value :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter (.merkle targetLevel targetNode)) 0 := by
  apply Concrete.chainWalk_queryBound_zero_of_avoids
  simp

theorem Concrete.oneTimePublicKey_queryBound_zero_merkleAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (targetLevel : MerkleLevel) (targetNode : MerkleNode) :
    (Concrete.oneTimePublicKey parameter secret leafIndex :
      OracleComp HashSpec (ChainIndex → Digest)).IsQueryBoundP
        (AtHashAddress parameter (.merkle targetLevel targetNode)) 0 := by
  rw [Concrete.oneTimePublicKey]
  exact Concrete.sequenceFin_queryBound_zero _ _ fun chain =>
    Concrete.chainWalk_queryBound_zero_merkleAddress parameter leafIndex chain
      0 (chainLength - 1) (secret leafIndex chain) targetLevel targetNode

theorem Concrete.leafAt_queryBound_zero_merkleAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (targetLevel : MerkleLevel) (targetNode : MerkleNode) :
    (Concrete.leafAt parameter secret leafIndex : OracleComp HashSpec Digest).IsQueryBoundP
      (AtHashAddress parameter (.merkle targetLevel targetNode)) 0 := by
  rw [Concrete.leafAt]
  refine OracleComp.isQueryBoundP_bind (m := 0)
    (Concrete.oneTimePublicKey_queryBound_zero_merkleAddress parameter secret leafIndex
      targetLevel targetNode) ?_
  intro endpoints _
  exact Concrete.tweakableHash_queryBound_atOtherAddress parameter
    (.merkle targetLevel targetNode) (.leaf leafIndex)
    (Concrete.leafPayload endpoints) (by simp)

theorem Concrete.encodingHash_queryBound_zero_at_other_input
    (parameter : PublicParameter) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) (target : HashInput)
    (hne : Concrete.CacheView.encodingInput parameter leafIndex (message, randomness) ≠
      target) :
    (Concrete.encodingHash parameter leafIndex message randomness :
      OracleComp HashSpec Digest).IsQueryBoundP (· = target) 0 := by
  simp [Concrete.encodingHash, Concrete.tweakableHash, Concrete.oracleHash,
    show ¬tweakableHashInput parameter (.encoding leafIndex)
      (Concrete.encodingPayload message randomness) = target by
        simpa only [Concrete.CacheView.encodingInput] using hne]

end XmssSecurity
end

end

-- XmssSecurity/Proof/EncodingHashCacheReplay.lean
section

@[expose] public section

/-!
# Encoding digests read back from a later cache

After a lazy random-oracle run of `Concrete.encodingHash` returns a digest, every cache extending
the run's final cache reads the same digest at that input
(`Concrete.CacheReplay.encodingHash_eq_of_run_support_of_cache_le`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

theorem Concrete.CacheReplay.encodingHash_eq_of_run_support_of_cache_le
    (parameter : PublicParameter)
    (initialCache resultCache largerCache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (message : Message) (randomness : Randomness)
    (digest : Digest)
    (hresult : (digest, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.encodingHash parameter leafIndex message randomness)).run
          initialCache))
    (hle : resultCache ≤ largerCache) :
    Concrete.CacheView.encodingHash largerCache parameter leafIndex
      (message, randomness) = digest := by
  have hmapped : (digest, resultCache) ∈ support
      ((fun result : HashOutput × QueryCache HashSpec =>
        (truncateHash result.1, result.2)) <$> (randomOracle
          (Concrete.CacheView.encodingInput parameter leafIndex
            (message, randomness))).run initialCache) := by
    simpa [Concrete.encodingHash, Concrete.tweakableHash,
      Concrete.oracleHash, Concrete.CacheView.encodingInput,
      map_eq_bind_pure_comp] using hresult
  rw [support_map] at hmapped
  obtain ⟨result, hquery, heq⟩ := hmapped
  have hcached := Concrete.CacheReplay.randomOracle_query_caches
    (Concrete.CacheView.encodingInput parameter leafIndex (message, randomness))
    initialCache result.1 result.2 hquery
  rw [show result.2 = resultCache from congrArg Prod.snd heq] at hcached
  have hcachedLarger := hle hcached
  rw [Concrete.CacheView.encodingHash,
    Concrete.CacheView.digestAt_eq_of_cache_eq_some hcachedLarger]
  exact congrArg Prod.fst heq

end XmssSecurity
end

end

-- XmssSecurity/Proof/OutcomeClassification.lean
section

@[expose] public section

/-!
# A winning outcome has a cache-level bad event

`ConcreteOutcomeConsistent cache outcome` says that the outcome's public key, verdict and returned
signatures are what `cache` replays, and that every top signature key generation computed decodes on
its bottom root. Read in such a cache, a winning outcome has a bad event
(`winning_outcome_has_badEvent`): a bottom one at a signed or an unsigned leaf index
(`OutcomeBadEventOccurs`), or a top one, its top signature of the bottom root it reaches being an
accepted strong forgery (`OutcomeTopBadEventOccurs`, through `top_badEvent_or_honest`).
-/

open OracleComp OracleSpec ENNReal
open scoped BigOperators

namespace XmssSecurity

def SigningTranscript.Returned (log : QueryLog SigningSpec)
    (request : SignRequest) (signature : Signature) : Prop :=
  ∃ entry ∈ log, entry.1 = request ∧ entry.2 = some signature

structure ConcreteOutcomeConsistent (cache : QueryCache HashSpec)
    (outcome : GameOutcome) : Prop where
  key : outcome.publicKey =
    Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey
  verification : outcome.verified = Concrete.verifyFromCache cache outcome.publicKey
    outcome.forgery.leafIndex outcome.forgery.message outcome.forgery.signature
  signing : ∀ request signature, SigningTranscript.Returned outcome.signingLog request signature →
    ∃ encoding,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter request.leafIndex
          (request.message, signature.randomness)) = some encoding ∧
      signature = Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
        request.leafIndex signature.randomness encoding
  /-- Every top signature key generation computed decodes, in the cache, on its bottom root. -/
  topSigned : ∀ key randomness encoding,
    outcome.secretKey.topSigned key = some (randomness, encoding) →
      TargetSum.decodeDigest
        (Concrete.CacheView.topEncodingHash cache outcome.secretKey.parameter key
          (Concrete.bottomRoot cache outcome.secretKey key, randomness)) = some encoding

noncomputable def OutcomeBadEventOccurs (cache : QueryCache HashSpec)
    (outcome : GameOutcome) (event : BadEvent) : Prop :=
  outcome.verified = true ∧
  ((∃ request signature signedEncoding forgedEncoding,
    ∃ hsignedEncoding : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter request.leafIndex
        (request.message, signature.randomness)) = some signedEncoding,
    TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter request.leafIndex
        (outcome.forgery.message, outcome.forgery.signature.randomness)) = some forgedEncoding ∧
    SigningTranscript.Returned outcome.signingLog request signature ∧
    request.leafIndex = outcome.forgery.leafIndex ∧
    Concrete.SameLeafIndexBadEventOccurs cache outcome.secretKey.parameter request.leafIndex
      request.message outcome.forgery.message signedEncoding forgedEncoding
      signature outcome.forgery.signature
      (TargetSum.decodeDigest_eq_some_iff.mp hsignedEncoding).2 event) ∨
  (∃ forgedEncoding,
    ∃ hforgedValid : TargetSum.Valid forgedEncoding,
    (¬ ∃ request signature,
      SigningTranscript.Returned outcome.signingLog request signature ∧
        request.leafIndex = outcome.forgery.leafIndex) ∧
    TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.forgery.leafIndex
        (outcome.forgery.message, outcome.forgery.signature.randomness)) = some forgedEncoding ∧
    Concrete.FreshLeafIndexBadEventOccurs cache outcome.secretKey.parameter
      outcome.forgery.leafIndex forgedEncoding outcome.forgery.signature
      (outcome.secretKey.chainStart outcome.forgery.leafIndex)
      (Concrete.signaturePath
        (Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
          outcome.forgery.leafIndex outcome.forgery.signature.randomness forgedEncoding))
      hforgedValid event))

/-- A top-layer bad event of the forgery: its bottom layer decodes and reaches a root, and its top
signature of that root is an accepted strong forgery of the top key or its tree's top signature. -/
noncomputable def OutcomeTopBadEventOccurs (cache : QueryCache HashSpec)
    (outcome : GameOutcome) (event : BadEvent) : Prop :=
  outcome.verified = true ∧
  ∃ encoding forgedTopEncoding,
    TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.forgery.leafIndex
        (outcome.forgery.message, outcome.forgery.signature.randomness)) = some encoding ∧
    let root := Merkle.ascend
      (Concrete.CacheView.nodeHash cache outcome.secretKey.parameter outcome.forgery.leafIndex)
      (Concrete.signaturePath outcome.forgery.signature) 0 treeHeight
      (Concrete.CacheView.leafHash cache outcome.secretKey.parameter outcome.forgery.leafIndex
        (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep cache outcome.secretKey.parameter
            outcome.forgery.leafIndex chain) encoding outcome.forgery.signature.chainValue))
    TargetSum.decodeDigest
      (Concrete.CacheView.topEncodingHash cache outcome.secretKey.parameter
        (topKeyOf outcome.forgery.leafIndex) (root, outcome.forgery.signature.top.randomness)) =
        some forgedTopEncoding ∧
    Concrete.TopBadEventOccurs cache outcome.secretKey (topKeyOf outcome.forgery.leafIndex) root
      outcome.forgery.signature.top forgedTopEncoding event

/-- An accepted top signature of a bottom root is a top-layer bad event, or the honest top signature
of the honest bottom root. -/
theorem top_badEvent_or_honest (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (htopSigned : ∀ key randomness encoding,
      secretKey.topSigned key = some (randomness, encoding) →
        TargetSum.decodeDigest
          (Concrete.CacheView.topEncodingHash cache secretKey.parameter key
            (Concrete.bottomRoot cache secretKey key, randomness)) = some encoding)
    (key : TopIndex) (root : Digest) (part : LayerSignature)
    (hverify : Concrete.verifyTopFromCache cache
      (Concrete.CacheReplay.publicKeyFromCache cache secretKey) key root part = true) :
    (∃ encoding event,
      TargetSum.decodeDigest
        (Concrete.CacheView.topEncodingHash cache secretKey.parameter key (root, part.randomness)) =
          some encoding ∧
      Concrete.TopBadEventOccurs cache secretKey key root part encoding event) ∨
    (root = Concrete.bottomRoot cache secretKey key ∧
      part = Concrete.CacheReplay.topPartFromCache cache secretKey key ∧
      (secretKey.topSigned key).isSome) := by
  have hpk : Concrete.CacheReplay.publicKeyFromCache cache secretKey =
      ⟨Concrete.CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart
        treeHeight Concrete.rootNode, secretKey.parameter⟩ := by
    rw [Concrete.CacheReplay.publicKeyFromCache]
  obtain ⟨forgedEncoding, hforgedEncoding, hforgedRoot⟩ :=
    (Concrete.verifyTopFromCache_eq_true_iff _ _ _ _ _).mp hverify
  rw [hpk] at hforgedEncoding hforgedRoot
  dsimp only at hforgedEncoding hforgedRoot
  have hforgedValid := (TargetSum.decodeDigest_eq_some_iff.mp hforgedEncoding).2
  cases hsigned : secretKey.topSigned key with
  | some signed =>
      obtain ⟨randomness, encoding⟩ := signed
      have hdecode := htopSigned key randomness encoding hsigned
      obtain ⟨hpart, -⟩ := Concrete.CacheReplay.layerPath_topPartFromCache cache secretKey key
        randomness encoding hsigned
      have hhonestRoot :
          Merkle.ascend (Concrete.CacheView.topNodeHash cache secretKey.parameter key)
              (Concrete.honestTopPath cache secretKey key) 0 treeHeight
              (Concrete.CacheView.topLeafHash cache secretKey.parameter key
                (recoveredEndpoints
                  (fun chain => Concrete.CacheView.topChainStep cache secretKey.parameter key chain)
                  encoding (Concrete.honestTopValues cache secretKey key encoding))) =
            Concrete.CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart
              treeHeight Concrete.rootNode := by
        rw [Concrete.CacheReplay.recover_honestTopValues]
        exact Concrete.CacheReplay.honestTopPath_ascends_to_root cache secretKey key
      by_cases hsame : (Concrete.bottomRoot cache secretKey key, randomness) =
            (root, part.randomness) ∧
          Concrete.honestTopValues cache secretKey key encoding = part.chainValue ∧
          Merkle.SamePathSegment (Concrete.honestTopPath cache secretKey key)
            (Concrete.layerPath part) 0 treeHeight
      · obtain ⟨hinput, hvalues, hpath⟩ := hsame
        simp only [Prod.mk.injEq] at hinput
        refine Or.inr ⟨hinput.1.symm, ?_, by simp⟩
        rw [hpart]
        obtain ⟨partRandomness, partValues, partPath⟩ := part
        dsimp only at hinput hvalues
        rw [hinput.2, hvalues, LayerSignature.mk.injEq]
        refine ⟨rfl, rfl, ?_⟩
        funext level
        have hlevel := hpath level.val level.isLt
        simp only [Nat.zero_add, Concrete.layerPath, level.isLt, ↓reduceDIte] at hlevel
        exact hlevel.symm
      · have hstrong : (Concrete.bottomRoot cache secretKey key, randomness) ≠
              (root, part.randomness) ∨
            Concrete.honestTopValues cache secretKey key encoding ≠ part.chainValue ∨
            ¬Merkle.SamePathSegment (Concrete.honestTopPath cache secretKey key)
              (Concrete.layerPath part) 0 treeHeight := by
          simpa only [not_and_or] using hsame
        obtain ⟨event, hevent⟩ := XmssSecurity.sameLeafIndex_forgery_has_badEvent
          (Concrete.CacheView.topEncodingHash cache secretKey.parameter key)
          (fun chain => Concrete.CacheView.topChainStep cache secretKey.parameter key chain)
          (Concrete.CacheView.topLeafHash cache secretKey.parameter key)
          (Concrete.CacheView.topNodeHash cache secretKey.parameter key)
          (Concrete.bottomRoot cache secretKey key, randomness) (root, part.randomness)
          encoding forgedEncoding
          (Concrete.honestTopValues cache secretKey key encoding) part.chainValue
          (Concrete.honestTopPath cache secretKey key) (Concrete.layerPath part)
          hdecode hforgedEncoding (hforgedRoot.trans hhonestRoot.symm) hstrong
        refine Or.inl ⟨forgedEncoding, event, hforgedEncoding, ?_⟩
        unfold Concrete.TopBadEventOccurs
        rw [hsigned]
        exact ⟨_, hevent⟩
  | none =>
      have hhonestRoot := Concrete.CacheReplay.honestTopPath_ascends_to_root cache secretKey key
      obtain ⟨event, hevent⟩ := XmssSecurity.freshLeafIndex_forgery_has_badEvent
        (fun chain => Concrete.CacheView.topChainStep cache secretKey.parameter key chain)
        (Concrete.CacheView.topLeafHash cache secretKey.parameter key)
        (Concrete.CacheView.topNodeHash cache secretKey.parameter key)
        forgedEncoding part.chainValue (secretKey.topChainStart key)
        (Concrete.layerPath part) (Concrete.honestTopPath cache secretKey key) hforgedValid
        (hforgedRoot.trans hhonestRoot.symm)
      refine Or.inl ⟨forgedEncoding, event, hforgedEncoding, ?_⟩
      unfold Concrete.TopBadEventOccurs
      rw [hsigned]
      exact ⟨hforgedValid, hevent⟩

/-- Every consistent winning execution has one of the concrete cache-level bad events, of the bottom
layer or of the top. -/
theorem winning_outcome_has_badEvent (cache : QueryCache HashSpec)
    (outcome : GameOutcome) (hconsistent : ConcreteOutcomeConsistent cache outcome)
    (hwin : outcome.won = true) :
    ∃ event, OutcomeBadEventOccurs cache outcome event ∨
      OutcomeTopBadEventOccurs cache outcome event := by
  obtain ⟨_, hnotContains, hverifed⟩ := outcome.won_eq_true_iff.mp hwin
  have hforgedVerify :
      Concrete.verifyFromCache cache outcome.publicKey outcome.forgery.leafIndex
        outcome.forgery.message outcome.forgery.signature = true := by
    rw [← hconsistent.verification]
    exact hverifed
  rw [hconsistent.key] at hforgedVerify
  have hparam : (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey).parameter =
      outcome.secretKey.parameter := by
    rw [Concrete.CacheReplay.publicKeyFromCache]
  obtain ⟨forgedEncoding, hforgedEncoding, htopVerify⟩ :=
    (Concrete.verifyFromCache_eq_true_iff cache
      (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey)
      outcome.forgery.leafIndex outcome.forgery.message outcome.forgery.signature).mp
      hforgedVerify
  rw [hparam] at hforgedEncoding htopVerify
  rcases top_badEvent_or_honest cache outcome.secretKey hconsistent.topSigned
      (topKeyOf outcome.forgery.leafIndex) _ outcome.forgery.signature.top htopVerify with
    ⟨topEncoding, event, htopEncoding, hevent⟩ | ⟨hrootEq, htopEq, hisSome⟩
  · exact ⟨event, Or.inr ⟨hverifed, forgedEncoding, topEncoding, hforgedEncoding, htopEncoding,
      hevent⟩⟩
  by_cases hsigned : ∃ request signature,
      SigningTranscript.Returned outcome.signingLog request signature ∧
      request.leafIndex = outcome.forgery.leafIndex
  · obtain ⟨request, signature, hentry, hleafIndex⟩ := hsigned
    obtain ⟨signedEncoding, hsignedEncoding, hsignature⟩ :=
      hconsistent.signing request signature hentry
    obtain ⟨⟨topRandomness, topSignedEncoding⟩, htopSigned⟩ :=
      Option.isSome_iff_exists.mp hisSome
    have hsignedVerify :
        Concrete.verifyFromCache cache
          (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey)
          request.leafIndex request.message signature = true := by
      rw [hsignature]
      refine Concrete.CacheReplay.verifyFromCache_signWithEncoding cache outcome.secretKey
        request.leafIndex request.message signature.randomness signedEncoding hsignedEncoding
        ⟨topRandomness, topSignedEncoding, ?_, ?_⟩
      · rw [hleafIndex]
        exact htopSigned
      · rw [hleafIndex]
        exact hconsistent.topSigned _ _ _ htopSigned
    have hstrong : request.message ≠ outcome.forgery.message ∨
        signature ≠ outcome.forgery.signature := by
      by_contra hsame
      push Not at hsame
      apply hnotContains
      obtain ⟨entry, hmem, hrequest, hsignatureEntry⟩ := hentry
      refine ⟨entry, hmem, ?_, ?_⟩
      · rw [hrequest]
        exact congrArg₂ SignRequest.mk hleafIndex hsame.1
      · rw [hsignatureEntry]
        exact congrArg some hsame.2
    have htop : signature.top = outcome.forgery.signature.top := by
      rw [htopEq, hsignature, ← hleafIndex]
      rfl
    have hhonestRoot := Concrete.CacheReplay.authenticationPath_ascends_to_root cache
      outcome.secretKey request.leafIndex signature.randomness signedEncoding
    rw [← hleafIndex] at hforgedVerify hforgedEncoding hrootEq
    have hroot :
        Concrete.bottomRootFromCache cache
            (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey) request.leafIndex
            outcome.forgery.message outcome.forgery.signature =
          Concrete.bottomRootFromCache cache
            (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey) request.leafIndex
            request.message signature := by
      unfold Concrete.bottomRootFromCache
      rw [hparam, hforgedEncoding, hsignedEncoding]
      dsimp only
      refine congrArg some (hrootEq.trans ?_)
      rw [hsignature, Concrete.CacheReplay.leafHash_recovered_signWithEncoding]
      exact hhonestRoot.symm
    obtain ⟨actualSignedEncoding, forgedEncoding', hactualSignedEncoding,
      hforgedEncoding', event, hevent⟩ :=
      Concrete.sameLeafIndex_badEvent_of_verifyFromCache cache
        (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey) request.leafIndex
        request.message outcome.forgery.message signature outcome.forgery.signature
        hsignedVerify hforgedVerify hstrong htop hroot
    generalize hp : (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey).parameter = p
      at hactualSignedEncoding hforgedEncoding' hevent
    obtain rfl : p = outcome.secretKey.parameter := hp.symm.trans hparam
    exact ⟨event, Or.inl ⟨hverifed, Or.inl ⟨request, signature, actualSignedEncoding,
      forgedEncoding', hactualSignedEncoding, hforgedEncoding', hentry, hleafIndex, hevent⟩⟩⟩
  · have hhonestRoot := Concrete.CacheReplay.authenticationPath_ascends_to_root cache
      outcome.secretKey outcome.forgery.leafIndex outcome.forgery.signature.randomness
      forgedEncoding
    have hforgedValid := (TargetSum.decodeDigest_eq_some_iff.mp hforgedEncoding).2
    obtain ⟨event, hevent⟩ := Concrete.freshLeafIndex_forgery_has_badEvent cache
      outcome.secretKey.parameter outcome.forgery.leafIndex forgedEncoding
      outcome.forgery.signature (outcome.secretKey.chainStart outcome.forgery.leafIndex)
      (Concrete.signaturePath
        (Concrete.CacheReplay.signWithEncoding cache outcome.secretKey outcome.forgery.leafIndex
          outcome.forgery.signature.randomness forgedEncoding)) hforgedValid
      (hrootEq.trans hhonestRoot.symm)
    exact ⟨event, Or.inl ⟨hverifed, Or.inr ⟨forgedEncoding, hforgedValid, hsigned,
      hforgedEncoding, hevent⟩⟩⟩

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedConcreteExecution.lean
section

@[expose] public section

/-!
# The detailed game's final cache replays its key and its verdict

In every execution of `detailedGameWithCache` the final cache replays the public key
(`capped_detailed_execution_key_consistent`) and the verdict
(`capped_detailed_execution_verification_consistent`), and the top signatures key generation
computed decode in it on their bottom roots (`capped_detailed_execution_topSigned_consistent`).
Given the same for the returned signatures, the execution is `ConcreteOutcomeConsistent`
(`capped_detailed_execution_consistent_of_signing`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

/-- **The verifier's run in a detailed game's execution**: from the adversary's cache, the
verifier's run on the forgery returns the execution's verdict and its final cache. -/
theorem capped_detailed_execution_verify_mem
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    ∃ adversaryCache : QueryCache HashSpec, (execution.1.verified, execution.2) ∈ support
      ((simulateQ randomOracle (Concrete.verify execution.1.publicKey execution.1.forgery.leafIndex
        execution.1.forgery.message execution.1.forgery.signature : OracleComp HashSpec Bool)).run
          adversaryCache) := by
  unfold detailedGameWithCache detailedGameCore at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, _hkeygen, hrest⟩ := hmem
  unfold detailedGameAfterKeygen at hrest
  simp only at hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨⟨forgery, signingLog⟩, adversaryCache⟩, _hadversary, hverifyRest⟩ := hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, hverify, hout⟩ := hverifyRest
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
  subst execution
  have hroute :
      simulateQ romImpl
          (Concrete.scheme.verify publicKey forgery.leafIndex forgery.message
            forgery.signature) =
        simulateQ randomOracle
          (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
            OracleComp HashSpec Bool) := by
    simp only [Concrete.scheme, romImpl]
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
        OracleComp HashSpec Bool)
  rw [hroute] at hverify
  exact ⟨adversaryCache, hverify⟩

theorem capped_detailed_execution_verification_consistent
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    execution.1.verified = Concrete.verifyFromCache execution.2 execution.1.publicKey
      execution.1.forgery.leafIndex execution.1.forgery.message execution.1.forgery.signature :=
  let ⟨adversaryCache, hverify⟩ := capped_detailed_execution_verify_mem adversary execution hmem
  (Concrete.CacheReplay.verifyFromCache_eq_of_mem_support _ _ _ _ adversaryCache _ _ hverify).symm

theorem Concrete.CacheReplay.topSignFrom_decode_of_eval (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (key : TopIndex) (root : Digest) (base : Randomness)
    (attempts trial : Nat) (randomness : Randomness) (encoding : Encoding)
    (heval : evalWithAnswerFn (Concrete.CacheReplay.answerFn cache)
      (Concrete.topSignFrom parameter key root base attempts trial :
        OracleComp HashSpec (Option (Randomness × Encoding))) = some (randomness, encoding)) :
    TargetSum.decodeDigest
      (Concrete.CacheView.topEncodingHash cache parameter key (root, randomness)) = some encoding := by
  have hdigest : ∀ randomness, evalWithAnswerFn (Concrete.CacheReplay.answerFn cache)
      (Concrete.topEncodingHash parameter key root randomness : OracleComp HashSpec Digest) =
      Concrete.CacheView.topEncodingHash cache parameter key (root, randomness) := by
    intro randomness
    simp [Concrete.topEncodingHash, Concrete.CacheView.topEncodingHash,
      Concrete.CacheView.topEncodingInput, Concrete.CacheView.tweakableHash]
  induction attempts generalizing trial with
  | zero => simp [Concrete.topSignFrom] at heval
  | succ attempts ih =>
      simp only [Concrete.topSignFrom, evalWithAnswerFn_bind, hdigest] at heval
      split at heval
      · rename_i found hdecode
        simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heval
        obtain ⟨rfl, rfl⟩ := heval
        exact hdecode
      · exact ih (trial + 1) heval

theorem Concrete.CacheReplay.eval_honestKeygen (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness) :
    evalWithAnswerFn (Concrete.CacheReplay.answerFn cache)
      (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
        OracleComp HashSpec _) =
      (Concrete.CacheReplay.topTreeNode cache parameter topSecret treeHeight Concrete.rootNode,
        fun key => evalWithAnswerFn (Concrete.CacheReplay.answerFn cache)
          (Concrete.topSignFrom parameter key
            (Concrete.CacheReplay.treeNode cache parameter secret treeHeight
              (Concrete.bottomRootNode key)) (topBase key) signingAttemptLimit 0 :
            OracleComp HashSpec (Option (Randomness × Encoding)))) := by
  simp [Concrete.honestKeygen, evalWithAnswerFn_bind]

/-- Key generation's honest computation, replayed in the final cache, gives the root and the top
signatures. -/
theorem capped_detailed_execution_keygen_eval
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    ∃ topBase : TopIndex → Randomness,
      execution.1.publicKey.parameter = execution.1.secretKey.parameter ∧
      evalWithAnswerFn (Concrete.CacheReplay.answerFn execution.2)
        (Concrete.honestKeygen execution.1.secretKey.parameter execution.1.secretKey.chainStart
          execution.1.secretKey.topChainStart (fun key _ => pure (topBase key)) :
          OracleComp HashSpec _) =
        (execution.1.publicKey.root, execution.1.secretKey.topSigned) := by
  unfold detailedGameWithCache detailedGameCore at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, hkeygen, hrest⟩ := hmem
  have hkeyCacheLe : keyCache ≤ execution.2 :=
    xmssRom_cache_le _ keyCache execution hrest
  simp only [Concrete.scheme] at hkeygen
  unfold Concrete.precomputedKeygen at hkeygen
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hkeygen
  obtain ⟨⟨parameter, parameterCache⟩, _hparameter, hkeygen⟩ := hkeygen
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hkeygen
  obtain ⟨⟨secret, secretCache⟩, _hsecret, hkeygen⟩ := hkeygen
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hkeygen
  obtain ⟨⟨topSecret, topSecretCache⟩, _htopSecret, hkeygen⟩ := hkeygen
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hkeygen
  obtain ⟨⟨topBase, topBaseCache⟩, _htopBase, hkeygen⟩ := hkeygen
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hkeygen
  obtain ⟨⟨treeResult, rootCache⟩, hroot, hout⟩ := hkeygen
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
  cases hout
  unfold detailedGameAfterKeygen at hrest
  simp only at hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨⟨forgery, signingLog⟩, adversaryCache⟩, _hadversary, hverifyRest⟩ := hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, _hverify, hfinal⟩ := hverifyRest
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfinal
  cases hfinal
  let honest : OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))) :=
    Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key))
  have hroute :
      simulateQ romImpl (liftM honest.withQueryLog) = simulateQ randomOracle honest.withQueryLog := by
    simp only [romImpl]
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) honest.withQueryLog
  rw [hroute] at hroot
  have hroot' : (treeResult.1, keyCache) ∈ support
      ((simulateQ randomOracle honest).run topBaseCache) := by
    rw [← withQueryLog_cache_projection, support_map]
    exact ⟨(treeResult, keyCache), hroot, rfl⟩
  refine ⟨topBase, rfl, ?_⟩
  exact Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support honest topBaseCache
    keyCache finalCache treeResult.1 hroot' hkeyCacheLe

theorem capped_detailed_execution_key_components_consistent
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    execution.1.publicKey.parameter = execution.1.secretKey.parameter ∧
      execution.1.publicKey.root = Concrete.CacheReplay.topTreeNode execution.2
        execution.1.secretKey.parameter execution.1.secretKey.topChainStart treeHeight
        Concrete.rootNode := by
  obtain ⟨topBase, hparameter, heval⟩ :=
    capped_detailed_execution_keygen_eval adversary execution hmem
  rw [Concrete.CacheReplay.eval_honestKeygen] at heval
  exact ⟨hparameter, (congrArg Prod.fst heval).symm⟩

/-- The top signatures key generation computed decode, in the final cache, on their bottom roots. -/
theorem capped_detailed_execution_topSigned_consistent
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    ∀ key randomness encoding,
      execution.1.secretKey.topSigned key = some (randomness, encoding) →
        TargetSum.decodeDigest
          (Concrete.CacheView.topEncodingHash execution.2 execution.1.secretKey.parameter key
            (Concrete.bottomRoot execution.2 execution.1.secretKey key, randomness)) = some encoding := by
  intro key randomness encoding hsigned
  obtain ⟨topBase, -, heval⟩ :=
    capped_detailed_execution_keygen_eval adversary execution hmem
  rw [Concrete.CacheReplay.eval_honestKeygen] at heval
  have hkey := congrFun (congrArg Prod.snd heval) key
  simp only at hkey
  rw [hsigned] at hkey
  exact Concrete.CacheReplay.topSignFrom_decode_of_eval execution.2 _ key _ (topBase key)
    signingAttemptLimit 0 randomness encoding hkey

theorem capped_detailed_execution_key_consistent
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    execution.1.publicKey =
      Concrete.CacheReplay.publicKeyFromCache execution.2 execution.1.secretKey := by
  obtain ⟨hparameter, hroot⟩ :=
    capped_detailed_execution_key_components_consistent adversary execution hmem
  cases hpublicKey : execution.1.publicKey with
  | mk root parameter =>
      simp only [hpublicKey] at hparameter hroot ⊢
      subst parameter
      exact Concrete.CacheReplay.publicKey_eq_publicKeyFromCache execution.2
        execution.1.secretKey root hroot

theorem capped_detailed_execution_consistent_of_signing
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary))
    (hsigning : ∀ request signature,
      SigningTranscript.Returned execution.1.signingLog request signature →
      ∃ encoding,
        TargetSum.decodeDigest
          (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
            request.leafIndex (request.message, signature.randomness)) = some encoding ∧
        signature = Concrete.CacheReplay.signWithEncoding execution.2 execution.1.secretKey
          request.leafIndex signature.randomness encoding) :
    ConcreteOutcomeConsistent execution.2 execution.1 :=
  ⟨capped_detailed_execution_key_consistent adversary execution hmem,
    capped_detailed_execution_verification_consistent adversary execution hmem, hsigning,
    capped_detailed_execution_topSigned_consistent adversary execution hmem⟩

end XmssSecurity
end

end

-- XmssSecurity/Proof/GlobalBadEvent.lean
section

@[expose] public section

/-!
# Bad events without their coordinate

`GlobalBadEvent` forgets the chain, slot or level of a bottom `BadEvent` and adds one `top` case for
every top bad event. A consistent winning outcome has a global bad event
(`winning_outcome_has_globalBadEvent`, from `winning_outcome_has_badEvent`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-- The five cryptographic failure mechanisms of the bottom layer, without coordinate indices, and
any bad event of the top layer. -/
inductive GlobalBadEvent where
  | encoding
  | chain
  | suffixCollision
  | leaf
  | merkle
  | top

def GlobalOutcomeBadEventOccurs
    (cache : QueryCache HashSpec) (outcome : GameOutcome) :
    GlobalBadEvent → Prop
  | .encoding => OutcomeBadEventOccurs cache outcome .encoding
  | .chain => ∃ chain, OutcomeBadEventOccurs cache outcome (.chain chain)
  | .suffixCollision =>
      ∃ slot, OutcomeBadEventOccurs cache outcome (.suffixCollision slot)
  | .leaf => OutcomeBadEventOccurs cache outcome .leaf
  | .merkle => ∃ level, OutcomeBadEventOccurs cache outcome (.merkle level)
  | .top => ∃ event, OutcomeTopBadEventOccurs cache outcome event

def WinningGlobalBadEventOccurs
    (cache : QueryCache HashSpec) (outcome : GameOutcome)
    (event : GlobalBadEvent) : Prop :=
  outcome.won = true ∧ GlobalOutcomeBadEventOccurs cache outcome event

theorem outcomeBadEventOccurs_implies_global
    {cache : QueryCache HashSpec} {outcome : GameOutcome} {event : BadEvent}
    (hevent : OutcomeBadEventOccurs cache outcome event) :
    ∃ globalEvent, GlobalOutcomeBadEventOccurs cache outcome globalEvent := by
  cases event with
  | encoding => exact ⟨.encoding, hevent⟩
  | chain chain => exact ⟨.chain, chain, hevent⟩
  | suffixCollision slot => exact ⟨.suffixCollision, slot, hevent⟩
  | leaf => exact ⟨.leaf, hevent⟩
  | merkle level => exact ⟨.merkle, level, hevent⟩

theorem winning_outcome_has_globalBadEvent
    (cache : QueryCache HashSpec) (outcome : GameOutcome)
    (hconsistent : ConcreteOutcomeConsistent cache outcome)
    (hwin : outcome.won = true) :
    ∃ event, WinningGlobalBadEventOccurs cache outcome event := by
  obtain ⟨event, hbottom | htop⟩ := winning_outcome_has_badEvent cache outcome hconsistent hwin
  · obtain ⟨globalEvent, hglobal⟩ := outcomeBadEventOccurs_implies_global hbottom
    exact ⟨globalEvent, hwin, hglobal⟩
  · exact ⟨.top, hwin, event, htop⟩
end XmssSecurity
end

end

-- XmssSecurity/Proof/SigningCacheTrace.lean
section

@[expose] public section

/-!
# The signing oracle's trace with caches

A `SigningCacheTrace` records, for each signing request, the answer and the hash caches before and
after it; `signingCacheTraceUpdate` extends it on each query and projects to the signing log
(`signingCacheTraceUpdate_toSigningLog`, `SigningTranscript.returned_toSigningLog_iff`). Per entry,
the module names the encoding collisions the proof bounds: a signed digest equal to that of another
input at the same leaf index already cached (`SigningCacheEntry.PreexistingEncodingCollision`,
`SigningCacheEntry.FreshSigningEncodingCollision`, `SigningCacheEntry.CachedSelectionCollision`) or
to that of the forgery's input (`SigningCacheEntry.FreshForgedEncodingCollision`,
`SigningCacheEntry.PostSigningFreshForgedEncodingCollision`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

structure SigningCacheEntry where
  request : SignRequest
  signature : Option Signature
  initialCache : QueryCache HashSpec
  finalCache : QueryCache HashSpec

abbrev SigningCacheTrace := List SigningCacheEntry

def SigningCacheTrace.CachesLe
    (trace : SigningCacheTrace) (cache : QueryCache HashSpec) : Prop :=
  ∀ entry ∈ trace, entry.initialCache ≤ cache ∧ entry.finalCache ≤ cache

def SigningCacheTrace.toSigningLog (trace : SigningCacheTrace) : QueryLog SigningSpec :=
  trace.map fun entry => ⟨entry.request, entry.signature⟩

theorem SigningTranscript.returned_toSigningLog_iff
    (trace : SigningCacheTrace) (request : SignRequest) (signature : Signature) :
    SigningTranscript.Returned trace.toSigningLog request signature ↔
      ∃ entry ∈ trace,
        entry.request = request ∧ entry.signature = some signature := by
  constructor
  · rintro ⟨loggedEntry, hlogged, hrequest, hsignature⟩
    rw [SigningCacheTrace.toSigningLog, List.mem_map] at hlogged
    obtain ⟨entry, hentry, heq⟩ := hlogged
    subst loggedEntry
    exact ⟨entry, hentry, hrequest, hsignature⟩
  · rintro ⟨entry, hentry, hrequest, hsignature⟩
    refine ⟨⟨entry.request, entry.signature⟩, ?_, hrequest, hsignature⟩
    exact List.mem_map.mpr ⟨entry, hentry, rfl⟩

def SigningCacheEntry.PreexistingEncodingCollision
    (secretKey : SecretKey) (entry : SigningCacheEntry) : Prop :=
  ∃ signature signedOutput oldInput oldOutput,
    entry.signature = some signature ∧
    entry.finalCache
      (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
        (entry.request.message, signature.randomness)) = some signedOutput ∧
    entry.initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex oldInput) =
        some oldOutput ∧
    oldInput ≠ (entry.request.message, signature.randomness) ∧
    truncateHash signedOutput = truncateHash oldOutput

def SigningCacheEntry.FreshSigningEncodingCollision
    (secretKey : SecretKey) (entry : SigningCacheEntry) : Prop :=
  ∃ signature signedOutput oldInput oldOutput,
    entry.signature = some signature ∧
    entry.initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
        (entry.request.message, signature.randomness)) = none ∧
    entry.finalCache
      (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
        (entry.request.message, signature.randomness)) = some signedOutput ∧
    entry.initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex oldInput) =
        some oldOutput ∧
    oldInput ≠ (entry.request.message, signature.randomness) ∧
    truncateHash signedOutput = truncateHash oldOutput

/-- The signer selected an input that was already cached, and another input at the same leaf index has the same digest. -/
def SigningCacheEntry.CachedSelectionCollision
    (secretKey : SecretKey) (cache : QueryCache HashSpec) (entry : SigningCacheEntry) : Prop :=
  ∃ signature signedOutput otherInput otherOutput,
    entry.signature = some signature ∧
    entry.initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
        (entry.request.message, signature.randomness)) = some signedOutput ∧
    cache (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex otherInput) =
      some otherOutput ∧
    otherInput ≠ (entry.request.message, signature.randomness) ∧
    truncateHash signedOutput = truncateHash otherOutput

def SigningCacheEntry.FreshForgedEncodingCollision
    (secretKey : SecretKey) (forgery : Forgery)
    (finalCache : QueryCache HashSpec) (entry : SigningCacheEntry) : Prop :=
  ∃ signature signedOutput forgedOutput,
    entry.signature = some signature ∧
    entry.request.leafIndex = forgery.leafIndex ∧
    entry.initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter forgery.leafIndex
        (forgery.message, forgery.signature.randomness)) = none ∧
    entry.finalCache
      (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
        (entry.request.message, signature.randomness)) = some signedOutput ∧
    finalCache
      (Concrete.CacheView.encodingInput secretKey.parameter forgery.leafIndex
        (forgery.message, forgery.signature.randomness)) = some forgedOutput ∧
    Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
        (entry.request.message, signature.randomness) ≠
      Concrete.CacheView.encodingInput secretKey.parameter forgery.leafIndex
        (forgery.message, forgery.signature.randomness) ∧
    truncateHash signedOutput = truncateHash forgedOutput

def SigningCacheEntry.PostSigningFreshForgedEncodingCollision
    (secretKey : SecretKey) (forgery : Forgery)
    (finalCache : QueryCache HashSpec) (entry : SigningCacheEntry) : Prop :=
  entry.FreshForgedEncodingCollision secretKey forgery finalCache ∧
    entry.finalCache
      (Concrete.CacheView.encodingInput secretKey.parameter forgery.leafIndex
        (forgery.message, forgery.signature.randomness)) = none ∧
    ∃ signature, entry.signature = some signature ∧
      entry.initialCache
        (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
          (entry.request.message, signature.randomness)) = none

def SigningCacheEntry.SuccessfulEncodingCached
    (secretKey : SecretKey) (entry : SigningCacheEntry) : Prop :=
  ∀ signature, entry.signature = some signature →
    ∃ output, entry.finalCache
      (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
        (entry.request.message, signature.randomness)) = some output

def SigningCacheTrace.SuccessfulEncodingsCached
    (secretKey : SecretKey) (trace : SigningCacheTrace) : Prop :=
  ∀ entry ∈ trace, entry.SuccessfulEncodingCached secretKey

def signingLogFragment
    (input : (OracleWorld + SigningSpec).Domain)
    (output : (OracleWorld + SigningSpec).Range input) : QueryLog SigningSpec :=
  match input with
  | .inl _ => []
  | .inr request => [⟨request, output⟩]

def signingCacheTraceUpdate
    (input : (OracleWorld + SigningSpec).Domain)
    (initialCache : QueryCache HashSpec)
    (output : (OracleWorld + SigningSpec).Range input)
    (finalCache : QueryCache HashSpec)
    (trace : SigningCacheTrace) : SigningCacheTrace :=
  match input with
  | .inl _ => trace
  | .inr request =>
      trace ++ [SigningCacheEntry.mk request output initialCache finalCache]

def signingLogUpdate
    (input : (OracleWorld + SigningSpec).Domain)
    (_initialCache : QueryCache HashSpec)
    (output : (OracleWorld + SigningSpec).Range input)
    (_finalCache : QueryCache HashSpec)
    (log : QueryLog SigningSpec) : QueryLog SigningSpec :=
  log ++ signingLogFragment input output

theorem signingCacheTraceUpdate_toSigningLog
    (input : (OracleWorld + SigningSpec).Domain)
    (initialCache : QueryCache HashSpec)
    (output : (OracleWorld + SigningSpec).Range input)
    (finalCache : QueryCache HashSpec) (trace : SigningCacheTrace) :
    (signingCacheTraceUpdate input initialCache output finalCache trace).toSigningLog =
      signingLogUpdate input initialCache output finalCache trace.toSigningLog := by
  cases input <;> simp [signingCacheTraceUpdate, signingLogUpdate,
    signingLogFragment, SigningCacheTrace.toSigningLog]

theorem SigningCacheTrace.CachesLe.mono
    {trace : SigningCacheTrace} {initialCache finalCache : QueryCache HashSpec}
    (htrace : trace.CachesLe initialCache) (hle : initialCache ≤ finalCache) :
    trace.CachesLe finalCache := by
  intro entry hentry
  exact ⟨(htrace entry hentry).1.trans hle, (htrace entry hentry).2.trans hle⟩

theorem signingCacheTraceUpdate_cachesLe
    (input : (OracleWorld + SigningSpec).Domain)
    (initialCache : QueryCache HashSpec)
    (output : (OracleWorld + SigningSpec).Range input)
    (finalCache : QueryCache HashSpec) (trace : SigningCacheTrace)
    (htrace : trace.CachesLe initialCache) (hle : initialCache ≤ finalCache) :
    (signingCacheTraceUpdate input initialCache output finalCache trace).CachesLe
      finalCache := by
  cases input with
  | inl worldInput =>
      exact htrace.mono hle
  | inr request =>
      intro entry hentry
      rw [signingCacheTraceUpdate, List.mem_append] at hentry
      rcases hentry with hentry | hentry
      · exact (htrace entry hentry).imp (fun h => h.trans hle) (fun h => h.trans hle)
      · simp only [List.mem_singleton] at hentry
        subst entry
        exact ⟨hle, le_rfl⟩

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedUnloggedSource.lean
section

@[expose] public section

/-!
# The unlogged source game after key generation

`cappedSourceUnloggedMappedAdversaryImpl` forwards the adversary's oracle queries and answers its
signing requests with the scheme's signer, without a log; with the signing log appended it is
`forwardOracles + signingOracle` (`cappedSourceUnloggedMappedAdversaryImpl_withTraceAppend_eq`). So
`cappedSourceUnloggedDetailedGameAfterKeygen`, the adversary followed by verification, is the
detailed game after key generation projected to the forgery and the verdict
(`cappedDetailedGameAfterKeygen_unloggedProjection`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

noncomputable def cappedSourceUnloggedMappedAdversaryImpl
    (_publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec) (OracleComp OracleWorld) := by
  intro input
  cases input with
  | inl worldInput => exact liftM (OracleWorld.query worldInput)
  | inr request =>
      exact Concrete.scheme.sign secretKey request.leafIndex request.message

theorem cappedSourceUnloggedMappedAdversaryImpl_withTraceAppend_eq
    (publicKey : PublicKey) (secretKey : SecretKey) :
    (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey).withTraceAppend
        signingLogFragment =
      (forwardOracles + signingOracle Concrete.scheme secretKey) := by
  funext input
  cases input with
  | inl worldInput =>
      apply WriterT.ext
      simp [cappedSourceUnloggedMappedAdversaryImpl, signingLogFragment, forwardOracles]
      rfl
  | inr request =>
      simp [cappedSourceUnloggedMappedAdversaryImpl, signingLogFragment, signingOracle]

noncomputable def cappedSourceUnloggedDetailedGameAfterKeygen
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey) :
    OracleComp OracleWorld (Forgery × Bool) := do
  let forgery ← simulateQ
    (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey)
    (adversary.main publicKey)
  let verified ← Concrete.scheme.verify publicKey forgery.leafIndex forgery.message
    forgery.signature
  pure (forgery, verified)

theorem cappedDetailedGameAfterKeygen_unloggedProjection
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey) :
    (fun outcome : GameOutcome => (outcome.forgery, outcome.verified)) <$>
        detailedGameAfterKeygen Concrete.scheme adversary publicKey secretKey =
      cappedSourceUnloggedDetailedGameAfterKeygen adversary publicKey secretKey := by
  let loggedAdversary :=
    (simulateQ
      ((cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey).withTraceAppend
        signingLogFragment) (adversary.main publicKey)).run
  let unloggedAdversary := simulateQ
    (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey)
    (adversary.main publicKey)
  let finish : Forgery → OracleComp OracleWorld (Forgery × Bool) := fun forgery => do
    let verified ← Concrete.scheme.verify publicKey forgery.leafIndex forgery.message
      forgery.signature
    pure (forgery, verified)
  have hprojection : Prod.fst <$> loggedAdversary = unloggedAdversary :=
    QueryImpl.fst_map_run_withTraceAppend
      (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey)
      signingLogFragment (adversary.main publicKey)
  rw [detailedGameAfterKeygen, ←
    cappedSourceUnloggedMappedAdversaryImpl_withTraceAppend_eq]
  change (fun outcome : GameOutcome => (outcome.forgery, outcome.verified)) <$>
      (loggedAdversary >>= fun result => do
        let verified ← Concrete.scheme.verify publicKey result.1.leafIndex
          result.1.message result.1.signature
        pure ⟨publicKey, secretKey, result.1, result.2, verified⟩) = _
  simp only [map_bind, map_pure]
  unfold cappedSourceUnloggedDetailedGameAfterKeygen
  change (loggedAdversary >>= fun result => finish result.1) =
    unloggedAdversary >>= finish
  rw [← bind_map_left, hprojection]

end XmssSecurity
end

end

-- XmssSecurity/Proof/EncodingActionTrace.lean
section

@[expose] public section

/-!
# The encoding actions of a game run

An `EncodingActionTrace` is the list of actions the encoding monitor observes in a run: a fresh hash
query at an encoding input of some leaf index (`.query`), and a signing request whose encoding input
was fresh before it and cached after it (`.sign`, with that output). `encodingActionTraceUpdate`
appends one step's observation, and `appendVerificationEncodingObservation` the forgery's fresh
encoding query. `FreshSigningActionsRepresented`, `UnsignedEncodingEntriesRepresented` and
`PostSigningQueriesRepresented` state which cached encoding entries the trace records, and
`encodingActionTraceUpdate_signLeafIndices_sublist` keeps its signed leaf indices a sublist of the
signing trace's.
-/

open OracleComp OracleSpec

namespace XmssSecurity

abbrev EncodingActionTrace := List EncodingMonitor.ObservedAction

def SigningCacheTrace.leafIndices (trace : SigningCacheTrace) : List LeafIndex :=
  trace.map fun entry => entry.request.leafIndex

@[simp]
theorem SigningCacheTrace.leafIndices_append
    (left right : SigningCacheTrace) :
    (left ++ right).leafIndices = left.leafIndices ++ right.leafIndices := by
  simp [SigningCacheTrace.leafIndices]

def FreshSigningActionsRepresented
    (secretKey : SecretKey) (signingTrace : SigningCacheTrace)
    (actions : EncodingActionTrace) : Prop :=
  ∀ entry ∈ signingTrace, ∀ signature, entry.signature = some signature →
    entry.initialCache
        (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
          (entry.request.message, signature.randomness)) = none →
    ∃ output before after,
      entry.finalCache
          (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
            (entry.request.message, signature.randomness)) = some output ∧
      actions = before ++ [.sign entry.request.leafIndex output] ++ after

def UnsignedEncodingEntriesRepresented
    (parameter : PublicParameter)
    (baseCache currentCache : QueryCache HashSpec)
    (signingTrace : SigningCacheTrace) (actions : EncodingActionTrace) : Prop :=
  ∀ leafIndex, leafIndex ∉ signingTrace.leafIndices → ∀ input output,
    encodingInputLeafIndex? parameter input = some leafIndex →
    baseCache input = none → currentCache input = some output →
    ∃ before after,
      actions = before ++ [.query leafIndex output] ++ after

def PostSigningQueriesRepresented
    (secretKey : SecretKey) (signingTrace : SigningCacheTrace)
    (currentCache : QueryCache HashSpec) (actions : EncodingActionTrace) : Prop :=
  signingTrace.leafIndices.Nodup →
    ∀ entry ∈ signingTrace, ∀ signature signedOutput targetInput targetOutput,
      entry.signature = some signature →
      entry.initialCache
          (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
            (entry.request.message, signature.randomness)) = none →
      entry.finalCache
          (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
            (entry.request.message, signature.randomness)) = some signedOutput →
      encodingInputLeafIndex? secretKey.parameter targetInput = some entry.request.leafIndex →
      entry.finalCache targetInput = none → currentCache targetInput = some targetOutput →
      ∃ before middle after,
        actions = before ++ [.sign entry.request.leafIndex signedOutput] ++ middle ++
          [.query entry.request.leafIndex targetOutput] ++ after

theorem UnsignedEncodingEntriesRepresented.refl
    (parameter : PublicParameter) (cache : QueryCache HashSpec) :
    UnsignedEncodingEntriesRepresented parameter cache cache [] [] := by
  intro leafIndex _ input output _ hfresh hcached
  rw [hfresh] at hcached
  cases hcached

theorem FreshSigningActionsRepresented.append_actions
    {secretKey : SecretKey} {signingTrace : SigningCacheTrace}
    {actions : EncodingActionTrace}
    (hrepresented : FreshSigningActionsRepresented secretKey signingTrace actions)
    (suffix : EncodingActionTrace) :
    FreshSigningActionsRepresented secretKey signingTrace (actions ++ suffix) := by
  intro entry hentry signature hsignature hfresh
  obtain ⟨output, before, after, houtput, hactions⟩ :=
    hrepresented entry hentry signature hsignature hfresh
  refine ⟨output, before, after ++ suffix, houtput, ?_⟩
  rw [hactions]
  simp [List.append_assoc]

noncomputable def encodingObservation?
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : QueryCache HashSpec × SigningCacheTrace)
    (output : (OracleWorld + SigningSpec).Range input)
    (finalState : QueryCache HashSpec × SigningCacheTrace) :
    Option EncodingMonitor.ObservedAction := by
  classical
  cases input with
  | inl worldInput =>
      cases worldInput with
      | inl uniformInput => exact none
      | inr hashInput =>
          exact if initialState.1 hashInput = none then
            match encodingInputLeafIndex? secretKey.parameter hashInput with
            | none => none
            | some leafIndex => some (.query leafIndex output)
          else
            none
  | inr request =>
      exact match output with
      | none => none
      | some signature =>
          let input := Concrete.CacheView.encodingInput secretKey.parameter request.leafIndex
            (request.message, signature.randomness)
          if initialState.1 input = none then
            match finalState.1 input with
            | none => none
            | some hashOutput => some (.sign request.leafIndex hashOutput)
          else
            none

noncomputable def encodingActionTraceUpdate
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : QueryCache HashSpec × SigningCacheTrace)
    (output : (OracleWorld + SigningSpec).Range input)
    (finalState : QueryCache HashSpec × SigningCacheTrace)
    (trace : EncodingActionTrace) : EncodingActionTrace :=
  match encodingObservation? secretKey input initialState output finalState with
  | none => trace
  | some observation => trace ++ [observation]

theorem encodingActionTraceUpdate_eq_or_append
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : QueryCache HashSpec × SigningCacheTrace)
    (output : (OracleWorld + SigningSpec).Range input)
    (finalState : QueryCache HashSpec × SigningCacheTrace)
    (trace : EncodingActionTrace) :
    encodingActionTraceUpdate secretKey input initialState output finalState trace = trace ∨
      ∃ observation,
        encodingActionTraceUpdate secretKey input initialState output finalState trace =
          trace ++ [observation] := by
  unfold encodingActionTraceUpdate
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

theorem encodingActionTraceUpdate_signLeafIndices_sublist
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : QueryCache HashSpec × SigningCacheTrace)
    (output : (OracleWorld + SigningSpec).Range input)
    (finalState : QueryCache HashSpec × SigningCacheTrace)
    (trace : EncodingActionTrace)
    (hfinalTrace : finalState.2 = signingCacheTraceUpdate input initialState.1 output
      finalState.1 initialState.2)
    (hsublist : List.Sublist (EncodingMonitor.observedSignLeafIndices trace)
      initialState.2.leafIndices) :
    List.Sublist (EncodingMonitor.observedSignLeafIndices
        (encodingActionTraceUpdate secretKey input initialState output finalState trace))
      finalState.2.leafIndices := by
  classical
  cases input with
  | inl worldInput =>
      rw [hfinalTrace]
      cases worldInput with
      | inl uniformInput =>
          simpa [encodingActionTraceUpdate, encodingObservation?,
            signingCacheTraceUpdate, SigningCacheTrace.leafIndices] using hsublist
      | inr hashInput =>
          by_cases hfresh : initialState.1 hashInput = none
          · cases hleafIndex : encodingInputLeafIndex? secretKey.parameter hashInput with
            | none =>
                simpa [encodingActionTraceUpdate, encodingObservation?, hfresh, hleafIndex,
                  signingCacheTraceUpdate, SigningCacheTrace.leafIndices] using hsublist
            | some leafIndex =>
                simpa [encodingActionTraceUpdate, encodingObservation?, hfresh, hleafIndex,
                  signingCacheTraceUpdate, SigningCacheTrace.leafIndices,
                  EncodingMonitor.observedSignLeafIndices] using hsublist
          · simpa [encodingActionTraceUpdate, encodingObservation?, hfresh,
              signingCacheTraceUpdate, SigningCacheTrace.leafIndices] using hsublist
  | inr request =>
      rw [hfinalTrace]
      cases output with
      | none =>
          have hbase := hsublist.trans
            (List.sublist_append_left initialState.2.leafIndices [request.leafIndex])
          simpa [encodingActionTraceUpdate, encodingObservation?,
            signingCacheTraceUpdate, SigningCacheTrace.leafIndices] using hbase
      | some signature =>
          let signedInput := Concrete.CacheView.encodingInput secretKey.parameter
            request.leafIndex (request.message, signature.randomness)
          by_cases hfresh : initialState.1 signedInput = none
          · cases houtput : finalState.1 signedInput with
            | none =>
                have hbase := hsublist.trans
                  (List.sublist_append_left initialState.2.leafIndices [request.leafIndex])
                simpa [encodingActionTraceUpdate, encodingObservation?, signedInput,
                  hfresh, houtput, signingCacheTraceUpdate,
                  SigningCacheTrace.leafIndices] using hbase
            | some hashOutput =>
                have happend : List.Sublist
                    (EncodingMonitor.observedSignLeafIndices trace ++ [request.leafIndex])
                      (initialState.2.leafIndices ++ [request.leafIndex]) :=
                  hsublist.append (List.Sublist.refl [request.leafIndex])
                simpa [encodingActionTraceUpdate, encodingObservation?, signedInput,
                  hfresh, houtput, signingCacheTraceUpdate, SigningCacheTrace.leafIndices,
                  EncodingMonitor.observedSignLeafIndices] using happend
          · have hbase := hsublist.trans
                (List.sublist_append_left initialState.2.leafIndices [request.leafIndex])
            simpa [encodingActionTraceUpdate, encodingObservation?, signedInput,
              hfresh, signingCacheTraceUpdate, SigningCacheTrace.leafIndices] using hbase

def appendVerificationEncodingObservation
    (secretKey : SecretKey) (forgery : Forgery)
    (initialCache finalCache : QueryCache HashSpec)
    (trace : EncodingActionTrace) : EncodingActionTrace :=
  let input := Concrete.CacheView.encodingInput secretKey.parameter forgery.leafIndex
    (forgery.message, forgery.signature.randomness)
  if initialCache input = none then
    match finalCache input with
    | none => trace
    | some output => trace ++ [.query forgery.leafIndex output]
  else
    trace

end XmssSecurity
end

end

-- XmssSecurity/Proof/FirstLaneEagerSimulation.lean
section

@[expose] public section

/-!
# The first-lane oracle, simulated eagerly

`eagerTraceImpl` answers the first-lane oracle `World` with fresh uniform hash outputs for encoding
queries and signing attempts and with a presampled table for reveals, and logs each encoding and
chain action as an `ActionTrace`. A trace's hazards are its encoding queries and probes
(`hazardCount`), at most a computation's bound on `IsHazardQuery`
(`simulate_eagerTrace_support_hazardCount_le`). `eagerExperiment` samples the table and runs the
simulation; it hits (`ExperimentHit`, `CombinedHit`) when the capped encoding monitor hits on the
trace's encoding actions or the reveal-probe monitor on its chain actions.
-/

open OracleComp OracleSpec

namespace XmssSecurity.FirstLaneOracleSimulation

variable {Index : Type} [Fintype Index] [DecidableEq Index]

inductive ObservedAction (Index : Type) where
  | encoding (action : EncodingMonitor.ObservedAction)
  | chain (action : RevealProbeOracleSimulation.ObservedAction Index)

abbrev ActionTrace (Index : Type) := List (ObservedAction Index)

def ActionTrace.encodingActions : ActionTrace Index → EncodingActionTrace :=
  List.filterMap fun action =>
    match action with
    | .encoding observed => some observed
    | .chain _ => none

def ActionTrace.chainActions : ActionTrace Index →
    RevealProbeOracleSimulation.ActionTrace Index :=
  List.filterMap fun action =>
    match action with
    | .encoding _ => none
    | .chain observed => some observed

def hazardCount : ActionTrace Index → Nat
  | [] => 0
  | .encoding (.query _ _) :: rest => (hazardCount rest).succ
  | .encoding (.sign _ _) :: rest => hazardCount rest
  | .chain (.probe _ _) :: rest => (hazardCount rest).succ
  | .chain (.reveal _ _) :: rest => hazardCount rest

omit [Fintype Index] [DecidableEq Index] in
@[simp]
theorem ActionTrace.encodingActions_append
    (left right : ActionTrace Index) :
    (left ++ right).encodingActions =
      left.encodingActions ++ right.encodingActions := by
  simp [ActionTrace.encodingActions]

omit [Fintype Index] [DecidableEq Index] in
@[simp]
theorem ActionTrace.chainActions_append
    (left right : ActionTrace Index) :
    (left ++ right).chainActions =
      left.chainActions ++ right.chainActions := by
  simp [ActionTrace.chainActions]

omit [Fintype Index] [DecidableEq Index] in
@[simp]
theorem hazardCount_append (left right : ActionTrace Index) :
    hazardCount (left ++ right) = hazardCount left + hazardCount right := by
  induction left with
  | nil => simp [hazardCount]
  | cons action left ih =>
      cases action with
      | encoding action =>
          cases action <;>
            simp [hazardCount, ih, Nat.add_comm,
              Nat.add_left_comm]
      | chain action =>
          cases action <;>
            simp [hazardCount, ih, Nat.add_comm,
              Nat.add_left_comm]

noncomputable def eagerImpl (table : Index → Digest) :
    QueryImpl (World Index) ProbComp := fun input =>
  match input with
  | .uniform n => liftM (unifSpec.query n)
  | .encodingQuery _ => uniformHashOutput
  | .encodingSignAttempt _ => uniformHashOutput
  | .probe _ _ => pure ()
  | .reveal index => pure (table index)

def traceFragment
    (input : (World Index).Domain) (output : (World Index).Range input) :
    ActionTrace Index :=
  match input with
  | .uniform _ => []
  | .encodingQuery leafIndex => [.encoding (.query leafIndex output)]
  | .encodingSignAttempt leafIndex => [.encoding (.sign leafIndex output)]
  | .probe index target => [.chain (.probe index target)]
  | .reveal index => [.chain (.reveal index output)]

noncomputable def eagerTraceImpl (table : Index → Digest) :
    QueryImpl (World Index) (WriterT (ActionTrace Index) ProbComp) :=
  (eagerImpl table).withTraceAppend traceFragment

omit [Fintype Index] [DecidableEq Index] in
theorem simulate_eagerTrace_liftProbComp {α : Type _}
    (table : Index → Digest) (computation : ProbComp α) :
    (simulateQ (eagerTraceImpl table)
      (liftProbComp (Index := Index) computation)).run =
        (fun result => (result, ([] : ActionTrace Index))) <$> computation := by
  unfold liftProbComp
  rw [← QueryImpl.simulateQ_compose]
  have himpl : eagerTraceImpl table ∘ₛ uniformForwardImpl =
      (QueryImpl.id' unifSpec).withTraceAppend (fun _ _ => ([] : ActionTrace Index)) := by
    funext n
    simp [eagerTraceImpl, uniformForwardImpl, uniformQuery, QueryImpl.apply_compose, eagerImpl,
      traceFragment]
  rw [himpl]
  simpa using QueryImpl.run_simulateQ_withTraceAppend_const_empty
    (Log := ActionTrace Index) (QueryImpl.id' unifSpec) computation

omit [Fintype Index] [DecidableEq Index] in
theorem simulate_eagerTrace_support_hazardCount_le {α : Type _}
    (table : Index → Digest) (computation : OracleComp (World Index) α)
    (fuel : Nat)
    (hbound : computation.IsQueryBoundP IsHazardQuery fuel)
    (result : α × ActionTrace Index)
    (hresult : result ∈ support
      ((simulateQ (eagerTraceImpl table) computation).run)) :
    hazardCount result.2 ≤ fuel := by
  induction computation using OracleComp.inductionOn generalizing fuel result with
  | pure value =>
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      simp [hazardCount]
  | query_bind input next ih =>
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hbound
      rw [simulateQ_query_bind, WriterT.run_bind', mem_support_bind_iff]
        at hresult
      obtain ⟨head, hhead, htail⟩ := hresult
      cases input with
      | uniform n =>
          simp [eagerTraceImpl, eagerImpl, traceFragment,
            WriterT.run_tell] at hhead
          obtain ⟨output, rfl⟩ := hhead
          rw [support_map] at htail
          obtain ⟨tail, htail, rfl⟩ := htail
          exact ih output fuel
            (by simpa [IsHazardQuery] using hbound.2 output) tail htail
      | encodingQuery leafIndex =>
          cases fuel with
          | zero => simp [IsHazardQuery] at hbound
          | succ remaining =>
              simp [eagerTraceImpl, eagerImpl, traceFragment,
                WriterT.run_tell] at hhead
              obtain ⟨output, _houtput, rfl⟩ := hhead
              rw [support_map] at htail
              obtain ⟨tail, htail, rfl⟩ := htail
              have htailCount := ih output remaining
                (by simpa [IsHazardQuery] using hbound.2 output) tail htail
              simpa [Prod.map, hazardCount] using Nat.succ_le_succ htailCount
      | encodingSignAttempt leafIndex =>
          simp [eagerTraceImpl, eagerImpl, traceFragment,
            WriterT.run_tell] at hhead
          obtain ⟨output, _houtput, rfl⟩ := hhead
          rw [support_map] at htail
          obtain ⟨tail, htail, rfl⟩ := htail
          exact ih output fuel
            (by simpa [IsHazardQuery] using hbound.2 output) tail htail
      | probe index target =>
          cases fuel with
          | zero => simp [IsHazardQuery] at hbound
          | succ remaining =>
              simp [eagerTraceImpl, eagerImpl, traceFragment,
                WriterT.run_tell] at hhead
              subst head
              rw [support_map] at htail
              obtain ⟨tail, htail, rfl⟩ := htail
              have htailCount := ih () remaining
                (by simpa [IsHazardQuery] using hbound.2 ()) tail htail
              simpa [Prod.map, hazardCount] using Nat.succ_le_succ htailCount
      | reveal index =>
          simp [eagerTraceImpl, eagerImpl, traceFragment,
            WriterT.run_tell] at hhead
          subst head
          rw [support_map] at htail
          obtain ⟨tail, htail, rfl⟩ := htail
          exact ih (table index) fuel
            (by simpa [IsHazardQuery] using hbound.2 (table index)) tail htail

def CombinedHit
    (table : Index → Digest) (trace : ActionTrace Index) : Prop :=
  CappedEncodingMonitor.runObserved EncodingMonitor.State.empty
      trace.encodingActions = true ∨
    RevealProbeOracleSimulation.runObserved table
      AdaptiveRevealMonitor.State.empty trace.chainActions = true

noncomputable def eagerExperiment {α : Type _}
    (computation : OracleComp (World Index) α) :
    ProbComp ((Index → Digest) × (α × ActionTrace Index)) := do
  let table ← RevealProbeOracleSimulation.eagerTableSample
  let result ← (simulateQ (eagerTraceImpl table) computation).run
  pure (table, result)

def ExperimentHit {α : Type _}
    (result : (Index → Digest) × (α × ActionTrace Index)) : Prop :=
  CombinedHit result.1 result.2.2

end XmssSecurity.FirstLaneOracleSimulation
end

end

-- XmssSecurity/Proof/EagerTraceInvariant.lean
section

@[expose] public section

/-!
# Invariants of the eager first-lane trace

`simulateQ_eagerTrace_support_invariant` lifts an invariant relating a start state, an action trace
and an end state from single queries to whole computations simulated through `eagerTraceImpl`, given
that it holds on the empty trace and composes along appended traces. `CacheGrowthRepresented` is
such an invariant: the cache grows, and every target input it gains appears in the trace as an
observed action.
-/

open OracleComp OracleSpec

namespace XmssSecurity

def CacheGrowthRepresented {Key : Type _} {Action : Type _}
    (target : Key → HashInput) (observe : Key → HashOutput → Action)
    (initial final : QueryCache HashSpec) (trace : List Action) : Prop :=
  initial ≤ final ∧
    ∀ key output, initial (target key) = none →
      final (target key) = some output → observe key output ∈ trace

theorem CacheGrowthRepresented.refl {Key : Type _} {Action : Type _}
    (target : Key → HashInput) (observe : Key → HashOutput → Action)
    (cache : QueryCache HashSpec) :
    CacheGrowthRepresented target observe cache cache [] := by
  constructor
  · exact le_rfl
  · intro key output hfresh hfinal
    rw [hfresh] at hfinal
    contradiction

theorem CacheGrowthRepresented.cacheQuery {Key : Type _} {Action : Type _}
    {target : Key → HashInput} {observe : Key → HashOutput → Action}
    (cache : QueryCache HashSpec) (key : Key) (output : HashOutput)
    (hfresh : cache (target key) = none)
    (hobserve : ∀ candidate,
      target candidate = target key →
        observe candidate output = observe key output) :
    CacheGrowthRepresented target observe cache
      (cache.cacheQuery (target key) output) [observe key output] := by
  constructor
  · exact QueryCache.le_cacheQuery cache hfresh
  · intro candidate targetOutput hcandidate hfinal
    by_cases heq : target candidate = target key
    · rw [heq, QueryCache.cacheQuery_self] at hfinal
      have : output = targetOutput := Option.some.inj hfinal
      subst targetOutput
      simp [hobserve candidate heq]
    · rw [QueryCache.cacheQuery_of_ne _ _ heq, hcandidate] at hfinal
      contradiction

theorem CacheGrowthRepresented.trans {Key : Type _} {Action : Type _}
    {target : Key → HashInput} {observe : Key → HashOutput → Action}
    {initial middle final : QueryCache HashSpec} {head tail : List Action}
    (hhead : CacheGrowthRepresented target observe initial middle head)
    (htail : CacheGrowthRepresented target observe middle final tail) :
    CacheGrowthRepresented target observe initial final (head ++ tail) := by
  constructor
  · exact hhead.1.trans htail.1
  · intro key output hfresh hfinal
    cases hmiddle : middle (target key) with
    | none => exact List.mem_append_right head (htail.2 key output hmiddle hfinal)
    | some middleOutput =>
        have hmiddleFinal : final (target key) = some middleOutput :=
          htail.1 hmiddle
        have : middleOutput = output :=
          Option.some.inj (hmiddleFinal.symm.trans hfinal)
        subst middleOutput
        exact List.mem_append_left tail (hhead.2 key output hfresh hmiddle)

theorem simulateQ_eagerTrace_support_invariant {ι : Type _} {Index : Type _} {α : Type _}
    {spec : OracleSpec ι} {State : Type}
    [Fintype Index] [DecidableEq Index]
    (table : Index → Digest)
    (impl : QueryImpl spec
      (StateT State (OracleComp (FirstLaneOracleSimulation.World Index))))
    (Invariant : State →
      FirstLaneOracleSimulation.ActionTrace Index → State → Prop)
    (empty : ∀ state, Invariant state [] state)
    (append : ∀ initial middle final headTrace tailTrace,
      Invariant initial headTrace middle →
      Invariant middle tailTrace final →
      Invariant initial (headTrace ++ tailTrace) final)
    (step : ∀ (input : spec.Domain) (state : State)
      (result : (spec.Range input × State) ×
        FirstLaneOracleSimulation.ActionTrace Index),
      result ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          ((impl input).run state)).run) →
      Invariant state result.2 result.1.2)
    (computation : OracleComp spec α) (initialState : State)
    (result : (α × State) ×
      FirstLaneOracleSimulation.ActionTrace Index)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ impl computation).run initialState)).run)) :
    Invariant initialState result.2 result.1.2 := by
  induction computation using OracleComp.inductionOn generalizing
      initialState result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure',
        support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact empty initialState
  | query_bind input next ih =>
      rw [simulateQ_bind, StateT.run_bind, simulateQ_bind,
        WriterT.run_bind', mem_support_bind_iff] at hresult
      obtain ⟨⟨⟨output, middleState⟩, headTrace⟩, hhead,
        hrestMapped⟩ := hresult
      rw [support_map] at hrestMapped
      obtain ⟨suffixResult, hsuffix, heq⟩ := hrestMapped
      rw [simulateQ_spec_query] at hhead
      have hfirst := step input initialState
        ((output, middleState), headTrace) hhead
      have hrest := ih output middleState suffixResult hsuffix
      have hcomposed := append initialState middleState suffixResult.1.2
        headTrace suffixResult.2 hfirst hrest
      simpa using Eq.mp (congrArg (fun candidate =>
        Invariant initialState candidate.2 candidate.1.2) heq) hcomposed

end XmssSecurity
end

end

-- XmssSecurity/Proof/FirstLaneEagerBound.lean
section

@[expose] public section

/-!
# The first lane's eager experiment hits with probability at most `fuel / 2^digestBits`

For a computation with at most `fuel` hazard queries, the probability that the eager experiment's
trace makes the combined monitor hit equals that of `structuralExperiment`, which runs both monitors
query by query while sampling, the unrevealed table values left for the end
(`combinedHit_probability_eq_structuralExperiment`). A potential argument bounds the latter:
`potential` charges the remaining fuel and the reveal-probe monitor's pending probes at
`2^-digestBits` each, plus the capped encoding monitor's pending risk, and the experiment hits from
any valid state with probability at most its potential (`structuralExperiment_true_probability_le`).
From the empty monitors the bound is `fuel / 2^digestBits`
(`structuralExperiment_empty_true_probability_le`), which `CappedExactFirstLaneBound` uses.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.FirstLaneOracleSimulation

variable {Index : Type} [Fintype Index] [DecidableEq Index]

omit [Fintype Index] [DecidableEq Index] in
@[simp] theorem eagerTraceImpl_run
    (table : Index → Digest) (input : (World Index).Domain) :
    (eagerTraceImpl table input).run =
      (fun output => (output, traceFragment input output)) <$>
        eagerImpl table input := by
  simp [eagerTraceImpl]

omit [Fintype Index] [DecidableEq Index] in
theorem eagerTrace_query_bind_run {α : Type _}
    (table : Index → Digest) (input : (World Index).Domain)
    (next : (World Index).Range input → OracleComp (World Index) α) :
    (simulateQ (eagerTraceImpl table)
      ((liftM (OracleSpec.query input) :
        OracleComp (World Index) ((World Index).Range input)) >>= next)).run = (do
      let output ← eagerImpl table input
      let tail ← (simulateQ (eagerTraceImpl table) (next output)).run
      pure (tail.1, traceFragment input output ++ tail.2)) := by
  rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind']
  simp only [eagerTraceImpl_run]
  simp [map_eq_bind_pure_comp, bind_assoc]
  apply bind_congr
  intro output
  apply bind_congr
  intro tail
  rfl

inductive EncodingRequest where
  | query (leafIndex : LeafIndex)
  | sign (leafIndex : LeafIndex)

def EncodingRequest.observed
    (request : EncodingRequest) (output : HashOutput) :
    EncodingMonitor.ObservedAction :=
  match request with
  | .query leafIndex => .query leafIndex output
  | .sign leafIndex => .sign leafIndex output

def EncodingRequest.cost : EncodingRequest → Nat
  | .query _ => 1
  | .sign _ => 0

noncomputable def applyEncodingRequest
    (request : EncodingRequest)
    (resume : HashOutput → Option EncodingMonitor.State → ProbComp Bool) :
    Option EncodingMonitor.State → ProbComp Bool
  | none => uniformHashOutput >>= fun output => resume output none
  | some state => uniformHashOutput >>= fun output =>
      match CappedEncodingMonitor.State.applyObserved state
        (request.observed output) with
      | none => resume output none
      | some (nextState, hit) =>
          if hit then pure true else resume output (some nextState)

theorem evalDist_sample_applyEncodingRequest {β : Type _}
    (sample : ProbComp β)
    (request : EncodingRequest)
    (resume : β → HashOutput → Option EncodingMonitor.State → ProbComp Bool)
    (state : Option EncodingMonitor.State) :
    (sample >>= fun seed =>
      applyEncodingRequest request (resume seed) state) =ᵈ
      (applyEncodingRequest request
        (fun output nextState => sample >>= fun seed =>
          resume seed output nextState) state) := by
  cases state with
  | none =>
      unfold applyEncodingRequest
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  | some state =>
      unfold applyEncodingRequest
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      apply EvalDistEq.bind_right
      intro output
      cases happly : CappedEncodingMonitor.State.applyObserved state
        (request.observed output) with
      | none => rfl
      | some result =>
          rcases result with ⟨nextState, hit⟩
          cases hit with
          | false => rfl
          | true =>
              exact OracleComp.EvalDistEq.bind_const sample (pure true)

noncomputable def runEagerQuery
    (table : Index → Digest)
    (encodingState : Option EncodingMonitor.State)
    (chainState : AdaptiveRevealMonitor.State Index)
    (fuel : Nat) (input : Query Index)
    (resume : (World Index).Range input → Option EncodingMonitor.State →
      AdaptiveRevealMonitor.State Index → Nat → ProbComp Bool) :
    ProbComp Bool :=
  match input with
  | .uniform n => do
      let output ← (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
      resume output encodingState chainState fuel
  | .encodingQuery leafIndex =>
      match fuel with
      | 0 => pure (RevealProbeOracleSimulation.tableHits chainState table)
      | remaining + 1 =>
          applyEncodingRequest (.query leafIndex)
            (fun output nextState =>
              resume output nextState chainState remaining)
            encodingState
  | .encodingSignAttempt leafIndex =>
      applyEncodingRequest (.sign leafIndex)
        (fun output nextState => resume output nextState chainState fuel)
        encodingState
  | .probe index target =>
      match fuel with
      | 0 => pure (RevealProbeOracleSimulation.tableHits chainState table)
      | remaining + 1 =>
          match chainState.revealed index with
          | some _ => resume () encodingState chainState remaining
          | none => resume () encodingState
              (chainState.addPending index target) remaining
  | .reveal index =>
      match chainState.revealed index with
      | some _ => resume (table index) encodingState chainState fuel
      | none =>
          let value := table index
          if value ∈ chainState.pending index then pure true
          else resume value encodingState (chainState.install index value) fuel

noncomputable def encodingPendingRisk : Option EncodingMonitor.State → ENNReal
  | none => 0
  | some state => CappedEncodingMonitor.State.pendingRisk state

noncomputable def potential
    (fuel : Nat) (encodingState : Option EncodingMonitor.State)
    (chainState : AdaptiveRevealMonitor.State Index) : ENNReal :=
  ((fuel + chainState.pendingCount : Nat) : ENNReal) *
      ((2 ^ digestBits : Nat) : ENNReal)⁻¹ +
    encodingPendingRisk encodingState

theorem applyEncodingRequest_true_probability_le
    (request : EncodingRequest)
    (resume : HashOutput → Option EncodingMonitor.State → ProbComp Bool)
    (state : Option EncodingMonitor.State) (fuel : Nat)
    (hresume : ∀ output nextState,
      Pr{let x ← resume output nextState}[x = true] ≤
        (fuel : ENNReal) * ((2 ^ digestBits : Nat) : ENNReal)⁻¹ +
          encodingPendingRisk nextState) :
    Pr{let x ← applyEncodingRequest request resume state}[x = true] ≤
      ((fuel + request.cost : Nat) : ENNReal) *
          ((2 ^ digestBits : Nat) : ENNReal)⁻¹ +
        encodingPendingRisk state := by
  cases request with
  | query leafIndex =>
      cases state with
      | none =>
          unfold applyEncodingRequest EncodingRequest.cost encodingPendingRisk
          refine (prEvent_bind_le_of_forall_le_of_support _ _ _ fun output _ =>
            hresume output none).trans ?_
          simp only [encodingPendingRisk, add_zero]
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          exact le_add_right le_rfl
      | some state =>
          let activeResume := fun output nextState =>
            resume output (some nextState)
          have hdirect :
              applyEncodingRequest (.query leafIndex) resume (some state) =
                CappedEncodingMonitor.applyHashOutputQueryMonitor leafIndex
                  activeResume state := by
            rw [CappedEncodingMonitor.applyHashOutputQueryMonitor_eq_observed]
            unfold applyEncodingRequest EncodingRequest.observed activeResume
            apply bind_congr
            intro output
            cases hsigned : state.signed leafIndex with
            | none =>
                by_cases hvalid :
                    TargetSum.ValidDigest (truncateHash output) <;>
                  simp [CappedEncodingMonitor.State.applyObserved, hsigned,
                    hvalid]
            | some target =>
                simp [CappedEncodingMonitor.State.applyObserved, hsigned]
          have hdist :
              (applyEncodingRequest (.query leafIndex) resume (some state)) =ᵈ
                (CappedEncodingMonitor.applyProgrammedQueryMonitor leafIndex
                  activeResume state) := by
            rw [hdirect]
            exact
              CappedEncodingMonitor.applyProgrammedQueryMonitor_evalDist_eq
                leafIndex activeResume state |>.symm
          refine (hdist.prEvent_eq (· = true)).le.trans ?_
          simpa [EncodingRequest.cost, encodingPendingRisk, Nat.cast_add,
            HiddenValue.card_digest] using
            CappedEncodingMonitor.applyProgrammedQueryMonitor_true_probability_le
              leafIndex activeResume state fuel fun output nextState => by
                simpa [activeResume, encodingPendingRisk,
                  HiddenValue.card_digest] using
                  hresume output (some nextState)
  | sign leafIndex =>
      cases state with
      | none =>
          unfold applyEncodingRequest EncodingRequest.cost encodingPendingRisk
          exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun output _ =>
            hresume output none
      | some state =>
          cases hsigned : state.signed leafIndex with
          | none =>
              let activeResume := fun output nextState =>
                resume output (some nextState)
              have hdirect :
                  applyEncodingRequest (.sign leafIndex) resume (some state) =
                    CappedEncodingMonitor.applyHashOutputSignAttemptMonitor leafIndex
                      activeResume state := by
                rw [CappedEncodingMonitor.applyHashOutputSignAttemptMonitor_eq_observed]
                unfold applyEncodingRequest EncodingRequest.observed activeResume
                apply bind_congr
                intro output
                by_cases hvalid :
                    TargetSum.ValidDigest (truncateHash output) <;>
                  simp [CappedEncodingMonitor.State.applyObserved, hsigned,
                    hvalid]
              have hdist :
                  (applyEncodingRequest (.sign leafIndex) resume (some state)) =ᵈ
                    (CappedEncodingMonitor.applyProgrammedSignAttemptMonitor
                        leafIndex activeResume state) := by
                rw [hdirect]
                exact
                  CappedEncodingMonitor.applyProgrammedSignAttemptMonitor_evalDist_eq
                    leafIndex activeResume state |>.symm
              refine (hdist.prEvent_eq (· = true)).le.trans ?_
              simpa [EncodingRequest.cost, encodingPendingRisk,
                HiddenValue.card_digest] using
                CappedEncodingMonitor.applyProgrammedSignAttemptMonitor_true_probability_le
                  leafIndex activeResume state fuel fun output nextState => by
                    simpa [activeResume, encodingPendingRisk,
                      HiddenValue.card_digest] using
                      hresume output (some nextState)
          | some target =>
              unfold applyEncodingRequest EncodingRequest.observed
              refine (prEvent_bind_le_of_forall_le_of_support _ _ _
                (ε := (fuel : ENNReal) *
                    ((2 ^ digestBits : Nat) : ENNReal)⁻¹ +
                  encodingPendingRisk (some state))
                fun output _ => ?_).trans ?_
              · by_cases hvalid : TargetSum.ValidDigest (truncateHash output)
                · rw [show CappedEncodingMonitor.State.applyObserved state
                      (.sign leafIndex output) = none by
                    simp [CappedEncodingMonitor.State.applyObserved, hsigned,
                      hvalid]]
                  exact (hresume output none).trans (by simp [encodingPendingRisk])
                · rw [show CappedEncodingMonitor.State.applyObserved state
                      (.sign leafIndex output) =
                        some (state, false) by
                    simp [CappedEncodingMonitor.State.applyObserved, hvalid]]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hresume output (some state)
              · simp [EncodingRequest.cost]

noncomputable def applyRevealRequest
    (state : AdaptiveRevealMonitor.State Index) (index : Index)
    (resume : Digest → AdaptiveRevealMonitor.State Index → ProbComp Bool) :
    ProbComp Bool := do
  let value ← $ᵗ Digest
  if value ∈ state.pending index then pure true
  else resume value (state.install index value)

theorem applyRevealRequest_true_probability_le
    (state : AdaptiveRevealMonitor.State Index) (index : Index)
    (resume : Digest → AdaptiveRevealMonitor.State Index → ProbComp Bool)
    (fuel : Nat) (offset : ENNReal)
    (hresume : ∀ value,
      Pr{let x ← resume value (state.install index value)}[x = true] ≤
        ((fuel + (state.install index value).pendingCount : Nat) : ENNReal) *
            ((2 ^ digestBits : Nat) : ENNReal)⁻¹ + offset) :
    Pr{let x ← applyRevealRequest state index resume}[x = true] ≤
      ((fuel + state.pendingCount : Nat) : ENNReal) *
          ((2 ^ digestBits : Nat) : ENNReal)⁻¹ + offset := by
  let installedCount := (state.install index 0).pendingCount
  refine (prEvent_bind_le_prEvent_add_of_support
    (mx := ($ᵗ Digest))
    (f := fun value =>
      if value ∈ state.pending index then pure true
      else resume value (state.install index value))
    (q := fun hit : Bool => hit = true)
    (p := fun value : Digest => value ∈ state.pending index)
    (ε := ((fuel + installedCount : Nat) : ENNReal) *
        ((2 ^ digestBits : Nat) : ENNReal)⁻¹ + offset) ?_).trans ?_
  · intro value _hvalue hmiss
    simp only [hmiss, ↓reduceIte]
    have hcount :
        (state.install index value).pendingCount = installedCount := rfl
    simpa [hcount] using hresume value
  · refine add_le_add
      (RevealProbeOracleSimulation.uniformDigest_mem_finset_le
        (state.pending index)) le_rfl |>.trans ?_
    have hconserve := state.pendingCount_install_add index 0
    calc
      ((state.pending index).card : ENNReal) *
            ((2 ^ digestBits : Nat) : ENNReal)⁻¹ +
          (((fuel + installedCount : Nat) : ENNReal) *
              ((2 ^ digestBits : Nat) : ENNReal)⁻¹ + offset) =
        ((((state.pending index).card + fuel + installedCount : Nat) :
              ENNReal) * ((2 ^ digestBits : Nat) : ENNReal)⁻¹ +
            offset) := by
          push_cast
          ring
      _ = ((fuel + state.pendingCount : Nat) : ENNReal) *
              ((2 ^ digestBits : Nat) : ENNReal)⁻¹ + offset := by
            rw [show
              (state.pending index).card + fuel + installedCount =
                fuel + state.pendingCount by omega]
      _ ≤ ((fuel + state.pendingCount : Nat) : ENNReal) *
              ((2 ^ digestBits : Nat) : ENNReal)⁻¹ + offset := le_rfl

theorem evalDist_eagerTableSample_applyRevealRequest
    (chainState : AdaptiveRevealMonitor.State Index)
    (index : Index) (hrevealed : chainState.revealed index = none)
    (resume : (Index → Digest) → Digest →
      AdaptiveRevealMonitor.State Index → ProbComp Bool) :
    (RevealProbeOracleSimulation.eagerTableSample >>= fun base =>
      let table := RevealProbeOracleSimulation.extendTable chainState base
      let value := table index
      if value ∈ chainState.pending index then pure true
      else resume table value (chainState.install index value)) =ᵈ
      (applyRevealRequest chainState index fun value nextState =>
        RevealProbeOracleSimulation.eagerTableSample >>= fun base =>
          resume (RevealProbeOracleSimulation.extendTable nextState base)
            value nextState) := by
  let continuation := fun (base : Index → Digest) =>
    let table := RevealProbeOracleSimulation.extendTable chainState base
    let value := table index
    if value ∈ chainState.pending index then pure true
    else resume table value (chainState.install index value)
  calc
    _ =ᵈ (do
          let value ← $ᵗ Digest
          let base ← RevealProbeOracleSimulation.eagerTableSample
          if value ∈ chainState.pending index then pure true
          else
            resume
              (RevealProbeOracleSimulation.extendTable
                (chainState.install index value) base)
              value (chainState.install index value)) := by
        unfold RevealProbeOracleSimulation.eagerTableSample
        refine (RevealProbeOracleSimulation.evalDist_uniformTable_eq_bind_update
          index continuation).trans ?_
        apply EvalDistEq.bind_right
        intro value
        apply EvalDistEq.bind_right
        intro base
        simp only [continuation]
        rw [RevealProbeOracleSimulation.extendTable_update_eq_install
          chainState index value base hrevealed]
        have hinstalled :
            RevealProbeOracleSimulation.extendTable
              (chainState.install index value) base index = value := by
          simp [RevealProbeOracleSimulation.extendTable,
            AdaptiveRevealMonitor.State.install]
        rw [hinstalled]
    _ =ᵈ (_ : ProbComp Bool) := by
      unfold applyRevealRequest

      apply EvalDistEq.bind_right
      intro value
      by_cases hhit : value ∈ chainState.pending index
      · simp only [hhit, ↓reduceIte]
        exact OracleComp.EvalDistEq.bind_const
          RevealProbeOracleSimulation.eagerTableSample (pure true)
      · simp [hhit]

noncomputable def runObserved
    (table : Index → Digest) :
    Option EncodingMonitor.State → AdaptiveRevealMonitor.State Index →
      ActionTrace Index → Bool
  | _encodingState, chainState, [] =>
      RevealProbeOracleSimulation.tableHits chainState table
  | encodingState, chainState, .encoding action :: rest =>
      match encodingState with
      | none => runObserved table none chainState rest
      | some state =>
          match CappedEncodingMonitor.State.applyObserved state action with
          | none => runObserved table none chainState rest
          | some (nextState, hit) =>
              hit || runObserved table (some nextState) chainState rest
  | encodingState, chainState, .chain (.probe index target) :: rest =>
      match chainState.revealed index with
      | some _ => runObserved table encodingState chainState rest
      | none => runObserved table encodingState
          (chainState.addPending index target) rest
  | encodingState, chainState, .chain (.reveal index _value) :: rest =>
      match chainState.revealed index with
      | some _ => runObserved table encodingState chainState rest
      | none =>
          let value := table index
          if value ∈ chainState.pending index then true
          else runObserved table encodingState
            (chainState.install index value) rest

theorem runObserved_eq_projected
    (table : Index → Digest) (encodingState : Option EncodingMonitor.State)
    (chainState : AdaptiveRevealMonitor.State Index)
    (trace : ActionTrace Index) :
    runObserved table encodingState chainState trace =
      ((match encodingState with
        | none => false
        | some state => CappedEncodingMonitor.runObserved state
            trace.encodingActions) ||
        RevealProbeOracleSimulation.runObserved table chainState
          trace.chainActions) := by
  induction trace generalizing encodingState chainState with
  | nil =>
      cases encodingState <;>
        simp [runObserved, ActionTrace.encodingActions,
          ActionTrace.chainActions, CappedEncodingMonitor.runObserved,
          RevealProbeOracleSimulation.runObserved]
  | cons action trace ih =>
      cases action with
      | encoding action =>
          cases encodingState with
          | none =>
              simpa [runObserved, ActionTrace.encodingActions,
                ActionTrace.chainActions] using ih none chainState
          | some state =>
              cases happly :
                CappedEncodingMonitor.State.applyObserved state action with
              | none =>
                  simpa [runObserved, ActionTrace.encodingActions,
                    ActionTrace.chainActions,
                    CappedEncodingMonitor.runObserved, happly] using
                    ih none chainState
              | some result =>
                  rcases result with ⟨nextState, hit⟩
                  cases hit <;>
                    simp [runObserved, ActionTrace.encodingActions,
                      ActionTrace.chainActions,
                      CappedEncodingMonitor.runObserved, happly,
                      ih (some nextState) chainState]
      | chain action =>
          cases action with
          | probe index target =>
              cases hrevealed : chainState.revealed index with
              | none =>
                  simpa [runObserved, ActionTrace.encodingActions,
                    ActionTrace.chainActions,
                    RevealProbeOracleSimulation.runObserved, hrevealed] using
                    ih encodingState (chainState.addPending index target)
              | some value =>
                  simpa [runObserved, ActionTrace.encodingActions,
                    ActionTrace.chainActions,
                    RevealProbeOracleSimulation.runObserved, hrevealed] using
                    ih encodingState chainState
          | reveal index value =>
              cases hrevealed : chainState.revealed index with
              | some revealed =>
                  simpa [runObserved, ActionTrace.encodingActions,
                    ActionTrace.chainActions,
                    RevealProbeOracleSimulation.runObserved, hrevealed] using
                    ih encodingState chainState
              | none =>
                  by_cases hhit : table index ∈ chainState.pending index
                  · simp [runObserved, ActionTrace.encodingActions,
                      ActionTrace.chainActions,
                      RevealProbeOracleSimulation.runObserved, hrevealed, hhit]
                  · simpa [runObserved, ActionTrace.encodingActions,
                      ActionTrace.chainActions,
                      RevealProbeOracleSimulation.runObserved, hrevealed,
                      hhit] using ih encodingState
                        (chainState.install index (table index))

theorem runObserved_empty_eq_combinedHit
    (table : Index → Digest) (trace : ActionTrace Index) :
    runObserved table (some EncodingMonitor.State.empty)
        AdaptiveRevealMonitor.State.empty trace = true ↔
      CombinedHit table trace := by
  rw [runObserved_eq_projected]
  simp only [Bool.or_eq_true]
  rfl

noncomputable def runStructural {α : Type _}
    (table : Index → Digest)
    (encodingState : Option EncodingMonitor.State)
    (chainState : AdaptiveRevealMonitor.State Index)
    (fuel : Nat) (computation : OracleComp (World Index) α) : ProbComp Bool :=
  OracleComp.construct
    (C := fun _ => Option EncodingMonitor.State →
      AdaptiveRevealMonitor.State Index → Nat → ProbComp Bool)
    (fun _ _encodingState chainState _fuel =>
      pure (RevealProbeOracleSimulation.tableHits chainState table))
    (fun input _next recursivelyRun encodingState chainState fuel =>
      runEagerQuery table encodingState chainState fuel input recursivelyRun)
    computation encodingState chainState fuel

theorem runStructural_query_bind {α : Type _}
    (table : Index → Digest)
    (encodingState : Option EncodingMonitor.State)
    (chainState : AdaptiveRevealMonitor.State Index)
    (fuel : Nat) (input : (World Index).Domain)
    (next : (World Index).Range input → OracleComp (World Index) α) :
    runStructural table encodingState chainState fuel
        ((liftM (OracleSpec.query input) :
          OracleComp (World Index) ((World Index).Range input)) >>= next) =
      runEagerQuery table encodingState chainState fuel input fun output
        nextEncoding nextChain nextFuel =>
          runStructural table nextEncoding nextChain nextFuel (next output) := by
  rw [runStructural, OracleComp.construct_query_bind]
  rfl

theorem evalDist_runObserved_eagerTrace_eq_runStructural {α : Type _}
    (table : Index → Digest)
    (encodingState : Option EncodingMonitor.State)
    (chainState : AdaptiveRevealMonitor.State Index)
    (fuel : Nat) (computation : OracleComp (World Index) α)
    (hbound : computation.IsQueryBoundP IsHazardQuery fuel) :
    ((fun result => runObserved table encodingState chainState result.2) <$>
      (simulateQ (eagerTraceImpl table) computation).run) =ᵈ
    (runStructural table encodingState chainState fuel computation) := by
  induction computation using OracleComp.inductionOn generalizing
      encodingState chainState fuel with
  | pure result =>
      simp [eagerTraceImpl, runObserved, runStructural]
  | query_bind input next ih =>
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hbound
      cases input with
      | uniform n =>
          rw [eagerTrace_query_bind_run, runStructural_query_bind]
          simp only [eagerImpl, traceFragment, map_bind, runEagerQuery]
          apply EvalDistEq.bind_right
          intro output
          simpa [runObserved] using
            ih output encodingState chainState fuel
              (by simpa [IsHazardQuery] using hbound.2 output)
      | encodingQuery leafIndex =>
          cases fuel with
          | zero => simp [IsHazardQuery] at hbound
          | succ remaining =>
              rw [eagerTrace_query_bind_run, runStructural_query_bind]
              simp only [eagerImpl, traceFragment, map_bind, runEagerQuery,
                applyEncodingRequest, EncodingRequest.observed]
              cases encodingState with
              | none =>
                  apply EvalDistEq.bind_right
                  intro output
                  simpa [runObserved] using
                    ih output none chainState remaining
                      (by simpa [IsHazardQuery] using hbound.2 output)
              | some state =>
                  apply EvalDistEq.bind_right
                  intro output
                  cases happly : CappedEncodingMonitor.State.applyObserved state
                    (.query leafIndex output) with
                  | none =>
                      simpa [runObserved, happly] using
                        ih output none chainState remaining
                          (by simpa [IsHazardQuery] using hbound.2 output)
                  | some result =>
                      rcases result with ⟨nextState, hit⟩
                      cases hit with
                      | false =>
                          simpa [runObserved, happly] using
                            ih output (some nextState) chainState remaining
                              (by simpa [IsHazardQuery] using hbound.2 output)
                      | true =>
                          simp [runObserved, happly]
                          exact OracleComp.EvalDistEq.map_const _ _
      | encodingSignAttempt leafIndex =>
          rw [eagerTrace_query_bind_run, runStructural_query_bind]
          simp only [eagerImpl, traceFragment, map_bind, runEagerQuery,
            applyEncodingRequest, EncodingRequest.observed]
          cases encodingState with
          | none =>
              apply EvalDistEq.bind_right
              intro output
              simpa [runObserved] using
                ih output none chainState fuel
                  (by simpa [IsHazardQuery] using hbound.2 output)
          | some state =>
              apply EvalDistEq.bind_right
              intro output
              cases happly : CappedEncodingMonitor.State.applyObserved state
                (.sign leafIndex output) with
              | none =>
                  simpa [runObserved, happly] using
                    ih output none chainState fuel
                      (by simpa [IsHazardQuery] using hbound.2 output)
              | some result =>
                  rcases result with ⟨nextState, hit⟩
                  cases hit with
                  | false =>
                      simpa [runObserved, happly] using
                        ih output (some nextState) chainState fuel
                          (by simpa [IsHazardQuery] using hbound.2 output)
                  | true =>
                      simp [runObserved, happly]
                      exact OracleComp.EvalDistEq.map_const _ _
      | probe index target =>
          cases fuel with
          | zero => simp [IsHazardQuery] at hbound
          | succ remaining =>
              rw [eagerTrace_query_bind_run, runStructural_query_bind]
              simp only [eagerImpl, traceFragment, map_bind, runEagerQuery]
              cases hrevealed : chainState.revealed index with
              | none =>
                  simpa [runObserved, hrevealed] using
                    ih () encodingState (chainState.addPending index target)
                      remaining
                      (by simpa [IsHazardQuery] using hbound.2 ())
              | some value =>
                  simpa [runObserved, hrevealed] using
                    ih () encodingState chainState remaining
                      (by simpa [IsHazardQuery] using hbound.2 ())
      | reveal index =>
          rw [eagerTrace_query_bind_run, runStructural_query_bind]
          simp only [eagerImpl, traceFragment, map_bind, runEagerQuery]
          cases hrevealed : chainState.revealed index with
          | some value =>
              simpa [runObserved, hrevealed] using
                ih (table index) encodingState chainState fuel
                  (by simpa [IsHazardQuery] using hbound.2 (table index))
          | none =>
              by_cases hhit : table index ∈ chainState.pending index
              · simp [runObserved, hrevealed, hhit]
                exact OracleComp.EvalDistEq.map_const _ _
              · simpa [runObserved, hrevealed, hhit] using
                  ih (table index) encodingState
                    (chainState.install index (table index)) fuel
                    (by simpa [IsHazardQuery] using hbound.2 (table index))

noncomputable def structuralExperiment {α : Type _}
    (encodingState : Option EncodingMonitor.State)
    (chainState : AdaptiveRevealMonitor.State Index)
    (fuel : Nat) (computation : OracleComp (World Index) α) : ProbComp Bool := do
  let base ← RevealProbeOracleSimulation.eagerTableSample
  runStructural (RevealProbeOracleSimulation.extendTable chainState base)
    encodingState chainState fuel computation

theorem structuralExperiment_query_bind {α : Type _}
    (encodingState : Option EncodingMonitor.State)
    (chainState : AdaptiveRevealMonitor.State Index)
    (fuel : Nat) (input : (World Index).Domain)
    (next : (World Index).Range input → OracleComp (World Index) α) :
    structuralExperiment encodingState chainState fuel
        ((liftM (OracleSpec.query input) :
          OracleComp (World Index) ((World Index).Range input)) >>= next) =
      RevealProbeOracleSimulation.eagerTableSample >>= fun base =>
        runEagerQuery
          (RevealProbeOracleSimulation.extendTable chainState base)
          encodingState chainState fuel input fun output nextEncoding nextChain
            nextFuel =>
              runStructural
                (RevealProbeOracleSimulation.extendTable chainState base)
                nextEncoding nextChain nextFuel (next output) := by
  unfold structuralExperiment
  apply bind_congr
  intro base
  exact runStructural_query_bind _ _ _ _ _ _

theorem eagerFinalize_true_probability_le
    (encodingState : Option EncodingMonitor.State)
    (chainState : AdaptiveRevealMonitor.State Index)
    (hvalid : RevealProbeOracleSimulation.StateValid chainState)
    (fuel : Nat) :
    Pr{let hit ← ((fun base : Index → Digest =>
        RevealProbeOracleSimulation.tableHits chainState
          (RevealProbeOracleSimulation.extendTable chainState base)) <$>
        RevealProbeOracleSimulation.eagerTableSample)}[hit = true] ≤
      potential fuel encodingState chainState := by
  refine (RevealProbeOracleSimulation.eagerFinalize_true_probability_le
    chainState hvalid).trans ?_
  unfold potential
  apply le_add_right
  gcongr
  omega

theorem structuralExperiment_true_probability_le {α : Type _}
    (encodingState : Option EncodingMonitor.State)
    (chainState : AdaptiveRevealMonitor.State Index)
    (hvalid : RevealProbeOracleSimulation.StateValid chainState)
    (fuel : Nat) (computation : OracleComp (World Index) α) :
    Pr{let hit ← structuralExperiment encodingState chainState fuel computation}[hit = true] ≤
      potential fuel encodingState chainState := by
  induction computation using OracleComp.inductionOn generalizing
      encodingState chainState fuel with
  | pure result =>
      change Pr{let hit ← (RevealProbeOracleSimulation.eagerTableSample >>= fun base : Index → Digest =>
          pure (RevealProbeOracleSimulation.tableHits chainState
            (RevealProbeOracleSimulation.extendTable chainState base)))}[hit = true] ≤ _
      rw [bind_pure_comp]
      exact eagerFinalize_true_probability_le encodingState chainState hvalid fuel
  | query_bind input next ih =>
      cases input with
      | uniform n =>
          have hdist :
              (structuralExperiment encodingState chainState fuel
                ((liftM (OracleSpec.query (spec := World Index) (.uniform n)) :
                  OracleComp (World Index) _) >>= next)) =ᵈ
                ((liftM (unifSpec.query n) : ProbComp _) >>= fun output =>
                  structuralExperiment encodingState chainState fuel
                    (next output)) := by
            rw [structuralExperiment_query_bind]
            simp only [runEagerQuery]
            exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
          refine (hdist.prEvent_eq (· = true)).le.trans ?_
          exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun output _ =>
            ih output encodingState chainState hvalid fuel
      | encodingQuery leafIndex =>
          cases fuel with
          | zero =>
              rw [structuralExperiment_query_bind]
              simp only [runEagerQuery]
              rw [bind_pure_comp]
              exact eagerFinalize_true_probability_le encodingState chainState
                hvalid 0
          | succ remaining =>
              let resume := fun output nextState =>
                structuralExperiment nextState chainState remaining (next output)
              have hdist :
                  (structuralExperiment encodingState chainState
                    (remaining + 1)
                    ((liftM (OracleSpec.query (spec := World Index)
                      (.encodingQuery leafIndex)) :
                      OracleComp (World Index) _) >>= next)) =ᵈ
                    (applyEncodingRequest (.query leafIndex) resume encodingState) := by
                rw [structuralExperiment_query_bind]
                simp only [runEagerQuery]
                simpa [resume, structuralExperiment] using
                  evalDist_sample_applyEncodingRequest
                    RevealProbeOracleSimulation.eagerTableSample
                    (.query leafIndex)
                    (fun base output nextState =>
                      runStructural
                        (RevealProbeOracleSimulation.extendTable chainState base)
                        nextState chainState remaining (next output))
                    encodingState
              refine (hdist.prEvent_eq (· = true)).le.trans ?_
              simpa [resume, potential, EncodingRequest.cost,
                HiddenValue.card_digest, Nat.add_assoc, Nat.add_comm,
                Nat.add_left_comm] using
                applyEncodingRequest_true_probability_le (.query leafIndex) resume
                  encodingState (remaining + chainState.pendingCount)
                  (fun output nextState => by
                    simpa [resume, potential, HiddenValue.card_digest] using
                      ih output nextState chainState hvalid remaining)
      | encodingSignAttempt leafIndex =>
          let resume := fun output nextState =>
            structuralExperiment nextState chainState fuel (next output)
          have hdist :
              (structuralExperiment encodingState chainState fuel
                ((liftM (OracleSpec.query (spec := World Index)
                  (.encodingSignAttempt leafIndex)) :
                  OracleComp (World Index) _) >>= next)) =ᵈ
                (applyEncodingRequest (.sign leafIndex) resume encodingState) := by
            rw [structuralExperiment_query_bind]
            simp only [runEagerQuery]
            simpa [resume, structuralExperiment] using
              evalDist_sample_applyEncodingRequest
                RevealProbeOracleSimulation.eagerTableSample
                (.sign leafIndex)
                (fun base output nextState =>
                  runStructural
                    (RevealProbeOracleSimulation.extendTable chainState base)
                    nextState chainState fuel (next output))
                encodingState
          refine (hdist.prEvent_eq (· = true)).le.trans ?_
          simpa [resume, potential, EncodingRequest.cost,
            HiddenValue.card_digest] using
            applyEncodingRequest_true_probability_le (.sign leafIndex) resume
              encodingState (fuel + chainState.pendingCount)
              (fun output nextState => by
                simpa [resume, potential, HiddenValue.card_digest] using
                  ih output nextState chainState hvalid fuel)
      | probe index target =>
          cases fuel with
          | zero =>
              rw [structuralExperiment_query_bind]
              simp only [runEagerQuery]
              rw [bind_pure_comp]
              exact eagerFinalize_true_probability_le encodingState chainState
                hvalid 0
          | succ remaining =>
              cases hrevealed : chainState.revealed index with
              | some value =>
                  rw [structuralExperiment_query_bind]
                  simp only [runEagerQuery, hrevealed]
                  change Pr{let hit ← (structuralExperiment encodingState chainState remaining
                      (next ()))}[hit = true] ≤ _
                  refine (ih () encodingState chainState hvalid remaining).trans ?_
                  unfold potential
                  gcongr
                  omega
              | none =>
                  rw [structuralExperiment_query_bind]
                  simp only [runEagerQuery, hrevealed]
                  change Pr{let hit ← (structuralExperiment encodingState
                      (chainState.addPending index target) remaining
                        (next ()))}[hit = true] ≤ _
                  refine (ih () encodingState
                    (chainState.addPending index target)
                    (hvalid.addPending index target hrevealed) remaining).trans ?_
                  unfold potential
                  have hnat : remaining +
                      (chainState.addPending index target).pendingCount ≤
                    remaining + 1 + chainState.pendingCount := by
                      have := chainState.pendingCount_addPending_le index target
                      omega
                  exact add_le_add
                    (mul_le_mul_left
                      (by exact_mod_cast hnat :
                        ((remaining +
                          (chainState.addPending index target).pendingCount : Nat) :
                            ENNReal) ≤
                          ((remaining + 1 + chainState.pendingCount : Nat) :
                            ENNReal)) _)
                    le_rfl
      | reveal index =>
          cases hrevealed : chainState.revealed index with
          | some value =>
              rw [structuralExperiment_query_bind]
              simp only [runEagerQuery, hrevealed]
              simp only [RevealProbeOracleSimulation.extendTable, hrevealed,
                Option.getD_some]
              change Pr{let hit ← (structuralExperiment encodingState chainState fuel
                  (next value))}[hit = true] ≤ _
              exact ih value encodingState chainState hvalid fuel
          | none =>
              let resume := fun value nextState =>
                structuralExperiment encodingState nextState fuel (next value)
              have hdist :
                  (structuralExperiment encodingState chainState fuel
                    ((liftM (OracleSpec.query (spec := World Index)
                      (.reveal index)) :
                      OracleComp (World Index) _) >>= next)) =ᵈ
                    (applyRevealRequest chainState index resume) := by
                rw [structuralExperiment_query_bind]
                simp only [runEagerQuery, hrevealed]
                simpa [resume, structuralExperiment] using
                  evalDist_eagerTableSample_applyRevealRequest chainState index
                    hrevealed fun table value nextState =>
                      runStructural table encodingState nextState fuel
                        (next value)
              refine (hdist.prEvent_eq (· = true)).le.trans ?_
              simpa [resume, potential] using
                applyRevealRequest_true_probability_le chainState index resume
                  fuel (encodingPendingRisk encodingState) fun value => by
                    exact ih value encodingState
                      (chainState.install index value)
                      (hvalid.install index value) fuel

theorem combinedHit_probability_eq_structuralExperiment {α : Type _}
    (fuel : Nat) (computation : OracleComp (World Index) α)
    (hbound : computation.IsQueryBoundP IsHazardQuery fuel) :
    Pr{let result ← eagerExperiment computation}[CombinedHit result.1 result.2.2] =
    Pr{let hit ← (structuralExperiment (some EncodingMonitor.State.empty)
        AdaptiveRevealMonitor.State.empty fuel computation)}[hit = true] := by
  unfold eagerExperiment structuralExperiment
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
  apply tsum_congr
  intro table
  congr 1
  rw [show (do
      let result ← (simulateQ (eagerTraceImpl table) computation).run
      pure (table, result)) =
    Prod.mk table <$> (simulateQ (eagerTraceImpl table) computation).run from
      bind_pure_comp _ _]
  rw [prEvent_map]
  change Pr{let result ← (simulateQ (eagerTraceImpl table) computation).run}[CombinedHit table result.2] =
    Pr{let hit ← (runStructural table (some EncodingMonitor.State.empty)
        AdaptiveRevealMonitor.State.empty fuel computation)}[hit = true]
  calc
    _ = Pr{let hit ← ((runObserved table (some EncodingMonitor.State.empty)
          AdaptiveRevealMonitor.State.empty ∘ Prod.snd) <$>
            (simulateQ (eagerTraceImpl table) computation).run)}[hit = true] := by
      rw [prEvent_map]
      exact prEvent_congr_of_support _ _ _ fun result _ =>
        (runObserved_empty_eq_combinedHit table result.2).symm
    _ = _ := (evalDist_runObserved_eagerTrace_eq_runStructural table
        (some EncodingMonitor.State.empty)
        AdaptiveRevealMonitor.State.empty fuel computation hbound).prEvent_eq (· = true)

theorem structuralExperiment_empty_true_probability_le {α : Type _}
    (fuel : Nat) (computation : OracleComp (World Index) α) :
    Pr{let hit ← (structuralExperiment (some EncodingMonitor.State.empty)
        AdaptiveRevealMonitor.State.empty fuel computation)}[hit = true] ≤
      (fuel : ENNReal) / ((2 ^ digestBits : Nat) : ENNReal) := by
  simpa [potential, encodingPendingRisk,
    AdaptiveRevealMonitor.State.pendingCount_empty,
    CappedEncodingMonitor.State.pendingRisk_empty, div_eq_mul_inv] using
      structuralExperiment_true_probability_le
        (some EncodingMonitor.State.empty)
        (AdaptiveRevealMonitor.State.empty :
          AdaptiveRevealMonitor.State Index)
        RevealProbeOracleSimulation.stateValid_empty fuel computation

end XmssSecurity.FirstLaneOracleSimulation
end

end

-- XmssSecurity/Proof/FirstLaneHazardEnforcement.lean
section

@[expose] public section

/-!
# Capping the first lane's hazards

`enforceHazardBound fuel` runs a first-lane computation with its hazards capped at `fuel`: past the
budget an encoding query is answered by a locally sampled uniform output instead of an oracle query,
and a probe is dropped. The capped computation makes at most `fuel` hazard queries
(`enforceHazardBound_isHazardQueryBoundP`), and its eager simulation is the original one with its
trace cut by `enforceHazardTrace` (`simulate_eagerTrace_enforceHazardBound`,
`eagerExperiment_enforceHazardBound_eq_map`), which keeps a trace within budget unchanged
(`enforceHazardTrace_eq_self_of_count_le`). A combined hit on a prefix persists in every extension
(`CombinedHit.append_of_prefix`, `CombinedHit.enforce_append_of_prefix`).
-/

open OracleComp OracleSpec

namespace QueryImpl

theorem simulateQ_stateHandler_trace {α : Type _}
    {ι : Type} {spec : OracleSpec ι}
    {Log State : Type}
    [EmptyCollection Log] [Append Log] [LawfulAppend Log]
    (eager : QueryImpl spec (WriterT Log ProbComp))
    (handler : QueryImpl spec (StateT State (OracleComp spec)))
    (advance : State → Log → State)
    (project : State → Log → Log)
    (advance_empty : ∀ state, advance state ∅ = state)
    (advance_append : ∀ state left right,
      advance state (left ++ right) = advance (advance state left) right)
    (project_empty : ∀ state, project state ∅ = ∅)
    (project_append : ∀ state left right,
      project state (left ++ right) =
        project state left ++ project (advance state left) right)
    (hquery : ∀ input state,
      (simulateQ eager ((handler input).run state)).run =
        (fun result =>
          ((result.1, advance state result.2), project state result.2)) <$>
          (simulateQ eager (liftM (spec.query input))).run)
    (computation : OracleComp spec α) (state : State) :
    (simulateQ eager ((simulateQ handler computation).run state)).run =
      (fun result =>
        ((result.1, advance state result.2), project state result.2)) <$>
        (simulateQ eager computation).run := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  induction computation using OracleComp.inductionOn generalizing state with
  | pure result => simp [advance_empty, project_empty]
  | query_bind input next ih =>
      rw [simulateQ_query_bind, StateT.run_bind]
      rw [simulateQ_bind, WriterT.run_bind']
      change (do
        let head ← (simulateQ eager ((handler input).run state)).run
        (Prod.map id fun tail => head.2 ++ tail) <$>
          ((simulateQ (eager.mapStateTBase handler) (next head.1.1)).run
            head.1.2).run) = _
      rw [hquery input state]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      rw [WriterT.run_bind']
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      apply bind_congr
      intro head
      rw [ih head.1 (advance state head.2)]
      simp [advance_append, project_append, Prod.map]

end QueryImpl

namespace XmssSecurity.FirstLaneOracleSimulation

variable {Index : Type} [Fintype Index] [DecidableEq Index]

noncomputable def hazardEnforcementImpl :
    QueryImpl (World Index) (StateT Nat (OracleComp (World Index))) :=
  fun input fuel =>
    match input with
    | .uniform n => do
        let output ← uniformQuery n
        pure (output, fuel)
    | .encodingQuery leafIndex =>
        match fuel with
        | 0 => do
            let output ← liftProbComp uniformHashOutput
            pure (output, 0)
        | remaining + 1 => do
            let output ← encodingQuery leafIndex
            pure (output, remaining)
    | .encodingSignAttempt leafIndex => do
        let output ← encodingSignAttemptQuery leafIndex
        pure (output, fuel)
    | .probe index target =>
        match fuel with
        | 0 => pure ((), 0)
        | remaining + 1 => do
            probeQuery index target
            pure ((), remaining)
    | .reveal index => do
        let value ← revealQuery index
        pure (value, fuel)

noncomputable def enforceHazardBound {α : Type _}
    (fuel : Nat) (computation : OracleComp (World Index) α) :
    OracleComp (World Index) α :=
  Prod.fst <$> (simulateQ hazardEnforcementImpl computation).run fuel

omit [Fintype Index] [DecidableEq Index] in
theorem liftProbComp_isHazardQueryBoundP {α : Type _} (computation : ProbComp α) :
    (liftProbComp (Index := Index) computation).IsQueryBoundP
      IsHazardQuery 0 := by
  unfold liftProbComp
  apply OracleComp.IsQueryBoundP.simulateQ_of_step
    (p := fun _ : unifSpec.Domain => False)
    (q := IsHazardQuery)
    (OracleComp.isQueryBoundP_false computation 0)
  · intro input hfalse
    exact hfalse.elim
  · intro input _
    change (uniformQuery (Index := Index) input).IsQueryBoundP
      IsHazardQuery 0
    rw [uniformQuery, OracleComp.isQueryBoundP_query_iff]
    simp [IsHazardQuery]

omit [Fintype Index] [DecidableEq Index] in
theorem simulate_hazardEnforcementImpl_run_isHazardQueryBoundP {α : Type _}
    (computation : OracleComp (World Index) α) (fuel : Nat) :
    (simulateQ hazardEnforcementImpl computation).run fuel |>.IsQueryBoundP
      IsHazardQuery fuel := by
  induction computation using OracleComp.inductionOn generalizing fuel with
  | pure result => simp
  | query_bind input next ih =>
      rw [simulateQ_query_bind, StateT.run_bind]
      cases input with
      | uniform n =>
          change (uniformQuery n >>= fun output =>
            (simulateQ hazardEnforcementImpl (next output)).run fuel)
              |>.IsQueryBoundP IsHazardQuery fuel
          rw [uniformQuery, OracleComp.isQueryBoundP_query_bind_iff]
          constructor
          · simp [IsHazardQuery]
          · intro output
            simpa [IsHazardQuery] using ih output fuel
      | encodingQuery leafIndex =>
          cases fuel with
          | zero =>
              change (liftProbComp uniformHashOutput >>= fun output =>
                (simulateQ hazardEnforcementImpl (next output)).run 0)
                  |>.IsQueryBoundP IsHazardQuery 0
              apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
                (liftProbComp_isHazardQueryBoundP uniformHashOutput)
              intro output _
              exact ih output 0
          | succ remaining =>
              change (encodingQuery leafIndex >>= fun output =>
                (simulateQ hazardEnforcementImpl (next output)).run remaining)
                  |>.IsQueryBoundP IsHazardQuery (remaining + 1)
              rw [encodingQuery, OracleComp.isQueryBoundP_query_bind_iff]
              constructor
              · simp [IsHazardQuery]
              · intro output
                simpa [IsHazardQuery] using ih output remaining
      | encodingSignAttempt leafIndex =>
          change (encodingSignAttemptQuery leafIndex >>= fun output =>
            (simulateQ hazardEnforcementImpl (next output)).run fuel)
              |>.IsQueryBoundP IsHazardQuery fuel
          rw [encodingSignAttemptQuery,
            OracleComp.isQueryBoundP_query_bind_iff]
          constructor
          · simp [IsHazardQuery]
          · intro output
            simpa [IsHazardQuery] using ih output fuel
      | probe index target =>
          cases fuel with
          | zero =>
              change (simulateQ hazardEnforcementImpl (next ())).run 0
                |>.IsQueryBoundP IsHazardQuery 0
              exact ih () 0
          | succ remaining =>
              change (probeQuery index target >>= fun _ =>
                (simulateQ hazardEnforcementImpl (next ())).run remaining)
                  |>.IsQueryBoundP IsHazardQuery (remaining + 1)
              rw [probeQuery, OracleComp.isQueryBoundP_query_bind_iff]
              constructor
              · simp [IsHazardQuery]
              · intro _
                simpa [IsHazardQuery] using ih () remaining
      | reveal index =>
          change (revealQuery index >>= fun value =>
            (simulateQ hazardEnforcementImpl (next value)).run fuel)
              |>.IsQueryBoundP IsHazardQuery fuel
          rw [revealQuery, OracleComp.isQueryBoundP_query_bind_iff]
          constructor
          · simp [IsHazardQuery]
          · intro value
            simpa [IsHazardQuery] using ih value fuel

omit [Fintype Index] [DecidableEq Index] in
theorem enforceHazardBound_isHazardQueryBoundP {α : Type _}
    (fuel : Nat) (computation : OracleComp (World Index) α) :
    (enforceHazardBound fuel computation).IsQueryBoundP IsHazardQuery fuel := by
  unfold enforceHazardBound
  apply (OracleComp.isQueryBoundP_map_iff _ _ fuel).2
  exact simulate_hazardEnforcementImpl_run_isHazardQueryBoundP computation fuel

def enforceHazardTrace : Nat → ActionTrace Index → ActionTrace Index
  | _, [] => []
  | fuel, .encoding (.sign leafIndex output) :: trace =>
      .encoding (.sign leafIndex output) :: enforceHazardTrace fuel trace
  | fuel, .chain (.reveal index value) :: trace =>
      .chain (.reveal index value) :: enforceHazardTrace fuel trace
  | 0, .encoding (.query _ _) :: trace => enforceHazardTrace 0 trace
  | fuel + 1, .encoding (.query leafIndex output) :: trace =>
      .encoding (.query leafIndex output) :: enforceHazardTrace fuel trace
  | 0, .chain (.probe _ _) :: trace => enforceHazardTrace 0 trace
  | fuel + 1, .chain (.probe index target) :: trace =>
      .chain (.probe index target) :: enforceHazardTrace fuel trace

omit [Fintype Index] [DecidableEq Index] in
theorem enforceHazardTrace_eq_self_of_count_le
    (trace : ActionTrace Index) (fuel : Nat)
    (hcount : hazardCount trace ≤ fuel) :
    enforceHazardTrace fuel trace = trace := by
  induction trace generalizing fuel with
  | nil => rfl
  | cons action trace ih =>
      cases action with
      | encoding action =>
          cases action with
          | sign leafIndex output =>
              simp only [hazardCount] at hcount
              simp only [enforceHazardTrace, List.cons.injEq, true_and]
              exact ih fuel hcount
          | query leafIndex output =>
              cases fuel with
              | zero => simp [hazardCount] at hcount
              | succ fuel =>
                  simp only [hazardCount, Nat.succ_le_succ_iff] at hcount
                  simp only [enforceHazardTrace, List.cons.injEq, true_and]
                  exact ih fuel hcount
      | chain action =>
          cases action with
          | reveal index value =>
              simp only [hazardCount] at hcount
              simp only [enforceHazardTrace, List.cons.injEq, true_and]
              exact ih fuel hcount
          | probe index target =>
              cases fuel with
              | zero => simp [hazardCount] at hcount
              | succ fuel =>
                  simp only [hazardCount, Nat.succ_le_succ_iff] at hcount
                  simp only [enforceHazardTrace, List.cons.injEq, true_and]
                  exact ih fuel hcount

omit [Fintype Index] [DecidableEq Index] in
theorem enforceHazardTrace_append
    (fuel : Nat) (left right : ActionTrace Index) :
    enforceHazardTrace fuel (left ++ right) =
      enforceHazardTrace fuel left ++
        enforceHazardTrace (fuel - hazardCount left) right := by
  induction left generalizing fuel with
  | nil => simp [hazardCount, enforceHazardTrace]
  | cons action left ih =>
      cases action with
      | encoding action =>
          cases action with
          | sign leafIndex output =>
              simp [hazardCount, enforceHazardTrace, ih]
          | query leafIndex output =>
              cases fuel with
              | zero => simp [hazardCount, enforceHazardTrace, ih]
              | succ fuel => simp [hazardCount, enforceHazardTrace, ih]
      | chain action =>
          cases action with
          | reveal index value =>
              simp [hazardCount, enforceHazardTrace, ih]
          | probe index target =>
              cases fuel with
              | zero => simp [hazardCount, enforceHazardTrace, ih]
              | succ fuel => simp [hazardCount, enforceHazardTrace, ih]

omit [Fintype Index] [DecidableEq Index] in
theorem CappedEncodingMonitor.runObserved_append_eq_true_of_prefix
    (state : EncodingMonitor.State) (left right : EncodingActionTrace)
    (hhit : CappedEncodingMonitor.runObserved state left = true) :
    CappedEncodingMonitor.runObserved state (left ++ right) = true := by
  induction left generalizing state with
  | nil => simp [CappedEncodingMonitor.runObserved] at hhit
  | cons action left ih =>
      cases happly : CappedEncodingMonitor.State.applyObserved state action with
      | none => simp [CappedEncodingMonitor.runObserved, happly] at hhit
      | some result =>
          rcases result with ⟨nextState, hit⟩
          cases hit with
          | false =>
              simp only [List.cons_append,
                CappedEncodingMonitor.runObserved, happly,
                Bool.false_or] at hhit ⊢
              exact ih nextState hhit
          | true =>
              simp [List.cons_append, CappedEncodingMonitor.runObserved,
                happly]

theorem CombinedHit.append_of_prefix
    (table : Index → Digest) (left right : ActionTrace Index)
    (hhit : CombinedHit table left) : CombinedHit table (left ++ right) := by
  rcases hhit with hencoding | hchain
  · apply Or.inl
    rw [ActionTrace.encodingActions_append]
    exact CappedEncodingMonitor.runObserved_append_eq_true_of_prefix
      EncodingMonitor.State.empty left.encodingActions right.encodingActions
        hencoding
  · apply Or.inr
    rw [ActionTrace.chainActions_append]
    exact RevealProbeOracleSimulation.runObserved_append_eq_true_of_prefix
      table AdaptiveRevealMonitor.State.empty left.chainActions
        right.chainActions hchain

theorem CombinedHit.enforce_append_of_prefix
    (table : Index → Digest) (fuel : Nat)
    (left right : ActionTrace Index)
    (hhit : CombinedHit table (enforceHazardTrace fuel left)) :
    CombinedHit table (enforceHazardTrace fuel (left ++ right)) := by
  rw [enforceHazardTrace_append]
  exact CombinedHit.append_of_prefix table (enforceHazardTrace fuel left)
    (enforceHazardTrace (fuel - hazardCount left) right) hhit

omit [Fintype Index] [DecidableEq Index] in
theorem simulate_eagerTrace_hazardEnforcementImpl_query
    (table : Index → Digest)
    (input : (World Index).Domain) (fuel : Nat) :
    (simulateQ (eagerTraceImpl table)
      ((hazardEnforcementImpl input).run fuel)).run =
        (fun result =>
          ((result.1, fuel - hazardCount result.2),
            enforceHazardTrace fuel result.2)) <$>
          (simulateQ (eagerTraceImpl table)
            (liftM ((World Index).query input))).run := by
  unfold hazardEnforcementImpl
  cases input with
  | uniform n =>
      simp [StateT.run, uniformQuery, eagerTraceImpl, eagerImpl,
        traceFragment, WriterT.run_tell,
        hazardCount, enforceHazardTrace]
  | encodingQuery leafIndex =>
      cases fuel with
      | zero =>
          simp [StateT.run, eagerTraceImpl, eagerImpl, traceFragment,
            WriterT.run_tell,
            enforceHazardTrace]
          change (fun x => ((x.1, 0), x.2)) <$>
              (simulateQ (eagerTraceImpl table)
                (liftProbComp uniformHashOutput)).run = _
          rw [simulate_eagerTrace_liftProbComp]
          simp
      | succ remaining =>
          simp [StateT.run, encodingQuery, eagerTraceImpl, eagerImpl,
            traceFragment, WriterT.run_tell,
            hazardCount, enforceHazardTrace]
  | encodingSignAttempt leafIndex =>
      simp [StateT.run, encodingSignAttemptQuery, eagerTraceImpl,
        eagerImpl, traceFragment,
        WriterT.run_tell, hazardCount, enforceHazardTrace]
  | probe index target =>
      cases fuel with
      | zero =>
          simp [StateT.run, eagerTraceImpl, eagerImpl, traceFragment,
            WriterT.run_tell,
            enforceHazardTrace]
      | succ remaining =>
          simp [StateT.run, probeQuery, eagerTraceImpl, eagerImpl,
            traceFragment, WriterT.run_tell,
            hazardCount, enforceHazardTrace]
  | reveal index =>
      simp [StateT.run, revealQuery, eagerTraceImpl, eagerImpl,
        traceFragment, WriterT.run_tell,
        hazardCount, enforceHazardTrace]

omit [Fintype Index] [DecidableEq Index] in
theorem simulate_eagerTrace_hazardEnforcementImpl_run {α : Type _}
    (table : Index → Digest)
    (computation : OracleComp (World Index) α) (fuel : Nat) :
    (simulateQ (eagerTraceImpl table)
      ((simulateQ hazardEnforcementImpl computation).run fuel)).run =
        (fun result =>
          ((result.1, fuel - hazardCount result.2),
            enforceHazardTrace fuel result.2)) <$>
          (simulateQ (eagerTraceImpl table) computation).run := by
  apply QueryImpl.simulateQ_stateHandler_trace
    (eagerTraceImpl table) hazardEnforcementImpl
    (fun fuel trace => fuel - hazardCount trace) enforceHazardTrace
  · intro state
    simp [hazardCount]
  · intro state left right
    simp [hazardCount_append, Nat.sub_add_eq]
  · intro state
    rfl
  · exact enforceHazardTrace_append
  · exact simulate_eagerTrace_hazardEnforcementImpl_query table
omit [Fintype Index] [DecidableEq Index] in
theorem simulate_eagerTrace_enforceHazardBound {α : Type _}
    (table : Index → Digest)
    (computation : OracleComp (World Index) α) (fuel : Nat) :
    (simulateQ (eagerTraceImpl table)
      (enforceHazardBound fuel computation)).run =
        (fun result => (result.1, enforceHazardTrace fuel result.2)) <$>
          (simulateQ (eagerTraceImpl table) computation).run := by
  unfold enforceHazardBound
  rw [simulateQ_map, WriterT.run_map',
    simulate_eagerTrace_hazardEnforcementImpl_run]
  simp [Functor.map_map, Prod.map]

def enforceEagerResult {α : Type _}
    (fuel : Nat)
    (result : (Index → Digest) × (α × ActionTrace Index)) :
    (Index → Digest) × (α × ActionTrace Index) :=
  (result.1, (result.2.1, enforceHazardTrace fuel result.2.2))

theorem eagerExperiment_enforceHazardBound_eq_map {α : Type _}
    (computation : OracleComp (World Index) α) (fuel : Nat) :
    eagerExperiment (enforceHazardBound fuel computation) =
      enforceEagerResult fuel <$> eagerExperiment computation := by
  unfold eagerExperiment
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]
  apply bind_congr
  intro table
  rw [simulate_eagerTrace_enforceHazardBound]
  rw [map_eq_bind_pure_comp]
  simp only [bind_assoc, pure_bind, Function.comp_apply, enforceEagerResult]

end XmssSecurity.FirstLaneOracleSimulation
end

end

-- XmssSecurity/Proof/BoundedFirstLaneCoupling.lean
section

@[expose] public section

/-!
# Coupling a budgeted simulation with the first lane, up to a hit

`relTriple_simulateQ_bind_bounded_firstLane` couples a simulation over `StateT` with one into the
first-lane oracle, simulated eagerly from a fixed table, under a per-query hazard cost and a budget
that each step consumes. From a step coupling that keeps a state relation and the hazard count
within the budget used, or else produces a combined hit, and a matching coupling of the final steps,
it couples the whole runs: outputs equal, states related and at most `countLimit` hazards, or a
combined hit on the trace cut at `hitLimit` hazards. A hit, once reached, persists through the rest
of the run (`relTriple_enforcedHit_append`). `CappedExactFirstLaneBound` and `OwnFirstLane` apply
it.
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity


theorem relTriple_enforcedHit_append {Index : Type _} {α : Type _} {β : Type _}
    [Fintype Index] [DecidableEq Index]
    (table : Index → Digest) (limit : Nat)
    (history fragment : FirstLaneOracleSimulation.ActionTrace Index)
    (hhit : FirstLaneOracleSimulation.CombinedHit table
      (FirstLaneOracleSimulation.enforceHazardTrace limit
        (history ++ fragment)))
    (left : ProbComp α)
    (right : ProbComp
      (β × FirstLaneOracleSimulation.ActionTrace Index)) :
    RelTriple left
      (Prod.map id (fun suffix => fragment ++ suffix) <$> right)
      (fun _ result => FirstLaneOracleSimulation.CombinedHit table
        (FirstLaneOracleSimulation.enforceHazardTrace limit
          (history ++ result.2))) := by
  have hmapped : RelTriple
      (id <$> left)
      (Prod.map id (fun suffix => fragment ++ suffix) <$> right)
      (fun _ result => FirstLaneOracleSimulation.CombinedHit table
        (FirstLaneOracleSimulation.enforceHazardTrace limit
          (history ++ result.2))) := by
    apply relTriple_map
    apply relTriple_post_mono
      (relTriple_prod (fun _ _ => True.intro) (fun _ _ => True.intro))
    intro _ result _hresults
    simpa [Prod.map, List.append_assoc] using
      FirstLaneOracleSimulation.CombinedHit.enforce_append_of_prefix
        table limit (history ++ fragment) result.2 hhit
  simpa only [id_map] using hmapped

theorem relTriple_simulateQ_bind_bounded_firstLane {ι : Type _} {Index : Type _} {σ₁ : Type _} {σ₂ : Type _} {α : Type _} {β : Type _}
    {spec : OracleSpec ι}
    [Fintype Index] [DecidableEq Index]
    (table : Index → Digest)
    (leftImpl : QueryImpl spec (StateT σ₁ ProbComp))
    (rightImpl : QueryImpl spec
      (StateT σ₂ (OracleComp (FirstLaneOracleSimulation.World Index))))
    (leftFinish : α → σ₁ → ProbComp (β × σ₁))
    (rightFinish : α → σ₂ →
      OracleComp (FirstLaneOracleSimulation.World Index) (β × σ₂))
    (cost : spec.Domain → Nat)
    (stateRel : σ₁ → σ₂ →
      FirstLaneOracleSimulation.ActionTrace Index → Prop)
    (accounted : σ₁ → Nat → Prop)
    (Budget : OracleComp spec α → Nat → σ₁ → Prop)
    (stepBudget : ∀ (input : spec.Domain)
      (next : spec.Range input → OracleComp spec α) (fuel : Nat)
      (leftState : σ₁) (result : spec.Range input × σ₁),
      Budget (liftM (spec.query input) >>= next) fuel leftState →
      result ∈ support ((leftImpl input).run leftState) →
      cost input ≤ fuel ∧ Budget (next result.1) (fuel - cost input) result.2)
    (stepCoupling : ∀ (used : Nat) (input : spec.Domain)
      (leftState : σ₁) (rightState : σ₂)
      (trace : FirstLaneOracleSimulation.ActionTrace Index),
      stateRel leftState rightState trace →
      FirstLaneOracleSimulation.hazardCount trace ≤ used →
      accounted leftState used →
      RelTriple ((leftImpl input).run leftState)
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          ((rightImpl input).run rightState)).run)
        (fun leftResult rightResult =>
          (leftResult.1 = rightResult.1.1 ∧
            stateRel leftResult.2 rightResult.1.2
              (trace ++ rightResult.2) ∧
            FirstLaneOracleSimulation.hazardCount
                (trace ++ rightResult.2) ≤ used + cost input ∧
            accounted leftResult.2 (used + cost input)) ∨
          (FirstLaneOracleSimulation.CombinedHit table
              (trace ++ rightResult.2) ∧
            FirstLaneOracleSimulation.hazardCount
                (trace ++ rightResult.2) ≤ used + cost input)))
    (countLimit hitLimit : Nat)
    (terminalCoupling : ∀ (value : α) (used fuel : Nat)
      (leftState : σ₁) (rightState : σ₂)
      (trace : FirstLaneOracleSimulation.ActionTrace Index),
      Budget (pure value) fuel leftState →
      stateRel leftState rightState trace →
      FirstLaneOracleSimulation.hazardCount trace ≤ used →
      accounted leftState used →
      used + fuel ≤ countLimit →
      RelTriple (leftFinish value leftState)
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (rightFinish value rightState)).run)
        (fun leftResult rightResult =>
          (leftResult.1 = rightResult.1.1 ∧
            stateRel leftResult.2 rightResult.1.2
              (trace ++ rightResult.2) ∧
            FirstLaneOracleSimulation.hazardCount
                (trace ++ rightResult.2) ≤ countLimit) ∨
          FirstLaneOracleSimulation.CombinedHit table
            (FirstLaneOracleSimulation.enforceHazardTrace hitLimit
              (trace ++ rightResult.2))))
    (used fuel : Nat)
    (computation : OracleComp spec α)
    (leftState : σ₁) (rightState : σ₂)
    (hbudget : Budget computation fuel leftState)
    (trace : FirstLaneOracleSimulation.ActionTrace Index)
    (hstate : stateRel leftState rightState trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used)
    (haccounted : accounted leftState used)
    (htotal : used + fuel ≤ countLimit)
    (hlimits : countLimit ≤ hitLimit) :
    RelTriple
      ((simulateQ leftImpl computation).run leftState >>= fun result =>
        leftFinish result.1 result.2)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (do
        let result ← (simulateQ rightImpl computation).run rightState
        rightFinish result.1 result.2)).run)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1.1 ∧
          stateRel leftResult.2 rightResult.1.2
            (trace ++ rightResult.2) ∧
          FirstLaneOracleSimulation.hazardCount
              (trace ++ rightResult.2) ≤ countLimit) ∨
        FirstLaneOracleSimulation.CombinedHit table
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit
            (trace ++ rightResult.2))) := by
  induction computation using OracleComp.inductionOn generalizing leftState
      rightState trace used fuel with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact terminalCoupling value used fuel leftState rightState trace hbudget
        hstate hcount haccounted htotal
  | query_bind input next ih =>
      simp only [StateT.run_bind, simulateQ_bind, WriterT.run_bind',
        simulateQ_spec_query, bind_assoc]
      apply relTriple_bind (relTriple_with_support
        (stepCoupling used input leftState rightState trace hstate hcount
          haccounted))
      intro headLeft headRight hhead
      have hnextBudget := stepBudget input next fuel leftState headLeft hbudget
        hhead.2.1
      rcases hhead.1 with hgood | hhit
      · obtain ⟨hvalue, hnextState, hnextCount, hnextAccounted⟩ := hgood
        have hnextBudget' : Budget (next headRight.1.1)
            (fuel - cost input) headLeft.2 := by
          rw [← hvalue]
          exact hnextBudget.2
        let appendTrace := fun result :
            ((β × σ₂) × FirstLaneOracleSimulation.ActionTrace Index) =>
          Prod.map id (fun tail => headRight.2 ++ tail) result
        have hrec := ih headRight.1.1 (used + cost input)
          (fuel - cost input) headLeft.2 headRight.1.2 hnextBudget'
            (trace ++ headRight.2) hnextState hnextCount hnextAccounted
              (by omega)
        rw [simulateQ_bind, WriterT.run_bind'] at hrec
        change RelTriple _ _ _ at hrec
        have hlifted : RelTriple
            (id <$> ((simulateQ leftImpl (next headRight.1.1)).run headLeft.2 >>=
              fun result => leftFinish result.1 result.2))
            (appendTrace <$>
              (do
                let handled ←
                  (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
                    ((simulateQ rightImpl
                      (next headRight.1.1)).run headRight.1.2)).run
                Prod.map id (fun tail => handled.2 ++ tail) <$>
                  (simulateQ
                    (FirstLaneOracleSimulation.eagerTraceImpl table)
                    (rightFinish handled.1.1 handled.1.2)).run))
            (fun leftResult rightResult =>
              (leftResult.1 = rightResult.1.1 ∧
                stateRel leftResult.2 rightResult.1.2
                  (trace ++ rightResult.2) ∧
                FirstLaneOracleSimulation.hazardCount
                    (trace ++ rightResult.2) ≤ countLimit) ∨
              FirstLaneOracleSimulation.CombinedHit table
                (FirstLaneOracleSimulation.enforceHazardTrace hitLimit
                  (trace ++ rightResult.2))) := by
          apply relTriple_map
          apply relTriple_post_mono hrec
          intro leftResult rightResult hresult
          simpa [appendTrace, Prod.map, List.append_assoc] using hresult
        rw [hvalue]
        change RelTriple _ (appendTrace <$> _) _
        simpa only [id_map] using hlifted
      · obtain ⟨hhit, hnextCount⟩ := hhit
        have hnextLimit : FirstLaneOracleSimulation.hazardCount
            (trace ++ headRight.2) ≤ hitLimit := hnextCount.trans (by omega)
        have henforced : FirstLaneOracleSimulation.CombinedHit table
            (FirstLaneOracleSimulation.enforceHazardTrace hitLimit
              (trace ++ headRight.2)) := by
          rw [FirstLaneOracleSimulation.enforceHazardTrace_eq_self_of_count_le
            (trace ++ headRight.2) hitLimit hnextLimit]
          exact hhit
        apply relTriple_post_mono
          (relTriple_enforcedHit_append table hitLimit trace headRight.2
            henforced
            ((simulateQ leftImpl (next headLeft.1)).run headLeft.2 >>=
              fun result => leftFinish result.1 result.2)
            (do
              let handled ←
                (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
                  ((simulateQ rightImpl
                    (next headRight.1.1)).run headRight.1.2)).run
              Prod.map id (fun tail => handled.2 ++ tail) <$>
                (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
                  (rightFinish handled.1.1 handled.1.2)).run))
        intro _leftResult _rightResult hresult
        exact Or.inr (by simpa [List.append_assoc] using hresult)

end XmssSecurity
end

end
