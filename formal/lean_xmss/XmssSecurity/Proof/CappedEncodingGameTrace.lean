module

public import LeanXmss.WithHash
public import LeanXmss.Scheme
public import XmssSecurity.Proof.ConsistentQueryBound
import Common.SequenceFin
public import XmssSecurity.Proof.BoundedFirstLaneCoupling
public import XmssSecurity.Proof.ChainTableTrajectories
public import VCVio.OracleComp.QueryTracking.SubSpec
public import XmssSecurity.Proof.ForgeryCases
public import XmssSecurity.Proof.Bridge.Naturality
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
import all PolyFun.PFunctor.Handler.Instrumentation

-- XmssSecurity/Proof/Bridge/Translate.lean
section

@[expose] public section

/-!
# The real scheme in the model's terms

`LeanXmss` and the model hash the same bytes. Each hash call, decoding step and verification routine
of `LeanXmss` equals the model's, with the leaf index of a signature moved to the request and a
layer's key `b < 2^16` read as a top index.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

set_option backward.isDefEq.respectTransparency false

/-- A top index as a key of the real scheme. -/
def topKey (key : TopIndex) : LeanXmss.KeyIndex :=
  ⟨key.val, by
    have := key.isLt
    simp only [topLifetime, treeHeight, LeanXmss.lifetime, LeanXmss.layerCount,
      LeanXmss.layerHeight] at *
    omega⟩

@[simp] theorem topKey_val (key : TopIndex) : (topKey key).val = key.val := rfl

theorem keyAt_bottom (index : LeafIndex) :
    LeanXmss.keyIndexOnLayer index LeanXmss.bottomLayer = index := by
  apply Fin.ext
  simp [LeanXmss.keyIndexOnLayer, LeanXmss.bottomLayer]

theorem keyAt_top (index : LeafIndex) :
    LeanXmss.keyIndexOnLayer index LeanXmss.topLayer = topKey (topKeyOf index) := by
  apply Fin.ext
  simp [LeanXmss.keyIndexOnLayer, LeanXmss.topLayer, topKeyOf, LeanXmss.layerHeight, treeHeight,
    LeanXmss.layerCount]

/-! ## Hash inputs -/

theorem hash_eq {parameter : PublicParameter} {domain : LeanXmss.HashDomain} {domain' : HashDomain}
    {payload payload' : HashInput}
    (h : LeanXmss.tweakableHashInput parameter domain payload =
      tweakableHashInput parameter domain' payload') :
    (LeanXmss.Verification.tweakableHashWithHash parameter domain payload :
        OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.tweakableHash parameter domain' payload' : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash LeanXmss.Verification.tweakableHashWithHash
      LeanXmss.Verification.thWithHash
  rw [LeanXmss.thInput_hashDomainFields, h]
  rfl

theorem chain_input (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) :
    LeanXmss.tweakableHashInput parameter (.chain LeanXmss.bottomLayer key step)
        (LeanXmss.Verification.chainPayload chain value) =
      tweakableHashInput parameter (.chain key chain step) (bytesLE 16 value) := by
  simp only [LeanXmss.tweakableHashInput, tweakableHashInput, LeanXmss.tweakBytes, tweakBytes,
    LeanXmss.hashDomainFields, hashDomainFields, LeanXmss.Verification.chainPayload, domainSuffix,
    List.append_assoc]
  rfl

theorem topChain_input (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) :
    LeanXmss.tweakableHashInput parameter (.chain LeanXmss.topLayer (topKey key) step)
        (LeanXmss.Verification.chainPayload chain value) =
      tweakableHashInput parameter (.topChain key chain step) (bytesLE 16 value) := by
  simp only [LeanXmss.tweakableHashInput, tweakableHashInput, LeanXmss.tweakBytes, tweakBytes,
    LeanXmss.hashDomainFields, hashDomainFields, LeanXmss.Verification.chainPayload, domainSuffix,
    List.append_assoc]
  rfl

theorem leaf_input (parameter : PublicParameter) (key : LeafIndex) (payload : HashInput) :
    LeanXmss.tweakableHashInput parameter (.leaf LeanXmss.bottomLayer key) payload =
      tweakableHashInput parameter (.leaf key) payload := by
  simp only [LeanXmss.tweakableHashInput, tweakableHashInput, LeanXmss.tweakBytes, tweakBytes,
    LeanXmss.hashDomainFields, hashDomainFields, domainSuffix, List.append_nil]
  rfl

theorem topLeaf_input (parameter : PublicParameter) (key : TopIndex) (payload : HashInput) :
    LeanXmss.tweakableHashInput parameter (.leaf LeanXmss.topLayer (topKey key)) payload =
      tweakableHashInput parameter (.topLeaf key) payload := by
  simp only [LeanXmss.tweakableHashInput, tweakableHashInput, LeanXmss.tweakBytes, tweakBytes,
    LeanXmss.hashDomainFields, hashDomainFields, domainSuffix, List.append_nil]
  rfl

theorem node_input (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (payload : HashInput) :
    LeanXmss.tweakableHashInput parameter (.node LeanXmss.bottomLayer (level.val + 1) node.val) payload =
      tweakableHashInput parameter (.merkle level node) payload := by
  simp only [LeanXmss.tweakableHashInput, tweakableHashInput, LeanXmss.tweakBytes, tweakBytes,
    LeanXmss.hashDomainFields, hashDomainFields, domainSuffix, List.append_nil]
  rfl

theorem topNode_input (parameter : PublicParameter) (level : MerkleLevel) (node : TopNode)
    (payload : HashInput) :
    LeanXmss.tweakableHashInput parameter (.node LeanXmss.topLayer (level.val + 1) node.val) payload =
      tweakableHashInput parameter (.topMerkle level node) payload := by
  simp only [LeanXmss.tweakableHashInput, tweakableHashInput, LeanXmss.tweakBytes, tweakBytes,
    LeanXmss.hashDomainFields, hashDomainFields, domainSuffix, List.append_nil]
  have h : LeanXmss.layerHi LeanXmss.topLayer (level.val + 1) = topFlag + level.val + 1 := by
    simp only [LeanXmss.layerHi, LeanXmss.topLayer, topFlag]
    omega
  rw [h]
  rfl

theorem message_input (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomness : Randomness) :
    LeanXmss.tweakableHashInput parameter (.message LeanXmss.bottomLayer key)
        (HashSig.littleEndianBytes 32 message ++ HashSig.littleEndianBytes 16 randomness) =
      tweakableHashInput parameter (.encoding key) (Concrete.encodingPayload message randomness) := by
  simp only [LeanXmss.tweakableHashInput, tweakableHashInput, LeanXmss.tweakBytes, tweakBytes,
    LeanXmss.hashDomainFields, hashDomainFields, domainSuffix, List.append_nil,
    Concrete.encodingPayload]
  rfl

theorem topMessage_input (parameter : PublicParameter) (key : TopIndex) (root : Digest)
    (randomness : Randomness) :
    LeanXmss.tweakableHashInput parameter (.message LeanXmss.topLayer (topKey key))
        (HashSig.littleEndianBytes 16 root ++ HashSig.littleEndianBytes 16 randomness) =
      tweakableHashInput parameter (.topEncoding key) (Concrete.topEncodingPayload root randomness) := by
  simp only [LeanXmss.tweakableHashInput, tweakableHashInput, LeanXmss.tweakBytes, tweakBytes,
    LeanXmss.hashDomainFields, hashDomainFields, domainSuffix, List.append_nil,
    Concrete.topEncodingPayload]
  rfl


/-! ## Hashing routines -/

theorem chainWalk_bottom (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    (LeanXmss.Verification.chainWalkWithHash parameter LeanXmss.bottomLayer key chain start steps value :
        OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.chainWalk parameter key chain start steps value : OracleComp HashSpec Digest) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [LeanXmss.Verification.chainWalk_eq_succ, Concrete.chainWalk, ih]
      apply bind_congr
      intro previous
      by_cases h : start + steps < chainLength - 1
      · conv_lhs => rw [dite_eq_left (show start + steps < HashSig.chainLength - 1 from h)]
        conv_rhs => rw [dite_eq_left h]
        exact hash_eq (chain_input parameter key chain ⟨start + steps, h⟩ previous)
      · conv_lhs => rw [dite_eq_right (show ¬start + steps < HashSig.chainLength - 1 from h)]
        conv_rhs => rw [dite_eq_right h]

theorem chainWalk_top (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    (LeanXmss.Verification.chainWalkWithHash parameter LeanXmss.topLayer (topKey key) chain start steps value :
        OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.topChainWalk parameter key chain start steps value : OracleComp HashSpec Digest) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [LeanXmss.Verification.chainWalk_eq_succ, Concrete.topChainWalk, ih]
      apply bind_congr
      intro previous
      by_cases h : start + steps < chainLength - 1
      · conv_lhs => rw [dite_eq_left (show start + steps < HashSig.chainLength - 1 from h)]
        conv_rhs => rw [dite_eq_left h]
        exact hash_eq (topChain_input parameter key chain ⟨start + steps, h⟩ previous)
      · conv_lhs => rw [dite_eq_right (show ¬start + steps < HashSig.chainLength - 1 from h)]
        conv_rhs => rw [dite_eq_right h]

theorem leafHash_bottom (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    (LeanXmss.Verification.leafHashWithHash parameter LeanXmss.bottomLayer key endpoints :
        OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.leafHash parameter key endpoints : OracleComp HashSpec Digest) :=
  hash_eq (leaf_input parameter key _)

theorem leafHash_top (parameter : PublicParameter) (key : TopIndex)
    (endpoints : ChainIndex → Digest) :
    (LeanXmss.Verification.leafHashWithHash parameter LeanXmss.topLayer (topKey key) endpoints :
        OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.topLeafHash parameter key endpoints : OracleComp HashSpec Digest) :=
  hash_eq (topLeaf_input parameter key _)

theorem messageDigest_bottom (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomness : Randomness) :
    (LeanXmss.Verification.messageDigestWithHash parameter LeanXmss.bottomLayer key (HashSig.littleEndianBytes 32 message)
        randomness : OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.encodingHash parameter key message randomness : OracleComp HashSpec Digest) :=
  hash_eq (message_input parameter key message randomness)

theorem messageDigest_top (parameter : PublicParameter) (key : TopIndex) (root : Digest)
    (randomness : Randomness) :
    (LeanXmss.Verification.messageDigestWithHash parameter LeanXmss.topLayer (topKey key) (HashSig.littleEndianBytes 16 root)
        randomness : OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.topEncodingHash parameter key root randomness : OracleComp HashSpec Digest) :=
  hash_eq (topMessage_input parameter key root randomness)

theorem nodeHash_bottom (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (left right : Digest) :
    (LeanXmss.Verification.tweakableHashWithHash parameter (.node LeanXmss.bottomLayer (level.val + 1) node.val)
        (HashSig.OverPermutation.nodePayload left right) : OracleComp LeanXmss.HashSpec
            HashSig.Digest) =
      (Concrete.nodeHash parameter level node left right : OracleComp HashSpec Digest) :=
  hash_eq (node_input parameter level node _)

theorem nodeHash_top (parameter : PublicParameter) (level : MerkleLevel) (node : TopNode)
    (left right : Digest) :
    (LeanXmss.Verification.tweakableHashWithHash parameter (.node LeanXmss.topLayer (level.val + 1) node.val)
        (HashSig.OverPermutation.nodePayload left right) : OracleComp LeanXmss.HashSpec
            HashSig.Digest) =
      (Concrete.topNodeHash parameter level node left right : OracleComp HashSpec Digest) :=
  hash_eq (topNode_input parameter level node _)

/-! ## The codeword -/

theorem encoding_eq (digest : Digest) :
    (HashSig.digestDigits digest : LeanXmss.Encoding) = TargetSum.digestEncoding digest := rfl

theorem digestTop_eq_zero_iff (digest : Digest) :
    TargetSum.digestTop digest = 0 ↔
      digest.toNat / 2 ^ (HashSig.winternitzBits * LeanXmss.chainCount) = 0 := by
  have hlt : digest.toNat < 2 ^ 128 := digest.isLt
  rw [← BitVec.toNat_inj]
  simp only [TargetSum.digestTop, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    TargetSum.zeroBits, digestBits, winternitzBits, numChains,
    HashSig.winternitzBits, LeanXmss.chainCount]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact Iff.rfl

theorem decode_eq (digest : Digest) :
    LeanXmss.Codeword.decode digest = TargetSum.decodeDigest digest := by
  unfold LeanXmss.Codeword.decode TargetSum.decodeDigest LeanXmss.Codeword.Valid TargetSum.Valid
  rw [← encoding_eq]
  by_cases h : TargetSum.digestTop digest = 0
  · have h' := (digestTop_eq_zero_iff digest).1 h
    simp only [h, h', true_and]
    rfl
  · have h' : ¬digest.toNat / 2 ^ (HashSig.winternitzBits * LeanXmss.chainCount) = 0 :=
      fun h'' => h ((digestTop_eq_zero_iff digest).2 h'')
    simp only [h, h', false_and, ite_false]


/-! ## Verification -/

theorem sequenceFin_eq {m : Type → Type} [Monad m] {α : Type} {n : Nat} (c : Fin n → m α) :
    HashSig.OverPermutation.sequenceFin c = Concrete.sequenceFin c := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Common.sequenceFin_succ, Concrete.sequenceFin, ih]

theorem treeFold_bottom (parameter : PublicParameter) (key : LeafIndex) (signature : Signature)
    (leaf : Digest) (levels : Nat) (hlevels : levels ≤ treeHeight) :
    (LeanXmss.Verification.treeFoldWithHash parameter LeanXmss.bottomLayer key signature.authPath levels leaf :
        OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.authenticationRoot parameter key signature levels leaf : OracleComp HashSpec Digest) := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
      have h : levels < treeHeight := by omega
      rw [LeanXmss.Verification.treeFold_eq_succ, Concrete.authenticationRoot, ih (by omega)]
      apply bind_congr
      intro current
      simp only [Concrete.authenticationNodeHash, Concrete.signaturePath, dite_eq_left h,
        dite_eq_left (show levels < LeanXmss.layerHeight from h)]
      by_cases hb : key.val.testBit levels
      · simp only [hb, ite_true]
        exact nodeHash_bottom parameter ⟨levels, h⟩ (Concrete.nodeIndex key levels) _ _
      · simp only [hb, Bool.false_eq_true, ite_false]
        exact nodeHash_bottom parameter ⟨levels, h⟩ (Concrete.nodeIndex key levels) _ _

theorem treeFold_top (parameter : PublicParameter) (key : TopIndex) (path : Fin treeHeight → Digest)
    (leaf : Digest) (levels : Nat) (hlevels : levels ≤ treeHeight) :
    (LeanXmss.Verification.treeFoldWithHash parameter LeanXmss.topLayer (topKey key) path
        levels leaf :
        OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.topAuthenticationRoot parameter key path levels leaf : OracleComp HashSpec Digest) := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
      have h : levels < treeHeight := by omega
      rw [LeanXmss.Verification.treeFold_eq_succ, Concrete.topAuthenticationRoot, ih (by omega)]
      apply bind_congr
      intro current
      simp only [dite_eq_left h, dite_eq_left (show levels < LeanXmss.layerHeight from h), topKey_val]
      by_cases hb : key.val.testBit levels
      · simp only [hb, ite_true]
        exact nodeHash_top parameter ⟨levels, h⟩ (Concrete.topNodeIndex key levels) _ _
      · simp only [hb, Bool.false_eq_true, ite_false]
        exact nodeHash_top parameter ⟨levels, h⟩ (Concrete.topNodeIndex key levels) _ _

/-- A model layer signature as the real scheme's. -/
def layerToReal (part : LayerSignature) : LeanXmss.LayerSignature :=
  ⟨part.randomness, part.chainValue, part.authPath⟩

/-- A real layer signature as the model's. -/
def layerToModel (part : LeanXmss.LayerSignature) : LayerSignature :=
  ⟨part.randomizer, part.chainValues, part.authenticationPath⟩

/-- A model signature at a leaf index as the real scheme's. -/
def toRealSig (index : LeafIndex) (signature : Signature) : LeanXmss.Signature :=
  ⟨index, fun lay => if lay = LeanXmss.bottomLayer then
    ⟨signature.randomness, signature.chainValue, signature.authPath⟩ else layerToReal signature.top⟩

/-- A real signature as the model's, its leaf index dropped. -/
def toModelSig (signature : LeanXmss.Signature) : Signature where
  randomness := (signature.layers LeanXmss.bottomLayer).randomizer
  chainValue := (signature.layers LeanXmss.bottomLayer).chainValues
  authPath := (signature.layers LeanXmss.bottomLayer).authenticationPath
  top := layerToModel (signature.layers LeanXmss.topLayer)

def toRealPk (publicKey : PublicKey) : HashSig.PublicKey := ⟨publicKey.root, publicKey.parameter⟩

def toModelPk (publicKey : HashSig.PublicKey) : PublicKey := ⟨publicKey.root, publicKey.parameter⟩

theorem layer_cases (lay : LeanXmss.Layer) : lay = LeanXmss.bottomLayer ∨ lay = LeanXmss.topLayer := by
  rcases lay with ⟨v, hv⟩
  simp only [LeanXmss.layerCount] at hv
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem topLayer_ne_bottom : LeanXmss.topLayer ≠ LeanXmss.bottomLayer := by decide

@[simp] theorem toRealSig_leafIndex (index : LeafIndex) (signature : Signature) :
    (toRealSig index signature).leafIndex = index := rfl

@[simp] theorem toModelSig_toRealSig (index : LeafIndex) (signature : Signature) :
    toModelSig (toRealSig index signature) = signature := by
  simp [toModelSig, toRealSig, layerToModel, layerToReal, topLayer_ne_bottom]

@[simp] theorem toRealSig_toModelSig (signature : LeanXmss.Signature) :
    toRealSig signature.leafIndex (toModelSig signature) = signature := by
  rcases signature with ⟨index, layers⟩
  simp only [toRealSig, toModelSig, layerToReal, layerToModel, LeanXmss.Signature.mk.injEq, true_and]
  funext lay
  rcases layer_cases lay with h | h <;> subst h
  · simp
  · simp [topLayer_ne_bottom]

theorem recoverChain_bottom (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (digit : Digit) (value : Digest) :
    (LeanXmss.Verification.recoverChainWithHash parameter LeanXmss.bottomLayer key chain digit
        value :
        OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.recoverChain parameter key chain digit value : OracleComp HashSpec Digest) :=
  chainWalk_bottom parameter key chain _ _ value

/-- The bottom layer's root in the model's terms. -/
theorem layerRoot_bottom (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (signature : Signature) :
    (LeanXmss.Verification.layerRootWithHash parameter LeanXmss.bottomLayer key (HashSig.littleEndianBytes 32 message)
        ⟨signature.randomness, signature.chainValue, signature.authPath⟩ :
        OracleComp LeanXmss.HashSpec (Option HashSig.Digest)) =
      ((do
        let digest ← Concrete.encodingHash parameter key message signature.randomness
        match TargetSum.decodeDigest digest with
        | none => pure none
        | some encoding => do
            let endpoints ← Concrete.recoverEndpoints parameter key encoding signature
            let leaf ← Concrete.leafHash parameter key endpoints
            let root ← Concrete.authenticationRoot parameter key signature treeHeight leaf
            pure (some root)) : OracleComp HashSpec (Option Digest)) := by
  unfold LeanXmss.Verification.layerRootWithHash LeanXmss.Verification.otsLeafWithHash
  simp only [bind_assoc]
  rw [messageDigest_bottom]
  apply bind_congr
  intro digest
  rw [decode_eq]
  cases TargetSum.decodeDigest digest with
  | none => simp
  | some encoding =>
      simp only [bind_assoc, pure_bind, sequenceFin_eq, recoverChain_bottom, leafHash_bottom,
        Concrete.recoverEndpoints]
      apply bind_congr
      intro endpoints
      apply bind_congr
      intro leaf
      rw [treeFold_bottom parameter key signature leaf LeanXmss.layerHeight le_rfl]
      rfl


/-- The top layer's root in the model's terms. -/
theorem layerRoot_top (parameter : PublicParameter) (key : TopIndex) (root : Digest)
    (part : LayerSignature) :
    (LeanXmss.Verification.layerRootWithHash parameter LeanXmss.topLayer (topKey key) (HashSig.littleEndianBytes 16 root)
        (layerToReal part) : OracleComp LeanXmss.HashSpec (Option HashSig.Digest)) =
      ((do
        let digest ← Concrete.topEncodingHash parameter key root part.randomness
        match TargetSum.decodeDigest digest with
        | none => pure none
        | some encoding => do
            let endpoints ← Concrete.sequenceFin fun chain =>
              Concrete.topChainWalk parameter key chain (encoding chain).val
                (chainLength - 1 - (encoding chain).val) (part.chainValue chain)
            let leaf ← Concrete.topLeafHash parameter key endpoints
            let topRoot ← Concrete.topAuthenticationRoot parameter key part.authPath treeHeight leaf
            pure (some topRoot)) : OracleComp HashSpec (Option Digest)) := by
  unfold LeanXmss.Verification.layerRootWithHash LeanXmss.Verification.otsLeafWithHash
  simp only [bind_assoc, layerToReal]
  rw [messageDigest_top]
  apply bind_congr
  intro digest
  rw [decode_eq]
  cases TargetSum.decodeDigest digest with
  | none => simp
  | some encoding =>
      simp only [bind_assoc, pure_bind, sequenceFin_eq, LeanXmss.Verification.recoverChainWithHash, chainWalk_top,
        leafHash_top]
      apply bind_congr
      intro endpoints
      apply bind_congr
      intro leaf
      rw [treeFold_top parameter key part.authPath leaf LeanXmss.layerHeight le_rfl]
      rfl

theorem verify_eq (publicKey : PublicKey) (index : LeafIndex) (message : Message)
    (signature : Signature) :
    (LeanXmss.Verification.verifyWithHash (toRealPk publicKey) message (toRealSig index signature) :
        OracleComp LeanXmss.HashSpec Bool) =
      (Concrete.verify publicKey index message signature : OracleComp HashSpec Bool) := by
  unfold LeanXmss.Verification.verifyWithHash Concrete.verify Concrete.verifyAfterLeaf Concrete.verifyTop
  simp only [toRealSig, toRealPk, ite_eq_left, ite_eq_right topLayer_ne_bottom, keyAt_bottom, keyAt_top]
  rw [layerRoot_bottom]
  simp only [bind_assoc]
  apply bind_congr
  intro digest
  cases TargetSum.decodeDigest digest with
  | none => simp
  | some encoding =>
      simp only [bind_assoc, pure_bind]
      apply bind_congr
      intro endpoints
      apply bind_congr
      intro leaf
      apply bind_congr
      intro root
      rw [layerRoot_top]
      simp only [bind_assoc]
      apply bind_congr
      intro digest'
      cases TargetSum.decodeDigest digest' with
      | none => simp
      | some encoding' => simp [bind_assoc]

theorem verify_eq' (publicKey : PublicKey) (message : Message) (signature : LeanXmss.Signature) :
    (LeanXmss.Verification.verifyWithHash (toRealPk publicKey) message signature :
        OracleComp LeanXmss.HashSpec Bool) =
      (Concrete.verify publicKey signature.leafIndex message (toModelSig signature) :
        OracleComp HashSpec Bool) := by
  conv_lhs => rw [← toRealSig_toModelSig signature]
  exact verify_eq publicKey signature.leafIndex message (toModelSig signature)

theorem verify_real (publicKey : HashSig.PublicKey) (message : Message) (signature : LeanXmss.Signature) :
    (LeanXmss.Verification.verifyWithHash publicKey message signature : OracleComp LeanXmss.HashSpec Bool) =
      (Concrete.verify (toModelPk publicKey) signature.leafIndex message (toModelSig signature) :
        OracleComp HashSpec Bool) :=
  verify_eq' (toModelPk publicKey) message signature

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/CappedChain/ChainInputTrace.lean
section

@[expose] public section

/-!
# The attacker's action trace

An `AttackerAction` is an adversary hash query or a signing request with its answer, and an
`AttackerActionTrace` lists them in order. It projects to its hash inputs
(`AttackerActionTrace.hashInputs`) and to the signing log (`AttackerActionTrace.toSigningLog`);
`attackerActionFragment` records one oracle query (a uniform query records nothing), with
`signingLogFragment` as its signing part (`attackerActionFragment_toSigningLog`).
-/

namespace XmssSecurity

inductive AttackerAction where
  | hash (input : HashInput)
  | sign (request : SignRequest) (signature : Option Signature)

abbrev AttackerActionTrace := List AttackerAction

end XmssSecurity

open OracleComp OracleSpec

namespace XmssSecurity.CappedChain

abbrev AttackerAction := XmssSecurity.AttackerAction

abbrev AttackerActionTrace := XmssSecurity.AttackerActionTrace

def AttackerAction.hashInput? : AttackerAction → Option HashInput
  | .hash input => some input
  | .sign _request _signature => none

def AttackerAction.signingEntry? :
    AttackerAction → Option ((_request : SignRequest) × Option Signature)
  | .hash _ => none
  | .sign request signature => some ⟨request, signature⟩

def AttackerActionTrace.hashInputs (trace : AttackerActionTrace) : List HashInput :=
  trace.filterMap AttackerAction.hashInput?

@[simp]
theorem AttackerActionTrace.hashInputs_append
    (left right : AttackerActionTrace) :
    (left ++ right).hashInputs = left.hashInputs ++ right.hashInputs := by
  simp [AttackerActionTrace.hashInputs]

def AttackerActionTrace.toSigningLog
    (trace : AttackerActionTrace) : QueryLog SigningSpec :=
  trace.filterMap AttackerAction.signingEntry?

@[simp]
theorem AttackerActionTrace.toSigningLog_append
    (left right : AttackerActionTrace) :
    (left ++ right).toSigningLog = left.toSigningLog ++ right.toSigningLog := by
  simp [AttackerActionTrace.toSigningLog]

def attackerActionFragment
    (input : (OracleWorld + SigningSpec).Domain)
    (output : (OracleWorld + SigningSpec).Range input) : AttackerActionTrace :=
  match input with
  | .inl (.inl _) => []
  | .inl (.inr hashInput) => [.hash hashInput]
  | .inr request => [.sign request output]

@[simp]
theorem attackerActionFragment_toSigningLog
    (input : (OracleWorld + SigningSpec).Domain)
    (output : (OracleWorld + SigningSpec).Range input) :
    (attackerActionFragment input output).toSigningLog = signingLogFragment input output := by
  cases input with
  | inl worldInput => cases worldInput <;> rfl
  | inr request => rfl

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedChain/ChainRevealFiltering.lean
section

@[expose] public section

/-!
# The returned chain coordinates as a list

`returnedChainValueIndexList` lists the chain coordinates the returned signatures send at a chain of
either layer, with every later digit on the same chain key (`chainSuffixValueIndices`,
`topSuffixValueIndices`); its members are exactly the `ReturnedChainValueIndex` coordinates
(`mem_returnedChainValueIndexList_iff`). A signing action with a signature in an attacker's trace is
returned in its signing log (`AttackerActionTrace.sign_mem_toSigningLog`).
-/

namespace XmssSecurity.CappedChain

open OracleSpec

noncomputable def chainSuffixValueIndices (key : ChainKey) (start : Digit) :
    List ChainValueIndex :=
  ((Finset.univ.filter fun later : Digit => start ≤ later).toList.map fun later =>
    (key, later))

@[simp]
theorem mem_chainSuffixValueIndices_iff
    (key candidateKey : ChainKey) (start candidate : Digit) :
    (candidateKey, candidate) ∈ chainSuffixValueIndices key start ↔
      candidateKey = key ∧ start ≤ candidate := by
  simp [chainSuffixValueIndices, and_comm, eq_comm]

/-- The top coordinates a returned signature of `leafIndex` sends at a chain. -/
noncomputable def topSuffixValueIndices (secretKey : SecretKey) (leafIndex : LeafIndex)
    (chain : ChainIndex) : List ChainValueIndex :=
  match secretKey.topSigned (topKeyOf leafIndex) with
  | none => []
  | some (_, topEncoding) => chainSuffixValueIndices (.inr (topKeyOf leafIndex)) (topEncoding chain)

noncomputable def returnedChainValueIndexList
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex) :
    List ChainValueIndex :=
  (log.flatMap fun entry =>
    match entry.2 with
    | none => []
    | some signature =>
        (match TargetSum.decodeDigest
            (Concrete.CacheView.encodingHash cache secretKey.parameter
              entry.1.leafIndex (entry.1.message, signature.randomness)) with
        | none => []
        | some encoding =>
            chainSuffixValueIndices (.inl entry.1.leafIndex) (encoding chain)) ++
          topSuffixValueIndices secretKey entry.1.leafIndex chain).dedup

@[simp]
theorem mem_returnedChainValueIndexList_iff
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex)
    (index : ChainValueIndex) :
    index ∈ returnedChainValueIndexList cache secretKey log chain ↔
      ReturnedChainValueIndex cache secretKey log chain index := by
  simp only [returnedChainValueIndexList, List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨entry, hentry, hindex⟩
    cases hsignature : entry.2 with
    | none => simp [hsignature] at hindex
    | some signature =>
        simp only [hsignature, List.mem_append] at hindex
        rcases hindex with hindex | hindex
        · left
          cases hdecode : TargetSum.decodeDigest
              (Concrete.CacheView.encodingHash cache secretKey.parameter
                entry.1.leafIndex (entry.1.message, signature.randomness)) with
          | none => simp [hdecode] at hindex
          | some encoding =>
              simp only [hdecode] at hindex
              have hsuffix := (mem_chainSuffixValueIndices_iff
                (.inl entry.1.leafIndex) index.1 (encoding chain) index.2).1 hindex
              exact ⟨entry.1, signature, encoding,
                ⟨entry, hentry, rfl, hsignature⟩, hdecode, hsuffix.1, hsuffix.2⟩
        · right
          unfold topSuffixValueIndices at hindex
          cases htop : secretKey.topSigned (topKeyOf entry.1.leafIndex) with
          | none => simp [htop] at hindex
          | some signed =>
              obtain ⟨randomness, topEncoding⟩ := signed
              simp only [htop] at hindex
              have hsuffix := (mem_chainSuffixValueIndices_iff
                (.inr (topKeyOf entry.1.leafIndex)) index.1 (topEncoding chain) index.2).1 hindex
              exact ⟨entry.1, signature, randomness, topEncoding,
                ⟨entry, hentry, rfl, hsignature⟩, htop, hsuffix.1, hsuffix.2⟩
  · rintro (⟨request, signature, encoding,
      ⟨entry, hentry, hrequest, hsignature⟩, hdecode, hkey, hdigit⟩ |
      ⟨request, signature, randomness, topEncoding,
      ⟨entry, hentry, hrequest, hsignature⟩, htop, hkey, hdigit⟩)
    · subst request
      refine ⟨entry, hentry, ?_⟩
      simp only [hsignature, hdecode, List.mem_append]
      exact Or.inl ((mem_chainSuffixValueIndices_iff
        (.inl entry.1.leafIndex) index.1 (encoding chain) index.2).2 ⟨hkey, hdigit⟩)
    · subst request
      refine ⟨entry, hentry, ?_⟩
      simp only [hsignature, List.mem_append]
      right
      unfold topSuffixValueIndices
      rw [htop]
      exact (mem_chainSuffixValueIndices_iff
        (.inr (topKeyOf entry.1.leafIndex)) index.1 (topEncoding chain) index.2).2 ⟨hkey, hdigit⟩

theorem AttackerActionTrace.sign_mem_toSigningLog
    (trace : AttackerActionTrace) (request : SignRequest) (signature : Signature)
    (hmem : AttackerAction.sign request (some signature) ∈ trace) :
    SigningTranscript.Returned trace.toSigningLog request signature := by
  refine ⟨⟨request, some signature⟩, ?_, rfl, rfl⟩
  exact List.mem_filterMap.mpr ⟨.sign request (some signature), hmem, rfl⟩

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedChain/ChainTracedGame.lean
section

@[expose] public section

/-!
# Outcomes and encodings of the action-traced game

`actionTraceOutcome` builds a game outcome from the key pair, the forgery, the verdict and an
attacker's action trace, taking the trace's signing log (`AttackerActionTrace.toSigningLog`).
`actionTracedForgeryEncoding` is the encoding the forgery's digest decodes to in the final cache,
all zeros when it does not decode.
-/

open OracleComp OracleSpec

namespace XmssSecurity.CappedChain

def actionTraceOutcome
    (publicKey : PublicKey) (secretKey : SecretKey)
    (result : (Forgery × Bool) × AttackerActionTrace) : GameOutcome :=
  ⟨publicKey, secretKey, result.1.1, result.2.toSigningLog, result.1.2⟩

noncomputable def actionTracedForgeryEncoding
    (result : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace)) : Encoding :=
  (TargetSum.decodeDigest
    (Concrete.CacheView.encodingHash result.1.2.2 result.1.1.1.2.parameter
      result.1.2.1.forgery.leafIndex
      (result.1.2.1.forgery.message,
        result.1.2.1.forgery.signature.randomness))).getD
          (fun _ => ⟨0, by simp [chainLength]⟩)

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedChain/DirectQueryAccounting.lean
section

@[expose] public section

/-!
# Hash costs of the adversary's and the verifier's queries

`directHashActionCost` charges one per adversary hash query and nothing for a uniform or signing
query: the number of hash inputs the query adds to the action trace
(`attackerActionFragment_hashInputs_length`). `verifierHashQueryCost` charges one per verifier hash
query. The first lane's hazard counts use both (`CappedExactFirstLaneTransportReduction`,
`CappedExactFirstLaneBound`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.CappedChain

def directHashActionCost :
    (OracleWorld + SigningSpec).Domain → Nat
  | .inl (.inr _) => 1
  | _ => 0

@[simp]
theorem attackerActionFragment_hashInputs_length
    (input : (OracleWorld + SigningSpec).Domain)
    (output : (OracleWorld + SigningSpec).Range input) :
    (attackerActionFragment input output).hashInputs.length =
      directHashActionCost input := by
  rcases input with (uniformOrHash | request)
  · rcases uniformOrHash with n | hashInput <;> rfl
  · rfl

def verifierHashQueryCost : OracleWorld.Domain → Nat
  | .inl _ => 0
  | .inr _ => 1

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedChain/KeygenUnaddressedCache.lean
section

@[expose] public section

/-!
# Key generation caches only addressed inputs

`KeygenAddressedHashInput parameter` holds the inputs at some hash address of the public parameter.
Honest key generation queries no other input (`Concrete.honestKeygen_queryBound_zero_unaddressed`),
so key generation's cache holds none of them (`Concrete.keygen_cache_none_unaddressed`), nor any
input at an encoding address (`Concrete.keygen_cache_none_at_encodingAddress`);
`CappedGlobalChainHighReplay` uses both.
-/

open OracleComp OracleSpec

namespace XmssSecurity.CappedChain

def KeygenAddressedHashInput
    (parameter : PublicParameter) (input : HashInput) : Prop :=
  ∃ domain, AtHashAddress parameter domain input

noncomputable instance (parameter : PublicParameter) :
    DecidablePred (KeygenAddressedHashInput parameter) :=
  Classical.decPred _

theorem Concrete.honestKeygen_queryBound_zero_unaddressed
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness) :
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _).IsQueryBoundP
        (fun input => ¬ KeygenAddressedHashInput parameter input) 0 :=
  have haddressed (domain : HashDomain) (payload : HashInput) :
      ¬ ¬ KeygenAddressedHashInput parameter (tweakableHashInput parameter domain payload) :=
    fun h => h ⟨domain, (atHashAddress_tweakableHashInput_iff parameter _ _ _).2 rfl⟩
  Concrete.honestKeygen_queryBound_zero parameter _ secret topSecret _
    (fun domain payload _ => haddressed domain payload)
    (fun domain payload _ _ => haddressed domain payload) fun _ _ => by simp

theorem Concrete.keygen_cache_none_unaddressed
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (input : HashInput)
    (hinput : ¬ KeygenAddressedHashInput keyResult.1.2.parameter input) :
    keyResult.2 input = none := by
  obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey] at hinput
  apply Concrete.CacheReplay.cache_none_of_zero_query_bound
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _) input ∅ keyResult.2 root
  · apply (Concrete.honestKeygen_queryBound_zero_unaddressed parameter secret topSecret topBase).of_imp
    intro candidate heq
    subst candidate
    exact hinput
  · simp
  · exact hroot

theorem Concrete.keygen_cache_none_at_encodingAddress
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (leafIndex : LeafIndex) (input : HashInput)
    (hinput : AtHashAddress keyResult.1.2.parameter (.encoding leafIndex) input) :
    keyResult.2 input = none := by
  obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey] at hinput
  apply Concrete.CacheReplay.cache_none_of_zero_query_bound
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _) input ∅ keyResult.2 root
  · apply (Concrete.honestKeygen_queryBound_zero_encodingAddress parameter secret topSecret topBase
      leafIndex).of_imp
    intro candidate heq
    subst candidate
    exact hinput
  · simp
  · exact hroot

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedChain/ReturnedChainValueCoverage.lean
section

@[expose] public section

/-!
# The set of returned chain coordinates

`ReturnedChainValueCovered` is the set of members of `returnedChainValueIndexList`, the same as
`returnedChainValueIndices` (`returnedChainValueCovered_iff_mem_indices`). It is closed forward
along each chain key (`ChainValueIndicesForwardClosed`, `returnedChainValueCovered_forwardClosed`)
and holds the bottom and top coordinates every returned signature sends
(`returnedChainValueCovered_contains_returned`, `returnedChainValueCovered_contains_returnedTop`);
`CappedGlobalChainHighCoverage` uses these facts.
-/

open OracleComp OracleSpec

namespace XmssSecurity.CappedChain

def ChainValueIndicesForwardClosed
    (covered : Set ChainValueIndex) : Prop :=
  ∀ key earlier later,
    (key, earlier) ∈ covered → earlier ≤ later →
      (key, later) ∈ covered

noncomputable def ReturnedChainValueCovered
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex) :
    Set ChainValueIndex :=
  {index | index ∈ returnedChainValueIndexList cache secretKey log chain}

theorem returnedChainValueCovered_iff
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex)
    (index : ChainValueIndex) :
    index ∈ ReturnedChainValueCovered cache secretKey log chain ↔
      ReturnedChainValueIndex cache secretKey log chain index :=
  mem_returnedChainValueIndexList_iff cache secretKey log chain index

theorem returnedChainValueCovered_forwardClosed
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex) :
    ChainValueIndicesForwardClosed
      (ReturnedChainValueCovered cache secretKey log chain) := by
  intro key earlier later hmem hle
  rw [returnedChainValueCovered_iff] at hmem ⊢
  rcases hmem with ⟨request, signature, encoding, hreturned, hdecode, hkey, hdigit⟩ |
    ⟨request, signature, randomness, topEncoding, hreturned, htop, hkey, hdigit⟩
  · exact Or.inl ⟨request, signature, encoding, hreturned, hdecode, hkey, hdigit.trans hle⟩
  · exact Or.inr ⟨request, signature, randomness, topEncoding, hreturned, htop, hkey,
      hdigit.trans hle⟩

theorem returnedChainValueCovered_contains_returned
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex)
    (request : SignRequest) (signature : Signature) (encoding : Encoding)
    (hreturned : SigningTranscript.Returned log request signature)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache secretKey.parameter request.leafIndex
        (request.message, signature.randomness)) = some encoding) :
    (.inl request.leafIndex, encoding chain) ∈
      ReturnedChainValueCovered cache secretKey log chain := by
  rw [returnedChainValueCovered_iff]
  exact Or.inl ⟨request, signature, encoding, hreturned, hdecode, rfl, le_rfl⟩

theorem returnedChainValueCovered_contains_returnedTop
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex)
    (request : SignRequest) (signature : Signature)
    (randomness : Randomness) (topEncoding : Encoding)
    (hreturned : SigningTranscript.Returned log request signature)
    (htop : secretKey.topSigned (topKeyOf request.leafIndex) = some (randomness, topEncoding)) :
    (.inr (topKeyOf request.leafIndex), topEncoding chain) ∈
      ReturnedChainValueCovered cache secretKey log chain := by
  rw [returnedChainValueCovered_iff]
  exact Or.inr ⟨request, signature, randomness, topEncoding, hreturned, htop, rfl, le_rfl⟩

theorem returnedChainValueCovered_iff_mem_indices
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex)
    (index : ChainValueIndex) :
    index ∈ ReturnedChainValueCovered cache secretKey log chain ↔
      index ∈ returnedChainValueIndices cache secretKey log chain := by
  rw [returnedChainValueCovered_iff, mem_returnedChainValueIndices_iff]

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedChain/SignatureChainValue.lean
section

@[expose] public section

/-!
# Writing and replaying a signature's chain values

`replaceSignatureChainValue` overwrites one chain value of a signature at the layer of a chain key,
as the causal simulation does when it reveals one. Over a cache extending key generation's, the
chain values of `Concrete.CacheReplay.signWithEncoding` and `Concrete.CacheReplay.topPartFromCache`
are the honest values `keygenChainValueTable` at the signed coordinates (`Concrete.CacheReplay.signWithEncoding_chainValue_eq_keygenChainValueTable`,
`Concrete.CacheReplay.topPartFromCache_chainValue_eq_keygenChainValueTable`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.CappedChain

/-- The chain values a signature sends at the layer of `key`. -/
def _root_.XmssSecurity.Signature.keyChainValue (signature : Signature) :
    ChainKey → ChainIndex → Digest
  | .inl _ => signature.chainValue
  | .inr _ => signature.top.chainValue

/-- Overwrite one chain value of a signature at the layer of `key`. -/
def replaceSignatureChainValue (key : ChainKey)
    (signature : Signature) (chain : ChainIndex) (value : Digest) : Signature :=
  match key with
  | .inl _ => { signature with chainValue := Function.update signature.chainValue chain value }
  | .inr _ => { signature with
      top := { signature.top with
        chainValue := Function.update signature.top.chainValue chain value } }

@[simp]
theorem replaceSignatureChainValue_same (key : ChainKey)
    (signature : Signature) (chain : ChainIndex) (value : Digest) :
    (replaceSignatureChainValue key signature chain value).keyChainValue key chain = value := by
  cases key <;> simp [replaceSignatureChainValue, Signature.keyChainValue]

theorem replaceSignatureChainValue_other (key : ChainKey)
    (signature : Signature) (chain candidate : ChainIndex) (value : Digest)
    (hne : candidate ≠ chain) :
    (replaceSignatureChainValue key signature chain value).keyChainValue key candidate =
      signature.keyChainValue key candidate := by
  cases key <;> simp [replaceSignatureChainValue, Signature.keyChainValue, Function.update_of_ne hne]

theorem Concrete.CacheReplay.signWithEncoding_chainValue_eq_keygenChainValueTable
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) (randomness : Randomness) (encoding : Encoding)
    (chain : ChainIndex) :
    (Concrete.CacheReplay.signWithEncoding largerCache keyResult.1.2
      leafIndex randomness encoding).chainValue chain =
      keygenChainValueTable keyResult.2 keyResult.1.2 chain
        (.inl leafIndex, encoding chain) := by
  have hwalk := Concrete.keygen_chainWalk_eq_of_cache_le keyResult hkeygen
    largerCache hle (.inl leafIndex) chain (encoding chain).val
    (Nat.le_pred_of_lt (encoding chain).isLt)
  simp only [Concrete.CacheReplay.signWithEncoding,
    Concrete.CacheReplay.signedChainValues, keygenChainValueTable]
  exact hwalk.symm

theorem Concrete.CacheReplay.topPartFromCache_chainValue_eq_keygenChainValueTable
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (key : TopIndex) (randomness : Randomness) (encoding : Encoding)
    (hsigned : keyResult.1.2.topSigned key = some (randomness, encoding))
    (chain : ChainIndex) :
    (Concrete.CacheReplay.topPartFromCache largerCache keyResult.1.2 key).chainValue chain =
      keygenChainValueTable keyResult.2 keyResult.1.2 chain
        (.inr key, encoding chain) := by
  have hwalk := Concrete.keygen_chainWalk_eq_of_cache_le keyResult hkeygen
    largerCache hle (.inr key) chain (encoding chain).val
    (Nat.le_pred_of_lt (encoding chain).isLt)
  simp only [Concrete.CacheReplay.topPartFromCache, hsigned, Concrete.honestTopValues,
    keygenChainValueTable, Wots.signChain]
  exact hwalk.symm

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedChain/SourceDirectTrace.lean
section

@[expose] public section

/-!
# The source game's oracles with an action trace

`unloggedMappedAdversaryImpl` answers the adversary's oracle queries with `romImpl` and its signing
requests with the scheme's signer, keeping no signing log. `actionTracedStateImpl` adds an
attacker's action trace to a stateful implementation, which gives
`sourceDirectTracedMappedAdversaryImpl`; the verifier's `sourceDirectTracedVerifierImpl` leaves the
trace unchanged and runs as `romImpl` on the cache (`sourceDirectTracedVerifierImpl_run_eq`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.CappedChain

noncomputable def unloggedMappedAdversaryImpl
    (_publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT (QueryCache HashSpec) ProbComp) := by
  classical
  intro input
  cases input with
  | inl worldInput =>
      exact romImpl worldInput
  | inr request =>
      exact simulateQ romImpl
        (Concrete.scheme.sign secretKey request.leafIndex request.message)

theorem unloggedMappedAdversaryImpl_apply_inl
    (publicKey : PublicKey) (secretKey : SecretKey)
    (worldInput : OracleWorld.Domain) :
    unloggedMappedAdversaryImpl publicKey secretKey (.inl worldInput) =
      romImpl worldInput := by
  rfl

theorem unloggedMappedAdversaryImpl_apply_inr
    (publicKey : PublicKey) (secretKey : SecretKey)
    (request : SignRequest) :
    unloggedMappedAdversaryImpl publicKey secretKey (.inr request) =
      (simulateQ romImpl
        (Concrete.scheme.sign secretKey request.leafIndex request.message) :
          StateT (QueryCache HashSpec) ProbComp (Option Signature)) := by
  rfl

noncomputable def sourceDirectMappedAdversaryImpl
    (publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT (QueryCache HashSpec) ProbComp) :=
  unloggedMappedAdversaryImpl publicKey secretKey

abbrev SourceTracedState := QueryCache HashSpec × AttackerActionTrace

noncomputable def actionTracedStateImpl
    {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (fragment : (input : spec.Domain) → spec.Range input →
      AttackerActionTrace) :
    QueryImpl spec (StateT (σ × AttackerActionTrace) ProbComp) :=
  fun input => StateT.mk fun state => do
    let result ← (impl input).run state.1
    pure (result.1, (result.2, state.2 ++ fragment input result.1))

noncomputable def sourceDirectTracedMappedAdversaryImpl
    (publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT SourceTracedState ProbComp) :=
  actionTracedStateImpl
    (sourceDirectMappedAdversaryImpl publicKey secretKey)
    attackerActionFragment

noncomputable abbrev sourceDirectTracedHashVerifierImpl
    (hashInput : HashInput) : StateT SourceTracedState ProbComp HashOutput :=
  StateT.mk fun state =>
    (fun result => (result.1, (result.2, state.2))) <$>
      (randomOracle hashInput).run state.1

noncomputable def sourceDirectTracedVerifierImpl :
    QueryImpl OracleWorld (StateT SourceTracedState ProbComp) :=
  fun input =>
    match input with
    | .inl n => StateT.mk fun state =>
        (fun result => (result.1, (result.2, state.2))) <$>
          (romImpl (.inl n)).run state.1
    | .inr hashInput => sourceDirectTracedHashVerifierImpl hashInput

theorem sourceDirectTracedVerifierImpl_query_run_eq
    (input : OracleWorld.Domain)
    (cache : QueryCache HashSpec) (trace : AttackerActionTrace) :
    (sourceDirectTracedVerifierImpl input).run (cache, trace) =
      (fun result => (result.1, (result.2, trace))) <$>
        (romImpl input).run cache := by
  rcases input with n | hashInput <;> rfl

theorem sourceDirectTracedVerifierImpl_run_eq {α : Type _}
    (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (trace : AttackerActionTrace) :
    (simulateQ sourceDirectTracedVerifierImpl computation).run (cache, trace) =
      (fun result => (result.1, (result.2, trace))) <$>
        (simulateQ romImpl computation).run cache :=
  (StateLens.fst : StateLens SourceTracedState (QueryCache HashSpec)
    ).simulateQ_run_eq sourceDirectTracedVerifierImpl romImpl
    (fun input state => sourceDirectTracedVerifierImpl_query_run_eq
      input state.1 state.2) computation (cache, trace)

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedChain/TreeCacheStable.lean
section

@[expose] public section

/-!
# Key generation's cache answers the trees

`TreeCacheStable` says that over any larger cache every valid bottom subtree runs without a fresh
query and returns its value replayed from the cache, and `TopCacheStable` that the replayed top
signatures do not change in larger caches. Key generation's cache has both
(`keygen_support_treeCacheStable`, `keygen_support_topCacheStable`), so authentication paths
replayed from it stay fixed (`TreeCacheStable.authenticationPath_eq`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.CappedChain

def TreeCacheStable
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (cache : QueryCache HashSpec) : Prop :=
  ∀ (levels : Nat) (node : MerkleNode),
    levels ≤ treeHeight → TreeSubtreeValid levels node →
    ∀ (largerCache : QueryCache HashSpec), cache ≤ largerCache →
    (simulateQ randomOracle
      (Concrete.treeNode parameter secret levels node :
        OracleComp HashSpec Digest)).run largerCache =
      pure (Concrete.CacheReplay.treeNode cache parameter secret levels node,
        largerCache)

theorem TreeCacheStable.treeNode_eq
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (cache : QueryCache HashSpec)
    (hstable : TreeCacheStable parameter secret cache)
    (levels : Nat) (node : MerkleNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TreeSubtreeValid levels node)
    (largerCache : QueryCache HashSpec) (hle : cache ≤ largerCache) :
    Concrete.CacheReplay.treeNode cache parameter secret levels node =
      Concrete.CacheReplay.treeNode largerCache parameter secret levels node := by
  have hrun := hstable levels node hlevels hvalid largerCache hle
  have hmem :
      (Concrete.CacheReplay.treeNode cache parameter secret levels node,
        largerCache) ∈ support
          ((simulateQ randomOracle
            (Concrete.treeNode parameter secret levels node :
              OracleComp HashSpec Digest)).run largerCache) := by
    rw [hrun]
    simp
  have hreplay := Concrete.CacheReplay.eval_answerFn_finalCache_eq_of_mem_support
    (Concrete.treeNode parameter secret levels node :
      OracleComp HashSpec Digest)
    largerCache largerCache
      (Concrete.CacheReplay.treeNode cache parameter secret levels node) hmem
  rw [Concrete.CacheReplay.eval_treeNode] at hreplay
  exact hreplay.symm

theorem TreeCacheStable.authenticationPath_eq
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (hstable : TreeCacheStable secretKey.parameter secretKey.chainStart cache)
    (largerCache : QueryCache HashSpec) (hle : cache ≤ largerCache)
    (leafIndex : LeafIndex) :
    Concrete.CacheReplay.authenticationPath cache secretKey leafIndex =
      Concrete.CacheReplay.authenticationPath largerCache secretKey leafIndex := by
  funext level
  exact TreeCacheStable.treeNode_eq secretKey.parameter secretKey.chainStart
    cache hstable level.val (Concrete.authenticationPathNode leafIndex level)
      (by omega) (authenticationPathNode_subtreeValid leafIndex level)
        largerCache hle

/-- The honest top signatures replayed from the key-generation cache do not change in larger caches. -/
def TopCacheStable (secretKey : SecretKey) (cache : QueryCache HashSpec) : Prop :=
  ∀ largerCache, cache ≤ largerCache → ∀ key,
    Concrete.CacheReplay.topPartFromCache cache secretKey key =
      Concrete.CacheReplay.topPartFromCache largerCache secretKey key

end XmssSecurity.CappedChain

namespace XmssSecurity

theorem keygen_support_treeCacheStable
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeyResult : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅)) :
    CappedChain.TreeCacheStable keyResult.1.2.parameter keyResult.1.2.chainStart
      keyResult.2 := by
  obtain ⟨parameter, secret, topSecret, topBase, result, hkey, hresult⟩ :=
    Concrete.keygen_support_rootTree keyResult hkeyResult
  rw [hkey]
  intro levels node hlevels hvalid largerCache hle
  refine ((Concrete.CacheReplay.honestKeygen_runsBelow_treeNode hresult levels node hlevels
    hvalid).run_eq largerCache hle).trans ?_
  rw [Concrete.CacheReplay.eval_treeNode]
  rfl

theorem keygen_support_topCacheStable
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeyResult : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅)) :
    CappedChain.TopCacheStable keyResult.1.2 keyResult.2 := by
  obtain ⟨parameter, secret, topSecret, topBase, result, hkey, hresult⟩ :=
    Concrete.keygen_support_rootTree keyResult hkeyResult
  rw [hkey]
  dsimp only [SecretKey.withoutPrecomputation]
  intro largerCache hle key
  unfold Concrete.CacheReplay.topPartFromCache
  split
  · rename_i randomness encoding _
    congr 1
    · funext chain
      have hrun := Concrete.CacheReplay.honestKeygen_runsBelow_topChainWalk hresult key chain
        (encoding chain).val (Nat.le_pred_of_lt (encoding chain).isLt)
      have heval := hrun.eval_eq largerCache hle
      rw [Concrete.CacheReplay.eval_topChainWalk, Concrete.CacheReplay.eval_topChainWalk] at heval
      exact heval
    · funext level
      have hlevel := level.isLt
      have hnode : (Concrete.topPathNode key level).val < 2 ^ (treeHeight - level.val) := by
        have hquotient : key.val / 2 ^ level.val < 2 ^ (treeHeight - level.val) := by
          rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), ← pow_add,
            Nat.sub_add_cancel hlevel.le]
          exact key.isLt
        have hone : 1 < 2 ^ (treeHeight - level.val) :=
          Nat.one_lt_two_pow (by omega)
        exact (Nat.mod_le _ _).trans_lt (Nat.xor_lt_two_pow hquotient hone)
      have hrun := Concrete.CacheReplay.honestKeygen_runsBelow_topTreeNode hresult level.val
        (Concrete.topPathNode key level) hlevel.le hnode
      have heval := hrun.eval_eq largerCache hle
      rw [Concrete.CacheReplay.eval_topTreeNode, Concrete.CacheReplay.eval_topTreeNode] at heval
      simp only [Concrete.honestTopPath, hlevel, ↓reduceDIte]
      exact heval
  · rfl

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedGlobalCausalSetup.lean
section

@[expose] public section

/-!
# The causal hash state and the signer's reveals

The causal simulation reads every chain value of key generation (`GlobalChainValueIndex`) as a
hidden value of `RevealProbeOracleSimulation`. Its state, `GlobalCausalHashState`, holds the random
oracle's cache, key generation's cache, the values revealed so far and the chain probes the hash
queries made (`globalCausalRecordedState`). `revealGlobalSignature` reveals the chain values a
returned signature sends at both layers and writes them into the signature, one layer at a time by
the side of the chain key (`revealGlobalSignatureChains`,
`globalSignatureRevealResult_allChains_chainValue`). `keygenViews_signWithEncoding_eq_globalReveal`
shows that a signature replayed from one key generation is the other's with the revealed table
values written in, under the relations defined here (`ProgrammedGlobalChainKeygenStableRelation`,
`ProgrammedGlobalChainKeygenFullCacheStableRelation`). Key generation with presampled trajectories
(`trajectoryProgrammedGlobalChainKeygen`) equals both the actual and the coupled key generation in
distribution.
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

variable (table : GlobalChainValueIndex → Digest) (keyView : ProgrammedGlobalChainKeygenView)
  (edgeHigh : GlobalChainEdgeIndex → Digest)

noncomputable def trajectoryProgrammedGlobalChainKeygen :
    ProbComp ProgrammedGlobalChainKeygenView :=
  eraseAllChainTrajectories <$> programmedAllChainTrajectoryKeygen

theorem evalDist_coupledGlobalChainKeygen_eq_trajectoryProgrammed :
    (coupledGlobalChainKeygen) =ᵈ
      (trajectoryProgrammedGlobalChainKeygen) :=
  evalDist_coupledGlobalChainKeygen_eq_programmedTrajectories

theorem evalDist_actualGlobalChainKeygen_eq_trajectoryProgrammed :
    (actualGlobalChainKeygen) =ᵈ
      (trajectoryProgrammedGlobalChainKeygen) :=
  evalDist_actualGlobalChainKeygen_eq_programmedAllChainTrajectories

theorem trajectoryProgrammedGlobalChainKeygen_support_table
    (result : ProgrammedGlobalChainKeygenView)
    (hresult : result ∈ support trajectoryProgrammedGlobalChainKeygen) :
    globalKeygenChainValueTable result.cache result.secretKey = result.table := by
  apply actualGlobalChainKeygen_support_table result
  exact (OracleComp.support_eq_of_evalDistEq
    evalDist_actualGlobalChainKeygen_eq_trajectoryProgrammed).symm.subset hresult

abbrev GlobalChainActionTracedResult :=
  ((ProgrammedGlobalChainKeygenView × (GameOutcome × QueryCache HashSpec)) ×
    AttackerActionTrace)

def eraseGlobalChainKeygenView
    (result : GlobalChainActionTracedResult) :
    ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace) :=
  ((((result.1.1.publicKey, Concrete.materializePrecomputation
      result.1.1.cache result.1.1.secretKey), result.1.1.cache),
    result.1.2), result.2)

structure GlobalCausalHashState where
  cache : QueryCache HashSpec
  keygenCache : QueryCache HashSpec
  revealed : GlobalChainValueIndex → Option Digest
  probes : List (GlobalChainValueIndex × Digest)

def GlobalCausalHashState.recordProbe
    (state : GlobalCausalHashState)
    (probe : Option (GlobalChainValueIndex × Digest)) :
    GlobalCausalHashState :=
  { state with probes :=
      match probe with
      | none => state.probes
      | some value => state.probes ++ [value] }

@[simp]
theorem GlobalCausalHashState.recordProbe_cache
    (state : GlobalCausalHashState)
    (probe : Option (GlobalChainValueIndex × Digest)) :
    (state.recordProbe probe).cache = state.cache := rfl

@[simp]
theorem GlobalCausalHashState.recordProbe_keygenCache
    (state : GlobalCausalHashState)
    (probe : Option (GlobalChainValueIndex × Digest)) :
    (state.recordProbe probe).keygenCache = state.keygenCache := rfl

@[simp]
theorem GlobalCausalHashState.recordProbe_revealed
    (state : GlobalCausalHashState)
    (probe : Option (GlobalChainValueIndex × Digest)) :
    (state.recordProbe probe).revealed = state.revealed := rfl

def GlobalCausalHashState.recordReveal
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex)
    (value : Digest) : GlobalCausalHashState :=
  { state with revealed := Function.update state.revealed index (some value) }

def GlobalCausalHashState.setCache
    (state : GlobalCausalHashState) (cache : QueryCache HashSpec) :
    GlobalCausalHashState :=
  { state with cache := cache }

@[simp]
theorem GlobalCausalHashState.setCache_revealed
    (state : GlobalCausalHashState) (cache : QueryCache HashSpec) :
    (state.setCache cache).revealed = state.revealed := rfl

noncomputable def globalCausalHashQuery
    (input : HashInput) :
    StateT GlobalCausalHashState
      (OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex))
      HashOutput := fun state =>
  (fun result : HashOutput × QueryCache HashSpec =>
    (result.1, state.setCache result.2)) <$>
      RevealProbeOracleSimulation.liftProbComp
        ((randomOracle input).run state.cache)

theorem globalCausalHashQuery_run
    (input : HashInput) (state : GlobalCausalHashState) :
    (globalCausalHashQuery input).run state =
      (fun result : HashOutput × QueryCache HashSpec =>
        (result.1, state.setCache result.2)) <$>
          RevealProbeOracleSimulation.liftProbComp
            ((randomOracle input).run state.cache) := rfl

noncomputable def globalCausalRecordedState
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) : GlobalCausalHashState :=
  state.recordProbe (globalChainInputProbe? secretKey.parameter input)

@[simp]
theorem globalCausalRecordedState_cache
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) :
    (globalCausalRecordedState secretKey input state).cache = state.cache := by
  rw [globalCausalRecordedState]
  exact GlobalCausalHashState.recordProbe_cache state _

@[simp]
theorem globalCausalRecordedState_keygenCache
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) :
    (globalCausalRecordedState secretKey input state).keygenCache =
      state.keygenCache := by
  rw [globalCausalRecordedState]
  exact GlobalCausalHashState.recordProbe_keygenCache state _

@[simp]
theorem globalCausalRecordedState_revealed
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) :
    (globalCausalRecordedState secretKey input state).revealed =
      state.revealed := by
  rw [globalCausalRecordedState]
  exact GlobalCausalHashState.recordProbe_revealed state _

def globalCausalUniformImpl :
    QueryImpl unifSpec
      (StateT GlobalCausalHashState
        (OracleComp
          (RevealProbeOracleSimulation.World GlobalChainValueIndex))) :=
  fun n => liftM (RevealProbeOracleSimulation.uniformQuery
    (Index := GlobalChainValueIndex) n)

theorem globalCausalHashQuery_run_isProbeQueryBoundP
    (input : HashInput) (state : GlobalCausalHashState) :
    (globalCausalHashQuery input).run state |>.IsQueryBoundP
      RevealProbeOracleSimulation.IsProbeQuery 0 := by
  unfold globalCausalHashQuery
  apply (OracleComp.isQueryBoundP_map_iff _ _ 0).2
  exact RevealProbeOracleSimulation.liftProbComp_isProbeQueryBoundP
    ((randomOracle input).run state.cache) 0

section Reveal

variable (table : GlobalChainValueIndex → Digest) (key : ChainKey) (encoding : ChainIndex → Digit)
  (chains : List ChainIndex) (signature : Signature) (state : GlobalCausalHashState)

/-- Reveal the chain values of `chains` at key `key`'s layer and write them into the signature. -/
noncomputable def revealGlobalSignatureChains (key : ChainKey) (encoding : ChainIndex → Digit) :
    List ChainIndex → Signature →
      StateT GlobalCausalHashState
        (OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)) Signature
  | [], signature => pure signature
  | chain :: chains, signature => fun state => do
      let index : GlobalChainValueIndex := (chain, key, encoding chain)
      let value ← RevealProbeOracleSimulation.revealQuery index
      (revealGlobalSignatureChains key encoding chains
        (replaceSignatureChainValue key signature chain value)).run
          (state.recordReveal index value)

/-- `revealGlobalSignatureChains` answered from `table`. -/
def globalSignatureRevealResult (table : GlobalChainValueIndex → Digest) (key : ChainKey)
    (encoding : ChainIndex → Digit) :
    List ChainIndex → Signature → GlobalCausalHashState → Signature × GlobalCausalHashState
  | [], signature, state => (signature, state)
  | chain :: chains, signature, state =>
      let index : GlobalChainValueIndex := (chain, key, encoding chain)
      globalSignatureRevealResult table key encoding chains
        (replaceSignatureChainValue key signature chain (table index))
        (state.recordReveal index (table index))

/-- The reveals `revealGlobalSignatureChains` makes. -/
def globalSignatureRevealTrace (table : GlobalChainValueIndex → Digest) (key : ChainKey)
    (encoding : ChainIndex → Digit) :
    List ChainIndex → RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex
  | [] => []
  | chain :: chains =>
      let index : GlobalChainValueIndex := (chain, key, encoding chain)
      .reveal index (table index) :: globalSignatureRevealTrace table key encoding chains

theorem simulate_eagerTrace_revealGlobalSignatureChains :
    (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((revealGlobalSignatureChains key encoding chains signature).run state)).run =
      pure (globalSignatureRevealResult table key encoding chains signature state,
        globalSignatureRevealTrace table key encoding chains) := by
  induction chains generalizing signature state with
  | nil => simp [revealGlobalSignatureChains, globalSignatureRevealResult, globalSignatureRevealTrace]
  | cons chain chains ih =>
      rw [revealGlobalSignatureChains]
      change (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table) (do
          let value ← RevealProbeOracleSimulation.revealQuery (chain, key, encoding chain)
          (revealGlobalSignatureChains key encoding chains
            (replaceSignatureChainValue key signature chain value)).run
              (state.recordReveal (chain, key, encoding chain) value))).run = _
      rw [simulateQ_bind, WriterT.run_bind',
        RevealProbeOracleSimulation.simulate_eagerTrace_revealQuery]
      simp only [pure_bind]
      rw [ih]
      simp [globalSignatureRevealResult, globalSignatureRevealTrace]

theorem globalSignatureRevealResult_chainValue_of_not_mem (candidate : ChainIndex)
    (hnotmem : candidate ∉ chains) :
    (globalSignatureRevealResult table key encoding chains signature state).1.keyChainValue key
      candidate = signature.keyChainValue key candidate := by
  induction chains generalizing signature state with
  | nil => rfl
  | cons chain chains ih =>
      simp only [List.mem_cons, not_or] at hnotmem
      rw [globalSignatureRevealResult, ih _ _ hnotmem.2]
      exact replaceSignatureChainValue_other key signature chain candidate _ hnotmem.1

theorem globalSignatureRevealResult_chainValue_of_mem (candidate : ChainIndex)
    (hnodup : chains.Nodup) (hmem : candidate ∈ chains) :
    (globalSignatureRevealResult table key encoding chains signature state).1.keyChainValue key
      candidate = table (candidate, key, encoding candidate) := by
  induction chains generalizing signature state with
  | nil => simp at hmem
  | cons chain chains ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · rw [globalSignatureRevealResult, globalSignatureRevealResult_chainValue_of_not_mem _ _ _ _ _ _
          _ hnodup.1]
        exact replaceSignatureChainValue_same key signature _ _
      · rw [globalSignatureRevealResult]
        exact ih _ _ hnodup.2 hmem

theorem globalSignatureRevealResult_allChains_chainValue (chain : ChainIndex) :
    (globalSignatureRevealResult table key encoding allChains signature state).1.keyChainValue key
      chain = table (chain, key, encoding chain) :=
  globalSignatureRevealResult_chainValue_of_mem _ _ _ _ _ _ _ allChains_nodup (by simp [allChains])

theorem revealGlobalSignatureChains_run_isProbeQueryBoundP :
    (revealGlobalSignatureChains key encoding chains signature).run state
        |>.IsQueryBoundP RevealProbeOracleSimulation.IsProbeQuery 0 := by
  induction chains generalizing signature state with
  | nil => simp [revealGlobalSignatureChains]
  | cons chain chains ih =>
      rw [revealGlobalSignatureChains]
      apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
        (RevealProbeOracleSimulation.revealQuery_isProbeQueryBoundP (chain, key, encoding chain) 0)
      intro value _hvalue
      exact ih _ _

theorem Signature.eq_of_fields
    (left right : Signature)
    (hrandomness : left.randomness = right.randomness)
    (hchainValue : left.chainValue = right.chainValue)
    (hauthPath : left.authPath = right.authPath)
    (htop : left.top = right.top) :
    left = right := by
  cases left
  cases right
  simp_all

/-- What a reveal leaves alone: `field` reads no chain value of key `key`'s layer. -/
theorem globalSignatureRevealResult_field {α : Type} (field : Signature → α)
    (hfield : ∀ signature chain value,
      field (replaceSignatureChainValue key signature chain value) = field signature) :
    field (globalSignatureRevealResult table key encoding chains signature state).1 =
      field signature := by
  induction chains generalizing signature state with
  | nil => rfl
  | cons chain chains ih =>
      rw [globalSignatureRevealResult, ih, hfield]

theorem globalSignatureRevealResult_randomness :
    (globalSignatureRevealResult table key encoding chains signature state).1.randomness =
      signature.randomness :=
  globalSignatureRevealResult_field table key encoding chains signature state Signature.randomness (by cases key <;> intros <;> rfl)

theorem globalSignatureRevealResult_authPath :
    (globalSignatureRevealResult table key encoding chains signature state).1.authPath =
      signature.authPath :=
  globalSignatureRevealResult_field table key encoding chains signature state Signature.authPath (by cases key <;> intros <;> rfl)

theorem globalSignatureRevealResult_inl_top (leafIndex : LeafIndex) :
    (globalSignatureRevealResult table (.inl leafIndex) encoding chains signature state).1.top =
      signature.top :=
  globalSignatureRevealResult_field table _ encoding chains signature state Signature.top (fun _ _ _ => rfl)

theorem globalSignatureRevealResult_inr_chainValue (topKey : TopIndex) :
    (globalSignatureRevealResult table (.inr topKey) encoding chains signature state).1.chainValue =
      signature.chainValue :=
  globalSignatureRevealResult_field table _ encoding chains signature state Signature.chainValue (fun _ _ _ => rfl)

theorem globalSignatureRevealResult_inr_topRandomness (topKey : TopIndex) :
    (globalSignatureRevealResult table (.inr topKey) encoding chains signature state).1.top.randomness =
      signature.top.randomness :=
  globalSignatureRevealResult_field table _ encoding chains signature state (·.top.randomness) (fun _ _ _ => rfl)

theorem globalSignatureRevealResult_inr_topAuthPath (topKey : TopIndex) :
    (globalSignatureRevealResult table (.inr topKey) encoding chains signature state).1.top.authPath =
      signature.top.authPath :=
  globalSignatureRevealResult_field table _ encoding chains signature state (·.top.authPath) (fun _ _ _ => rfl)

theorem globalSignatureRevealResult_cache :
    (globalSignatureRevealResult table key encoding chains signature state).2.cache = state.cache := by
  induction chains generalizing signature state with
  | nil => rfl
  | cons chain chains ih => rw [globalSignatureRevealResult, ih]; rfl

theorem globalSignatureRevealResult_keygenCache :
    (globalSignatureRevealResult table key encoding chains signature state).2.keygenCache =
      state.keygenCache := by
  induction chains generalizing signature state with
  | nil => rfl
  | cons chain chains ih => rw [globalSignatureRevealResult, ih]; rfl

end Reveal

/-- Reveal the chain values a returned signature sends: its bottom ones and those of its top
signature. An unsigned bottom tree's signature is never returned, so nothing is revealed. -/
noncomputable def revealGlobalSignature
    (topSigned : TopIndex → Option (Randomness × Encoding))
    (request : SignRequest) (encoding : ChainIndex → Digit) (signature : Signature) :
    StateT GlobalCausalHashState
      (OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)) Signature :=
  fun state =>
    match topSigned (topKeyOf request.leafIndex) with
    | none => pure (signature, state)
    | some (_, topEncoding) => do
        let bottom ← (revealGlobalSignatureChains (.inl request.leafIndex) encoding allChains signature).run state
        (revealGlobalSignatureChains (.inr (topKeyOf request.leafIndex)) topEncoding allChains bottom.1).run bottom.2

noncomputable def globalSignatureFullRevealResult
    (topSigned : TopIndex → Option (Randomness × Encoding))
    (request : SignRequest) (encoding : ChainIndex → Digit) (signature : Signature)
    (state : GlobalCausalHashState) : Signature × GlobalCausalHashState :=
  match topSigned (topKeyOf request.leafIndex) with
  | none => (signature, state)
  | some (_, topEncoding) =>
      let bottom := globalSignatureRevealResult table (.inl request.leafIndex) encoding allChains signature state
      globalSignatureRevealResult table (.inr (topKeyOf request.leafIndex)) topEncoding allChains bottom.1 bottom.2

noncomputable def globalSignatureFullRevealTrace
    (topSigned : TopIndex → Option (Randomness × Encoding))
    (request : SignRequest) (encoding : ChainIndex → Digit) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  match topSigned (topKeyOf request.leafIndex) with
  | none => []
  | some (_, topEncoding) =>
      globalSignatureRevealTrace table (.inl request.leafIndex) encoding allChains ++
        globalSignatureRevealTrace table (.inr (topKeyOf request.leafIndex)) topEncoding allChains

theorem simulate_eagerTrace_revealGlobalSignature
    (topSigned : TopIndex → Option (Randomness × Encoding))
    (request : SignRequest) (encoding : ChainIndex → Digit) (signature : Signature)
    (state : GlobalCausalHashState) :
    (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((revealGlobalSignature topSigned request encoding signature).run state)).run =
      pure (globalSignatureFullRevealResult table topSigned request encoding signature state,
        globalSignatureFullRevealTrace table topSigned request encoding) := by
  unfold globalSignatureFullRevealResult globalSignatureFullRevealTrace
  cases htop : topSigned (topKeyOf request.leafIndex) with
  | none =>
      have hrun : (revealGlobalSignature topSigned request encoding signature).run state =
          pure (signature, state) := by
        unfold revealGlobalSignature
        rw [htop]
        rfl
      rw [hrun]
      simp
  | some signed =>
      obtain ⟨randomness, topEncoding⟩ := signed
      have hrun : (revealGlobalSignature topSigned request encoding signature).run state =
          ((revealGlobalSignatureChains (.inl request.leafIndex) encoding allChains signature).run state >>=
            fun bottom => (revealGlobalSignatureChains (.inr (topKeyOf request.leafIndex)) topEncoding allChains
              bottom.1).run bottom.2) := by
        unfold revealGlobalSignature
        rw [htop]
        rfl
      rw [hrun, simulateQ_bind, WriterT.run_bind',
        simulate_eagerTrace_revealGlobalSignatureChains]
      simp only [pure_bind]
      rw [simulate_eagerTrace_revealGlobalSignatureChains]
      simp

theorem revealGlobalSignature_run_isProbeQueryBoundP
    (topSigned : TopIndex → Option (Randomness × Encoding))
    (request : SignRequest) (encoding : ChainIndex → Digit) (signature : Signature)
    (state : GlobalCausalHashState) :
    (revealGlobalSignature topSigned request encoding signature).run state
        |>.IsQueryBoundP RevealProbeOracleSimulation.IsProbeQuery 0 := by
  cases htop : topSigned (topKeyOf request.leafIndex) with
  | none =>
      have hrun : (revealGlobalSignature topSigned request encoding signature).run state =
          pure (signature, state) := by
        unfold revealGlobalSignature
        rw [htop]
        rfl
      rw [hrun]
      exact OracleComp.isQueryBoundP_pure _ _ 0
  | some signed =>
      obtain ⟨randomness, topEncoding⟩ := signed
      have hrun : (revealGlobalSignature topSigned request encoding signature).run state =
          ((revealGlobalSignatureChains (.inl request.leafIndex) encoding allChains signature).run state >>=
            fun bottom => (revealGlobalSignatureChains (.inr (topKeyOf request.leafIndex)) topEncoding allChains
              bottom.1).run bottom.2) := by
        unfold revealGlobalSignature
        rw [htop]
        rfl
      rw [hrun]
      apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
        (revealGlobalSignatureChains_run_isProbeQueryBoundP (.inl request.leafIndex) encoding allChains
          signature state)
      intro bottom _
      exact revealGlobalSignatureChains_run_isProbeQueryBoundP (.inr (topKeyOf request.leafIndex))
        topEncoding allChains
        bottom.1 bottom.2

theorem globalSignatureFullRevealResult_cache
    (topSigned : TopIndex → Option (Randomness × Encoding))
    (request : SignRequest) (encoding : ChainIndex → Digit) (signature : Signature)
    (state : GlobalCausalHashState) :
    (globalSignatureFullRevealResult table topSigned request encoding signature
      state).2.cache = state.cache := by
  unfold globalSignatureFullRevealResult
  cases topSigned (topKeyOf request.leafIndex) with
  | none => rfl
  | some signed =>
      simp only
      rw [globalSignatureRevealResult_cache, globalSignatureRevealResult_cache]

theorem globalSignatureFullRevealResult_randomness
    (topSigned : TopIndex → Option (Randomness × Encoding))
    (request : SignRequest) (encoding : ChainIndex → Digit) (signature : Signature)
    (state : GlobalCausalHashState) :
    (globalSignatureFullRevealResult table topSigned request encoding signature
      state).1.randomness = signature.randomness := by
  unfold globalSignatureFullRevealResult
  cases topSigned (topKeyOf request.leafIndex) with
  | none => rfl
  | some signed =>
      simp only
      rw [globalSignatureRevealResult_randomness, globalSignatureRevealResult_randomness]

theorem globalSignatureFullRevealResult_keygenCache
    (topSigned : TopIndex → Option (Randomness × Encoding))
    (request : SignRequest) (encoding : ChainIndex → Digit) (signature : Signature)
    (state : GlobalCausalHashState) :
    (globalSignatureFullRevealResult table topSigned request encoding signature
      state).2.keygenCache = state.keygenCache := by
  unfold globalSignatureFullRevealResult
  cases topSigned (topKeyOf request.leafIndex) with
  | none => rfl
  | some signed =>
      simp only
      rw [globalSignatureRevealResult_keygenCache, globalSignatureRevealResult_keygenCache]

def ProgrammedGlobalChainKeygenView.keyResult
    (view : ProgrammedGlobalChainKeygenView) :
    (PublicKey × SecretKey) × QueryCache HashSpec :=
  ((view.publicKey, view.secretKey), view.cache)

theorem actualGlobalChainKeygen_support_keyResult
    (view : ProgrammedGlobalChainKeygenView)
    (hview : view ∈ support actualGlobalChainKeygen) :
    view.keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅) := by
  unfold actualGlobalChainKeygen at hview
  rw [mem_support_bind_iff] at hview
  obtain ⟨keyResult, hkeyResult, hpure⟩ := hview
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst view
  exact hkeyResult

theorem trajectoryProgrammedGlobalChainKeygen_support_keyResult
    (view : ProgrammedGlobalChainKeygenView)
    (hview : view ∈ support trajectoryProgrammedGlobalChainKeygen) :
    view.keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅) := by
  apply actualGlobalChainKeygen_support_keyResult view
  exact (OracleComp.support_eq_of_evalDistEq
    evalDist_actualGlobalChainKeygen_eq_trajectoryProgrammed).symm.subset hview

theorem trajectoryProgrammedGlobalChainKeygen_support_treeCacheStable
    (view : ProgrammedGlobalChainKeygenView)
    (hview : view ∈ support trajectoryProgrammedGlobalChainKeygen) :
    TreeCacheStable view.secretKey.parameter view.secretKey.chainStart
      view.cache :=
  keygen_support_treeCacheStable view.keyResult
    (trajectoryProgrammedGlobalChainKeygen_support_keyResult view hview)

theorem trajectoryProgrammedGlobalChainKeygen_support_topCacheStable
    (view : ProgrammedGlobalChainKeygenView)
    (hview : view ∈ support trajectoryProgrammedGlobalChainKeygen) :
    TopCacheStable view.secretKey view.cache :=
  keygen_support_topCacheStable view.keyResult
    (trajectoryProgrammedGlobalChainKeygen_support_keyResult view hview)

def ProgrammedGlobalChainKeygenStableRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase) : Prop :=
  ProgrammedGlobalChainKeygenRelation left right ∧
    TreeCacheStable left.secretKey.parameter left.secretKey.chainStart
      left.cache ∧
    TreeCacheStable right.1.secretKey.parameter right.1.secretKey.chainStart
      right.1.cache ∧
    TopCacheStable left.secretKey left.cache ∧
    TopCacheStable right.1.secretKey right.1.cache

theorem keygen_parameter_eq
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeyResult : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅)) :
    keyResult.1.1.parameter = keyResult.1.2.parameter := by
  obtain ⟨parameter, secret, topSecret, topBase, root, hkey, _hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hkeyResult
  rw [hkey]
  rfl

theorem LayerSignature.eq_of_fields
    (left right : LayerSignature)
    (hrandomness : left.randomness = right.randomness)
    (hchainValue : left.chainValue = right.chainValue)
    (hauthPath : left.authPath = right.authPath) :
    left = right := by
  cases left
  cases right
  simp_all

/-- When its bottom tree is signed, a signature replayed from one key generation is the one the
other key generation's signer writes the revealed table values into. -/
theorem keygenViews_signWithEncoding_eq_globalReveal
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (hrel : ProgrammedGlobalChainKeygenStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (_hrightSupport : right.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (leftCache rightCache : QueryCache HashSpec)
    (hleftLe : left.cache ≤ leftCache)
    (hrightLe : right.1.cache ≤ rightCache)
    (request : SignRequest) (randomness : Randomness) (encoding : Encoding)
    (rightState : GlobalCausalHashState)
    (topRandomness : Randomness) (topEncoding : Encoding)
    (htop : left.secretKey.topSigned (topKeyOf request.leafIndex) =
      some (topRandomness, topEncoding)) :
    Concrete.CacheReplay.signWithEncoding leftCache left.secretKey
        request.leafIndex randomness encoding =
      (globalSignatureFullRevealResult right.2 right.1.secretKey.topSigned request encoding
        (Concrete.CacheReplay.signWithEncoding rightCache right.1.secretKey
          request.leafIndex randomness encoding) rightState).1 := by
  have hleftKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    left hleftSupport
  have hrightTop : right.1.secretKey.topSigned (topKeyOf request.leafIndex) =
      some (topRandomness, topEncoding) := by
    rw [← hrel.1.2.2.1]
    exact htop
  have htable : globalKeygenChainValueTable left.cache left.secretKey = right.2 := by
    rw [trajectoryProgrammedGlobalChainKeygen_support_table left hleftSupport, hrel.1.1]
  unfold globalSignatureFullRevealResult
  rw [hrightTop]
  simp only
  apply Signature.eq_of_fields
  · rw [globalSignatureRevealResult_randomness, globalSignatureRevealResult_randomness]
    rfl
  · funext chain
    rw [globalSignatureRevealResult_inr_chainValue]
    refine Eq.trans ?_ (globalSignatureRevealResult_allChains_chainValue right.2
      (.inl request.leafIndex) encoding _ rightState chain).symm
    have hchain :=
      Concrete.CacheReplay.signWithEncoding_chainValue_eq_keygenChainValueTable
        left.keyResult hleftKey leftCache hleftLe request.leafIndex randomness
          encoding chain
    rw [show (Concrete.CacheReplay.signWithEncoding leftCache left.secretKey
        request.leafIndex randomness encoding).chainValue chain =
      keygenChainValueTable left.cache left.secretKey chain
        (.inl request.leafIndex, encoding chain) by
          simpa [ProgrammedGlobalChainKeygenView.keyResult] using hchain]
    rw [← htable]
    rfl
  · funext level
    calc
      (Concrete.CacheReplay.signWithEncoding leftCache left.secretKey
          request.leafIndex randomness encoding).authPath level =
        Concrete.CacheReplay.authenticationPath left.cache left.secretKey
          request.leafIndex level := by
            rw [Concrete.CacheReplay.signWithEncoding]
            exact congrFun (hrel.2.1.authenticationPath_eq left.secretKey
              left.cache leftCache hleftLe request.leafIndex).symm level
      _ = Concrete.CacheReplay.authenticationPath right.1.cache
          right.1.secretKey request.leafIndex level :=
            congrFun (hrel.1.2.2.2.1 request.leafIndex) level
      _ = _ := by
        rw [globalSignatureRevealResult_authPath, globalSignatureRevealResult_authPath]
        change Concrete.CacheReplay.authenticationPath right.1.cache
            right.1.secretKey request.leafIndex level =
          Concrete.CacheReplay.authenticationPath rightCache
            right.1.secretKey request.leafIndex level
        exact congrFun (hrel.2.2.1.authenticationPath_eq right.1.secretKey
          right.1.cache rightCache hrightLe request.leafIndex) level
  · have hleftTop := hrel.2.2.2.1 leftCache hleftLe (topKeyOf request.leafIndex)
    have hrightTopStable := hrel.2.2.2.2 rightCache hrightLe (topKeyOf request.leafIndex)
    apply LayerSignature.eq_of_fields
    · rw [globalSignatureRevealResult_inr_topRandomness, globalSignatureRevealResult_inl_top]
      change (Concrete.CacheReplay.topPartFromCache leftCache left.secretKey
          (topKeyOf request.leafIndex)).randomness =
        (Concrete.CacheReplay.topPartFromCache rightCache right.1.secretKey
          (topKeyOf request.leafIndex)).randomness
      simp [Concrete.CacheReplay.topPartFromCache, htop, hrightTop]
    · funext chain
      refine Eq.trans ?_ (globalSignatureRevealResult_allChains_chainValue right.2
        (.inr (topKeyOf request.leafIndex)) topEncoding _ _ chain).symm
      change (Concrete.CacheReplay.topPartFromCache leftCache left.secretKey
          (topKeyOf request.leafIndex)).chainValue chain = _
      have hchain := Concrete.CacheReplay.topPartFromCache_chainValue_eq_keygenChainValueTable
        left.keyResult hleftKey leftCache hleftLe (topKeyOf request.leafIndex) topRandomness
        topEncoding htop chain
      rw [show (Concrete.CacheReplay.topPartFromCache leftCache left.secretKey
          (topKeyOf request.leafIndex)).chainValue chain =
        keygenChainValueTable left.cache left.secretKey chain
          (.inr (topKeyOf request.leafIndex), topEncoding chain) by
            simpa [ProgrammedGlobalChainKeygenView.keyResult] using hchain, ← htable]
      rfl
    · funext level
      rw [globalSignatureRevealResult_inr_topAuthPath, globalSignatureRevealResult_inl_top]
      change (Concrete.CacheReplay.topPartFromCache leftCache left.secretKey
          (topKeyOf request.leafIndex)).authPath level =
        (Concrete.CacheReplay.topPartFromCache rightCache right.1.secretKey
          (topKeyOf request.leafIndex)).authPath level
      rw [← hleftTop, ← hrightTopStable]
      simp only [Concrete.CacheReplay.topPartFromCache, htop, hrightTop]
      exact hrel.1.2.2.2.2 (topKeyOf request.leafIndex) level.val

def GlobalSigningComparableHashInput
    (parameter : PublicParameter) (input : HashInput) : Prop :=
  ∃ leafIndex message randomness,
    input = Concrete.CacheView.encodingInput parameter leafIndex
      (message, randomness)

def GlobalSigningRevealsAgree
    (state : GlobalCausalHashState) : Prop :=
  ∀ index value, state.revealed index = some value → table index = value

theorem GlobalSigningRevealsAgree.setCache
    {table : GlobalChainValueIndex → Digest}
    {state : GlobalCausalHashState}
    (hagrees : GlobalSigningRevealsAgree table state)
    (cache : QueryCache HashSpec) :
    GlobalSigningRevealsAgree table { state with cache := cache } :=
  hagrees

theorem GlobalSigningRevealsAgree.recordReveal
    {table : GlobalChainValueIndex → Digest}
    {state : GlobalCausalHashState}
    (hagrees : GlobalSigningRevealsAgree table state)
    (index : GlobalChainValueIndex) :
    GlobalSigningRevealsAgree table
      (state.recordReveal index (table index)) := by
  intro candidate value hvalue
  by_cases heq : candidate = index
  · subst candidate
    simp [GlobalCausalHashState.recordReveal] at hvalue
    exact hvalue
  · simp [GlobalCausalHashState.recordReveal,
      Function.update_of_ne heq] at hvalue
    exact hagrees candidate value hvalue

theorem GlobalSigningRevealsAgree.globalSignatureRevealResult
    {table : GlobalChainValueIndex → Digest}
    {state : GlobalCausalHashState}
    (hagrees : GlobalSigningRevealsAgree table state)
    (key : ChainKey) (encoding : ChainIndex → Digit)
    (chains : List ChainIndex) (signature : Signature) :
    GlobalSigningRevealsAgree table
      (globalSignatureRevealResult table key encoding chains signature state).2 := by
  induction chains generalizing signature state with
  | nil => exact hagrees
  | cons chain chains ih =>
      apply ih
      exact hagrees.recordReveal (chain, key, encoding chain)

theorem GlobalSigningRevealsAgree.globalSignatureFullRevealResult
    {table : GlobalChainValueIndex → Digest}
    {state : GlobalCausalHashState}
    (hagrees : GlobalSigningRevealsAgree table state)
    (topSigned : TopIndex → Option (Randomness × Encoding))
    (request : SignRequest) (encoding : ChainIndex → Digit) (signature : Signature) :
    GlobalSigningRevealsAgree table
      (globalSignatureFullRevealResult table topSigned request encoding signature state).2 := by
  unfold XmssSecurity.CappedChain.globalSignatureFullRevealResult
  cases topSigned (topKeyOf request.leafIndex) with
  | none => exact hagrees
  | some signed =>
      exact (hagrees.globalSignatureRevealResult (.inl request.leafIndex) encoding allChains
        signature).globalSignatureRevealResult (.inr (topKeyOf request.leafIndex)) signed.2
          allChains _

def ProgrammedGlobalChainKeygenFullCacheRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase) : Prop :=
  ProgrammedGlobalChainKeygenRelation left right ∧
    ∃ leftEndpoints rightEndpoints,
      GlobalTreeCacheCorrespondence left.secretKey.parameter leftEndpoints
        rightEndpoints left.cache right.1.cache ∧
      ReplayEndpointsMatch left.secretKey.parameter left.secretKey.keyChainStart
        leftEndpoints left.cache ∧
      ReplayEndpointsMatch right.1.secretKey.parameter
        right.1.secretKey.keyChainStart rightEndpoints right.1.cache

def GlobalTreeSigningCacheRelation
    (parameter : PublicParameter)
    (leftStart rightStart : ChainKey → ChainIndex → Digest)
    (leftCache rightCache : QueryCache HashSpec) : Prop :=
  ∃ leftEndpoints rightEndpoints,
    GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints
      leftCache rightCache ∧
    ReplayEndpointsMatch parameter leftStart leftEndpoints leftCache ∧
    ReplayEndpointsMatch parameter rightStart rightEndpoints rightCache

def ProgrammedGlobalChainKeygenFullCacheStableRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase) : Prop :=
  ProgrammedGlobalChainKeygenFullCacheRelation left right ∧
    TreeCacheStable left.secretKey.parameter left.secretKey.chainStart
      left.cache ∧
    TreeCacheStable right.1.secretKey.parameter right.1.secretKey.chainStart
      right.1.cache ∧
    TopCacheStable left.secretKey left.cache ∧
    TopCacheStable right.1.secretKey right.1.cache ∧
    GlobalTreeSigningCacheRelation left.secretKey.parameter
      left.secretKey.keyChainStart right.1.secretKey.keyChainStart left.cache
        right.1.cache

theorem ProgrammedGlobalChainKeygenFullCacheStableRelation.toStable
    {left : ProgrammedGlobalChainKeygenView}
    {right : KeygenViewWithBase}
    (hrel : ProgrammedGlobalChainKeygenFullCacheStableRelation left right) :
    ProgrammedGlobalChainKeygenStableRelation left right :=
  ⟨hrel.1.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1⟩

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedGlobalCausalUniformTrace.lean
section

@[expose] public section

/-!
# Uniform queries of the causal simulation leave no trace

Run eagerly from a table (`RevealProbeOracleSimulation.eagerTraceImpl`), a uniform query of the
causal simulation (`globalCausalUniformImpl`) is a plain uniform sample: it keeps the causal state
and logs no action (`simulate_eagerTrace_globalCausalUniformImpl`). `CappedGlobalChainHighCoverage`
uses it.
-/

open OracleComp OracleSpec

namespace XmssSecurity.CappedChain

theorem simulate_eagerTrace_globalCausalUniformImpl
    (table : GlobalChainValueIndex → Digest) (n : Nat)
    (state : GlobalCausalHashState) :
    (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
      ((globalCausalUniformImpl n).run state)).run =
      (fun output => ((output, state),
        ([] : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex))) <$>
          (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
  unfold globalCausalUniformImpl
  rw [OracleComp.liftM_run_StateT, simulateQ_bind]
  simp [RevealProbeOracleSimulation.uniformQuery,
    RevealProbeOracleSimulation.eagerTraceImpl,
    RevealProbeOracleSimulation.eagerImpl,
    RevealProbeOracleSimulation.traceFragment,
    WriterT.run_tell,
    map_eq_bind_pure_comp]

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/PrecomputedKeyConsistency.lean
section

@[expose] public section

/-!
# A precomputed key agrees with its key generation cache

`PrecomputedKeyConsistent` says the precomputed signer's output for any leaf index, randomizer and
encoding equals its replay `Concrete.CacheReplay.signWithEncoding` from any cache extending the key
generation cache. Every key of `Concrete.precomputedKeygen` is consistent with its cache
(`Concrete.precomputedKeygen_support_consistent`), whose support corresponds to that of the lazy
`Concrete.keygen` (`Concrete.precomputedKeygen_support_oldKeygen`,
`Concrete.oldKeygen_support_materializedPrecomputedKeygen`). The key generation cache holds no
bottom encoding input and, per chain and step, exactly the input on the honest walk
(`Concrete.precomputedKeygen_cache_has_chainInput`,
`Concrete.precomputedKeygen_cache_chainInput_eq_none_of_ne`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

def PrecomputedKeyConsistent (keygenCache : QueryCache HashSpec)
    (secretKey : SecretKey) : Prop :=
  ∀ largerCache, keygenCache ≤ largerCache →
    ∀ leafIndex randomness encoding,
      Concrete.precomputedSignWithEncoding secretKey leafIndex randomness encoding =
        Concrete.CacheReplay.signWithEncoding largerCache secretKey leafIndex randomness encoding

theorem Concrete.precomputedKeygen_support_oldKeygen
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅)) :
    ((keyResult.1.1, Concrete.erasePrecomputation keyResult.1.2), keyResult.2) ∈
      support ((simulateQ romImpl Concrete.keygen).run ∅) := by
  have hmapped : ((Concrete.erasePrecomputedKeyResult keyResult.1, keyResult.2)) ∈
      support ((simulateQ romImpl
        (Concrete.erasePrecomputedKeyResult <$> Concrete.precomputedKeygen)).run ∅) := by
    rw [simulateQ_map, StateT.run_map, support_map]
    exact ⟨keyResult, hmem, rfl⟩
  rw [Concrete.erasePrecomputedKeygen_eq_keygen] at hmapped
  exact hmapped

theorem Concrete.oldKeygen_support_materializedPrecomputedKeygen
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅)) :
    Concrete.materializeCachedKeyResult keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) := by
  rw [← OracleComp.support_eq_of_evalDistEq
    Concrete.evalDist_materialized_keygen_eq_precomputedKeygen]

  rw [support_map]
  exact ⟨keyResult, hmem, rfl⟩

theorem Concrete.precomputedKeygen_support_secretKey_components
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅)) :
    ∃ parameter secret topSecret topSigned,
      keyResult.1.2 = Concrete.precomputedSecretKey parameter secret topSecret topSigned keyResult.2 := by
  unfold Concrete.precomputedKeygen at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨parameter, parameterCache⟩, hparameter, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨secret, secretCache⟩, hsecret, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨topSecret, topSecretCache⟩, htopSecret, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨topBase, topBaseCache⟩, htopBase, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨result, resultCache⟩, hresult, hout⟩ := hmem
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hout
  subst keyResult
  have h1 : parameterCache = ∅ :=
    xmssRom_lift_probComp_cache_eq Concrete.samplePublicParameter ∅ (parameter, parameterCache) hparameter
  have h2 : secretCache = parameterCache :=
    xmssRom_lift_probComp_cache_eq Concrete.sampleSecret parameterCache (secret, secretCache) hsecret
  have h3 : topSecretCache = secretCache :=
    xmssRom_lift_probComp_cache_eq Concrete.sampleTopSecret secretCache (topSecret, topSecretCache)
      htopSecret
  have h4 : topBaseCache = topSecretCache :=
    xmssRom_lift_probComp_cache_eq Concrete.sampleTopBase topSecretCache (topBase, topBaseCache) htopBase
  let honest : OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))) :=
    Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key))
  have hroute :
      simulateQ romImpl (liftM honest.withQueryLog) =
        simulateQ (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
          honest.withQueryLog := by
    simp only [romImpl]
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) honest.withQueryLog
  rw [hroute, h4, h3, h2, h1] at hresult
  have hcache := hashCacheOfLog_eq_finalCache_of_empty honest (result, resultCache) hresult
  exact ⟨parameter, secret, topSecret, result.1.2, by simp only; rw [hcache]⟩
/-- Every bottom chain walk from its start ran inside key generation. -/
theorem Concrete.keygen_runsBelow_chainWalk
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (leafIndex : LeafIndex) (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    Concrete.CacheReplay.RunsBelow
      (Concrete.chainWalk keyResult.1.2.parameter leafIndex chain 0 steps
        (keyResult.1.2.chainStart leafIndex chain) : OracleComp HashSpec Digest) keyResult.2 := by
  obtain ⟨parameter, secret, topSecret, topBase, result, hkey, hresult⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey]
  exact Concrete.CacheReplay.honestKeygen_runsBelow_chainWalk hresult leafIndex chain steps hsteps

/-- A chain step's input is cached by every run of the walk through it. -/
theorem Concrete.CacheReplay.RunsBelow.chainInput_cached {parameter : PublicParameter}
    {leafIndex : LeafIndex} {chain : ChainIndex} {value : Digest} {cache : QueryCache HashSpec}
    (step : ChainStep)
    (hrun : Concrete.CacheReplay.RunsBelow
      (Concrete.chainWalk parameter leafIndex chain 0 (step.val + 1) value :
        OracleComp HashSpec Digest) cache) :
    ∃ output, cache
      (Concrete.CacheView.chainInput parameter leafIndex chain step
        (Wots.walk (Concrete.CacheView.chainStep cache parameter leafIndex chain)
          0 step.val value)) = some output := by
  obtain ⟨beforeCache, afterCache, digest, hmem, hafter⟩ := hrun
  rw [Concrete.chainWalk] at hmem
  obtain ⟨previous, middleCache, hprevious, hrest, hmiddleLe⟩ :=
    Concrete.CacheReplay.runsBelow_bind_left hmem
  have hstep : 0 + step.val < chainLength - 1 := by simp
  simp only [hstep, ↓reduceDIte] at hrest
  obtain ⟨output, hcached, _⟩ := Concrete.CacheReplay.tweakableHash_query_cached parameter _ _
    middleCache afterCache digest hrest
  have hwalk := Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.chainWalk parameter leafIndex chain 0 step.val value : OracleComp HashSpec Digest)
    beforeCache middleCache cache previous hprevious (hmiddleLe.trans hafter)
  rw [Concrete.CacheReplay.eval_chainWalk] at hwalk
  refine ⟨output, ?_⟩
  rw [hwalk]
  have hposition : (⟨0 + step.val, hstep⟩ : ChainStep) = step := Fin.ext (by simp)
  rw [hposition] at hcached
  exact hafter hcached

/-- The honest top signature of a precomputed key is its replay from the key-generation cache. -/
theorem Concrete.precomputed_topPart_eq (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (topSecret : TopIndex → ChainIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding)) (cache : QueryCache HashSpec)
    (key : TopIndex) :
    Concrete.topPart (Concrete.precomputedSecretKey parameter secret topSecret topSigned cache) key =
      Concrete.CacheReplay.topPartFromCache cache
        (Concrete.precomputedSecretKey parameter secret topSecret topSigned cache) key := by
  unfold Concrete.topPart Concrete.CacheReplay.topPartFromCache
  rcases (Concrete.precomputedSecretKey parameter secret topSecret topSigned cache).topSigned key with
    _ | ⟨randomness, encoding⟩
  · rfl
  · dsimp only
    congr 1
    · funext chain
      simp [Concrete.precomputedSecretKey, Concrete.honestTopValues, Wots.signChain]
    · funext level
      simp [Concrete.precomputedSecretKey, Concrete.honestTopPath, level.isLt]

theorem Concrete.precomputedKeygen_support_consistent
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅)) :
    PrecomputedKeyConsistent keyResult.2 keyResult.1.2 := by
  obtain ⟨parameter, secret, topSecret, topSigned, hsecretKey⟩ :=
    Concrete.precomputedKeygen_support_secretKey_components keyResult hmem
  have hold := Concrete.precomputedKeygen_support_oldKeygen keyResult hmem
  have hstable := keygen_support_treeCacheStable _ hold
  have htopStable := keygen_support_topCacheStable _ hold
  intro largerCache hle leafIndex randomness encoding
  have hchains (chain : ChainIndex) :=
    (Concrete.keygen_runsBelow_chainWalk _ hold leafIndex chain (encoding chain).val
      (Nat.le_pred_of_lt (encoding chain).isLt)).eval_eq largerCache hle
  rw [hsecretKey] at hstable htopStable hchains ⊢
  unfold Concrete.precomputedSignWithEncoding Concrete.CacheReplay.signWithEncoding
  congr 1
  · rw [Concrete.CacheReplay.precomputedSignedChainValues_eq]
    funext chain
    have hchain := hchains chain
    rw [Concrete.CacheReplay.eval_chainWalk, Concrete.CacheReplay.eval_chainWalk] at hchain
    exact hchain
  · rw [Concrete.CacheReplay.precomputedAuthenticationPath_eq]
    exact CappedChain.TreeCacheStable.authenticationPath_eq
      (Concrete.precomputedSecretKey parameter secret topSecret topSigned keyResult.2) keyResult.2
      hstable largerCache hle leafIndex
  · rw [Concrete.precomputed_topPart_eq]
    exact htopStable largerCache hle (topKeyOf leafIndex)
theorem Concrete.precomputedKeygen_cache_none_encodingInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (targetLeafIndex : LeafIndex) (targetInput : Message × Randomness) :
    keyResult.2
      (Concrete.CacheView.encodingInput keyResult.1.2.parameter targetLeafIndex targetInput) =
        none := by
  let oldKeyResult : (PublicKey × SecretKey) × QueryCache HashSpec :=
    ((keyResult.1.1, Concrete.erasePrecomputation keyResult.1.2), keyResult.2)
  have hold := Concrete.precomputedKeygen_support_oldKeygen keyResult hmem
  exact Concrete.keygen_cache_none_encodingInput oldKeyResult hold targetLeafIndex targetInput

theorem Concrete.precomputedKeygen_chainWalk_eq_of_cache_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) (chain : ChainIndex) (steps : Nat)
    (hsteps : steps ≤ chainLength - 1) :
    Wots.walk
        (Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
        0 steps (keyResult.1.2.chainStart leafIndex chain) =
      Wots.walk
        (Concrete.CacheView.chainStep largerCache keyResult.1.2.parameter leafIndex chain)
        0 steps (keyResult.1.2.chainStart leafIndex chain) := by
  have heval := (Concrete.keygen_runsBelow_chainWalk _
    (Concrete.precomputedKeygen_support_oldKeygen keyResult hmem) leafIndex chain steps
    hsteps).eval_eq largerCache hle
  rw [Concrete.CacheReplay.eval_chainWalk, Concrete.CacheReplay.eval_chainWalk] at heval
  exact heval
theorem Concrete.precomputedKeygen_cache_has_chainInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep) :
    ∃ output, keyResult.2
      (Concrete.CacheView.chainInput keyResult.1.2.parameter leafIndex chain step
        (Wots.walk
          (Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
          0 step.val (keyResult.1.2.chainStart leafIndex chain))) = some output :=
  (Concrete.keygen_runsBelow_chainWalk _ (Concrete.precomputedKeygen_support_oldKeygen keyResult hmem)
    leafIndex chain (step.val + 1) step.isLt).chainInput_cached step
theorem Concrete.precomputedKeygen_cache_chainInput_eq_none_of_ne
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep) (value : Digest)
    (hne : value ≠ Wots.walk
      (Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
      0 step.val (keyResult.1.2.chainStart leafIndex chain)) :
    keyResult.2
      (Concrete.CacheView.chainInput keyResult.1.2.parameter leafIndex chain step value) = none := by
  obtain ⟨honestOutput, hhonest⟩ :=
    Concrete.precomputedKeygen_cache_has_chainInput keyResult hmem leafIndex chain step
  cases hcandidate : keyResult.2
      (Concrete.CacheView.chainInput keyResult.1.2.parameter leafIndex chain step value) with
  | none => rfl
  | some candidateOutput =>
      exfalso
      apply hne
      apply Concrete.CacheView.chainInput_injective keyResult.1.2.parameter leafIndex chain step
      exact Concrete.keygen_cache_unique_chainAddress _
        (Concrete.precomputedKeygen_support_oldKeygen keyResult hmem) leafIndex chain step _ _
        candidateOutput honestOutput
        ((atHashAddress_tweakableHashInput_iff keyResult.1.2.parameter _ _ _).2 rfl)
        ((atHashAddress_tweakableHashInput_iff keyResult.1.2.parameter _ _ _).2 rfl) hcandidate hhonest
theorem Concrete.precomputedKeygen_cache_has_chainValue_preimage
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (leafIndex : LeafIndex) (chain : ChainIndex) (digit : Digit)
    (hpositive : 0 < digit.val) :
    ∃ previous : ChainStep, ∃ output,
      previous.val + 1 = digit.val ∧
      keyResult.2
        (Concrete.CacheView.chainInput keyResult.1.2.parameter leafIndex chain previous
          (Wots.walk
            (Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
            0 previous.val (keyResult.1.2.chainStart leafIndex chain))) = some output ∧
      truncateHash output =
        Wots.signChain
          (Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
          digit (keyResult.1.2.chainStart leafIndex chain) := by
  let previous : ChainStep := ⟨digit.val - 1, by
    have hdigit := digit.isLt
    omega⟩
  obtain ⟨output, hcached⟩ :=
    Concrete.precomputedKeygen_cache_has_chainInput keyResult hmem leafIndex chain previous
  refine ⟨previous, output, by dsimp only [previous]; omega, hcached, ?_⟩
  let step := Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain
  calc
    truncateHash output = Concrete.CacheView.digestAt keyResult.2
        (Concrete.CacheView.chainInput keyResult.1.2.parameter leafIndex chain previous
          (Wots.walk step 0 previous.val
            (keyResult.1.2.chainStart leafIndex chain))) :=
      (Concrete.CacheView.digestAt_eq_of_cache_eq_some hcached).symm
    _ = step previous.val
        (Wots.walk step 0 previous.val (keyResult.1.2.chainStart leafIndex chain)) := by
      symm
      exact Concrete.CacheView.chainStep_eq keyResult.2 keyResult.1.2.parameter leafIndex chain
        previous.val _ previous.isLt
    _ = Wots.signChain step digit (keyResult.1.2.chainStart leafIndex chain) := by
      unfold Wots.signChain
      rw [show digit.val = previous.val + 1 by dsimp only [previous]; omega]
      simp only [Wots.walk, zero_add]
end XmssSecurity
end

end

-- XmssSecurity/Proof/PrecomputedBoundedSign.lean
section

@[expose] public section

/-!
# A signature of the precomputed signer is a cache replay

A successful run of the capped retry signer comes from one successful attempt whose cache lies
below the final one (`Concrete.precomputedSignBoundedAttempts_success_origin`). Hence, for a key
consistent with its key generation cache (`PrecomputedKeyConsistent`), a signature that
`Concrete.precomputedCappedSign` returns is, in any larger cache, the replay
`Concrete.CacheReplay.signWithEncoding` of the encoding its digest decodes to
(`Concrete.precomputedCappedSign_success_replay`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

theorem Concrete.precomputedSignBoundedAttempts_success_origin
    (attempts trial : Nat) (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (base : Randomness)
    (initialCache finalCache : QueryCache HashSpec) (signature : Signature)
    (hmem : (some signature, finalCache) ∈ support
      ((simulateQ romImpl
        (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base attempts trial)).run
          initialCache)) :
    ∃ randomness attemptCache resultCache,
      (some signature, resultCache) ∈ support
        ((simulateQ randomOracle
          (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
            OracleComp HashSpec (Option Signature))).run attemptCache) ∧
      resultCache ≤ finalCache := by
  induction attempts generalizing trial initialCache finalCache signature with
  | zero =>
      simp [Concrete.precomputedSignBoundedAttempts] at hmem
  | succ attempts ih =>
      rw [Concrete.precomputedSignBoundedAttempts] at hmem
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨result, resultCache⟩, hattempt, hcontinue⟩ := hmem
      set randomness := base + BitVec.ofNat randomnessBits trial
      have hroute :
          simulateQ romImpl
              (liftM (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
                OracleComp HashSpec (Option Signature))) =
            simulateQ randomOracle
              (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
                OracleComp HashSpec (Option Signature)) := by
        change simulateQ (unifFwdImpl HashSpec + randomOracle)
            (liftM (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
              OracleComp HashSpec (Option Signature))) = _
        exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
          (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
          (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
            OracleComp HashSpec (Option Signature))
      rw [hroute] at hattempt
      cases result with
      | none =>
          exact ih (trial + 1) resultCache finalCache signature hcontinue
      | some found =>
          simp only [simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hcontinue
          obtain ⟨hsignature, hcache⟩ := hcontinue
          have hsignature' : signature = found := Option.some.inj hsignature
          subst found
          subst finalCache
          exact ⟨randomness, initialCache, resultCache, hattempt, le_rfl⟩

theorem Concrete.precomputedSignBoundedAttempts_success_replay
    (attempts trial : Nat) (secretKey : SecretKey) (request : SignRequest) (base : Randomness)
    (keygenCache initialCache resultCache largerCache : QueryCache HashSpec)
    (signature : Signature)
    (hconsistent : PrecomputedKeyConsistent keygenCache secretKey)
    (hkeygenLe : keygenCache ≤ largerCache)
    (hmem : (some signature, resultCache) ∈ support
      ((simulateQ romImpl
        (Concrete.precomputedSignBoundedAttempts secretKey request.leafIndex
          request.message base attempts trial)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ encoding,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash largerCache secretKey.parameter request.leafIndex
          (request.message, signature.randomness)) = some encoding ∧
      signature = Concrete.CacheReplay.signWithEncoding largerCache secretKey
        request.leafIndex signature.randomness encoding := by
  obtain ⟨randomness, attemptCache, finalAttemptCache, hattempt, hattemptLe⟩ :=
    Concrete.precomputedSignBoundedAttempts_success_origin attempts trial secretKey
      request.leafIndex request.message base initialCache resultCache signature hmem
  have heval := Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.precomputedSignAttempt secretKey request.leafIndex request.message randomness :
      OracleComp HashSpec (Option Signature)) attemptCache finalAttemptCache largerCache
      (some signature) hattempt (hattemptLe.trans hle)
  unfold Concrete.precomputedSignAttempt at heval
  simp only [evalWithAnswerFn_bind, Concrete.CacheReplay.eval_encodingHash] at heval
  split at heval
  · rename_i _ encoding hdecode
    simp only [evalWithAnswerFn_pure, Option.some.injEq] at heval
    have hrandomness : randomness = signature.randomness := by
      simpa only [Concrete.precomputedSignWithEncoding] using
        congrArg Signature.randomness heval
    refine ⟨encoding, ?_, ?_⟩
    · rw [← hrandomness]
      exact hdecode
    · rw [← hrandomness, ← heval]
      exact hconsistent largerCache hkeygenLe request.leafIndex randomness encoding
  · simp at heval

theorem Concrete.precomputedCappedSign_success_replay
    (secretKey : SecretKey) (request : SignRequest)
    (keygenCache initialCache resultCache largerCache : QueryCache HashSpec)
    (signature : Signature)
    (hconsistent : PrecomputedKeyConsistent keygenCache secretKey)
    (hkeygenLe : keygenCache ≤ largerCache)
    (hmem : (some signature, resultCache) ∈ support
      ((simulateQ romImpl
        (Concrete.precomputedCappedSign secretKey request.leafIndex
          request.message)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ encoding,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash largerCache secretKey.parameter request.leafIndex
          (request.message, signature.randomness)) = some encoding ∧
      signature = Concrete.CacheReplay.signWithEncoding largerCache secretKey
        request.leafIndex signature.randomness encoding := by
  rw [Concrete.precomputedCappedSign, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨base, baseCache⟩, hbase, hrest⟩ := hmem
  have hbaseCache : baseCache = initialCache :=
    xmssRom_lift_probComp_cache_eq Concrete.signingRandomness initialCache
      (base, baseCache) hbase
  subst baseCache
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨result, attemptsCache⟩, hattempts, hreturn⟩ := hrest
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hreturn
  obtain ⟨hresult, rfl⟩ := hreturn
  split at hresult
  · subst hresult
    exact Concrete.precomputedSignBoundedAttempts_success_replay signingAttemptLimit 0
      secretKey request base keygenCache initialCache resultCache largerCache signature
      hconsistent hkeygenLe hattempts hle
  · simp at hresult

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedSigningLogReplay.lean
section

@[expose] public section

/-!
# The detailed game's final cache replays the returned signatures

`cappedMappedAdversaryImpl` runs the adversary with the lazy random oracle and the capped signer,
logging the signing queries. Its cache only grows (`cappedMappedAdversary_cache_le`), and every
signature it returns is what any larger cache replays from the encoding its message digest decodes
to (`cappedMappedAdversary_signingLog_consistent`). So every execution of `detailedGameWithCache` is
`ConcreteOutcomeConsistent` in its final cache (`capped_detailed_execution_consistent`).
-/

open OracleComp OracleSpec ENNReal
open scoped BigOperators

namespace XmssSecurity

def SigningLogConsistent (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) : Prop :=
  ∀ request signature, SigningTranscript.Returned log request signature →
    ∃ encoding,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash cache secretKey.parameter request.leafIndex
          (request.message, signature.randomness)) = some encoding ∧
      signature = Concrete.CacheReplay.signWithEncoding cache secretKey
        request.leafIndex signature.randomness encoding

noncomputable def cappedMappedAdversaryImpl
    (_publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec)
      (WriterT (QueryLog SigningSpec) (StateT (QueryCache HashSpec) ProbComp)) :=
  romImpl.writerTMapBase
    (forwardOracles + signingOracle Concrete.scheme secretKey)

theorem cappedMappedAdversary_cache_le {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialCache : QueryCache HashSpec)
    (result : (α × QueryLog SigningSpec) × QueryCache HashSpec)
    (hmem : result ∈ support
      (((simulateQ (cappedMappedAdversaryImpl publicKey secretKey) computation).run).run
        initialCache)) :
    initialCache ≤ result.2 := by
  apply xmssRom_cache_le
    ((simulateQ (forwardOracles + signingOracle Concrete.scheme secretKey)
      computation).run) initialCache result
  rw [QueryImpl.simulateQ_writerTMapBase_run]
  exact hmem

theorem cappedMappedAdversary_signingLog_consistent {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialCache : QueryCache HashSpec)
    (result : (α × QueryLog SigningSpec) × QueryCache HashSpec)
    (hmem : result ∈ support
      (((simulateQ (cappedMappedAdversaryImpl publicKey secretKey) computation).run).run
        initialCache))
    (keygenCache largerCache : QueryCache HashSpec)
    (hconsistent : PrecomputedKeyConsistent keygenCache secretKey)
    (hkeygenLe : keygenCache ≤ largerCache) (hle : result.2 ≤ largerCache) :
    SigningLogConsistent largerCache secretKey result.1.2 := by
  induction computation using OracleComp.inductionOn generalizing initialCache result with
  | pure value =>
      simp only [simulateQ_pure, WriterT.run_pure', StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hmem
      subst result
      intro request signature hreturned
      obtain ⟨entry, hentry, _⟩ := hreturned
      simp at hentry
  | query_bind input next ih =>
      rw [simulateQ_bind] at hmem
      rw [WriterT.run_bind', StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨⟨output, queryLog⟩, middleCache⟩, hquery, hrestMapped⟩ := hmem
      rw [StateT.run_map, support_map] at hrestMapped
      obtain ⟨⟨⟨value, restLog⟩, finalCache⟩, hrest, heq⟩ := hrestMapped
      cases heq
      intro request signature hreturned
      obtain ⟨entry, hentry, hrequest, hsignature⟩ := hreturned
      change entry ∈ queryLog ++ restLog at hentry
      change finalCache ≤ largerCache at hle
      rw [List.mem_append] at hentry
      rcases hentry with hcurrent | hlater
      · cases input with
        | inl worldInput =>
            simp only [simulateQ_spec_query, cappedMappedAdversaryImpl,
              QueryImpl.writerTMapBase, QueryImpl.add_apply_inl, forwardOracles,
              WriterT.run_mk] at hquery
            erw [WriterT.run_liftM] at hquery
            rw [simulateQ_map, StateT.run_map, support_map] at hquery
            obtain ⟨⟨worldOutput, worldCache⟩, _hworld, heq⟩ := hquery
            cases heq
            simp at hcurrent
        | inr signingRequest =>
            simp only [simulateQ_spec_query, cappedMappedAdversaryImpl,
              QueryImpl.writerTMapBase, QueryImpl.add_apply_inr,
              signingOracle] at hquery
            rw [WriterT.run_mk] at hquery
            erw [QueryImpl.run_withLogging_apply] at hquery
            erw [simulateQ_bind] at hquery
            rw [StateT.run_bind, mem_support_bind_iff] at hquery
            obtain ⟨⟨signOutput, signCache⟩, hsign, hpure⟩ := hquery
            cases hpure
            simp only [List.mem_singleton] at hcurrent
            cases hcurrent
            simp only at hrequest hsignature
            have hmiddleFinal : signCache ≤ finalCache :=
              cappedMappedAdversary_cache_le publicKey secretKey (next signOutput)
                signCache ((value, restLog), finalCache) hrest
            rw [hrequest] at hsign
            rw [hsignature] at hsign
            change (some signature, signCache) ∈ support
              ((simulateQ romImpl
                (Concrete.precomputedCappedSign secretKey request.leafIndex
                  request.message)).run initialCache) at hsign
            apply Concrete.precomputedCappedSign_success_replay secretKey request
              keygenCache initialCache signCache largerCache signature hconsistent hkeygenLe
            · exact hsign
            · exact hmiddleFinal.trans hle
      · apply ih output middleCache ((value, restLog), finalCache) hrest hle
        exact ⟨entry, hlater, hrequest, hsignature⟩

theorem capped_detailed_execution_signingLog_consistent
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    SigningLogConsistent execution.2 execution.1.secretKey execution.1.signingLog := by
  have hgame := hmem
  unfold detailedGameWithCache detailedGameCore at hgame
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hgame
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, hkeygen, hrest⟩ := hgame
  unfold detailedGameAfterKeygen at hrest
  simp only at hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨⟨forgery, signingLog⟩, adversaryCache⟩, hadversary, hverifyRest⟩ := hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, hverify, hfinal⟩ := hverifyRest
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hfinal
  subst execution
  simp only
  have hadversary' : ((forgery, signingLog), adversaryCache) ∈ support
      (((simulateQ (cappedMappedAdversaryImpl publicKey secretKey)
        (adversary.main publicKey)).run).run keyCache) := by
    rw [cappedMappedAdversaryImpl]
    rw [← QueryImpl.simulateQ_writerTMapBase_run]
    exact hadversary
  have hcacheLe : adversaryCache ≤ finalCache :=
    xmssRom_cache_le _ adversaryCache (verified, finalCache) hverify
  have hkeygen' : ((publicKey, secretKey), keyCache) ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) := by
    simpa only [Concrete.scheme] using hkeygen
  have hconsistent :=
    Concrete.precomputedKeygen_support_consistent
      ((publicKey, secretKey), keyCache) hkeygen'
  have hkeygenLeAdversary : keyCache ≤ adversaryCache :=
    cappedMappedAdversary_cache_le publicKey secretKey (adversary.main publicKey)
      keyCache ((forgery, signingLog), adversaryCache) hadversary'
  exact cappedMappedAdversary_signingLog_consistent publicKey secretKey
    (adversary.main publicKey) keyCache ((forgery, signingLog), adversaryCache)
    hadversary' keyCache finalCache hconsistent
      (hkeygenLeAdversary.trans hcacheLe) hcacheLe

theorem capped_detailed_execution_consistent
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    ConcreteOutcomeConsistent execution.2 execution.1 :=
  capped_detailed_execution_consistent_of_signing adversary execution hmem
    (capped_detailed_execution_signingLog_consistent adversary execution hmem)

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedLeafOrientation.lean
section

@[expose] public section

/-!
# A leaf bad event is a fresh collision with key generation's leaf

`keygenLeafTargetInput` sends a leaf input to the honest leaf input key generation cached at its
leaf index. After a supported key generation, the bottom leaf bad event of a game
(`OutcomeBadEventOccurs` at `.leaf`) is an adaptive fresh digest collision between key generation's
cache and the final cache against that target (`leaf_event_afterKeygen_orientation`, in the sense of
`Rom.AdaptiveFreshDigestCollisionWith`). At a signed leaf index the signed endpoints are the honest
WOTS public key (`signed_recoveredEndpoints_eq_oneTimePublicKey`), at an unsigned one the event is a
collision with it (`fresh_leaf_badEvent_is_collision`), and the forged leaf input, which
verification caches, is absent after key generation (`leafCollision_afterKeygen_orientation`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.CappedLeaf


/-- Map a leaf input to the honest leaf input fixed by key generation at the same leaf index. -/
noncomputable def keygenLeafTargetInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (input : HashInput) : HashInput :=
  if h : ∃ leafIndex endpoints,
      input = Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints then
    Concrete.CacheView.leafInput secretKey.parameter h.choose
      (Concrete.CacheReplay.oneTimePublicKey cache secretKey.parameter
        secretKey.chainStart h.choose)
  else input

@[simp]
theorem keygenLeafTargetInput_leafInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (leafIndex : LeafIndex) (endpoints : ChainIndex → Digest) :
    keygenLeafTargetInput secretKey cache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints) =
      Concrete.CacheView.leafInput secretKey.parameter leafIndex
        (Concrete.CacheReplay.oneTimePublicKey cache secretKey.parameter
          secretKey.chainStart leafIndex) := by
  unfold keygenLeafTargetInput
  split
  · rename_i h
    obtain ⟨chosenEndpoints, hinput⟩ := h.choose_spec
    have hleafIndex : h.choose = leafIndex := by
      have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
        (hinput.trans rfl)
      simp only [HashDomain.leaf.injEq] at hdomain
      exact hdomain.symm
    rw [hleafIndex]
  · rename_i h
    exfalso
    exact h ⟨leafIndex, endpoints, rfl⟩

attribute [irreducible] keygenLeafTargetInput

theorem detailedGameAfterKeygen_keys_eq
    (adversary : Adversary) (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec) (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary publicKey secretKey)).run
          initialCache)) :
    execution.1.publicKey = publicKey ∧ execution.1.secretKey = secretKey := by
  unfold detailedGameAfterKeygen at hmem
  simp only at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨forgery, signingLog⟩, adversaryCache⟩, _hadversary, hverifyRest⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, _hverify, hfinal⟩ := hverifyRest
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hfinal
  cases hfinal
  exact ⟨rfl, rfl⟩

/-- Cache facts for one leaf collision assemble into the adaptive fresh-collision predicate. -/
theorem adaptiveFreshDigestCollisionWith_of_leafCollision
    (secretKey : SecretKey) (initialCache finalCache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (forgedEndpoints : ChainIndex → Digest)
    (forgedOutput honestOutput : HashOutput)
    (hforgedFinal : finalCache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex forgedEndpoints) =
        some forgedOutput)
    (hforgedInitial : initialCache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex forgedEndpoints) = none)
    (hhonestInitial : initialCache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex
        (Concrete.CacheReplay.oneTimePublicKey initialCache secretKey.parameter
          secretKey.chainStart leafIndex)) = some honestOutput)
    (hhonestFinal : finalCache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex
        (Concrete.CacheReplay.oneTimePublicKey initialCache secretKey.parameter
          secretKey.chainStart leafIndex)) = some honestOutput)
    (hstable : Concrete.CacheReplay.oneTimePublicKey finalCache secretKey.parameter
        secretKey.chainStart leafIndex =
      Concrete.CacheReplay.oneTimePublicKey initialCache secretKey.parameter
        secretKey.chainStart leafIndex)
    (hleafEquality : Concrete.CacheView.leafHash finalCache secretKey.parameter leafIndex
        forgedEndpoints =
      Concrete.CacheView.leafHash finalCache secretKey.parameter leafIndex
        (Concrete.CacheReplay.oneTimePublicKey finalCache secretKey.parameter
          secretKey.chainStart leafIndex)) :
    Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      (keygenLeafTargetInput secretKey initialCache) := by
  let forgedInput := Concrete.CacheView.leafInput secretKey.parameter leafIndex forgedEndpoints
  refine ⟨forgedInput, forgedOutput, honestOutput, hforgedFinal, hforgedInitial, ?_, ?_⟩
  · rw [show forgedInput = Concrete.CacheView.leafInput secretKey.parameter leafIndex
      forgedEndpoints by rfl]
    rw [keygenLeafTargetInput_leafInput]
    exact hhonestInitial
  · rw [show forgedInput = Concrete.CacheView.leafInput secretKey.parameter leafIndex
      forgedEndpoints by rfl]
    rw [keygenLeafTargetInput_leafInput]
    rw [Concrete.CacheView.digestAt_eq_of_cache_eq_some hforgedFinal,
      Concrete.CacheView.digestAt_eq_of_cache_eq_some hhonestFinal]
    unfold Concrete.CacheView.leafHash at hleafEquality
    rw [Concrete.CacheView.digestAt_eq_of_cache_eq_some hforgedFinal] at hleafEquality
    rw [hstable, Concrete.CacheView.digestAt_eq_of_cache_eq_some hhonestFinal] at hleafEquality
    exact hleafEquality

/-- A final-cache leaf collision against the honest WOTS public key is fresh after key generation. -/
theorem leafCollision_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (secretKey : SecretKey) (hsecret : secretKey = keyResult.1.2)
    (leafIndex : LeafIndex) (forgedEndpoints : ChainIndex → Digest) (forgedOutput : HashOutput)
    (hforgedCached : execution.2
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex forgedEndpoints) =
        some forgedOutput)
    (hleafCollision : Wots.HasLeafCollision
      (Concrete.CacheView.leafHash execution.2 secretKey.parameter leafIndex)
      forgedEndpoints
      (Concrete.CacheReplay.oneTimePublicKey execution.2 secretKey.parameter
        secretKey.chainStart leafIndex)) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenLeafTargetInput keyResult.1.2 keyResult.2) := by
  subst secretKey
  have hafterCacheLe := xmssRom_cache_le
    (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)
    keyResult.2 execution hafter
  have hkeygen' : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) := by
    simpa only [Concrete.scheme] using hkeygen
  let oldKeyResult : (PublicKey × SecretKey) × QueryCache HashSpec :=
    ((keyResult.1.1, Concrete.erasePrecomputation keyResult.1.2), keyResult.2)
  have holdKeygen : oldKeyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅) :=
    Concrete.precomputedKeygen_support_oldKeygen keyResult hkeygen'
  have honeTimeStable := (Concrete.keygen_oneTimePublicKey_eq_of_cache_le oldKeyResult
    holdKeygen execution.2 hafterCacheLe leafIndex).symm
  change Concrete.CacheReplay.oneTimePublicKey execution.2 keyResult.1.2.parameter
      keyResult.1.2.chainStart leafIndex =
    Concrete.CacheReplay.oneTimePublicKey keyResult.2 keyResult.1.2.parameter
      keyResult.1.2.chainStart leafIndex at honeTimeStable
  obtain ⟨honestOutput, hhonestCached⟩ :=
    Concrete.keygen_cache_has_leafInput oldKeyResult holdKeygen leafIndex
  change keyResult.2
      (Concrete.CacheView.leafInput keyResult.1.2.parameter leafIndex
        (Concrete.CacheReplay.oneTimePublicKey keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.chainStart leafIndex)) = some honestOutput at hhonestCached
  have hforgedInitial : keyResult.2
      (Concrete.CacheView.leafInput keyResult.1.2.parameter leafIndex forgedEndpoints) = none := by
    apply Concrete.keygen_cache_leafInput_eq_none_of_ne oldKeyResult holdKeygen leafIndex
      forgedEndpoints
    intro heq
    apply hleafCollision.1
    exact heq.trans honeTimeStable.symm
  exact adaptiveFreshDigestCollisionWith_of_leafCollision keyResult.1.2 keyResult.2
    execution.2 leafIndex forgedEndpoints forgedOutput honestOutput hforgedCached hforgedInitial
    hhonestCached (hafterCacheLe hhonestCached) honeTimeStable hleafCollision.2

/-- The leaf branch of a concrete fresh-leaf-index event is exactly a collision with the honest WOTS public key. -/
theorem fresh_leaf_badEvent_is_collision
    (cache : QueryCache HashSpec) (secretKey : SecretKey) (leafIndex : LeafIndex)
    (forgedEncoding : Encoding) (forgedSignature : Signature)
    (honestPath : Nat → Digest) (hforgedValid : TargetSum.Valid forgedEncoding)
    (hevent : Concrete.FreshLeafIndexBadEventOccurs cache secretKey.parameter leafIndex
      forgedEncoding forgedSignature (secretKey.chainStart leafIndex) honestPath
      hforgedValid .leaf) :
    Wots.HasLeafCollision
      (Concrete.CacheView.leafHash cache secretKey.parameter leafIndex)
      (recoveredEndpoints
        (fun chain => Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
        forgedEncoding forgedSignature.chainValue)
      (Concrete.CacheReplay.oneTimePublicKey cache secretKey.parameter
        secretKey.chainStart leafIndex) := by
  change Wots.HasLeafCollision
    (Concrete.CacheView.leafHash cache secretKey.parameter leafIndex)
    (recoveredEndpoints
      (fun chain => Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
      forgedEncoding forgedSignature.chainValue)
    (fun chain => Wots.walk
      (Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain) 0
      (chainLength - 1) (secretKey.chainStart leafIndex chain))
  simpa [Concrete.FreshLeafIndexBadEventOccurs, XmssSecurity.FreshLeafIndexBadEventOccurs,
    Wots.publicChain] using hevent

/-- A successful detailed execution caches the forged leaf for its uniquely decoded encoding. -/
theorem detailed_execution_verified_leaf_cached_as
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hgame : execution ∈ support (detailedGameWithCache Concrete.scheme adversary))
    (encoding : Encoding) (hverified : execution.1.verified = true)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some encoding) :
    ∃ output, execution.2
      (Concrete.CacheView.leafInput execution.1.secretKey.parameter execution.1.forgery.leafIndex
        (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep execution.2
            execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
          encoding execution.1.forgery.signature.chainValue)) = some output := by
  obtain ⟨actualEncoding, output, hactualDecode, hcached⟩ :=
    capped_detailed_execution_verified_leaf_cached adversary execution hgame hverified
  have hencoding : actualEncoding = encoding := by
    rw [hdecode] at hactualDecode
    exact Option.some.inj hactualDecode.symm
  subst actualEncoding
  exact ⟨output, hcached⟩

/-- A supported fresh leaf witness supplies both the verifier query and its concrete leaf collision. -/
theorem fresh_leaf_event_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (hevent : OutcomeBadEventOccurs execution.2 execution.1 .leaf)
    (hfresh : ∃ forgedEncoding,
      ∃ hforgedValid : TargetSum.Valid forgedEncoding,
      (¬ ∃ request signature,
        SigningTranscript.Returned execution.1.signingLog request signature ∧
          request.leafIndex = execution.1.forgery.leafIndex) ∧
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
          execution.1.forgery.leafIndex
          (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
          some forgedEncoding ∧
      Concrete.FreshLeafIndexBadEventOccurs execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex forgedEncoding execution.1.forgery.signature
        (execution.1.secretKey.chainStart execution.1.forgery.leafIndex)
        (Concrete.signaturePath
          (Concrete.CacheReplay.signWithEncoding execution.2 execution.1.secretKey
            execution.1.forgery.leafIndex execution.1.forgery.signature.randomness forgedEncoding))
        hforgedValid .leaf) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenLeafTargetInput keyResult.1.2 keyResult.2) := by
  obtain ⟨forgedEncoding, hforgedValid, _hunsigned, hforgedDecode, hleafEvent⟩ := hfresh
  have hkeys := detailedGameAfterKeygen_keys_eq adversary keyResult.1.1
    keyResult.1.2 keyResult.2 execution hafter
  have hgame : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary) := by
    unfold detailedGameWithCache detailedGameCore
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
    exact ⟨keyResult, hkeygen, hafter⟩
  obtain ⟨forgedOutput, hforgedCached⟩ :=
    detailed_execution_verified_leaf_cached_as adversary execution hgame
      forgedEncoding hevent.1 hforgedDecode
  let forgedEndpoints := recoveredEndpoints
    (fun chain => Concrete.CacheView.chainStep execution.2
      execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
    forgedEncoding execution.1.forgery.signature.chainValue
  apply leafCollision_afterKeygen_orientation adversary keyResult hkeygen execution
    hafter execution.1.secretKey hkeys.2 execution.1.forgery.leafIndex
      forgedEndpoints forgedOutput
  · simpa [forgedEndpoints] using hforgedCached
  · exact fresh_leaf_badEvent_is_collision execution.2 execution.1.secretKey
      execution.1.forgery.leafIndex forgedEncoding execution.1.forgery.signature
      (Concrete.signaturePath
        (Concrete.CacheReplay.signWithEncoding execution.2 execution.1.secretKey
          execution.1.forgery.leafIndex execution.1.forgery.signature.randomness
          forgedEncoding)) hforgedValid hleafEvent


theorem signed_recoveredEndpoints_eq_oneTimePublicKey
    (cache : QueryCache HashSpec) (secretKey : SecretKey) (leafIndex : LeafIndex)
    (signature : Signature) (encoding : Encoding)
    (hsignature : signature = Concrete.CacheReplay.signWithEncoding cache secretKey
      leafIndex signature.randomness encoding) :
    recoveredEndpoints
        (fun chain => Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
        encoding signature.chainValue =
      Concrete.CacheReplay.oneTimePublicKey cache secretKey.parameter
        secretKey.chainStart leafIndex := by
  rw [hsignature]
  funext chain
  change Wots.recoverChain
      (Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
      (encoding chain)
      (Wots.signChain (Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
        (encoding chain) (secretKey.chainStart leafIndex chain)) =
    Wots.publicChain (Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
      (secretKey.chainStart leafIndex chain)
  exact Wots.recover_signChain_eq_publicChain _ _ _

theorem same_leaf_badEvent_is_collision
    (cache : QueryCache HashSpec) (secretKey : SecretKey) (request : SignRequest)
    (signature forgedSignature : Signature) (forgedMessage : Message)
    (signedEncoding forgedEncoding : Encoding)
    (hsignedValid : TargetSum.Valid signedEncoding)
    (hsignature : signature = Concrete.CacheReplay.signWithEncoding cache secretKey
      request.leafIndex signature.randomness signedEncoding)
    (hevent : Concrete.SameLeafIndexBadEventOccurs cache secretKey.parameter request.leafIndex
      request.message forgedMessage signedEncoding forgedEncoding signature forgedSignature
      hsignedValid .leaf) :
    Wots.HasLeafCollision
      (Concrete.CacheView.leafHash cache secretKey.parameter request.leafIndex)
      (recoveredEndpoints
        (fun chain => Concrete.CacheView.chainStep cache secretKey.parameter
          request.leafIndex chain)
        forgedEncoding forgedSignature.chainValue)
      (Concrete.CacheReplay.oneTimePublicKey cache secretKey.parameter
        secretKey.chainStart request.leafIndex) := by
  change Wots.HasLeafCollision
    (Concrete.CacheView.leafHash cache secretKey.parameter request.leafIndex)
    (recoveredEndpoints
      (fun chain => Concrete.CacheView.chainStep cache secretKey.parameter request.leafIndex chain)
      forgedEncoding forgedSignature.chainValue)
    (recoveredEndpoints
      (fun chain => Concrete.CacheView.chainStep cache secretKey.parameter request.leafIndex chain)
      signedEncoding signature.chainValue) at hevent
  rw [signed_recoveredEndpoints_eq_oneTimePublicKey cache secretKey request.leafIndex
    signature signedEncoding hsignature] at hevent
  exact hevent

theorem detailed_execution_returned_signature_eq
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hgame : execution ∈ support (detailedGameWithCache Concrete.scheme adversary))
    (request : SignRequest) (signature : Signature) (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        request.leafIndex (request.message, signature.randomness)) = some encoding)
    (hreturned : SigningTranscript.Returned execution.1.signingLog request signature) :
    signature = Concrete.CacheReplay.signWithEncoding execution.2 execution.1.secretKey
      request.leafIndex signature.randomness encoding := by
  obtain ⟨actualEncoding, hactualDecode, hsignature⟩ :=
    (capped_detailed_execution_consistent adversary execution hgame).signing request signature hreturned
  have hencoding : actualEncoding = encoding := by
    rw [hdecode] at hactualDecode
    exact Option.some.inj hactualDecode.symm
  subst actualEncoding
  exact hsignature

theorem afterKeygen_execution_mem_detailedGame
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2)) :
    execution ∈ support (detailedGameWithCache Concrete.scheme adversary) := by
  unfold detailedGameWithCache detailedGameCore
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
  exact ⟨keyResult, hkeygen, hafter⟩

theorem same_leaf_witness_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (hverified : execution.1.verified = true)
    (request : SignRequest) (signature : Signature)
    (signedEncoding forgedEncoding : Encoding)
    (hsignedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        request.leafIndex (request.message, signature.randomness)) = some signedEncoding)
    (hforgedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        request.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some forgedEncoding)
    (hreturned : SigningTranscript.Returned execution.1.signingLog request signature)
    (hleafIndex : request.leafIndex = execution.1.forgery.leafIndex)
    (hleafEvent : Concrete.SameLeafIndexBadEventOccurs execution.2
      execution.1.secretKey.parameter request.leafIndex request.message
      execution.1.forgery.message signedEncoding forgedEncoding signature
      execution.1.forgery.signature
      (TargetSum.decodeDigest_eq_some_iff.mp hsignedDecode).2 .leaf) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenLeafTargetInput keyResult.1.2 keyResult.2) := by
  have hkeys := detailedGameAfterKeygen_keys_eq adversary keyResult.1.1 keyResult.1.2
    keyResult.2 execution hafter
  have hgame := afterKeygen_execution_mem_detailedGame adversary keyResult hkeygen
    execution hafter
  have hsignature := detailed_execution_returned_signature_eq adversary execution hgame
    request signature signedEncoding hsignedDecode hreturned
  have hdecodeLeafIndex := congrArg (fun leafIndex => TargetSum.decodeDigest
    (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter leafIndex
      (execution.1.forgery.message, execution.1.forgery.signature.randomness))) hleafIndex
  have hforgedDecode' : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some forgedEncoding := hdecodeLeafIndex.symm.trans hforgedDecode
  obtain ⟨forgedOutput, hforgedCached⟩ :=
    capped_detailed_execution_verified_leaf_cached_as adversary execution hgame forgedEncoding
      hverified hforgedDecode'
  have hleafCollision := same_leaf_badEvent_is_collision execution.2
    execution.1.secretKey request signature execution.1.forgery.signature
    execution.1.forgery.message signedEncoding forgedEncoding
    (TargetSum.decodeDigest_eq_some_iff.mp hsignedDecode).2 hsignature hleafEvent
  rw [hleafIndex] at hleafCollision
  exact leafCollision_afterKeygen_orientation adversary keyResult hkeygen execution
    hafter execution.1.secretKey hkeys.2 execution.1.forgery.leafIndex
      (recoveredEndpoints
        (fun chain => Concrete.CacheView.chainStep execution.2
          execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
        forgedEncoding execution.1.forgery.signature.chainValue)
      forgedOutput hforgedCached hleafCollision

theorem leaf_event_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (hevent : OutcomeBadEventOccurs execution.2 execution.1 .leaf) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenLeafTargetInput keyResult.1.2 keyResult.2) := by
  rcases hevent.2 with hsame | hfresh
  · obtain ⟨request, signature, signedEncoding, forgedEncoding, hsignedDecode,
      hforgedDecode, hreturned, hleafIndex, hleafEvent⟩ := hsame
    exact same_leaf_witness_afterKeygen_orientation adversary keyResult hkeygen execution
      hafter hevent.1 request signature signedEncoding forgedEncoding hsignedDecode
      hforgedDecode hreturned hleafIndex hleafEvent
  · exact fresh_leaf_event_afterKeygen_orientation adversary keyResult hkeygen execution
      hafter hevent hfresh

end XmssSecurity.CappedLeaf
end

end

-- XmssSecurity/Proof/CappedSuffixOrientation.lean
section

@[expose] public section

/-!
# A suffix-collision bad event is a fresh collision with key generation's chain step

After a supported key generation, a bottom suffix-collision bad event of a game at any slot
(`OutcomeBadEventOccurs` at `.suffixCollision slot`) is an adaptive fresh digest collision between
key generation's cache and the final cache against `keygenChainTargetInput`, the honest chain step
input at the same address (`suffixCollision_event_afterKeygen_orientation`, in the sense of
`Rom.AdaptiveFreshDigestCollisionWith`). At a signed or an unsigned leaf index alike, the forged
chain step, which verification caches (`detailed_execution_verified_chain_query_cached_as`),
collides with the honest chain's step at the same address, which key generation cached with no other
input there (`chainCollision_afterKeygen_orientation`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.CappedSuffix

theorem detailed_execution_verified_chain_query_cached_as
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support (detailedGameWithCache Concrete.scheme adversary))
    (encoding : Encoding) (hverified : execution.1.verified = true)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some encoding)
    (chain : ChainIndex) (offset : Nat)
    (hoffset : offset < chainLength - 1 - (encoding chain).val) :
    ∃ output, execution.2
      (Concrete.CacheView.chainInput execution.1.secretKey.parameter
        execution.1.forgery.leafIndex chain
        ⟨(encoding chain).val + offset, by omega⟩
        (Wots.walk
          (Concrete.CacheView.chainStep execution.2 execution.1.secretKey.parameter
            execution.1.forgery.leafIndex chain)
          (encoding chain).val offset (execution.1.forgery.signature.chainValue chain))) =
        some output := by
  have hparameter :=
    (capped_detailed_execution_key_components_consistent adversary execution hmem).1
  unfold detailedGameWithCache detailedGameCore at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, _hkeygen, hrest⟩ := hmem
  unfold detailedGameAfterKeygen at hrest
  simp only at hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨⟨forgery, signingLog⟩, adversaryCache⟩, _hadversary, hverifyRest⟩ := hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, hverify, hfinal⟩ := hverifyRest
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hfinal
  cases hfinal
  simp only at hparameter hverified hdecode ⊢
  subst verified
  have hroute :
      simulateQ romImpl
          (Concrete.scheme.verify publicKey forgery.leafIndex forgery.message forgery.signature) =
        simulateQ (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
          (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
            OracleComp HashSpec Bool) := by
    simp only [Concrete.scheme, romImpl]
    change simulateQ (unifFwdImpl HashSpec +
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)))
      (liftM (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
        OracleComp HashSpec Bool)) = _
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
        OracleComp HashSpec Bool)
  rw [hroute] at hverify
  have hdecodePublic : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash finalCache publicKey.parameter forgery.leafIndex
        (forgery.message, forgery.signature.randomness)) = some encoding := by
    rw [hparameter]
    exact hdecode
  rw [← hparameter]
  exact Concrete.CacheReplay.verify_true_chain_query_cached_as_in_largerCache publicKey
    forgery.leafIndex forgery.message forgery.signature encoding chain offset hoffset
    adversaryCache finalCache finalCache hverify hdecodePublic le_rfl

theorem Wots.walk_signChain_eq_honest (step : Nat → Digest → Digest)
    (digit : Digit) (offset : Nat) (secret : Digest) :
    Wots.walk step digit.val offset (Wots.signChain step digit secret) =
      Wots.walk step 0 (digit.val + offset) secret := by
  simpa only [Wots.signChain, zero_add] using
    (Wots.walk_add step 0 digit.val offset secret).symm

theorem adaptiveFreshDigestCollisionWith_of_chainCollision
    (secretKey : SecretKey) (initialCache finalCache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (forgedValue : Digest) (forgedOutput honestOutput : HashOutput)
    (hforgedFinal : finalCache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step forgedValue) =
        some forgedOutput)
    (hforgedInitial : initialCache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step forgedValue) = none)
    (hhonestInitial : initialCache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step
        (Wots.walk (Concrete.CacheView.chainStep initialCache secretKey.parameter leafIndex chain)
          0 step.val (secretKey.chainStart leafIndex chain))) = some honestOutput)
    (hcollision : Concrete.CacheView.digestAt finalCache
        (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step forgedValue) =
      Concrete.CacheView.digestAt finalCache
        (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step
          (Wots.walk (Concrete.CacheView.chainStep initialCache secretKey.parameter leafIndex chain)
            0 step.val (secretKey.chainStart leafIndex chain)))) :
    Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      (keygenChainTargetInput secretKey initialCache) := by
  let forgedInput := Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step
    forgedValue
  refine ⟨forgedInput, forgedOutput, honestOutput, hforgedFinal, hforgedInitial, ?_, ?_⟩
  · rw [show forgedInput = Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step
      forgedValue by rfl]
    rw [keygenChainTargetInput_chainInput]
    exact hhonestInitial
  · rw [show forgedInput = Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step
      forgedValue by rfl]
    rw [keygenChainTargetInput_chainInput]
    exact hcollision

theorem chainCollision_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (secretKey : SecretKey) (hsecret : secretKey = keyResult.1.2)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (forgedValue : Digest) (forgedOutput : HashOutput)
    (hforgedCached : execution.2
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step forgedValue) =
        some forgedOutput)
    (hne : forgedValue ≠ Wots.walk
      (Concrete.CacheView.chainStep execution.2 secretKey.parameter leafIndex chain)
      0 step.val (secretKey.chainStart leafIndex chain))
    (hstepCollision : Concrete.CacheView.chainStep execution.2 secretKey.parameter leafIndex chain
        step.val forgedValue =
      Concrete.CacheView.chainStep execution.2 secretKey.parameter leafIndex chain step.val
        (Wots.walk (Concrete.CacheView.chainStep execution.2 secretKey.parameter leafIndex chain)
          0 step.val (secretKey.chainStart leafIndex chain))) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenChainTargetInput keyResult.1.2 keyResult.2) := by
  subst secretKey
  have hafterCacheLe := xmssRom_cache_le
    (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)
    keyResult.2 execution hafter
  have hkeygen' : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) := by
    simpa only [Concrete.scheme] using hkeygen
  have hstable := Concrete.precomputedKeygen_chainWalk_eq_of_cache_le keyResult hkeygen'
    execution.2
    hafterCacheLe leafIndex chain step.val (Nat.le_of_lt step.isLt)
  obtain ⟨honestOutput, hhonestCached⟩ :=
    Concrete.precomputedKeygen_cache_has_chainInput keyResult hkeygen' leafIndex chain step
  have hforgedInitial := Concrete.precomputedKeygen_cache_chainInput_eq_none_of_ne
    keyResult hkeygen' leafIndex chain step forgedValue (by
      intro heq
      apply hne
      exact heq.trans hstable)
  have hcollision := hstepCollision
  rw [← hstable] at hcollision
  rw [Concrete.CacheView.chainStep_eq _ _ _ _ _ _ step.isLt,
    Concrete.CacheView.chainStep_eq _ _ _ _ _ _ step.isLt] at hcollision
  exact adaptiveFreshDigestCollisionWith_of_chainCollision keyResult.1.2 keyResult.2
    execution.2 leafIndex chain step forgedValue forgedOutput honestOutput hforgedCached
    hforgedInitial hhonestCached hcollision

theorem same_suffix_collision_facts
    (cache : QueryCache HashSpec) (secretKey : SecretKey) (request : SignRequest)
    (signature forgedSignature : Signature) (signedEncoding forgedEncoding : Encoding)
    (position : TargetSum.SuffixPosition signedEncoding)
    (hsignature : signature = Concrete.CacheReplay.signWithEncoding cache secretKey
      request.leafIndex signature.randomness signedEncoding)
    (hsuffix : Wots.IsSuffixCollisionAt
      (fun chain => Concrete.CacheView.chainStep cache secretKey.parameter request.leafIndex chain)
      signedEncoding forgedEncoding signature.chainValue forgedSignature.chainValue position) :
    let chain := position.1
    let suffixOffset := position.2.val
    let recoveryOffset := (signedEncoding chain).val - (forgedEncoding chain).val +
      suffixOffset
    let targetStep : ChainStep := ⟨(signedEncoding chain).val + suffixOffset, by
      have hoffset : suffixOffset < chainLength - 1 - (signedEncoding chain).val := by
        simpa only [chain, suffixOffset] using position.2.isLt
      omega⟩
    let forgedValue := Wots.walk
      (Concrete.CacheView.chainStep cache secretKey.parameter request.leafIndex chain)
      (forgedEncoding chain).val recoveryOffset (forgedSignature.chainValue chain)
    recoveryOffset < chainLength - 1 - (forgedEncoding chain).val ∧
      forgedValue ≠ Wots.walk
        (Concrete.CacheView.chainStep cache secretKey.parameter request.leafIndex chain)
        0 targetStep.val (secretKey.chainStart request.leafIndex chain) ∧
      Concrete.CacheView.chainStep cache secretKey.parameter request.leafIndex chain
          targetStep.val forgedValue =
        Concrete.CacheView.chainStep cache secretKey.parameter request.leafIndex chain
          targetStep.val
          (Wots.walk
            (Concrete.CacheView.chainStep cache secretKey.parameter request.leafIndex chain)
            0 targetStep.val (secretKey.chainStart request.leafIndex chain)) := by
  dsimp only [Wots.IsSuffixCollisionAt] at hsuffix
  let chain := position.1
  let suffixOffset := position.2.val
  have hle := hsuffix.1
  have hne := hsuffix.2.1
  have heq := hsuffix.2.2
  have hsignedValue := congrArg (fun candidate : Signature => candidate.chainValue chain)
    hsignature
  simp only [Concrete.CacheReplay.signWithEncoding,
    Concrete.CacheReplay.signedChainValues] at hsignedValue
  rw [hsignedValue] at hne heq
  let step := Concrete.CacheView.chainStep cache secretKey.parameter request.leafIndex chain
  change Wots.walk step (signedEncoding chain).val suffixOffset
      (Wots.walk step (forgedEncoding chain).val
        ((signedEncoding chain).val - (forgedEncoding chain).val)
        (forgedSignature.chainValue chain)) ≠
    Wots.walk step (signedEncoding chain).val suffixOffset
      (Wots.signChain step (signedEncoding chain)
        (secretKey.chainStart request.leafIndex chain)) at hne
  change step ((signedEncoding chain).val + suffixOffset)
      (Wots.walk step (signedEncoding chain).val suffixOffset
        (Wots.walk step (forgedEncoding chain).val
          ((signedEncoding chain).val - (forgedEncoding chain).val)
          (forgedSignature.chainValue chain))) =
    step ((signedEncoding chain).val + suffixOffset)
      (Wots.walk step (signedEncoding chain).val suffixOffset
        (Wots.signChain step (signedEncoding chain)
          (secretKey.chainStart request.leafIndex chain))) at heq
  have hleVal : (forgedEncoding chain).val ≤ (signedEncoding chain).val := by
    exact_mod_cast hle
  have hforgedWalk := (Wots.walk_add step (forgedEncoding chain).val
    ((signedEncoding chain).val - (forgedEncoding chain).val) suffixOffset
    (forgedSignature.chainValue chain)).symm
  rw [Nat.add_sub_of_le hleVal] at hforgedWalk
  have hhonestWalk := Wots.walk_signChain_eq_honest step (signedEncoding chain)
    suffixOffset (secretKey.chainStart request.leafIndex chain)
  change _ ∧ _ ∧ _
  constructor
  · have hoffset : suffixOffset < chainLength - 1 - (signedEncoding chain).val := by
      simpa only [chain, suffixOffset] using position.2.isLt
    change (signedEncoding chain).val - (forgedEncoding chain).val + suffixOffset <
      chainLength - 1 - (forgedEncoding chain).val
    omega
  · rw [← hforgedWalk, ← hhonestWalk]
    exact ⟨hne, heq⟩

theorem fresh_suffix_collision_facts
    (cache : QueryCache HashSpec) (secretKey : SecretKey) (leafIndex : LeafIndex)
    (forgedSignature : Signature) (encoding : Encoding)
    (position : TargetSum.SuffixPosition encoding)
    (hsuffix : Wots.IsSuffixCollisionAt
      (fun chain => Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
      encoding encoding
      (fun chain => Wots.signChain
        (Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
        (encoding chain) (secretKey.chainStart leafIndex chain))
      forgedSignature.chainValue position) :
    let chain := position.1
    let suffixOffset := position.2.val
    let targetStep : ChainStep := ⟨(encoding chain).val + suffixOffset, by
      have hoffset : suffixOffset < chainLength - 1 - (encoding chain).val := by
        simpa only [chain, suffixOffset] using position.2.isLt
      omega⟩
    let forgedValue := Wots.walk
      (Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
      (encoding chain).val suffixOffset (forgedSignature.chainValue chain)
    suffixOffset < chainLength - 1 - (encoding chain).val ∧
      forgedValue ≠ Wots.walk
        (Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
        0 targetStep.val (secretKey.chainStart leafIndex chain) ∧
      Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain
          targetStep.val forgedValue =
        Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain
          targetStep.val
          (Wots.walk
            (Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
            0 targetStep.val (secretKey.chainStart leafIndex chain)) := by
  let request : SignRequest := ⟨leafIndex, 0⟩
  let signedSignature := Concrete.CacheReplay.signWithEncoding cache secretKey
    leafIndex forgedSignature.randomness encoding
  have hsignature : signedSignature =
      Concrete.CacheReplay.signWithEncoding cache secretKey request.leafIndex
        signedSignature.randomness encoding := by
    rfl
  have hsuffix' : Wots.IsSuffixCollisionAt
      (fun chain => Concrete.CacheView.chainStep cache secretKey.parameter
        request.leafIndex chain)
      encoding encoding signedSignature.chainValue forgedSignature.chainValue
      position := by
    have hsignedValues : signedSignature.chainValue = fun chain => Wots.signChain
        (Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
        (encoding chain) (secretKey.chainStart leafIndex chain) := by
      funext chain
      rfl
    rw [hsignedValues]
    simpa [request] using hsuffix
  simpa [request, signedSignature] using
    same_suffix_collision_facts cache secretKey request signedSignature
      forgedSignature encoding encoding position hsignature hsuffix'

theorem fresh_suffix_witness_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (forgedEncoding : Encoding) (hverified : execution.1.verified = true)
    (hforgedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some forgedEncoding)
    (position : TargetSum.SuffixPosition forgedEncoding)
    (hsuffix : Wots.IsSuffixCollisionAt
      (fun chain => Concrete.CacheView.chainStep execution.2
        execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
      forgedEncoding forgedEncoding
      (fun chain => Wots.signChain
        (Concrete.CacheView.chainStep execution.2 execution.1.secretKey.parameter
          execution.1.forgery.leafIndex chain)
        (forgedEncoding chain)
        (execution.1.secretKey.chainStart execution.1.forgery.leafIndex chain))
      execution.1.forgery.signature.chainValue position) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenChainTargetInput keyResult.1.2 keyResult.2) := by
  have hkeys := CappedLeaf.detailedGameAfterKeygen_keys_eq adversary keyResult.1.1 keyResult.1.2
    keyResult.2 execution hafter
  have hgame := CappedLeaf.afterKeygen_execution_mem_detailedGame adversary keyResult hkeygen
    execution hafter
  have hfacts := fresh_suffix_collision_facts execution.2 execution.1.secretKey
    execution.1.forgery.leafIndex execution.1.forgery.signature forgedEncoding position hsuffix
  dsimp only at hfacts
  obtain ⟨hoffset, hne, hstepCollision⟩ := hfacts
  let chain := position.1
  let suffixOffset := position.2.val
  have htargetStep : (forgedEncoding chain).val + suffixOffset < chainLength - 1 := by
    have := position.2.isLt
    change suffixOffset < chainLength - 1 - (forgedEncoding chain).val at this
    omega
  let targetStep : ChainStep := ⟨(forgedEncoding chain).val + suffixOffset, htargetStep⟩
  let forgedValue := Wots.walk
    (Concrete.CacheView.chainStep execution.2 execution.1.secretKey.parameter
      execution.1.forgery.leafIndex chain)
    (forgedEncoding chain).val suffixOffset
    (execution.1.forgery.signature.chainValue chain)
  obtain ⟨forgedOutput, hforgedCached⟩ :=
    detailed_execution_verified_chain_query_cached_as adversary execution hgame
      forgedEncoding hverified hforgedDecode chain suffixOffset hoffset
  apply chainCollision_afterKeygen_orientation adversary keyResult hkeygen execution hafter
    execution.1.secretKey hkeys.2 execution.1.forgery.leafIndex chain targetStep forgedValue
    forgedOutput
  · simpa [chain, suffixOffset, targetStep, forgedValue] using hforgedCached
  · simpa [chain, suffixOffset, targetStep, forgedValue] using hne
  · simpa [chain, suffixOffset, targetStep, forgedValue] using hstepCollision

theorem same_suffix_witness_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (hverified : execution.1.verified = true)
    (request : SignRequest) (signature : Signature)
    (signedEncoding forgedEncoding : Encoding)
    (hsignedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        request.leafIndex (request.message, signature.randomness)) = some signedEncoding)
    (hforgedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        request.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some forgedEncoding)
    (hreturned : SigningTranscript.Returned execution.1.signingLog request signature)
    (hleafIndex : request.leafIndex = execution.1.forgery.leafIndex)
    (position : TargetSum.SuffixPosition signedEncoding)
    (hsuffix : Wots.IsSuffixCollisionAt
      (fun chain => Concrete.CacheView.chainStep execution.2
        execution.1.secretKey.parameter request.leafIndex chain)
      signedEncoding forgedEncoding signature.chainValue
      execution.1.forgery.signature.chainValue position) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenChainTargetInput keyResult.1.2 keyResult.2) := by
  have hkeys := CappedLeaf.detailedGameAfterKeygen_keys_eq adversary keyResult.1.1 keyResult.1.2
    keyResult.2 execution hafter
  have hgame := CappedLeaf.afterKeygen_execution_mem_detailedGame adversary keyResult hkeygen
    execution hafter
  have hsignature := CappedLeaf.detailed_execution_returned_signature_eq adversary execution hgame
    request signature signedEncoding hsignedDecode hreturned
  have hfacts := same_suffix_collision_facts execution.2 execution.1.secretKey request
    signature execution.1.forgery.signature signedEncoding forgedEncoding position
    hsignature hsuffix
  dsimp only at hfacts
  obtain ⟨hrecovery, hne, hstepCollision⟩ := hfacts
  let chain := position.1
  let suffixOffset := position.2.val
  let recoveryOffset := (signedEncoding chain).val - (forgedEncoding chain).val +
    suffixOffset
  have htargetStep : (signedEncoding chain).val + suffixOffset < chainLength - 1 := by
    have := position.2.isLt
    change suffixOffset < chainLength - 1 - (signedEncoding chain).val at this
    omega
  let targetStep : ChainStep := ⟨(signedEncoding chain).val + suffixOffset, htargetStep⟩
  have hsuffixParts := hsuffix
  dsimp only [Wots.IsSuffixCollisionAt] at hsuffixParts
  have hencodingLe : (forgedEncoding chain).val ≤ (signedEncoding chain).val := by
    exact_mod_cast hsuffixParts.1
  have hstepValueEq : (forgedEncoding chain).val + recoveryOffset =
      (signedEncoding chain).val + suffixOffset := by
    dsimp only [recoveryOffset]
    omega
  let forgedValue : LeafIndex → Digest := fun candidateLeafIndex => Wots.walk
    (Concrete.CacheView.chainStep execution.2 execution.1.secretKey.parameter
      candidateLeafIndex chain)
    (forgedEncoding chain).val recoveryOffset
    (execution.1.forgery.signature.chainValue chain)
  have hdecodeLeafIndex := congrArg (fun candidateLeafIndex => TargetSum.decodeDigest
    (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
      candidateLeafIndex
      (execution.1.forgery.message, execution.1.forgery.signature.randomness))) hleafIndex
  have hforgedDecode' : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some forgedEncoding := hdecodeLeafIndex.symm.trans hforgedDecode
  obtain ⟨forgedOutput, hforgedCached⟩ :=
    detailed_execution_verified_chain_query_cached_as adversary execution hgame
      forgedEncoding hverified hforgedDecode' chain recoveryOffset hrecovery
  have hqueriedStep : (forgedEncoding chain).val + recoveryOffset < chainLength - 1 := by
    omega
  have hstepEq :
      (⟨(forgedEncoding chain).val + recoveryOffset, hqueriedStep⟩ : ChainStep) =
        targetStep := by
    apply Fin.ext
    exact hstepValueEq
  rw [hstepEq] at hforgedCached
  rw [hleafIndex] at hne hstepCollision
  apply chainCollision_afterKeygen_orientation adversary keyResult hkeygen execution
    hafter execution.1.secretKey hkeys.2 execution.1.forgery.leafIndex chain
      targetStep (forgedValue execution.1.forgery.leafIndex) forgedOutput
  · simpa [chain, recoveryOffset, targetStep, forgedValue] using hforgedCached
  · simpa [chain, suffixOffset, recoveryOffset, targetStep, forgedValue] using hne
  · simpa [chain, suffixOffset, recoveryOffset, targetStep, forgedValue] using
      hstepCollision

theorem suffixCollision_event_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (slot : Fin verificationChainHashes)
    (hevent : OutcomeBadEventOccurs execution.2 execution.1 (.suffixCollision slot)) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenChainTargetInput keyResult.1.2 keyResult.2) := by
  rcases hevent.2 with hsame | hfresh
  · obtain ⟨request, signature, signedEncoding, forgedEncoding, hsignedDecode,
      hforgedDecode, hreturned, hleafIndex, hbad⟩ := hsame
    change ∃ position : TargetSum.SuffixPosition signedEncoding,
      TargetSum.enumerateSuffixPositions signedEncoding
        (TargetSum.decodeDigest_eq_some_iff.mp hsignedDecode).2 position = slot ∧
      Wots.IsSuffixCollisionAt
        (fun chain => Concrete.CacheView.chainStep execution.2
          execution.1.secretKey.parameter request.leafIndex chain)
        signedEncoding forgedEncoding signature.chainValue
        execution.1.forgery.signature.chainValue position at hbad
    obtain ⟨position, _hslot, hsuffix⟩ := hbad
    exact same_suffix_witness_afterKeygen_orientation adversary keyResult hkeygen
      execution hafter hevent.1 request signature signedEncoding forgedEncoding
      hsignedDecode hforgedDecode hreturned hleafIndex position hsuffix
  · obtain ⟨forgedEncoding, hforgedValid, _hunsigned, hforgedDecode, hbad⟩ := hfresh
    change ∃ position : TargetSum.SuffixPosition forgedEncoding,
      TargetSum.enumerateSuffixPositions forgedEncoding hforgedValid position = slot ∧
      Wots.IsSuffixCollisionAt
        (fun chain => Concrete.CacheView.chainStep execution.2
          execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
        forgedEncoding forgedEncoding
        (fun chain => Wots.signChain
          (Concrete.CacheView.chainStep execution.2 execution.1.secretKey.parameter
            execution.1.forgery.leafIndex chain)
          (forgedEncoding chain)
          (execution.1.secretKey.chainStart execution.1.forgery.leafIndex chain))
        execution.1.forgery.signature.chainValue position at hbad
    obtain ⟨position, _hslot, hsuffix⟩ := hbad
    exact fresh_suffix_witness_afterKeygen_orientation adversary keyResult hkeygen
      execution hafter forgedEncoding hevent.1 hforgedDecode position hsuffix

end XmssSecurity.CappedSuffix
end

end

-- XmssSecurity/Proof/PrecomputedBoundedSignCache.lean
section

@[expose] public section

/-!
# The encoding inputs the precomputed signer caches

Which bottom encoding inputs a run of `Concrete.precomputedCappedSign` adds to the cache. It adds
none at another leaf index
(`Concrete.precomputedCappedSign_preserves_other_leafIndex_encodingInput`). A failed attempt
caches a digest that does not decode, so it never adds an input whose digest decodes in a later
cache; hence a successful run adds no such input other than its signed one
(`Concrete.precomputedCappedSign_preserves_later_valid_other_encodingInput`). The signed input
itself is cached and decodes (`Concrete.precomputedCappedSign_success_encodingInput_cached`,
`Concrete.precomputedCappedSign_success_decode`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

theorem Concrete.precomputedSignAttempt_queryBound_zero_at_other_encodingInput
    (secretKey : SecretKey) (leafIndex targetLeafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) (targetInput : Message × Randomness)
    (hne : Concrete.CacheView.encodingInput secretKey.parameter leafIndex
        (message, randomness) ≠
      Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) :
    (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature)).IsQueryBoundP
        (· = Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) 0 := by
  rw [Concrete.precomputedSignAttempt]
  refine OracleComp.isQueryBoundP_bind (m := 0)
    (Concrete.encodingHash_queryBound_zero_at_other_input secretKey.parameter leafIndex
      message randomness
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) hne) ?_
  intro digest _
  split <;> simp

theorem Concrete.precomputedSignAttempt_none_attemptedInput_ne_of_later_decode
    (secretKey : SecretKey) (leafIndex targetLeafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) (targetInput : Message × Randomness)
    (initialCache resultCache largerCache : QueryCache HashSpec)
    (hmem : (none, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
          OracleComp HashSpec (Option Signature))).run initialCache))
    (hle : resultCache ≤ largerCache) (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash largerCache secretKey.parameter targetLeafIndex
        targetInput) = some encoding) :
    Concrete.CacheView.encodingInput secretKey.parameter leafIndex (message, randomness) ≠
      Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput := by
  intro heq
  have heval := Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature)) initialCache resultCache largerCache none hmem hle
  unfold Concrete.precomputedSignAttempt at heval
  simp only [evalWithAnswerFn_bind, Concrete.CacheReplay.eval_encodingHash] at heval
  have hattemptDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash largerCache secretKey.parameter leafIndex
        (message, randomness)) = some encoding := by
    unfold Concrete.CacheView.encodingHash at hdecode ⊢
    rw [heq]
    exact hdecode
  rw [hattemptDecode] at heval
  cases heval

theorem Concrete.precomputedSignAttempt_none_preserves_later_valid_encodingInput
    (secretKey : SecretKey) (leafIndex targetLeafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) (targetInput : Message × Randomness)
    (initialCache resultCache largerCache : QueryCache HashSpec)
    (hmem : (none, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
          OracleComp HashSpec (Option Signature))).run initialCache))
    (hle : resultCache ≤ largerCache) (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash largerCache secretKey.parameter targetLeafIndex
        targetInput) = some encoding)
    (hnone : initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none) :
    resultCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none := by
  apply Concrete.CacheReplay.cache_none_of_zero_query_bound
    (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature))
    (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput)
    initialCache resultCache none
  · exact Concrete.precomputedSignAttempt_queryBound_zero_at_other_encodingInput
      secretKey leafIndex targetLeafIndex message randomness targetInput
        (Concrete.precomputedSignAttempt_none_attemptedInput_ne_of_later_decode secretKey
          leafIndex targetLeafIndex message randomness targetInput initialCache resultCache largerCache
          hmem hle encoding hdecode)
  · exact hnone
  · exact hmem

theorem Concrete.precomputedSignAttempt_some_randomness
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (initialCache resultCache : QueryCache HashSpec)
    (signature : Signature)
    (hmem : (some signature, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
          OracleComp HashSpec (Option Signature))).run initialCache)) :
    signature.randomness = randomness := by
  have heval := Concrete.CacheReplay.eval_answerFn_finalCache_eq_of_mem_support
    (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature)) initialCache resultCache (some signature) hmem
  unfold Concrete.precomputedSignAttempt at heval
  simp only [evalWithAnswerFn_bind, Concrete.CacheReplay.eval_encodingHash] at heval
  split at heval
  · simp only [evalWithAnswerFn_pure, Option.some.injEq] at heval
    simpa only [Concrete.precomputedSignWithEncoding] using
      congrArg Signature.randomness heval.symm
  · simp at heval

theorem Concrete.precomputedSignAttempt_some_preserves_other_encodingInput
    (secretKey : SecretKey) (leafIndex targetLeafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) (targetInput : Message × Randomness)
    (initialCache resultCache : QueryCache HashSpec) (signature : Signature)
    (hmem : (some signature, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
          OracleComp HashSpec (Option Signature))).run initialCache))
    (hne : Concrete.CacheView.encodingInput secretKey.parameter leafIndex
        (message, signature.randomness) ≠
      Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput)
    (hnone : initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none) :
    resultCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none := by
  have hrandomness := Concrete.precomputedSignAttempt_some_randomness secretKey leafIndex message
    randomness initialCache resultCache signature hmem
  apply Concrete.CacheReplay.cache_none_of_zero_query_bound
    (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature))
    (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput)
    initialCache resultCache (some signature)
  · apply Concrete.precomputedSignAttempt_queryBound_zero_at_other_encodingInput
    simpa [hrandomness] using hne
  · exact hnone
  · exact hmem

theorem Concrete.precomputedSignBoundedAttempts_preserves_later_valid_other_encodingInput
    (attempts trial : Nat) (secretKey : SecretKey) (leafIndex targetLeafIndex : LeafIndex)
    (message : Message) (base : Randomness) (targetInput : Message × Randomness)
    (initialCache resultCache largerCache : QueryCache HashSpec)
    (result : Option Signature)
    (hmem : (result, resultCache) ∈ support
      ((simulateQ romImpl
        (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base attempts trial)).run
          initialCache))
    (hle : resultCache ≤ largerCache) (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash largerCache secretKey.parameter targetLeafIndex
        targetInput) = some encoding)
    (hother : ∀ signature, result = some signature →
      Concrete.CacheView.encodingInput secretKey.parameter leafIndex
          (message, signature.randomness) ≠
        Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput)
    (hnone : initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none) :
    resultCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none := by
  induction attempts generalizing trial initialCache resultCache result with
  | zero =>
      simp only [Concrete.precomputedSignBoundedAttempts, simulateQ_pure, StateT.run_pure,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨_, hcache⟩ := hmem
      subst resultCache
      exact hnone
  | succ attempts ih =>
      rw [Concrete.precomputedSignBoundedAttempts] at hmem
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨attemptResult, attemptCache⟩, hattempt, hcontinue⟩ := hmem
      set randomness := base + BitVec.ofNat randomnessBits trial
      have hroute :
          simulateQ romImpl
              (liftM (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
                OracleComp HashSpec (Option Signature))) =
            simulateQ randomOracle
              (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
                OracleComp HashSpec (Option Signature)) := by
        change simulateQ (unifFwdImpl HashSpec + randomOracle)
            (liftM (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
              OracleComp HashSpec (Option Signature))) = _
        exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
          (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
          (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
            OracleComp HashSpec (Option Signature))
      rw [hroute] at hattempt
      cases attemptResult with
      | none =>
          have hattemptLeResult : attemptCache ≤ resultCache :=
            xmssRom_cache_le
              (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base attempts
                (trial + 1))
              attemptCache (result, resultCache) hcontinue
          have hattemptNone :=
            Concrete.precomputedSignAttempt_none_preserves_later_valid_encodingInput
              secretKey leafIndex targetLeafIndex message randomness targetInput initialCache
              attemptCache largerCache hattempt (hattemptLeResult.trans hle) encoding hdecode
              hnone
          exact ih (trial + 1) attemptCache resultCache result hcontinue hle hother hattemptNone
      | some signature =>
          simp only [simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hcontinue
          obtain ⟨hresult, hcache⟩ := hcontinue
          have hsignature : result = some signature := hresult
          subst resultCache
          exact Concrete.precomputedSignAttempt_some_preserves_other_encodingInput
            secretKey leafIndex targetLeafIndex message randomness targetInput initialCache
            attemptCache signature hattempt (hother signature hsignature) hnone

theorem Concrete.precomputedCappedSign_preserves_later_valid_other_encodingInput
    (secretKey : SecretKey) (leafIndex targetLeafIndex : LeafIndex)
    (message : Message) (targetInput : Message × Randomness)
    (initialCache resultCache largerCache : QueryCache HashSpec)
    (result : Option Signature)
    (hmem : (result, resultCache) ∈ support
      ((simulateQ romImpl
        (Concrete.precomputedCappedSign secretKey leafIndex message)).run initialCache))
    (hle : resultCache ≤ largerCache) (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash largerCache secretKey.parameter targetLeafIndex
        targetInput) = some encoding)
    (hother : ∀ signature, result = some signature →
      Concrete.CacheView.encodingInput secretKey.parameter leafIndex
          (message, signature.randomness) ≠
        Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput)
    (hnone : initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none)
    (hsuccess : result.isSome) :
    resultCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none := by
  rw [Concrete.precomputedCappedSign, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨base, baseCache⟩, hbase, hmem⟩ := hmem
  have hbaseCache : baseCache = initialCache :=
    xmssRom_lift_probComp_cache_eq Concrete.signingRandomness initialCache (base, baseCache) hbase
  subst baseCache
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨inner, innerCache⟩, hmem, hreturn⟩ := hmem
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hreturn
  obtain ⟨hresult, rfl⟩ := hreturn
  split at hresult
  · subst hresult
    exact Concrete.precomputedSignBoundedAttempts_preserves_later_valid_other_encodingInput
      signingAttemptLimit 0 secretKey leafIndex targetLeafIndex message base targetInput
      initialCache resultCache largerCache result hmem hle encoding hdecode hother hnone
  · subst hresult
    simp at hsuccess

theorem Concrete.precomputedSignBoundedAttempts_preserves_other_leafIndex_encodingInput
    (attempts trial : Nat) (secretKey : SecretKey) (leafIndex targetLeafIndex : LeafIndex)
    (message : Message) (base : Randomness) (targetInput : Message × Randomness)
    (initialCache finalCache : QueryCache HashSpec) (result : Option Signature)
    (hmem : (result, finalCache) ∈ support
      ((simulateQ romImpl
        (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base attempts trial)).run
          initialCache))
    (hne : leafIndex ≠ targetLeafIndex)
    (hnone : initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none) :
    finalCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none := by
  induction attempts generalizing trial initialCache finalCache result with
  | zero =>
      simp only [Concrete.precomputedSignBoundedAttempts, simulateQ_pure, StateT.run_pure,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨_, hcache⟩ := hmem
      subst finalCache
      exact hnone
  | succ attempts ih =>
      rw [Concrete.precomputedSignBoundedAttempts] at hmem
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨attemptResult, attemptCache⟩, hattempt, hcontinue⟩ := hmem
      set randomness := base + BitVec.ofNat randomnessBits trial
      have hroute :
          simulateQ romImpl
              (liftM (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
                OracleComp HashSpec (Option Signature))) =
            simulateQ randomOracle
              (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
                OracleComp HashSpec (Option Signature)) := by
        change simulateQ (unifFwdImpl HashSpec + randomOracle)
            (liftM (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
              OracleComp HashSpec (Option Signature))) = _
        exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
          (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
          (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
            OracleComp HashSpec (Option Signature))
      rw [hroute] at hattempt
      have hattemptNone : attemptCache
          (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) =
            none := by
        apply Concrete.CacheReplay.cache_none_of_zero_query_bound
          (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
            OracleComp HashSpec (Option Signature))
          (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput)
          initialCache attemptCache attemptResult
        · apply Concrete.precomputedSignAttempt_queryBound_zero_at_other_encodingInput
          intro heq
          exact hne (Concrete.CacheView.leafIndex_eq_of_encodingInput_eq
            secretKey.parameter heq)
        · exact hnone
        · exact hattempt
      cases attemptResult with
      | none => exact ih (trial + 1) attemptCache finalCache result hcontinue hattemptNone
      | some signature =>
          simp only [simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hcontinue
          obtain ⟨_, hcache⟩ := hcontinue
          subst finalCache
          exact hattemptNone

theorem Concrete.precomputedCappedSign_preserves_other_leafIndex_encodingInput
    (secretKey : SecretKey) (leafIndex targetLeafIndex : LeafIndex)
    (message : Message) (targetInput : Message × Randomness)
    (initialCache finalCache : QueryCache HashSpec) (result : Option Signature)
    (hmem : (result, finalCache) ∈ support
      ((simulateQ romImpl
        (Concrete.precomputedCappedSign secretKey leafIndex message)).run initialCache))
    (hne : leafIndex ≠ targetLeafIndex)
    (hnone : initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none) :
    finalCache
      (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none := by
  rw [Concrete.precomputedCappedSign, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨base, baseCache⟩, hbase, hmem⟩ := hmem
  have hbaseCache : baseCache = initialCache :=
    xmssRom_lift_probComp_cache_eq Concrete.signingRandomness initialCache (base, baseCache) hbase
  subst baseCache
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨inner, innerCache⟩, hmem, hreturn⟩ := hmem
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hreturn
  obtain ⟨hresult, rfl⟩ := hreturn
  exact Concrete.precomputedSignBoundedAttempts_preserves_other_leafIndex_encodingInput
    signingAttemptLimit 0 secretKey leafIndex targetLeafIndex message base targetInput initialCache
    finalCache inner hmem hne hnone

theorem Concrete.precomputedCappedSign_success_decode
    (secretKey : SecretKey) (request : SignRequest)
    (initialCache finalCache : QueryCache HashSpec) (signature : Signature)
    (hmem : (some signature, finalCache) ∈ support
      ((simulateQ romImpl
        (Concrete.precomputedCappedSign secretKey request.leafIndex
          request.message)).run initialCache)) :
    ∃ encoding, TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash finalCache secretKey.parameter request.leafIndex
        (request.message, signature.randomness)) = some encoding := by
  rw [Concrete.precomputedCappedSign, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨base, baseCache⟩, hbase, hmem⟩ := hmem
  have hbaseCache : baseCache = initialCache :=
    xmssRom_lift_probComp_cache_eq Concrete.signingRandomness initialCache (base, baseCache) hbase
  subst baseCache
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨inner, innerCache⟩, hmem, hreturn⟩ := hmem
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hreturn
  obtain ⟨hresult, rfl⟩ := hreturn
  split at hresult
  · subst hresult
    obtain ⟨randomness, attemptCache, resultCache, hattempt, hle⟩ :=
      Concrete.precomputedSignBoundedAttempts_success_origin signingAttemptLimit 0 secretKey
        request.leafIndex request.message base initialCache finalCache signature hmem
    have heval := Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
      (Concrete.precomputedSignAttempt secretKey request.leafIndex request.message randomness :
        OracleComp HashSpec (Option Signature)) attemptCache resultCache finalCache
        (some signature) hattempt hle
    unfold Concrete.precomputedSignAttempt at heval
    simp only [evalWithAnswerFn_bind, Concrete.CacheReplay.eval_encodingHash] at heval
    split at heval
    · rename_i _ encoding hdecode
      simp only [evalWithAnswerFn_pure, Option.some.injEq] at heval
      have hrandomness : randomness = signature.randomness := by
        simpa only [Concrete.precomputedSignWithEncoding] using
          congrArg Signature.randomness heval
      exact ⟨encoding, by simpa only [hrandomness] using hdecode⟩
    · simp at heval
  · simp at hresult

theorem Concrete.precomputedCappedSign_success_encodingInput_cached
    (secretKey : SecretKey)
    (request : SignRequest) (initialCache finalCache : QueryCache HashSpec)
    (signature : Signature)
    (hmem : (some signature, finalCache) ∈ support
      ((simulateQ romImpl
        (Concrete.precomputedCappedSign secretKey request.leafIndex
          request.message)).run initialCache)) :
    ∃ output, finalCache
      (Concrete.CacheView.encodingInput secretKey.parameter request.leafIndex
        (request.message, signature.randomness)) = some output := by
  obtain ⟨encoding, hdecode⟩ :=
    Concrete.precomputedCappedSign_success_decode secretKey request
      initialCache finalCache signature hmem
  exact Concrete.CacheView.encodingInput_cached_of_decode_some finalCache
    secretKey.parameter request.leafIndex request.message signature.randomness encoding hdecode

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedSigningCacheTrace.lean
section

@[expose] public section

/-!
# The detailed game with the capped signer's cache trace

`cappedCacheTracedMappedAdversaryImpl` runs the adversary with the lazy random oracle and the capped
signer, recording a `SigningCacheTrace`, and `cappedDetailedGameWithSigningTrace` is the detailed
game run with it: its caches and its log project to `detailedGameWithCache`
(`cappedDetailedGameWithSigningTrace_cache_projection`,
`cappedCacheTracedMappedAdversaryImpl_log_projection_eq_mapped`). Along a run the trace's caches
stay below the game's, every successful signature's encoding input is cached
(`cappedDetailedGameWithSigningTrace_invariants`), and a signing never caches another valid encoding
input that was absent before it (`SigningCacheTrace.PreservesOtherValidEncodingInputs`). So a fresh
forged-encoding collision whose forged input decodes, at a signing whose own input was fresh, is a
post-signing one (`SigningCacheEntry.postSigningFreshForgedEncodingCollision_of_valid_fresh`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

def SigningCacheEntry.PreservesOtherValidEncodingInputs
    (secretKey : SecretKey) (entry : SigningCacheEntry) : Prop :=
  ∀ signature, entry.signature = some signature →
    ∀ targetLeafIndex targetInput encoding,
      TargetSum.decodeDigest
          (Concrete.CacheView.encodingHash entry.finalCache secretKey.parameter
            targetLeafIndex targetInput) = some encoding →
      Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
          (entry.request.message, signature.randomness) ≠
        Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput →
      entry.initialCache
          (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none →
      entry.finalCache
          (Concrete.CacheView.encodingInput secretKey.parameter targetLeafIndex targetInput) = none

def SigningCacheTrace.PreservesOtherValidEncodingInputs
    (secretKey : SecretKey) (trace : SigningCacheTrace) : Prop :=
  ∀ entry ∈ trace, entry.PreservesOtherValidEncodingInputs secretKey

noncomputable def cappedUnloggedMappedAdversaryImpl
    (_publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT (QueryCache HashSpec) ProbComp) := by
  intro input
  cases input with
  | inl worldInput => exact romImpl worldInput
  | inr request =>
      exact simulateQ romImpl
        (Concrete.scheme.sign secretKey request.leafIndex request.message)

noncomputable def cappedCacheTracedMappedAdversaryImpl
    (publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT (QueryCache HashSpec × SigningCacheTrace) ProbComp) :=
  QueryImpl.extendState (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
    signingCacheTraceUpdate

theorem cappedUnloggedMappedAdversaryImpl_cache_le
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialCache : QueryCache HashSpec)
    (result : (OracleWorld + SigningSpec).Range input × QueryCache HashSpec)
    (hmem : result ∈ support
      ((cappedUnloggedMappedAdversaryImpl publicKey secretKey input).run initialCache)) :
    initialCache ≤ result.2 := by
  cases input with
  | inl worldInput =>
      cases worldInput with
      | inl uniformInput =>
          have hrun :
              (unifFwdImpl HashSpec uniformInput).run initialCache =
                (fun sample => (sample, initialCache)) <$>
                  (liftM (unifSpec.query uniformInput) : ProbComp _) := by
            simpa [simulateQ_query] using
              (unifFwdImpl.simulateQ_run
                (hashSpec := HashSpec)
                (liftM (unifSpec.query uniformInput) : ProbComp _) initialCache)
          change result ∈ support
            ((unifFwdImpl HashSpec uniformInput).run initialCache) at hmem
          rw [hrun, support_map] at hmem
          obtain ⟨sample, _hsample, heq⟩ := hmem
          exact le_of_eq (congrArg Prod.snd heq)
      | inr hashInput =>
          change result ∈ support
            ((randomOracle (spec := HashSpec) hashInput).run initialCache) at hmem
          exact QueryImpl.withCaching_cache_le uniformSampleImpl hashInput initialCache
            result hmem
  | inr request =>
      exact xmssRom_cache_le
        (Concrete.scheme.sign secretKey request.leafIndex request.message)
        initialCache result hmem

theorem cappedCacheTracedMappedAdversaryImpl_query_cachesLe
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialCache : QueryCache HashSpec) (initialTrace : SigningCacheTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      (QueryCache HashSpec × SigningCacheTrace))
    (htrace : initialTrace.CachesLe initialCache)
    (hmem : result ∈ support
      ((cappedCacheTracedMappedAdversaryImpl publicKey secretKey input).run
        (initialCache, initialTrace))) :
    result.2.2.CachesLe result.2.1 := by
  rw [cappedCacheTracedMappedAdversaryImpl, QueryImpl.extendState_apply,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨output, finalCache⟩, hbase, hpure⟩ := hmem
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  exact signingCacheTraceUpdate_cachesLe input initialCache output finalCache
    initialTrace htrace
    (cappedUnloggedMappedAdversaryImpl_cache_le publicKey secretKey input initialCache
      (output, finalCache) hbase)

theorem cappedCacheTracedMappedAdversaryImpl_query_successfulEncodingsCached
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialCache : QueryCache HashSpec) (initialTrace : SigningCacheTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      (QueryCache HashSpec × SigningCacheTrace))
    (htrace : initialTrace.SuccessfulEncodingsCached secretKey)
    (hmem : result ∈ support
      ((cappedCacheTracedMappedAdversaryImpl publicKey secretKey input).run
        (initialCache, initialTrace))) :
    result.2.2.SuccessfulEncodingsCached secretKey := by
  rw [cappedCacheTracedMappedAdversaryImpl, QueryImpl.extendState_apply,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨output, finalCache⟩, hbase, hpure⟩ := hmem
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  cases input with
  | inl worldInput => simpa [signingCacheTraceUpdate] using htrace
  | inr request =>
      intro entry hentry
      rw [signingCacheTraceUpdate, List.mem_append] at hentry
      rcases hentry with hentry | hentry
      · exact htrace entry hentry
      · simp only [List.mem_singleton] at hentry
        subst entry
        intro signature hsignature
        change output = some signature at hsignature
        subst output
        exact Concrete.precomputedCappedSign_success_encodingInput_cached secretKey request
          initialCache finalCache signature hbase

theorem cappedCacheTracedMappedAdversaryImpl_query_preservesOtherValidEncodingInputs
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialCache : QueryCache HashSpec) (initialTrace : SigningCacheTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      (QueryCache HashSpec × SigningCacheTrace))
    (htrace : initialTrace.PreservesOtherValidEncodingInputs secretKey)
    (hmem : result ∈ support
      ((cappedCacheTracedMappedAdversaryImpl publicKey secretKey input).run
        (initialCache, initialTrace))) :
    result.2.2.PreservesOtherValidEncodingInputs secretKey := by
  rw [cappedCacheTracedMappedAdversaryImpl, QueryImpl.extendState_apply,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨output, finalCache⟩, hbase, hpure⟩ := hmem
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  cases input with
  | inl worldInput => simpa [SigningCacheTrace.PreservesOtherValidEncodingInputs,
      signingCacheTraceUpdate] using htrace
  | inr request =>
      intro entry hentry
      rw [signingCacheTraceUpdate, List.mem_append] at hentry
      rcases hentry with hentry | hentry
      · exact htrace entry hentry
      · simp only [List.mem_singleton] at hentry
        subst entry
        intro signature hsignature targetLeafIndex targetInput encoding hdecode hother hnone
        change output = some signature at hsignature
        subst output
        by_cases hleafIndex : request.leafIndex = targetLeafIndex
        · exact Concrete.precomputedCappedSign_preserves_later_valid_other_encodingInput
            secretKey request.leafIndex targetLeafIndex request.message targetInput
            initialCache finalCache finalCache (some signature) hbase le_rfl encoding hdecode
            (by
              intro candidate hcand
              have heq : candidate = signature := Option.some.inj hcand.symm
              subst candidate
              exact hother)
            hnone rfl
        · exact Concrete.precomputedCappedSign_preserves_other_leafIndex_encodingInput
            secretKey request.leafIndex targetLeafIndex request.message targetInput
            initialCache finalCache (some signature) hbase hleafIndex hnone

theorem cappedCacheTracedMappedAdversaryImpl_cachesLe {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialCache : QueryCache HashSpec) (initialTrace : SigningCacheTrace)
    (result : α × (QueryCache HashSpec × SigningCacheTrace))
    (htrace : initialTrace.CachesLe initialCache)
    (hmem : result ∈ support
      ((simulateQ (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
        computation).run (initialCache, initialTrace))) :
    result.2.2.CachesLe result.2.1 :=
  OracleComp.simulateQ_run_preservesInv
    (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
    (fun state => state.2.CachesLe state.1)
    (by
      intro input state hstate queryResult hquery
      exact cappedCacheTracedMappedAdversaryImpl_query_cachesLe
        publicKey secretKey input state.1 state.2 queryResult hstate hquery)
    computation (initialCache, initialTrace) htrace result hmem

theorem cappedCacheTracedMappedAdversaryImpl_successfulEncodingsCached {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialCache : QueryCache HashSpec) (initialTrace : SigningCacheTrace)
    (result : α × (QueryCache HashSpec × SigningCacheTrace))
    (htrace : initialTrace.SuccessfulEncodingsCached secretKey)
    (hmem : result ∈ support
      ((simulateQ (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
        computation).run (initialCache, initialTrace))) :
    result.2.2.SuccessfulEncodingsCached secretKey :=
  OracleComp.simulateQ_run_preservesInv
    (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
    (fun state => state.2.SuccessfulEncodingsCached secretKey)
    (by
      intro input state hstate queryResult hquery
      exact cappedCacheTracedMappedAdversaryImpl_query_successfulEncodingsCached
        publicKey secretKey input state.1 state.2 queryResult hstate hquery)
    computation (initialCache, initialTrace) htrace result hmem

theorem cappedCacheTracedMappedAdversaryImpl_preservesOtherValidEncodingInputs {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialCache : QueryCache HashSpec) (initialTrace : SigningCacheTrace)
    (result : α × (QueryCache HashSpec × SigningCacheTrace))
    (htrace : initialTrace.PreservesOtherValidEncodingInputs secretKey)
    (hmem : result ∈ support
      ((simulateQ (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
        computation).run (initialCache, initialTrace))) :
    result.2.2.PreservesOtherValidEncodingInputs secretKey :=
  OracleComp.simulateQ_run_preservesInv
    (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
    (fun state => state.2.PreservesOtherValidEncodingInputs secretKey)
    (by
      intro input state hstate queryResult hquery
      exact
        cappedCacheTracedMappedAdversaryImpl_query_preservesOtherValidEncodingInputs
          publicKey secretKey input state.1 state.2 queryResult hstate hquery)
    computation (initialCache, initialTrace) htrace result hmem

noncomputable def cappedSelectivelyLoggedMappedAdversaryImpl
    (publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec)
      (WriterT (QueryLog SigningSpec) (StateT (QueryCache HashSpec) ProbComp)) :=
  QueryImpl.withTraceAppend (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
    signingLogFragment

noncomputable def cappedLogTracedMappedAdversaryImpl
    (publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT (QueryCache HashSpec × QueryLog SigningSpec) ProbComp) :=
  QueryImpl.extendState (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
    signingLogUpdate

theorem cappedSelectivelyLoggedMappedAdversaryImpl_apply_inr
    (publicKey : PublicKey) (secretKey : SecretKey) (request : SignRequest) :
    cappedSelectivelyLoggedMappedAdversaryImpl publicKey secretKey (.inr request) =
      QueryImpl.withLogging
        (fun request => simulateQ romImpl
          (Concrete.scheme.sign secretKey
            request.leafIndex request.message)) request := by
  rfl

theorem cappedMappedAdversaryImpl_apply_inr
    (publicKey : PublicKey) (secretKey : SecretKey) (request : SignRequest) :
    cappedMappedAdversaryImpl publicKey secretKey (.inr request) =
      QueryImpl.withLogging
        (fun request => simulateQ romImpl
          (Concrete.scheme.sign secretKey
            request.leafIndex request.message)) request := by
  change WriterT.mk (simulateQ romImpl
      ((QueryImpl.withLogging (spec := SigningSpec)
        (fun request => Concrete.scheme.sign secretKey
          request.leafIndex request.message) request).run)) = _
  apply WriterT.ext
  rw [WriterT.run_mk, QueryImpl.run_withLogging_apply,
    QueryImpl.run_withLogging_apply, simulateQ_bind]
  simp

theorem cappedSelectivelyLoggedMappedAdversaryImpl_eq_mapped
    (publicKey : PublicKey) (secretKey : SecretKey) :
    cappedSelectivelyLoggedMappedAdversaryImpl publicKey secretKey =
      cappedMappedAdversaryImpl publicKey secretKey := by
  funext input
  cases input with
  | inl worldInput =>
      change (do
          let output ← liftM (romImpl worldInput)
          tell ([] : QueryLog SigningSpec)
          pure output) =
        WriterT.mk ((fun output => (output, ([] : QueryLog SigningSpec))) <$>
          romImpl worldInput)
      apply WriterT.ext
      simp
  | inr request =>
      rw [cappedSelectivelyLoggedMappedAdversaryImpl_apply_inr,
        cappedMappedAdversaryImpl_apply_inr]

theorem cappedCacheTracedMappedAdversaryImpl_cache_projection {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialCache : QueryCache HashSpec) (initialTrace : SigningCacheTrace) :
    Prod.map id Prod.fst <$>
        (simulateQ (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
          computation).run (initialCache, initialTrace) =
      (simulateQ (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
        computation).run initialCache :=
  OracleComp.extendState_run_proj_eq
    (cappedUnloggedMappedAdversaryImpl publicKey secretKey) signingCacheTraceUpdate
    computation initialCache initialTrace

theorem cappedCacheTracedMappedAdversaryImpl_log_projection {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialCache : QueryCache HashSpec) (initialTrace : SigningCacheTrace) :
    Prod.map id (fun state => (state.1, state.2.toSigningLog)) <$>
        (simulateQ (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
          computation).run (initialCache, initialTrace) =
      (simulateQ (cappedLogTracedMappedAdversaryImpl publicKey secretKey)
        computation).run (initialCache, initialTrace.toSigningLog) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
    (cappedLogTracedMappedAdversaryImpl publicKey secretKey)
    (fun state => (state.1, state.2.toSigningLog))
  intro input state
  rw [cappedCacheTracedMappedAdversaryImpl, cappedLogTracedMappedAdversaryImpl,
    QueryImpl.extendState_apply, QueryImpl.extendState_apply, map_bind]
  apply bind_congr
  intro result
  simp only [map_pure]
  simpa [Prod.map] using congrArg (fun log => (result.1, (result.2, log)))
    (signingCacheTraceUpdate_toSigningLog input state.1 result.1 result.2 state.2)

theorem cappedSelectivelyLoggedMappedAdversaryImpl_query_run_eq_logTraced
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialCache : QueryCache HashSpec) (initialLog : QueryLog SigningSpec) :
    (fun result =>
      (result.1.1, (result.2, initialLog ++ result.1.2))) <$>
        (((cappedSelectivelyLoggedMappedAdversaryImpl publicKey secretKey input).run).run
          initialCache) =
      (cappedLogTracedMappedAdversaryImpl publicKey secretKey input).run
        (initialCache, initialLog) := by
  rw [cappedSelectivelyLoggedMappedAdversaryImpl, QueryImpl.withTraceAppend_apply,
    cappedLogTracedMappedAdversaryImpl, QueryImpl.extendState_apply]
  simp only [WriterT.run_bind', WriterT.run_monadLift', WriterT.run_tell,
    WriterT.run_pure', StateT.run_bind, StateT.run_pure, map_bind,
    bind_map_left, pure_bind, map_pure, Prod.map, id_eq]
  apply bind_congr
  intro result
  simp [signingLogUpdate]

theorem cappedSelectivelyLoggedMappedAdversaryImpl_run_eq_logTraced {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialCache : QueryCache HashSpec) (initialLog : QueryLog SigningSpec) :
    (fun result =>
      (result.1.1, (result.2, initialLog ++ result.1.2))) <$>
        (((simulateQ (cappedSelectivelyLoggedMappedAdversaryImpl publicKey secretKey)
          computation).run).run initialCache) =
      (simulateQ (cappedLogTracedMappedAdversaryImpl publicKey secretKey)
        computation).run (initialCache, initialLog) := by
  induction computation using OracleComp.inductionOn generalizing
      initialCache initialLog with
  | pure value => simp
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, WriterT.run_bind', StateT.run_bind, map_bind, id_map]
      rw [← cappedSelectivelyLoggedMappedAdversaryImpl_query_run_eq_logTraced
        publicKey secretKey input initialCache initialLog]
      simp only [bind_map_left]
      apply bind_congr
      intro prefixResult
      simpa [List.append_assoc] using
        ih prefixResult.1.1 prefixResult.2 (initialLog ++ prefixResult.1.2)

theorem cappedCacheTracedMappedAdversaryImpl_log_projection_eq_mapped {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialCache : QueryCache HashSpec) :
    Prod.map id (fun state => (state.1, state.2.toSigningLog)) <$>
        (simulateQ (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
          computation).run (initialCache, []) =
      (fun result => (result.1.1, (result.2, result.1.2))) <$>
        (((simulateQ (cappedMappedAdversaryImpl publicKey secretKey)
          computation).run).run initialCache) := by
  rw [cappedCacheTracedMappedAdversaryImpl_log_projection]
  simp only [SigningCacheTrace.toSigningLog, List.map_nil]
  rw [← cappedSelectivelyLoggedMappedAdversaryImpl_run_eq_logTraced
    publicKey secretKey computation initialCache []]
  rw [cappedSelectivelyLoggedMappedAdversaryImpl_eq_mapped]
  rfl

noncomputable def cappedDetailedGameAfterKeygenWithSigningTrace
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec) :
    ProbComp (GameOutcome × (QueryCache HashSpec × SigningCacheTrace)) := do
  let (forgery, adversaryCache, trace) ←
    (simulateQ (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
      (adversary.main publicKey)).run (initialCache, [])
  let (verified, finalCache) ←
    (simulateQ romImpl
      (Concrete.scheme.verify publicKey forgery.leafIndex forgery.message
        forgery.signature)).run adversaryCache
  pure (⟨publicKey, secretKey, forgery, trace.toSigningLog, verified⟩,
    (finalCache, trace))

theorem cappedDetailedGameAfterKeygenWithSigningTrace_cache_projection
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec) :
    Prod.map id Prod.fst <$>
        cappedDetailedGameAfterKeygenWithSigningTrace adversary publicKey secretKey
          initialCache =
      (simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary publicKey secretKey)).run
          initialCache := by
  let finish : Forgery × (QueryCache HashSpec × QueryLog SigningSpec) →
      ProbComp (GameOutcome × QueryCache HashSpec) := fun result => do
    let (verified, finalCache) ←
      (simulateQ romImpl
        (Concrete.scheme.verify publicKey result.1.leafIndex result.1.message
          result.1.signature)).run result.2.1
    pure (⟨publicKey, secretKey, result.1, result.2.2, verified⟩, finalCache)
  have hbridge := congrArg (fun computation => computation >>= finish)
    (cappedCacheTracedMappedAdversaryImpl_log_projection_eq_mapped publicKey secretKey
      (adversary.main publicKey) initialCache)
  simpa [cappedDetailedGameAfterKeygenWithSigningTrace, detailedGameAfterKeygen,
    cappedMappedAdversaryImpl, finish, bind_map_left, map_bind, bind_assoc,
    Prod.map, QueryImpl.simulateQ_writerTMapBase_run] using hbridge

noncomputable def cappedDetailedGameWithSigningTrace
    (adversary : Adversary) :
    ProbComp (GameOutcome × (QueryCache HashSpec × SigningCacheTrace)) := do
  let keyResult ← (simulateQ romImpl Concrete.scheme.keygen).run ∅
  cappedDetailedGameAfterKeygenWithSigningTrace adversary keyResult.1.1 keyResult.1.2
    keyResult.2

theorem cappedDetailedGameWithSigningTrace_cache_projection
    (adversary : Adversary) :
    Prod.map id Prod.fst <$> cappedDetailedGameWithSigningTrace adversary =
      detailedGameWithCache Concrete.scheme adversary := by
  unfold cappedDetailedGameWithSigningTrace detailedGameWithCache detailedGameCore
  rw [simulateQ_bind, StateT.run_bind]
  simp only [map_bind]
  apply bind_congr
  intro keyResult
  exact cappedDetailedGameAfterKeygenWithSigningTrace_cache_projection adversary
    keyResult.1.1 keyResult.1.2 keyResult.2

theorem cappedDetailedGameAfterKeygenWithSigningTrace_invariants
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec)
    (result : GameOutcome × (QueryCache HashSpec × SigningCacheTrace))
    (hmem : result ∈ support
      (cappedDetailedGameAfterKeygenWithSigningTrace adversary publicKey secretKey
        initialCache)) :
    result.1.secretKey = secretKey ∧
      result.2.2.toSigningLog = result.1.signingLog ∧
      result.2.2.CachesLe result.2.1 ∧
      result.2.2.SuccessfulEncodingsCached secretKey := by
  unfold cappedDetailedGameAfterKeygenWithSigningTrace at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨forgery, adversaryCache, trace⟩, hadversary, hrest⟩ := hmem
  rw [mem_support_bind_iff] at hrest
  obtain ⟨⟨verified, finalCache⟩, hverify, hfinal⟩ := hrest
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have htrace := cappedCacheTracedMappedAdversaryImpl_cachesLe publicKey secretKey
      (adversary.main publicKey) initialCache []
      (forgery, (adversaryCache, trace)) (by simp [SigningCacheTrace.CachesLe])
      hadversary
    exact htrace.mono (xmssRom_cache_le
      (Concrete.scheme.verify publicKey forgery.leafIndex forgery.message
        forgery.signature) adversaryCache (verified, finalCache) hverify)
  · exact cappedCacheTracedMappedAdversaryImpl_successfulEncodingsCached
      publicKey secretKey (adversary.main publicKey) initialCache []
      (forgery, (adversaryCache, trace))
      (by simp [SigningCacheTrace.SuccessfulEncodingsCached]) hadversary

theorem cappedDetailedGameAfterKeygenWithSigningTrace_preservesOtherValidEncodingInputs
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec)
    (result : GameOutcome × (QueryCache HashSpec × SigningCacheTrace))
    (hmem : result ∈ support
      (cappedDetailedGameAfterKeygenWithSigningTrace adversary publicKey secretKey
        initialCache)) :
    result.2.2.PreservesOtherValidEncodingInputs secretKey := by
  unfold cappedDetailedGameAfterKeygenWithSigningTrace at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨forgery, adversaryCache, trace⟩, hadversary, hrest⟩ := hmem
  rw [mem_support_bind_iff] at hrest
  obtain ⟨⟨verified, finalCache⟩, _hverify, hfinal⟩ := hrest
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  exact cappedCacheTracedMappedAdversaryImpl_preservesOtherValidEncodingInputs
    publicKey secretKey (adversary.main publicKey) initialCache []
    (forgery, (adversaryCache, trace))
    (by simp [SigningCacheTrace.PreservesOtherValidEncodingInputs]) hadversary

theorem cappedDetailedGameWithSigningTrace_invariants
    (adversary : Adversary)
    (result : GameOutcome × (QueryCache HashSpec × SigningCacheTrace))
    (hmem : result ∈ support (cappedDetailedGameWithSigningTrace adversary)) :
    result.2.2.toSigningLog = result.1.signingLog ∧
      result.2.2.CachesLe result.2.1 ∧
      result.2.2.SuccessfulEncodingsCached result.1.secretKey := by
  unfold cappedDetailedGameWithSigningTrace at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, _hkeygen, hrest⟩ := hmem
  obtain ⟨hsecretKey, hlog, hcaches, hcached⟩ :=
    cappedDetailedGameAfterKeygenWithSigningTrace_invariants adversary
      publicKey secretKey keyCache result hrest
  exact ⟨hlog, hcaches, by simpa [hsecretKey] using hcached⟩

theorem cappedDetailedGameWithSigningTrace_preservesOtherValidEncodingInputs
    (adversary : Adversary)
    (result : GameOutcome × (QueryCache HashSpec × SigningCacheTrace))
    (hmem : result ∈ support (cappedDetailedGameWithSigningTrace adversary)) :
    result.2.2.PreservesOtherValidEncodingInputs result.1.secretKey := by
  unfold cappedDetailedGameWithSigningTrace at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, _hkeygen, hrest⟩ := hmem
  have hpreserves :=
    cappedDetailedGameAfterKeygenWithSigningTrace_preservesOtherValidEncodingInputs
      adversary publicKey secretKey keyCache result hrest
  have hsecretKey :=
    (cappedDetailedGameAfterKeygenWithSigningTrace_invariants adversary publicKey
      secretKey keyCache result hrest).1
  simpa [hsecretKey] using hpreserves

theorem SigningCacheEntry.freshForgedEncodingCollision_finalCache_none_of_valid
    (secretKey : SecretKey) (forgery : Forgery)
    (gameCache : QueryCache HashSpec) (entry : SigningCacheEntry)
    (hpreserves : entry.PreservesOtherValidEncodingInputs secretKey)
    (hcache : entry.finalCache ≤ gameCache)
    (hevent : entry.FreshForgedEncodingCollision secretKey forgery gameCache)
    (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash gameCache secretKey.parameter forgery.leafIndex
        (forgery.message, forgery.signature.randomness)) = some encoding) :
    entry.finalCache
      (Concrete.CacheView.encodingInput secretKey.parameter forgery.leafIndex
        (forgery.message, forgery.signature.randomness)) = none := by
  obtain ⟨signature, _signedOutput, forgedOutput, hsignature, _hleafIndex,
    hinitial, _hsigned, hforged, hne, _hdigest⟩ := hevent
  let forgedInput := Concrete.CacheView.encodingInput secretKey.parameter
    forgery.leafIndex (forgery.message, forgery.signature.randomness)
  cases hlocal : entry.finalCache forgedInput with
  | none => rfl
  | some localOutput =>
      have hgame := hcache hlocal
      have houtput : localOutput = forgedOutput :=
        Option.some.inj (hgame.symm.trans hforged)
      have hdecodeLocal : TargetSum.decodeDigest
          (Concrete.CacheView.encodingHash entry.finalCache secretKey.parameter
            forgery.leafIndex (forgery.message, forgery.signature.randomness)) =
          some encoding := by
        rw [Concrete.CacheView.encodingHash,
          Concrete.CacheView.digestAt_eq_of_cache_eq_some hlocal, houtput,
          ← Concrete.CacheView.digestAt_eq_of_cache_eq_some hforged,
          ← Concrete.CacheView.encodingHash]
        exact hdecode
      have hnone := hpreserves signature hsignature forgery.leafIndex
        (forgery.message, forgery.signature.randomness) encoding hdecodeLocal hne
        hinitial
      rw [hlocal] at hnone
      exact hnone

theorem SigningCacheEntry.postSigningFreshForgedEncodingCollision_of_valid_fresh
    (secretKey : SecretKey) (forgery : Forgery)
    (gameCache : QueryCache HashSpec) (entry : SigningCacheEntry)
    (hpreserves : entry.PreservesOtherValidEncodingInputs secretKey)
    (hcache : entry.finalCache ≤ gameCache)
    (hevent : entry.FreshForgedEncodingCollision secretKey forgery gameCache)
    (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash gameCache secretKey.parameter forgery.leafIndex
        (forgery.message, forgery.signature.randomness)) = some encoding)
    (signature : Signature) (hsignature : entry.signature = some signature)
    (hsignedFresh : entry.initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
        (entry.request.message, signature.randomness)) = none) :
    entry.PostSigningFreshForgedEncodingCollision secretKey forgery gameCache :=
  ⟨hevent, entry.freshForgedEncodingCollision_finalCache_none_of_valid secretKey
    forgery gameCache hpreserves hcache hevent encoding hdecode,
    signature, hsignature, hsignedFresh⟩

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedEncodingGameTrace.lean
section

@[expose] public section

/-!
# The detailed game with its encoding action trace

`cappedDetailedGameWithEncodingTrace` runs the detailed game of the concrete scheme (its capped
retry signer) with the signing cache trace and, on top, the encoding actions of
`EncodingActionTrace`: each oracle step appends its observation, and the final verification appends
the forgery's fresh encoding query. Forgetting the encoding trace gives
`cappedDetailedGameWithSigningTrace` (`cappedDetailedGameWithEncodingTrace_projection`), and
forgetting both traces `detailedGameWithCache`
(`cappedDetailedGameWithEncodingTrace_cache_projection`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

noncomputable def cappedEncodingTracedMappedAdversaryImpl
    (publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)
        ProbComp) :=
  QueryImpl.extendState
    (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
    (encodingActionTraceUpdate secretKey)

theorem cappedEncodingTracedMappedAdversaryImpl_projection {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialState : QueryCache HashSpec × SigningCacheTrace)
    (initialTrace : EncodingActionTrace) :
    Prod.map id Prod.fst <$>
        (simulateQ (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
          computation).run (initialState, initialTrace) =
      (simulateQ (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
        computation).run initialState :=
  OracleComp.extendState_run_proj_eq
    (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
    (encodingActionTraceUpdate secretKey) computation initialState initialTrace

noncomputable def cappedDetailedGameAfterKeygenWithEncodingTrace
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec) :
    ProbComp (GameOutcome ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)) := do
  let (forgery, adversaryState, encodingTrace) ←
    (simulateQ (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
      (adversary.main publicKey)).run ((initialCache, []), [])
  let (verified, finalCache) ←
    (simulateQ romImpl
      (Concrete.scheme.verify publicKey forgery.leafIndex forgery.message
        forgery.signature)).run adversaryState.1
  let finalEncodingTrace := appendVerificationEncodingObservation secretKey forgery
    adversaryState.1 finalCache encodingTrace
  pure (⟨publicKey, secretKey, forgery, adversaryState.2.toSigningLog, verified⟩,
    ((finalCache, adversaryState.2), finalEncodingTrace))

theorem cappedDetailedGameAfterKeygenWithEncodingTrace_projection
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec) :
    (fun result => (result.1, result.2.1)) <$>
        cappedDetailedGameAfterKeygenWithEncodingTrace adversary publicKey secretKey
          initialCache =
      cappedDetailedGameAfterKeygenWithSigningTrace adversary publicKey secretKey
        initialCache := by
  let finishEncoding : Forgery ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace) →
      ProbComp (GameOutcome × (QueryCache HashSpec × SigningCacheTrace)) :=
    fun result => do
      let (verified, finalCache) ←
        (simulateQ romImpl
          (Concrete.scheme.verify publicKey result.1.leafIndex result.1.message
            result.1.signature)).run result.2.1.1
      pure (⟨publicKey, secretKey, result.1, result.2.1.2.toSigningLog, verified⟩,
        (finalCache, result.2.1.2))
  let finishSigning : Forgery × (QueryCache HashSpec × SigningCacheTrace) →
      ProbComp (GameOutcome × (QueryCache HashSpec × SigningCacheTrace)) :=
    fun result => do
      let (verified, finalCache) ←
        (simulateQ romImpl
          (Concrete.scheme.verify publicKey result.1.leafIndex result.1.message
            result.1.signature)).run result.2.1
      pure (⟨publicKey, secretKey, result.1, result.2.2.toSigningLog, verified⟩,
        (finalCache, result.2.2))
  have hbridge := congrArg (fun computation => computation >>= finishSigning)
    (cappedEncodingTracedMappedAdversaryImpl_projection publicKey secretKey
      (adversary.main publicKey) (initialCache, []) [])
  simpa [cappedDetailedGameAfterKeygenWithEncodingTrace,
    cappedDetailedGameAfterKeygenWithSigningTrace, finishEncoding, finishSigning,
    bind_map_left, map_bind, bind_assoc, Prod.map] using hbridge

noncomputable def cappedDetailedGameWithEncodingTrace
    (adversary : Adversary) :
    ProbComp (GameOutcome ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)) := do
  let keyResult ← (simulateQ romImpl Concrete.scheme.keygen).run ∅
  cappedDetailedGameAfterKeygenWithEncodingTrace adversary keyResult.1.1
    keyResult.1.2 keyResult.2

theorem cappedDetailedGameWithEncodingTrace_projection
    (adversary : Adversary) :
    (fun result => (result.1, result.2.1)) <$>
        cappedDetailedGameWithEncodingTrace adversary =
      cappedDetailedGameWithSigningTrace adversary := by
  unfold cappedDetailedGameWithEncodingTrace cappedDetailedGameWithSigningTrace
  simp only [map_bind]
  apply bind_congr
  intro keyResult
  exact cappedDetailedGameAfterKeygenWithEncodingTrace_projection adversary
    keyResult.1.1 keyResult.1.2 keyResult.2

theorem cappedDetailedGameWithEncodingTrace_cache_projection
    (adversary : Adversary) :
    (fun result => (result.1, result.2.1.1)) <$>
        cappedDetailedGameWithEncodingTrace adversary =
      detailedGameWithCache Concrete.scheme adversary := by
  calc
    _ = Prod.map id Prod.fst <$>
        cappedDetailedGameWithSigningTrace adversary := by
          rw [← cappedDetailedGameWithEncodingTrace_projection, Functor.map_map]
          rfl
    _ = _ := cappedDetailedGameWithSigningTrace_cache_projection adversary

end XmssSecurity
end

end
