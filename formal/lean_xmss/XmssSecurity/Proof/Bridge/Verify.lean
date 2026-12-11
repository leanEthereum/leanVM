module

public import LeanXmss.Scheme
public import XmssSecurity.Proof.ForgeryCases
import Common.SequenceFin

/-! # Verification of the byte specification in the packed hash model -/

@[expose] public section

/-!
## The real scheme in the model's terms

`LeanXmss` and the model hash the same bytes. Each hash call, decoding step and verification routine
of `LeanXmss` equals the model's, with the leaf index of a signature moved to the request.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

set_option backward.isDefEq.respectTransparency false

/-! ## Hash inputs -/

/-- The model's big-endian bytes of a number cut to the width are the statement's. -/
theorem bytesBE_ofNat (n x : Nat) :
    bytesBE n (BitVec.ofNat (8 * n) x) = HashSig.bigEndian n x := by
  apply List.ext_getElem (by simp [bytesBE, HashSig.bigEndian])
  intro i h1 _
  simp only [bytesBE, List.length_ofFn] at h1
  simp only [bytesBE, List.getElem_ofFn, HashSig.bigEndian, List.getElem_map,
    List.getElem_reverse, List.getElem_range, List.length_range]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.toUInt8]
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul]
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  have e (m : ℕ) : (UInt8.ofNat m).toNat = m % 2 ^ 8 := by
    simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
  rw [e, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hb : b < 8
  · have : b + 8 * (n - 1 - i) < 8 * n := by omega
    simp [hb, this]
  · simp [hb]

/-- The statement's address at layer and tree `0` is the model's. -/
theorem address_eq_fieldBytes (type keyPair word2 word3 : Nat) :
    HashSig.address 0 0 type keyPair word2 word3 =
      fieldBytes (tweakFields type keyPair word2 word3) := by
  simp only [HashSig.address, ← bytesBE_ofNat]
  rfl

theorem hash_eq {parameter : PublicParameter} {domain : LeanXmss.HashDomain} {domain' : HashDomain}
    {payload payload' : HashInput}
    (h : LeanXmss.tweakableHashInput parameter domain payload =
      tweakableHashInput parameter domain' payload') :
    (LeanXmss.Verification.tweakableHashWithHash parameter domain payload :
        OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.tweakableHash parameter domain' payload' : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash LeanXmss.Verification.tweakableHashWithHash
      LeanXmss.Verification.thWithHash
  rw [LeanXmss.hasherInput_hashDomainAddress, h]
  rfl

theorem chain_input (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) :
    LeanXmss.tweakableHashInput parameter (.chain key chain step)
        (HashSig.littleEndianBytes 18 value) =
      tweakableHashInput parameter (.chain key chain step) (Concrete.valueBytes value) := by
  simp only [LeanXmss.tweakableHashInput, tweakableHashInput, LeanXmss.tweakBytes, tweakBytes,
    LeanXmss.hashDomainAddress, hashDomainFields, address_eq_fieldBytes]
  rfl

theorem leaf_input (parameter : PublicParameter) (key : LeafIndex) (payload : HashInput) :
    LeanXmss.tweakableHashInput parameter (.leaf key) payload =
      tweakableHashInput parameter (.leaf key) payload := by
  simp only [LeanXmss.tweakableHashInput, tweakableHashInput, LeanXmss.tweakBytes, tweakBytes,
    LeanXmss.hashDomainAddress, hashDomainFields, address_eq_fieldBytes]
  rfl

theorem node_input (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (payload : HashInput) :
    LeanXmss.tweakableHashInput parameter (.node (level.val + 1) node.val) payload =
      tweakableHashInput parameter (.merkle level node) payload := by
  simp only [LeanXmss.tweakableHashInput, tweakableHashInput, LeanXmss.tweakBytes, tweakBytes,
    LeanXmss.hashDomainAddress, hashDomainFields, address_eq_fieldBytes]
  rfl

theorem message_input (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomness) :
    LeanXmss.digestInput randomness parameter root message key =
      Concrete.encodingHashInput parameter root key message randomness := by
  simp only [LeanXmss.digestInput, LeanXmss.framedMessage, Concrete.encodingHashInput,
    Concrete.encodingFrame, List.append_assoc, ← bytesBE_ofNat]
  rfl

/-! ## Hashing routines -/

theorem chainWalk_eq (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    (LeanXmss.Verification.chainWalkWithHash parameter key chain start steps value :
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

theorem leafHash_eq (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    (LeanXmss.Verification.leafHashWithHash parameter key endpoints :
        OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.leafHash parameter key endpoints : OracleComp HashSpec Digest) :=
  hash_eq (leaf_input parameter key _)

theorem messageDigest_eq (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomness) :
    (LeanXmss.Verification.messageDigestWithHash parameter root key message
        randomness : OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.encodingHash parameter root key message randomness : OracleComp HashSpec Digest) := by
  unfold Concrete.encodingHash LeanXmss.Verification.messageDigestWithHash
  rw [message_input]
  rfl

theorem nodeHash_eq (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (left right : Digest) :
    (LeanXmss.Verification.tweakableHashWithHash parameter (.node (level.val + 1) node.val)
        (HashSig.OverPermutation.nodePayload left right) : OracleComp LeanXmss.HashSpec
            HashSig.Digest) =
      (Concrete.nodeHash parameter level node left right : OracleComp HashSpec Digest) :=
  hash_eq (node_input parameter level node _)

/-! ## The codeword -/

theorem encoding_eq (digest : Digest) :
    (HashSig.digestDigits digest : LeanXmss.Encoding) = TargetSum.digestEncoding digest := rfl

theorem valid_iff (digest : Digest) :
    LeanXmss.Codeword.Valid digest ↔ TargetSum.Valid (TargetSum.digestEncoding digest) := by
  unfold LeanXmss.Codeword.Valid TargetSum.Valid HashSig.digitSum TargetSum.sum
  exact Iff.rfl

theorem decode_eq (digest : Digest) :
    LeanXmss.Codeword.decode digest = TargetSum.decodeDigest digest := by
  unfold LeanXmss.Codeword.decode TargetSum.decodeDigest
  by_cases h : TargetSum.Valid (TargetSum.digestEncoding digest)
  · rw [ite_eq_left ((valid_iff digest).2 h), ite_eq_left h, encoding_eq]
  · rw [ite_eq_right (mt (valid_iff digest).1 h), ite_eq_right h]

/-! ## Verification -/

theorem sequenceFin_eq {m : Type → Type} [Monad m] {α : Type} {n : Nat} (c : Fin n → m α) :
    HashSig.OverPermutation.sequenceFin c = Concrete.sequenceFin c := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Common.sequenceFin_succ, Concrete.sequenceFin, ih]

theorem treeFold_eq (parameter : PublicParameter) (key : LeafIndex) (signature : Signature)
    (leaf : Digest) (levels : Nat) (hlevels : levels ≤ treeHeight) :
    (LeanXmss.Verification.treeFoldWithHash parameter key signature.authPath levels leaf :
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
        dite_eq_left (show levels < LeanXmss.logLifetime from h)]
      by_cases hb : key.val.testBit levels
      · simp only [hb, ite_true]
        exact nodeHash_eq parameter ⟨levels, h⟩ (Concrete.nodeIndex key levels) _ _
      · simp only [hb, Bool.false_eq_true, ite_false]
        exact nodeHash_eq parameter ⟨levels, h⟩ (Concrete.nodeIndex key levels) _ _

/-- A model signature at a leaf index as the real scheme's. -/
def toRealSig (index : LeafIndex) (signature : Signature) : LeanXmss.SignatureFields :=
  ⟨index, signature.randomness, signature.chainValue, signature.authPath⟩

/-- A real signature as the model's, its leaf index dropped. -/
def toModelSig (signature : LeanXmss.SignatureFields) : Signature where
  randomness := signature.randomizer
  chainValue := signature.chainValues
  authPath := signature.authenticationPath

def toRealPk (publicKey : PublicKey) : LeanXmss.PublicKeyFields :=
  ⟨publicKey.root, publicKey.parameter⟩

def toModelPk (publicKey : LeanXmss.PublicKeyFields) : PublicKey :=
  ⟨publicKey.root, publicKey.parameter⟩

@[simp] theorem toRealSig_leafIndex (index : LeafIndex) (signature : Signature) :
    (toRealSig index signature).leafIndex = index := rfl

@[simp] theorem toModelSig_toRealSig (index : LeafIndex) (signature : Signature) :
    toModelSig (toRealSig index signature) = signature := rfl

@[simp] theorem toRealSig_toModelSig (signature : LeanXmss.SignatureFields) :
    toRealSig signature.leafIndex (toModelSig signature) = signature := rfl

theorem recoverChain_eq (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (digit : Digit) (value : Digest) :
    (LeanXmss.Verification.recoverChainWithHash parameter key chain digit
        value :
        OracleComp LeanXmss.HashSpec HashSig.Digest) =
      (Concrete.recoverChain parameter key chain digit value : OracleComp HashSpec Digest) :=
  chainWalk_eq parameter key chain _ _ value

theorem verify_eq (publicKey : PublicKey) (index : LeafIndex) (message : Message)
    (signature : Signature) :
    (LeanXmss.Verification.verifyWithHash (toRealPk publicKey) message (toRealSig index signature) :
        OracleComp LeanXmss.HashSpec Bool) =
      (Concrete.verify publicKey index message signature : OracleComp HashSpec Bool) := by
  unfold LeanXmss.Verification.verifyWithHash Concrete.verify Concrete.verifyAfterLeaf
    LeanXmss.Verification.otsLeafWithHash
  simp only [toRealSig, toRealPk, bind_assoc]
  rw [messageDigest_eq]
  apply bind_congr
  intro digest
  rw [decode_eq]
  cases TargetSum.decodeDigest digest with
  | none => simp
  | some encoding =>
      simp only [bind_assoc, pure_bind, sequenceFin_eq, recoverChain_eq, leafHash_eq,
        Concrete.recoverEndpoints]
      apply bind_congr
      intro endpoints
      apply bind_congr
      intro leaf
      rw [treeFold_eq publicKey.parameter index signature leaf LeanXmss.logLifetime le_rfl]
      rfl

theorem verify_eq' (publicKey : PublicKey) (message : Message)
    (signature : LeanXmss.SignatureFields) :
    (LeanXmss.Verification.verifyWithHash (toRealPk publicKey) message signature :
        OracleComp LeanXmss.HashSpec Bool) =
      (Concrete.verify publicKey signature.leafIndex message (toModelSig signature) :
        OracleComp HashSpec Bool) := by
  conv_lhs => rw [← toRealSig_toModelSig signature]
  exact verify_eq publicKey signature.leafIndex message (toModelSig signature)

theorem verify_real (publicKey : LeanXmss.PublicKeyFields) (message : Message)
    (signature : LeanXmss.SignatureFields) :
    (LeanXmss.Verification.verifyWithHash publicKey message signature : OracleComp LeanXmss.HashSpec Bool) =
      (Concrete.verify (toModelPk publicKey) signature.leafIndex message (toModelSig signature) :
        OracleComp HashSpec Bool) :=
  verify_eq' (toModelPk publicKey) message signature

end XmssSecurity.Bridge
end
