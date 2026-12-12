module

public import XmssSecurity.Proof.Bridge.Shake

/-!
# The randomizer's key

`SK.prf` is the keys label's answer at bytes `18` to `49`; it enters only the inputs
`SK.prf || P || M' || BE_32(e)` of the randomizer bases. Every other honest SHAKE256 read is a
one-time key's label, which differs from the keys label in its address type (`5` against `9`): the
signer and the tree read nothing else of the table (`Ots.*`), so the keys label's answer can be
drawn apart from the rest.

In parts:

* The labels
* Reads of the one-time keys' labels only
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.ShakeBridge

open LeanXmss HashSig Common.TwoHash

/-! ## The labels -/

/-- The keys label `keysTag || A_keys`. -/
def keysLabel : Label := labelOf (KeyGenerationAndSigning.keysInput secretKey0)

/-- One-time key `e`'s label `P || A_prf(e)`. -/
def otsLabel (parameter : PublicParameter) (key : LeafIndex) : Label :=
  labelOf (KeyGenerationAndSigning.otsInput parameter key secretKey0)

theorem labelOf_otsInput (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) :
    labelOf (KeyGenerationAndSigning.otsInput parameter key secretKey) = otsLabel parameter key := by
  apply Vector.toList_inj.mp
  simp only [otsLabel, KeyGenerationAndSigning.otsInput, hasherInput]
  rw [labelOf_append _ _ (by simp [littleEndianBytes, keygenDomainAddress, address, bigEndian]),
    labelOf_append _ _ (by simp [littleEndianBytes, keygenDomainAddress, address, bigEndian])]

theorem labelOf_keysInput (secretKey : SecretKey) :
    labelOf (KeyGenerationAndSigning.keysInput secretKey) = keysLabel := by
  apply Vector.toList_inj.mp
  simp only [keysLabel, KeyGenerationAndSigning.keysInput]
  rw [labelOf_append _ _ (by simp [keysTag, keygenDomainAddress, address, bigEndian]),
    labelOf_append _ _ (by simp [keysTag, keygenDomainAddress, address, bigEndian])]

/-- A one-time key's label is not the keys label: their address types differ at byte `27`. -/
theorem otsLabel_ne_keysLabel (parameter : PublicParameter) (key : LeafIndex) :
    otsLabel parameter key ≠ keysLabel := by
  intro h
  have h27 := congrArg (fun l : Label ↦ l.toList[27]?) h
  simp only [otsLabel, keysLabel, KeyGenerationAndSigning.otsInput,
    KeyGenerationAndSigning.keysInput, hasherInput] at h27
  rw [labelOf_append _ _ (by simp [littleEndianBytes, keygenDomainAddress, address, bigEndian]),
    labelOf_append _ _ (by simp [keysTag, keygenDomainAddress, address, bigEndian])] at h27
  rw [List.getElem?_append_right (by simp [littleEndianBytes]),
    List.getElem?_append_right (by simp [keysTag, bigEndian])] at h27
  simp [littleEndianBytes, keysTag, keygenDomainAddress, address, bigEndian] at h27

/-! ## Reads of the one-time keys' labels only

Two tables that agree off the keys label give the same tree, paths and one-time signatures. -/

namespace Ots

open LeanXmss.Verification LeanXmss.KeyGenerationAndSigning

attribute [local irreducible] Codeword.decode

variable {g g' : {l : Label // AllLabels l} → ShakeOutput}
  (hg : ∀ l : {l : Label // AllLabels l}, l.1 ≠ keysLabel → g l = g' l)
include hg

theorem otsSecrets (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) :
    simulateQ (tabH g) (otsSecretsWithHash (m := OracleComp TwoHash) parameter key secretKey) =
      simulateQ (tabH g') (otsSecretsWithHash (m := OracleComp TwoHash) parameter key secretKey) := by
  simp only [otsSecretsWithHash, simulateQ_map, shakeWithHash, simulateQ_shakeQuery, tabH]
  rw [hg _ (by rw [labelOf_otsInput]; exact otsLabel_ne_keysLabel parameter key)]

theorem oneTimePublicKey (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) :
    simulateQ (tabH g) (oneTimePublicKeyWithHash (m := OracleComp TwoHash) parameter key
      secretKey) =
      simulateQ (tabH g') (oneTimePublicKeyWithHash (m := OracleComp TwoHash) parameter key
        secretKey) := by
  simp only [oneTimePublicKeyWithHash, simulateQ_bind, LeanXmss.simulateQ_sequenceFin,
    otsSecrets hg, Tab.chainWalk]

theorem treeNode (parameter : PublicParameter) (secretKey : SecretKey) (level index : ℕ) :
    simulateQ (tabH g) (treeNodeWithHash (m := OracleComp TwoHash) parameter secretKey level
      index) =
      simulateQ (tabH g') (treeNodeWithHash (m := OracleComp TwoHash) parameter secretKey level
        index) := by
  simp only [treeNodeWithHash, LeanXmss.simulateQ_buildTree, simulateQ_bind, oneTimePublicKey hg,
    Tab.leafHash, tweakableHashWithHash, Tab.th]

theorem treePath (parameter : PublicParameter) (secretKey : SecretKey) (key : LeafIndex) :
    simulateQ (tabH g) (treePathWithHash (m := OracleComp TwoHash) parameter secretKey key) =
      simulateQ (tabH g') (treePathWithHash (m := OracleComp TwoHash) parameter secretKey key) := by
  simp only [treePathWithHash, LeanXmss.simulateQ_sequenceFin, treeNode hg]

theorem otsSignFrom (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (secretKey : SecretKey) (message : Message) (base : Randomizer) :
    ∀ attempts trial : ℕ,
      simulateQ (tabH g) (otsSignFromWithHash (m := OracleComp TwoHash) parameter root key
        secretKey message base attempts trial) =
        simulateQ (tabH g') (otsSignFromWithHash (m := OracleComp TwoHash) parameter root key
          secretKey message base attempts trial)
  | 0, _ => by simp [otsSignFromWithHash_zero]
  | attempts + 1, trial => by
    simp only [otsSignFromWithHash_succ, simulateQ_bind, Tab.messageDigest]
    refine bind_congr fun digest ↦ ?_
    rcases Codeword.decode digest with _ | encoding
    · exact otsSignFrom parameter root key secretKey message base attempts _
    · simp only [simulateQ_bind, simulateQ_pure, otsSecrets hg, LeanXmss.simulateQ_sequenceFin,
        Tab.chainWalk]

theorem sign (signerKey : SignerKey) (index : LeafIndex) (message : Message) :
    simulateQ (tabH g) (signWithHash (m := OracleComp TwoHash) signerKey index message) =
      simulateQ (tabH g') (signWithHash (m := OracleComp TwoHash) signerKey index message) := by
  simp only [signWithHash, otsSignWithHash, simulateQ_bind, Tab.randomizerBase, otsSignFrom hg]
  refine bind_congr fun signed ↦ ?_
  rcases signed with _ | ⟨randomness, values⟩
  · simp
  · simp only [simulateQ_bind, simulateQ_pure, treePath hg]

end Ots

/-! ## Key generation reads the keys label once -/

open LeanXmss.KeyGenerationAndSigning in
/-- Key generation over a table: `P || SK.prf` from the keys label, then the tree. -/
theorem keygen_keys (g : {l : Label // AllLabels l} → ShakeOutput) :
    simulateQ (tabH g) (keygenWithHash (m := OracleComp TwoHash) secretKey0) = (do
      let root ← simulateQ (tabH g) (treeNodeWithHash (m := OracleComp TwoHash)
        (keysOfOutput (cut ShakeRead.keys (g ⟨keysLabel, trivial⟩))).1 secretKey0 logLifetime 0)
      pure ((⟨root, (keysOfOutput (cut ShakeRead.keys (g ⟨keysLabel, trivial⟩))).1⟩ :
          PublicKeyFields),
        (⟨secretKey0, (keysOfOutput (cut ShakeRead.keys (g ⟨keysLabel, trivial⟩))).1,
          (keysOfOutput (cut ShakeRead.keys (g ⟨keysLabel, trivial⟩))).2, root⟩ : SignerKey))) := by
  simp only [keygenWithHash, deriveSignerKey, deriveKeysWithHash, simulateQ_bind, simulateQ_map,
    simulateQ_pure, shakeWithHash, simulateQ_shakeQuery, tabH, labelOf_keysInput, map_pure,
    pure_bind, bind_assoc]

/-- A table updated at the keys label agrees with it off the keys label. -/
theorem update_agree (g : {l : Label // AllLabels l} → ShakeOutput) (v : ShakeOutput) :
    ∀ l : {l : Label // AllLabels l}, l.1 ≠ keysLabel →
      Function.update g ⟨keysLabel, trivial⟩ v l = g l :=
  fun _ hl ↦ Function.update_of_ne (fun h ↦ hl (congrArg Subtype.val h)) _ _

/-- The game with one hash, the keys `P || SK.prf` given and the one-time keys' labels read in
`g`. -/
noncomputable def game1K (g : {l : Label // AllLabels l} → ShakeOutput)
    (keys : PublicParameter × List UInt8)
    (main1 : PublicKeyFields → OracleComp (OracleWorld + SigningOracleSpecFields) ForgeryFields) :
    OracleComp OracleWorld Bool := do
  let root ← (liftM (simulateQ (tabH g) (KeyGenerationAndSigning.treeNodeWithHash
    (m := OracleComp TwoHash) keys.1 secretKey0 logLifetime 0)) : OracleComp OracleWorld _)
  let pk : PublicKeyFields := ⟨root, keys.1⟩
  let sk : SignerKey := ⟨secretKey0, keys.1, keys.2, root⟩
  let ((forgery, log) : ForgeryFields × QueryLog SigningOracleSpecFields) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningOracleSpecFields) (OracleComp OracleWorld)) + signing1 g sk)
      (main1 pk)).run
  let verified ← (liftM (simulateQ (tabH g) (scheme.verify pk forgery)) : OracleComp OracleWorld _)
  return scheme.win log forgery && verified

theorem scheme_sign (sk : SignerKey) (request : SigningRequest) :
    scheme.sign sk request =
      KeyGenerationAndSigning.signWithHash sk request.leafIndex request.message := rfl

theorem signing1_update (g : {l : Label // AllLabels l} → ShakeOutput) (v : ShakeOutput)
    (sk : SignerKey) :
    signing1 (Function.update g ⟨keysLabel, trivial⟩ v) sk = signing1 g sk := by
  simp only [signing1, scheme_sign, Ots.sign (update_agree g v)]

theorem game1_update (g : {l : Label // AllLabels l} → ShakeOutput) (v : ShakeOutput)
    (main1 : PublicKeyFields → OracleComp (OracleWorld + SigningOracleSpecFields) ForgeryFields) :
    game1 (Function.update g ⟨keysLabel, trivial⟩ v) main1 =
      game1K g (KeyGenerationAndSigning.keysOfOutput (cut ShakeRead.keys v)) main1 := by
  unfold game1 game1K
  rw [show scheme.keygen secretKey0 = KeyGenerationAndSigning.keygenWithHash secretKey0 from rfl,
    keygen_keys, Function.update_self, Ots.treeNode (update_agree g v)]
  simp only [signing1_update, liftM_bind, bind_assoc, liftM_pure, pure_bind]
  refine bind_congr fun root ↦ ?_
  refine bind_congr fun result ↦ ?_
  rw [show scheme.verify _ result.1 = LeanXmss.Verification.verifyWithHash _ result.1.message
      result.1.signature from rfl, Tab.verify, Tab.verify]

/-- **The keys label drawn apart**: over a uniform table, the one-hash game, post-processed by
`post`, is the game whose keys `P || SK.prf` are read from a uniform answer drawn apart from the
table. -/
theorem game1_split {β : Type} (post : OracleComp OracleWorld Bool → OracleComp OracleWorld β)
    (main1 : PublicKeyFields → OracleComp (OracleWorld + SigningOracleSpecFields) ForgeryFields) :
    (($ᵗ ({l : Label // AllLabels l} → ShakeOutput) : ProbComp _) >>= fun g ↦
        (simulateQ HashSpec.romImpl (post (game1 g main1))).run' ∅) =ᵈ
      (($ᵗ ShakeOutput : ProbComp _) >>= fun v ↦
        ($ᵗ ({l : Label // AllLabels l} → ShakeOutput) : ProbComp _) >>= fun g ↦
          (simulateQ HashSpec.romImpl (post (game1K g
            (KeyGenerationAndSigning.keysOfOutput (cut ShakeRead.keys v)) main1))).run' ∅) := by
  have h := (Common.uniform_update_evalDistEq (P := AllLabels) ⟨keysLabel, trivial⟩
    (fun g ↦ (simulateQ HashSpec.romImpl (post (game1 g main1))).run' ∅)).symm
  simp_rw [game1_update] at h
  exact h

end XmssSecurity.ShakeBridge

end
