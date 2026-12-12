module

public import Sphincs.Natural
public import Sphincs.Spec
public import LeanSphincs.Proof.Spec.Main
public import LeanSphincs.Proof.Rpm.Keys

/-!
# leanSPHINCS in the random-permutation model

**The end theorem.** The proof's scheme with the pruned key (`leanSphincs.Rpm.rpmScheme`, typed keys
and signatures over a `Params`, `b = 10`) is strongly unforgeable in the random-permutation model at
the adversary's own count, with the constant 815 (`leanSphincs.Rpm.standardUsers`). The statement's
scheme computes the same values in the byte encoding, under every fixed permutation: its algorithms
over the model's `π` are the proof's scheme on bytes (`Sphincs.SpecEq`), whose values under a fixed permutation are the typed scheme's, encoded
(`leanSphincs.Spec.keys_fst`, `sign_value`, `verify_bridge`). So the security carries over
(`leanSphincs.Model.Encoding.stronglyUnforgeable`, `statementEncoding`), to VCVio's game of the
statement (`stronglyUnforgeableVcv_of_onPaths`), and to the statement's game, VCVio's once read in VCVio
(`leanSphincsStronglyUnforgeable_iff_vcv`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace Sphincs

open leanSphincs leanSphincs.Model leanSphincs.Spec

/-- leanSPHINCS, its algorithms over the model's `π`, as a scheme of the proof's model. -/
noncomputable def schemeModel : SignatureScheme SecretKey PublicKey SecretKey HashSig.Message Signature where
  sampleSeed := sampleSecretKeyVcv
  generateKeys secretKey :=
    (fun keys ↦ (keys.1, secretKey)) <$> keygen Common.queryPermutation secretKey
  sign secretKey message := sign Common.queryPermutation secretKey message
  verify publicKey message signature := verify Common.queryPermutation publicKey message signature

/-! ## Bytes -/

theorem PublicKey.toList_ofBytes {bytes : Bytes} (h : bytes.length = 36) :
    (PublicKey.ofBytes bytes).bytes.toList = bytes := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 ↦ ?_
  simp [PublicKey.ofBytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem Signature.ofBytes_toList (signature : Signature) :
    Signature.ofBytes signature.bytes.toList = signature := by
  obtain ⟨bytes⟩ := signature
  refine congrArg Signature.mk (Vector.toList_inj.mp ?_)
  refine List.ext_getElem (by simp only [Vector.length_toList]) fun i h1 h2 ↦ ?_
  simp [List.getD_eq_getElem?_getD]

theorem message_ext_bytes {m m' : HashSig.Message} (h : m.bytes.toList = m'.bytes.toList) : m = m' := by
  obtain ⟨b⟩ := m
  obtain ⟨b'⟩ := m'
  exact congrArg HashSig.Message.mk (Vector.toList_inj.mp h)

theorem signatureByteCount_eq : signatureByteCount = SIG := rfl

/-- A message's bytes, read as the typed scheme's message and encoded again. -/
theorem encMessage_decMessage_bytes (m : HashSig.Message) :
    encMessage (decMessage m.bytes) = m.bytes.toList :=
  encMessage_decMessage m.bytes

theorem encPublicKey_length (p : Spec.Profile) (pk : @leanSphincs.PublicKey p.params) :
    (@encPublicKey p.params pk).length = 36 := by
  cases p <;> simp [encPublicKey, bytesLE]

/-! ## The two encodings

Stated for a `p : Spec.Profile` whose kept height is the statement's (`hp`), the pruned key's. -/

/-- The statement's key generation is the proof's on bytes, read as the statement's. -/
theorem keygen_eq (p : Spec.Profile) (hp : keptHeight = p.b) (secretKey : SecretKey) :
    keygen Common.queryPermutation secretKey =
      (fun keys ↦ (PublicKey.ofBytes keys.1, SpecEq.ofSpec keys.2)) <$>
        Spec.keygen secretKey.bytes.toList p.b := by
  have h : keygenBytes Common.queryPermutation secretKey.bytes.toList =
      (fun keys ↦ (keys.1, SpecEq.ofSpec keys.2)) <$>
        Spec.keygen secretKey.bytes.toList p.b := by
    rw [← hp, ← SpecEq.keygenBytes_eq, Functor.map_map]
    simp [SpecEq.ofSpec_toSpec]
  simp only [keygen, h, map_eq_bind_pure_comp, bind_assoc]
  rfl

/-- Under a fixed permutation, what the statement's key generation builds from a secret key. -/
def keysAt (p : Spec.Profile) (σ : Equiv.Perm KeccakState) (secretKey : SecretKey) : Bytes × Spec.SecretKey :=
  Id.run (Gen.keygen (hashesOf σ) secretKey.bytes.toList p.b)

theorem keysAt_b (p : Spec.Profile) (σ : Equiv.Perm KeccakState) (secretKey : SecretKey) :
    (keysAt p σ secretKey).2.b = p.b := by
  unfold keysAt Gen.keygen
  split <;> rfl

theorem simulateQ_keygen_eq (p : Spec.Profile) (hp : keptHeight = p.b) (σ : Equiv.Perm KeccakState)
    (secretKey : SecretKey) :
    simulateQ (permutationImpl σ) (keygen Common.queryPermutation secretKey) =
      pure (PublicKey.ofBytes (keysAt p σ secretKey).1, SpecEq.ofSpec (keysAt p σ secretKey).2) := by
  rw [keygen_eq p hp, simulateQ_map, simulateQ_keygen, map_pure]
  rfl

/-- Under a fixed permutation, the signature the statement's signer makes is the typed signer's,
encoded. -/
theorem signAt_eq (p : Spec.Profile) (σ : Equiv.Perm KeccakState) (secretKey : SecretKey) (message : HashSig.Message) :
    Id.run (Gen.sign (hashesOf σ) (keysAt p σ secretKey).2 message.bytes.toList) =
      Option.map (@encSignature p.params) ((Spec.encoding p).signOld σ
        ((Spec.encoding p).keysOld σ (decSeed secretKey.bytes)).2 (decMessage message.bytes)) :=
  sign_value p σ secretKey.bytes message.bytes

/-- **The statement's scheme is the proof's typed scheme in the byte encoding**: under every fixed
permutation, its key generation, signer and verifier return the typed scheme's values, encoded. -/
noncomputable def statementEncoding (p : Spec.Profile) (hp : keptHeight = p.b) :
    Encoding (@Rpm.rpmScheme p.params) schemeModel where
  seed secretKey := decSeed secretKey.bytes
  publicKey pk := PublicKey.ofBytes (@encPublicKey p.params pk)
  request message := decMessage message.bytes
  response := Option.map (Signature.ofBytes ∘ @encSignature p.params)
  forgery f := (decMessage f.1.bytes, decSignature p f.2.bytes.toList)
  seed_uniform := by
    have h := (Spec.encoding p).seed_uniform
    simp only [Spec.encoding, Spec.scheme] at h
    simp only [schemeModel, sampleSecretKeyVcv, Functor.map_map]
    exact h
  keysOld := (Spec.encoding p).keysOld
  signOld := (Spec.encoding p).signOld
  verifyOld := (Spec.encoding p).verifyOld
  keysNew σ secretKey := (PublicKey.ofBytes (keysAt p σ secretKey).1, secretKey)
  signNew σ secretKey message :=
    Option.map Signature.ofBytes
      (Id.run (Gen.sign (hashesOf σ) (keysAt p σ secretKey).2 message.bytes.toList))
  verifyNew σ publicKey message signature :=
    Id.run (Gen.verify (hashesOf σ) publicKey.bytes.toList message.bytes.toList
      signature.bytes.toList)
  keysOld_eq := (Spec.encoding p).keysOld_eq
  signOld_eq := (Spec.encoding p).signOld_eq
  verifyOld_eq := (Spec.encoding p).verifyOld_eq
  keysNew_eq σ secretKey := by
    simp only [schemeModel, simulateQ_map, simulateQ_keygen_eq p hp, map_pure]
  signNew_eq σ secretKey message := by
    simp only [schemeModel, sign, simulateQ_bind, simulateQ_keygen_eq p hp, pure_bind, signWithKey,
      SpecEq.signBytes_eq, SpecEq.toSpec_ofSpec _ ((keysAt_b p σ secretKey).trans hp.symm),
      simulateQ_map, simulateQ_sign, map_pure]
  verifyNew_eq σ publicKey message signature := by
    simp only [schemeModel, verify, SpecEq.verifyBytes_eq, simulateQ_verify]
  publicKey_eq σ secretKey := by
    simp only [keysAt]
    rw [keys_fst p σ secretKey.bytes]
    rfl
  sign_eq σ secretKey message := by
    show Option.map Signature.ofBytes
        (Id.run (Gen.sign (hashesOf σ) (keysAt p σ secretKey).2 message.bytes.toList)) = _
    rw [signAt_eq p, Option.map_map]

/-- A forgery that wins against the statement's scheme decodes to one that wins against the typed
scheme: it verifies, its signature has `5646` bytes, and the signer did not return it. -/
theorem encoding_win (p : Spec.Profile) (hp : keptHeight = p.b) (σ : Equiv.Perm KeccakState)
    (pk : @leanSphincs.PublicKey p.params) (f : HashSig.Message × Signature)
    (L : List (HashSig.Message × Option (@leanSphincs.Signature p.params)))
    (hv : (statementEncoding p hp).verifyNew σ ((statementEncoding p hp).publicKey pk) f.1 f.2 = true)
    (hw : ¬∃ entry ∈ L.map fun x ↦ (⟨x.1, (statementEncoding p hp).response x.2⟩ :
        (_ : HashSig.Message) × Option Signature), entry.1 = f.1 ∧ entry.2 = some f.2) :
    (statementEncoding p hp).verifyOld σ pk ((statementEncoding p hp).forgery f).1
        ((statementEncoding p hp).forgery f).2 = true ∧
      ¬∃ entry ∈ L.map fun x ↦ (⟨(statementEncoding p hp).request x.1, x.2⟩ :
          (_ : leanSphincs.Message) × Option (@leanSphincs.Signature p.params)),
        entry.1 = ((statementEncoding p hp).forgery f).1 ∧
          entry.2 = some ((statementEncoding p hp).forgery f).2 := by
  have hsig : f.2.bytes.toList.length = SIG := by rw [Vector.length_toList]; rfl
  simp only [statementEncoding] at hv ⊢
  rw [PublicKey.toList_ofBytes (encPublicKey_length p pk)] at hv
  have hv' : Id.run (Gen.verify (hashesOf σ) (@encPublicKey p.params pk)
      (encMessage (decMessage f.1.bytes))
      (@encSignature p.params (decSignature p f.2.bytes.toList))) =
        true := by
    rw [encMessage_decMessage_bytes, encSignature_decSignature p _ hsig]
    exact hv
  rw [verify_bridge p (hashesOf σ) (@keccakOf p.params σ)
    (@shakeOf p.params σ) (hashesAgree_of p σ)] at hv'
  refine ⟨hv', ?_⟩
  rintro ⟨entry, hentry, h1, h2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hentry
  refine hw ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
  · dsimp only at h1 ⊢
    have := congrArg encMessage h1
    rw [encMessage_decMessage_bytes, encMessage_decMessage_bytes] at this
    exact message_ext_bytes this
  · change Option.map (Signature.ofBytes ∘ @encSignature p.params) x.2 = some f.2
    rw [show x.2 = some (decSignature p f.2.bytes.toList) from h2, Option.map_some,
      Function.comp_apply, encSignature_decSignature p _ hsig,
      Signature.ofBytes_toList]

/-- The typed scheme's security, the pruned key's. -/
theorem rpmScheme_stronglyUnforgeable :
    StronglyUnforgeableOnPaths (@Rpm.rpmScheme Spec.Profile.standard.params) signatureLimit
      securitySlack 143 :=
  Rpm.standardUsers

/-- **leanSPHINCS in the proof's game**, with bounds on every path. -/
theorem schemeModel_stronglyUnforgeable :
    StronglyUnforgeableOnPaths schemeModel signatureLimit securitySlack 143 :=
  (statementEncoding .standard rfl).stronglyUnforgeable
    (fun σ pk f L hv hw ↦ encoding_win .standard rfl σ pk f L hv hw) rpmScheme_stronglyUnforgeable

/-! ## VCVio's game of the statement -/

theorem ownCalls_eq :
    (ownCalls : Common.RandomPermutationOracles.Domain ⊕ HashSig.Message → ℕ) =
      Common.SufCma.adversaryPermutationCost := by
  funext t
  cases t <;> rfl

theorem signingRequests_eq :
    (signingRequests : Common.RandomPermutationOracles.Domain ⊕ HashSig.Message → ℕ) =
      Common.SufCma.signingRequestCost := by
  funext t
  cases t <;> rfl

/-- The adversary of VCVio's game of the statement as one of the proof's game: its forgery's message
and signature. -/
def pairAdversary {α : Type}
    (adversary : α → OracleComp (Common.RandomPermutationOracles + (HashSig.Message →ₒ Option Signature))
      Forgery) (pk : α) :
    OracleComp (Common.RandomPermutationOracles + (HashSig.Message →ₒ Option Signature))
      (HashSig.Message × Signature) :=
  (fun f ↦ (f.message, f.signature)) <$> adversary pk

/-- **The two games are one**: VCVio's game of the statement's scheme is the proof's game of the same
algorithms, the forgery read as a pair. -/
theorem forgeryGame_eq
    (adversary : PublicKey →
      OracleComp (Common.RandomPermutationOracles + (HashSig.Message →ₒ Option Signature)) Forgery) :
    Common.SufCma.forgeryGame RandomPermutationModel.sufCmaSchemeVcv adversary =
      plainForgeryGame schemeModel (pairAdversary adversary) := by
  simp only [Common.SufCma.forgeryGame, plainForgeryGame, pairAdversary, simulateQ_map,
    WriterT.run_map', bind_map_left]
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ bind_congr fun z ↦ ?_
  simp only [RandomPermutationModel.sufCmaSchemeVcv, schemeModel, Prod.map, id]
  refine bind_congr fun verified ↦ ?_
  rw [Bool.and_comm]
  rfl

/-- **VCVio's game of the statement**, from the proof's game with bounds on every path. -/
theorem stronglyUnforgeableVcv_of_onPaths {limit slack bits : ℕ}
    (h : StronglyUnforgeableOnPaths schemeModel limit slack bits) :
    Common.SufCma.StronglyUnforgeable RandomPermutationModel.sufCmaSchemeVcv limit slack bits := by
  intro q adversary hq hn
  rw [forgeryGame_eq]
  exact h q (pairAdversary adversary)
    (fun pk ↦ Transfer.isWeightBound_map _ (ownCalls_eq ▸ hq pk))
    (fun pk ↦ Transfer.isWeightBound_map _ (signingRequests_eq ▸ hn pk))

/-! ## The end theorem -/

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model, in VCVio**. -/
theorem leanSphincsStronglyUnforgeableVcv : LeanSphincsStronglyUnforgeableVcv :=
  stronglyUnforgeableVcv_of_onPaths schemeModel_stronglyUnforgeable

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model**:
`leanSphincsStronglyUnforgeableVcv` carried to the statement's model. -/
theorem leanSphincsStronglyUnforgeable : LeanSphincsStronglyUnforgeable :=
  leanSphincsStronglyUnforgeable_iff_vcv.mpr leanSphincsStronglyUnforgeableVcv

end Sphincs

end
