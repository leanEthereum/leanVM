module

public import Sphincs.Natural
public import Sphincs.Spec
public import LeanSphincs.Proof.Spec.Main
public import LeanSphincs.Proof.Rpm.Keys

/-!
# leanSPHINCS in the random-permutation model

**The end theorem.** The proof's scheme with each profile's key (`leanSphincs.Rpm.rpmScheme`, typed
keys and signatures over a `Params`) is strongly unforgeable in the random-permutation model at the
adversary's own count, with the constant 815 (`leanSphincs.Rpm.standardUsers`,
`leanSphincs.Rpm.automatedUsers`). The statement's scheme computes the same values in the byte
encoding, under every fixed permutation: its algorithms over the model's `π` are the proof's scheme
on bytes (`Sphincs.SpecEq`), whose values under a fixed permutation are the typed scheme's, encoded
(`leanSphincs.Spec.keys_fst`, `sign_value`, `verify_bridge`). So the security carries over
(`leanSphincs.Model.Encoding.stronglyUnforgeable`, `encoding`), to VCVio's game of the statement
(`stronglyUnforgeableVcv_of_onPaths`), and to the statement's game, VCVio's once read in VCVio
(`leanSphincsStronglyUnforgeable_iff_vcv`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace Sphincs

open leanSphincs leanSphincs.Model leanSphincs.Spec

/-- The proof's profile of a profile. -/
def Profile.toSpec : Sphincs.Profile → leanSphincs.Spec.Profile
  | .standard => .standard
  | .automated => .automated

theorem Profile.keptHeight_eq (profile : Sphincs.Profile) :
    profile.keptHeight = profile.toSpec.b := by
  cases profile <;> rfl

/-- leanSPHINCS with a profile, its algorithms over the model's `π`, as a scheme of the proof's
model. -/
noncomputable def schemeModel (profile : Sphincs.Profile) :
    SignatureScheme SecretKey PublicKey SigningKey HashSig.Message Signature where
  sampleSeed := sampleSecretKeyVcv
  generateKeys secretKey := keygen Common.queryPermutation secretKey profile
  sign key message := sign Common.queryPermutation key message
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

theorem encPublicKey_length (profile : Sphincs.Profile) (pk : @leanSphincs.PublicKey profile.toSpec.params) :
    (@encPublicKey profile.toSpec.params pk).length = 36 := by
  cases profile <;> simp [encPublicKey, bytesLE] <;> rfl

/-! ## The two encodings -/

/-- **The statement's scheme is the proof's typed scheme in the byte encoding**: under every fixed
permutation, its key generation, signer and verifier return the typed scheme's values, encoded. -/
noncomputable def encoding (profile : Sphincs.Profile) :
    Encoding (@Rpm.rpmScheme profile.toSpec.params) (schemeModel profile) where
  seed secretKey := decSeed secretKey.bytes
  publicKey pk := PublicKey.ofBytes (@encPublicKey profile.toSpec.params pk)
  request message := decMessage message.bytes
  response := Option.map (Signature.ofBytes ∘ @encSignature profile.toSpec.params)
  forgery f := (decMessage f.1.bytes, decSignature profile.toSpec f.2.bytes.toList)
  seed_uniform := by
    have h := (Spec.encoding profile.toSpec).seed_uniform
    simp only [Spec.encoding, Spec.scheme] at h
    simp only [schemeModel, sampleSecretKeyVcv, Functor.map_map]
    exact h
  keysOld := (Spec.encoding profile.toSpec).keysOld
  signOld := (Spec.encoding profile.toSpec).signOld
  verifyOld := (Spec.encoding profile.toSpec).verifyOld
  keysNew σ secretKey :=
    let keys := Id.run (Gen.keygen (hashesOf σ) secretKey.bytes.toList profile.keptHeight)
    (PublicKey.ofBytes keys.1, SpecEq.ofSpec keys.2)
  signNew σ key message :=
    Option.map Signature.ofBytes (Id.run (Gen.sign (hashesOf σ) key.toSpec message.bytes.toList))
  verifyNew σ publicKey message signature :=
    Id.run (Gen.verify (hashesOf σ) publicKey.bytes.toList message.bytes.toList
      signature.bytes.toList)
  keysOld_eq := (Spec.encoding profile.toSpec).keysOld_eq
  signOld_eq := (Spec.encoding profile.toSpec).signOld_eq
  verifyOld_eq := (Spec.encoding profile.toSpec).verifyOld_eq
  keysNew_eq σ secretKey := by
    have h : keygenBytes Common.queryPermutation secretKey.bytes.toList profile.toSpec.b =
        (fun keys ↦ (keys.1, SpecEq.ofSpec keys.2)) <$>
          Spec.keygen secretKey.bytes.toList profile.toSpec.b := by
      rw [← SpecEq.keygenBytes_eq, Functor.map_map]
      simp [SpecEq.ofSpec_toSpec]
    show simulateQ (permutationImpl σ) (keygen Common.queryPermutation secretKey profile) = _
    simp only [keygen, Profile.keptHeight_eq, h, ← bind_pure_comp, simulateQ_bind,
      simulateQ_pure, simulateQ_keygen, pure_bind]
  signNew_eq σ key message := by
    simp only [schemeModel, sign, SpecEq.signBytes_eq, simulateQ_map, simulateQ_sign, map_pure]
  verifyNew_eq σ publicKey message signature := by
    simp only [schemeModel, verify, SpecEq.verifyBytes_eq, simulateQ_verify]
  publicKey_eq σ secretKey := by
    simp only [Profile.keptHeight_eq]
    rw [keys_fst profile.toSpec σ secretKey.bytes]
    rfl
  sign_eq σ secretKey message := by
    simp only [Profile.keptHeight_eq, SpecEq.toSpec_ofSpec]
    have h := sign_value profile.toSpec σ secretKey.bytes message.bytes
    refine (congrArg (Option.map Signature.ofBytes) h).trans ?_
    rw [Option.map_map]
    rfl

/-- A forgery that wins against the statement's scheme decodes to one that wins against the typed
scheme: it verifies, its signature has `5646` bytes, and the signer did not return it. -/
theorem encoding_win (profile : Sphincs.Profile) (σ : Equiv.Perm KeccakState)
    (pk : @leanSphincs.PublicKey profile.toSpec.params) (f : HashSig.Message × Signature)
    (L : List (HashSig.Message × Option (@leanSphincs.Signature profile.toSpec.params)))
    (hv : (encoding profile).verifyNew σ ((encoding profile).publicKey pk) f.1 f.2 = true)
    (hw : ¬∃ entry ∈ L.map fun x ↦ (⟨x.1, (encoding profile).response x.2⟩ :
        (_ : HashSig.Message) × Option Signature), entry.1 = f.1 ∧ entry.2 = some f.2) :
    (encoding profile).verifyOld σ pk ((encoding profile).forgery f).1
        ((encoding profile).forgery f).2 = true ∧
      ¬∃ entry ∈ L.map fun x ↦ (⟨(encoding profile).request x.1, x.2⟩ :
          (_ : leanSphincs.Message) × Option (@leanSphincs.Signature profile.toSpec.params)),
        entry.1 = ((encoding profile).forgery f).1 ∧
          entry.2 = some ((encoding profile).forgery f).2 := by
  have hsig : f.2.bytes.toList.length = SIG := by rw [Vector.length_toList]; rfl
  simp only [encoding] at hv ⊢
  rw [PublicKey.toList_ofBytes (encPublicKey_length profile pk)] at hv
  have hv' : Id.run (Gen.verify (hashesOf σ) (@encPublicKey profile.toSpec.params pk)
      (encMessage (decMessage f.1.bytes))
      (@encSignature profile.toSpec.params (decSignature profile.toSpec f.2.bytes.toList))) =
        true := by
    rw [encMessage_decMessage_bytes, encSignature_decSignature profile.toSpec _ hsig]
    exact hv
  rw [verify_bridge profile.toSpec (hashesOf σ) (@keccakOf profile.toSpec.params σ)
    (@shakeOf profile.toSpec.params σ) (hashesAgree_of profile.toSpec σ)] at hv'
  refine ⟨hv', ?_⟩
  rintro ⟨entry, hentry, h1, h2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hentry
  refine hw ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
  · dsimp only at h1 ⊢
    have := congrArg encMessage h1
    rw [encMessage_decMessage_bytes, encMessage_decMessage_bytes] at this
    exact message_ext_bytes this
  · change Option.map (Signature.ofBytes ∘ @encSignature profile.toSpec.params) x.2 = some f.2
    rw [show x.2 = some (decSignature profile.toSpec f.2.bytes.toList) from h2, Option.map_some,
      Function.comp_apply, encSignature_decSignature profile.toSpec _ hsig,
      Signature.ofBytes_toList]

/-- The typed scheme's security for a profile, its limit the profile's. -/
theorem rpmScheme_stronglyUnforgeable (profile : Sphincs.Profile) :
    StronglyUnforgeableOnPaths (@Rpm.rpmScheme profile.toSpec.params) profile.signatureLimit
      securitySlack 143 := by
  cases profile
  · exact Rpm.standardUsers
  · exact Rpm.automatedUsers

/-- **leanSPHINCS in the proof's game**, with bounds on every path. -/
theorem schemeModel_stronglyUnforgeable (profile : Sphincs.Profile) :
    StronglyUnforgeableOnPaths (schemeModel profile) profile.signatureLimit securitySlack 143 :=
  (encoding profile).stronglyUnforgeable
    (fun σ pk f L hv hw ↦ encoding_win profile σ pk f L hv hw)
    (rpmScheme_stronglyUnforgeable profile)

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
theorem forgeryGame_eq (profile : Sphincs.Profile)
    (adversary : PublicKey →
      OracleComp (Common.RandomPermutationOracles + (HashSig.Message →ₒ Option Signature)) Forgery) :
    Common.SufCma.forgeryGame (RandomPermutationModel.sufCmaSchemeVcv profile) adversary =
      plainForgeryGame (schemeModel profile) (pairAdversary adversary) := by
  simp only [Common.SufCma.forgeryGame, plainForgeryGame, pairAdversary, simulateQ_map,
    WriterT.run_map', bind_map_left]
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ bind_congr fun z ↦ ?_
  simp only [RandomPermutationModel.sufCmaSchemeVcv, schemeModel, Prod.map, id]
  refine bind_congr fun verified ↦ ?_
  rw [Bool.and_comm]
  rfl

/-- **VCVio's game of the statement**, from the proof's game with bounds on every path. -/
theorem stronglyUnforgeableVcv_of_onPaths {profile : Sphincs.Profile} {limit slack bits : ℕ}
    (h : StronglyUnforgeableOnPaths (schemeModel profile) limit slack bits) :
    Common.SufCma.StronglyUnforgeable (RandomPermutationModel.sufCmaSchemeVcv profile) limit slack
      bits := by
  intro q adversary hq hn
  rw [forgeryGame_eq]
  exact h q (pairAdversary adversary)
    (fun pk ↦ Transfer.isWeightBound_map _ (ownCalls_eq ▸ hq pk))
    (fun pk ↦ Transfer.isWeightBound_map _ (signingRequests_eq ▸ hn pk))

/-! ## The end theorem -/

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model, in VCVio**. -/
theorem leanSphincsStronglyUnforgeableVcv (profile : Sphincs.Profile) :
    LeanSphincsStronglyUnforgeableVcv profile :=
  stronglyUnforgeableVcv_of_onPaths (schemeModel_stronglyUnforgeable profile)

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model**, for each profile:
`leanSphincsStronglyUnforgeableVcv` carried to the statement's model. -/
theorem leanSphincsStronglyUnforgeable (profile : Sphincs.Profile) :
    LeanSphincsStronglyUnforgeable profile :=
  (leanSphincsStronglyUnforgeable_iff_vcv profile).mpr (leanSphincsStronglyUnforgeableVcv profile)

end Sphincs

end
