module

public import LeanSphincs.Proof.Spec.Transport
public import LeanSphincs.Proof.Spec.LiftRpm
public import LeanSphincs.Proof.Spec.Decode
public import LeanSphincs.Proof.Spec.BridgeVerify
public import LeanSphincs.Proof.Spec.BridgeKeygen
public import LeanSphincs.Proof.Spec.BridgeSign

@[expose] public section

/-! The scheme of `Scheme/Spec.lean` is the proofs' scheme `Rpm.rpmScheme` in the byte encoding
(`encoding`), so security and correctness carry over (`stronglyUnforgeable_of_rpm`, `correct_of_rpm`). -/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Spec

open Model Rpm

/-- The verifier accepts only a message of 36 bytes and a signature of `SIG` bytes. -/
theorem verify_lengths (H : Hashes Id) (pk m sig : Bytes)
    (h : Id.run (Gen.verify H pk m sig) = true) : m.length = MSG_LEN ∧ sig.length = SIG := by
  unfold Gen.verify at h
  split at h
  · cases h
  · rename_i hlen
    exact ⟨by_contra fun h' ↦ hlen (.inr (.inl h')), by_contra fun h' ↦ hlen (.inr (.inr h'))⟩

/-- Under a fixed permutation, the public key of a seed is the encoding of the proofs' public key. -/
theorem keys_fst (p : Profile) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32) :
    (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).1 =
      @encPublicKey p.params (@Seeded.keygenFromSeed p.params Id _ (idHash (@keccakOf p.params σ))
        (@idShake p.params (@shakeOf p.params σ)) (decSeed s)).1 := by
  have h := keygen_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ) (hashesAgree_of p σ) (decSeed s)
  rw [encSeed_decSeed] at h
  exact congrArg Prod.fst h

/-- Under a fixed permutation, what the signer returns under the key of a seed is the encoding of
what the proofs' signer returns. -/
theorem sign_value (p : Profile) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32)
    (m : Vector UInt8 MSG_LEN) :
    Id.run (Gen.sign (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2 m.toList) =
      Option.map (@encSignature p.params) (@Seeded.sign p.params Id _ (idHash (@keccakOf p.params σ))
        (@idShake p.params (@shakeOf p.params σ))
        (@Seeded.keygenFromSeed p.params Id _ (idHash (@keccakOf p.params σ))
          (@idShake p.params (@shakeOf p.params σ)) (decSeed s)).2 (decMessage m)) := by
  have hk := keygen_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ) (hashesAgree_of p σ) (decSeed s)
  rw [encSeed_decSeed] at hk
  have hs := sign_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ) (hashesAgree_of p σ) (decSeed s)
    (decMessage m)
  rw [encMessage_decMessage] at hs
  rw [← hs]
  simp only [Id.run]
  rw [hk]

/-- The scheme of a profile as the byte encoding of the proofs' scheme. -/
noncomputable def encoding (p : Profile) : Model.Encoding (@rpmScheme p.params) (scheme p) where
  seed := decSeed
  publicKey := @encPublicKey p.params
  request := decMessage
  response := Option.map (@encSignature p.params)
  forgery := fun f ↦ (decMessage f.1, decSignature p f.2)
  seed_uniform := decSeed_uniform
  keysOld := fun σ s ↦ @Seeded.keygenFromSeed p.params Id _ (idHash (@keccakOf p.params σ))
    (@idShake p.params (@shakeOf p.params σ)) s
  signOld := fun σ sk m ↦ @Seeded.sign p.params Id _ (idHash (@keccakOf p.params σ))
    (@idShake p.params (@shakeOf p.params σ)) sk m
  verifyOld := fun σ pk m signature ↦
    @Concrete.verify p.params Id _ (idHash (@keccakOf p.params σ)) pk m signature
  keysNew := fun σ s ↦ Id.run (Gen.keygen (hashesOf σ) s.toList p.b)
  signNew := fun σ sk m ↦ Id.run (Gen.sign (hashesOf σ) sk m.toList)
  verifyNew := fun σ pk m signature ↦ Id.run (Gen.verify (hashesOf σ) pk m.toList signature)
  keysOld_eq := @simulateQ_rpm_keygen p.params
  signOld_eq := @simulateQ_rpm_sign p.params
  verifyOld_eq := @simulateQ_rpm_verify p.params
  keysNew_eq := fun σ s ↦ simulateQ_keygen σ s.toList p.b
  signNew_eq := fun σ sk m ↦ simulateQ_sign σ sk m.toList
  verifyNew_eq := fun σ pk m signature ↦ simulateQ_verify σ pk m.toList signature
  publicKey_eq := keys_fst p
  sign_eq := sign_value p

/-- Security of the proofs' scheme is security of the scheme of `Scheme/Spec.lean`. -/
theorem stronglyUnforgeable_of_rpm (p : Profile) {slack securityBits : ℕ}
    (h : StronglyUnforgeableOnPaths (@rpmScheme p.params) (@signatureLimit p.params) slack securityBits) :
    StronglyUnforgeableOnPaths (scheme p) p.limit slack securityBits := by
  have hlimit : @signatureLimit p.params = p.limit := by cases p <;> rfl
  rw [hlimit] at h
  refine (encoding p).stronglyUnforgeable (fun σ pk f L hv hw ↦ ?_) h
  dsimp only [encoding] at hv hw ⊢
  obtain ⟨-, hsig⟩ := verify_lengths _ _ _ _ hv
  have hv' : Id.run (Gen.verify (hashesOf σ) (@encPublicKey p.params pk)
      (encMessage (decMessage f.1))
      (@encSignature p.params (decSignature p f.2))) = true := by
    rw [encMessage_decMessage, encSignature_decSignature p _ hsig]
    exact hv
  rw [verify_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ)
    (hashesAgree_of p σ)] at hv'
  refine ⟨hv', ?_⟩
  rintro ⟨entry, hentry, h1, h2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hentry
  refine hw ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
  · have := congrArg encMessage h1
    rw [encMessage_decMessage, encMessage_decMessage] at this
    exact Vector.toList_inj.mp this
  · show Option.map (@encSignature p.params) x.2 = some f.2
    rw [show x.2 = some (decSignature p f.2) from h2, Option.map_some,
      encSignature_decSignature p _ hsig]

/-- Correctness of the proofs' scheme is correctness of the scheme of `Scheme/Spec.lean`. -/
theorem correct_of_rpm (p : Profile) {failure : ℕ → ℝ≥0∞}
    (h : Correct (@rpmScheme p.params) failure) : Correct (scheme p) failure := by
  refine (encoding p).correct (fun r hr ↦ ?_) (fun σ pk m r signature' hc ↦ ?_) h
  · exact Option.map_eq_none_iff.mp hr
  · dsimp only [encoding] at hc ⊢
    rcases r with _ | signature
    · cases hc
    · refine ⟨signature, rfl, fun hv ↦ ?_⟩
      obtain rfl : signature' = @encSignature p.params signature := (Option.some.inj hc).symm
      rw [← encMessage_decMessage m,
        verify_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ) (hashesAgree_of p σ)]
      exact hv

end leanSphincs.Spec
