module

public import LeanSphincs.Proof.Spec.LiftSpec
public import LeanSphincs.Proof.Spec.Codec

@[expose] public section

/-! The proofs' scheme under a fixed permutation: each algorithm of `Rpm.rpmScheme`, its calls of `π`
answered by a permutation `σ`, returns the value of the proofs' algorithm at two fixed hash
functions, which agree with the spec's sponges over `σ`. -/

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Model Rpm

/-! ## Bytes read as a little-endian number, and back -/

/-- Byte `i` of a little-endian number. -/
theorem foldr_bytes_div_mod : ∀ (l : List UInt8) (i : ℕ) (h : i < l.length),
    l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 / 256 ^ i % 256 = l[i].toNat
  | [], i, h => absurd h (by simp)
  | b :: l, 0, _ => by
    have hb := b.toNat_lt
    simp only [List.foldr_cons, pow_zero, Nat.div_one, List.getElem_cons_zero]
    omega
  | b :: l, i + 1, h => by
    have hb := b.toNat_lt
    have ih := foldr_bytes_div_mod l i (by simpa using h)
    simp only [List.foldr_cons, List.getElem_cons_succ]
    rw [pow_succ, Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul]
    have h2 : (b.toNat + 256 * List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l) / 256 =
        List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l := by
      omega
    rw [h2, ih]

/-- The bytes of the little-endian number of `n` bytes are these bytes. -/
theorem bytesLE_eq_of_toNat {n : ℕ} (v : BitVec (8 * n)) (l : List UInt8) (hl : l.length = n)
    (hv : v.toNat = l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0) : bytesLE n v = l := by
  refine List.ext_getElem (by rw [hl]; simp [bytesLE]) fun i h1 h2 ↦ ?_
  have hi : i < n := hl ▸ h2
  apply UInt8.toNat_inj.mp
  rw [← foldr_bytes_div_mod l i h2, ← hv]
  simp only [bytesLE, List.getElem_ofFn, UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  rw [pow_mul]
  norm_num

/-! ## Forward calls answered by a fixed permutation -/

/-- Forward calls answered by a fixed permutation: the value with the permutation as a function. -/
theorem simulateQ_permutationImpl_fwdImpl (σ : Equiv.Perm KeccakState) {α : Type}
    (Z : OracleComp FwdSpec α) :
    simulateQ (permutationImpl σ) (simulateQ fwdImpl Z) = pure (simulateQ (fnImpl σ) Z) := by
  induction Z using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind x k ih =>
    have h1 : simulateQ (permutationImpl σ) (simulateQ fwdImpl (liftM (FwdSpec.query x) >>= k)) =
        simulateQ (permutationImpl σ) (simulateQ fwdImpl (k (σ x))) := by
      simp only [simulateQ_bind, simulateQ_spec_query, fwdImpl, queryPermutation]
      exact pure_bind _ _
    have h2 : simulateQ (fnImpl σ) (liftM (FwdSpec.query x) >>= k) =
        simulateQ (fnImpl σ) (k (σ x)) := by
      rw [simulateQ_bind, simulateQ_spec_query]
      rfl
    rw [h1, h2, ih]

section

variable [Params]

/-- The proofs' Keccak-256 over a fixed permutation. -/
def keccakOf (σ : Equiv.Perm KeccakState) : QueryImpl HashSpec Id := fun m ↦ twoHashFn σ (.inl m)

/-- The proofs' table of SHAKE256 answers over a fixed permutation. -/
noncomputable def shakeOf (σ : Equiv.Perm KeccakState) : HashInput → ShakeOutput := tableFn σ

/-- The two hashes over the permutation as a function are the two fixed hash functions. -/
theorem fnImpl_compose_twoHashFwd (σ : Equiv.Perm KeccakState) :
    (fnImpl σ ∘ₛ twoHashFwd : QueryImpl TwoHash Id) = fixedHashes (keccakOf σ) (shakeOf σ) := by
  funext t
  rcases t with m | ⟨m, read⟩
  · rfl
  · exact twoHashFn_shake σ m read

/-- A computation over the two hashes, these computed over a fixed permutation: its value at the two
fixed hash functions. -/
theorem simulateQ_permutationImpl_twoHash (σ : Equiv.Perm KeccakState) {α : Type}
    (Y : OracleComp TwoHash α) :
    simulateQ (permutationImpl σ) (simulateQ
        (Transfer.twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)) Y) =
      pure (simulateQ (fixedHashes (keccakOf σ) (shakeOf σ)) Y) := by
  rw [simulateQ_twoHashOverPermutation_eq, simulateQ_permutationImpl_fwdImpl,
    ← QueryImpl.simulateQ_compose, fnImpl_compose_twoHashFwd]

theorem simulateQ_rpm_keygen (σ : Equiv.Perm KeccakState) (seed : MasterSeed) :
    simulateQ (permutationImpl σ) (rpmScheme.generateKeys seed) =
      pure (@Seeded.keygenFromSeed _ Id _ (idHash (keccakOf σ)) (idShake (shakeOf σ)) seed) := by
  rw [rpmScheme_generateKeys]
  refine (simulateQ_permutationImpl_twoHash σ _).trans (congrArg pure ?_)
  exact @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ _ (idHash (keccakOf σ))
    (idShake (shakeOf σ)) (fixedHom (keccakOf σ) (shakeOf σ)) seed

theorem simulateQ_rpm_sign (σ : Equiv.Perm KeccakState) (sk : Seeded.SecretKey) (m : Message) :
    simulateQ (permutationImpl σ) (rpmScheme.sign sk m) =
      pure (@Seeded.sign _ Id _ (idHash (keccakOf σ)) (idShake (shakeOf σ)) sk m) := by
  rw [rpmScheme_sign]
  refine (simulateQ_permutationImpl_twoHash σ _).trans (congrArg pure ?_)
  exact @Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ _ (idHash (keccakOf σ))
    (idShake (shakeOf σ)) (fixedHom (keccakOf σ) (shakeOf σ)) sk m

theorem simulateQ_rpm_verify (σ : Equiv.Perm KeccakState) (pk : PublicKey)
    (message : Message) (signature : Signature) :
    simulateQ (permutationImpl σ) (rpmScheme.verify pk message signature) =
      pure (@Concrete.verify _ Id _ (idHash (keccakOf σ)) pk message signature) := by
  rw [rpmScheme_verify]
  refine (simulateQ_permutationImpl_twoHash σ _).trans (congrArg pure ?_)
  refine (simulateQ_fixed_keccakOnly (keccakOf σ) (shakeOf σ) _).trans ?_
  exact @Security.Natural.SchemeHom.map_verify _ _ _ _ _ _ (@shakeTableCall _ ⟨shakeOf σ⟩)
    (idHash (keccakOf σ)) (idShake (shakeOf σ)) (tableEvalHom (keccakOf σ) (shakeOf σ)) pk
    message signature

/-- The proofs' Keccak-256 over `σ`: the digest of the sponge over `σ`, read as a number. -/
theorem keccakOf_eq (σ : Equiv.Perm KeccakState) (x : HashInput) :
    keccakOf σ x = keccakReading (Keccak.Digest256.toBytes
      (Id.run (Keccak.keccak256With (fun x ↦ (pure (σ x) : Id KeccakState)) x))) := by
  simp only [keccakOf, twoHashFn, twoHashFwd, Keccak.keccak256With, simulateQ_map, simulateQ_bind,
    simulateQ_pure, Transfer.simulateQ_absorbWith, simulateQ_spec_query, fnImpl]
  rfl

/-- The spec's sponges over `σ` agree with the proofs' two functions over `σ`. -/
theorem hashesAgree_of' (σ : Equiv.Perm KeccakState) :
    HashesAgree (hashesOf σ) (keccakOf σ) (shakeOf σ) := by
  refine ⟨fun x ↦ ?_, fun x length hlen ↦ ?_⟩
  · rw [keccakOf_eq]
    refine (bytesLE_eq_of_toNat (n := 32) _ _ ?_ ?_).symm
    · exact (Vector.length_toList (xs := Keccak.Digest256.toBytes _))
    · show (Transfer.digestBytesEquivBitVec _).toNat = _
      rw [Transfer.digestBytesEquivBitVec_apply, BitVec.toNat_ofNat]
      refine Nat.mod_eq_of_lt ?_
      have h := foldr_bytes_lt (Keccak.Digest256.toBytes
        (Id.run (Keccak.keccak256With (fun x ↦ (pure (σ x) : Id KeccakState)) x))).toList
      rw [Vector.length_toList] at h
      exact h
  · have htable : bytesLE shakeBytes (shakeOf σ x) =
        (Id.run (Keccak.shake256With (fun x ↦ (σ x : Id KeccakState)) x shakeBytes)).toList :=
      bytesLE_eq_of_toNat _ _ (Vector.length_toList ..) (bytesEquivBitVec_toNat shakeBytes _)
    rw [htable]
    exact (shake256With_id_take _ x hlen).symm

end

/-- The spec's sponges over `σ` agree with the proofs' two functions over `σ`. -/
theorem hashesAgree_of (p : Profile) (σ : Equiv.Perm KeccakState) :
    @HashesAgree p.params (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ) :=
  @hashesAgree_of' p.params σ

end leanSphincs.Spec
