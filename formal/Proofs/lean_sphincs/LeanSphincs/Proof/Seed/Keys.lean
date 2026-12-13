module

public import LeanSphincs.Proof.Seed.Coupling
public import LeanSphincs.Proof.Scheme.Uniform

@[expose] public section

/-!
# The answer of the key derivation

The SHAKE256 answer at `T ‖ ADRS ‖ S` is `P` (its first `n` bytes), `SK.prf` (the next 32) and a rest. A
uniform answer is three independent uniform parts (`evalDist_keysAnswer`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.SeedModel

variable [Params]

/-- The number of bits of a key answer after `P` and `SK.prf`. -/
def keyRestBits : Nat := shakeOutputBits - digestBits - hashOutputBits

abbrev KeyRest := BitVec keyRestBits

theorem keyBits_le : digestBits + hashOutputBits ≤ shakeOutputBits := by
  have hn := hashBytes_eq
  have hv := numChains_eq
  have h : hashBytes * numChains ≤ shakeBytes := Nat.mul_le_mul_left _ (le_max_left _ _)
  rw [hn, hv] at h
  rw [shakeOutputBits, digestBits, hn, hashOutputBits]
  omega

theorem shakeOutputBits_split : shakeOutputBits = digestBits + (hashOutputBits + keyRestBits) := by
  have := keyBits_le
  unfold keyRestBits
  omega

def keyRest (keys : ShakeOutput) : KeyRest := keys.extractLsb' (digestBits + hashOutputBits) keyRestBits

def keysAnswer (parameter : Digest) (prf : HashOutput) (rest : KeyRest) : ShakeOutput :=
  BitVec.ofNat shakeOutputBits
    (parameter.toNat + 2 ^ digestBits * (prf.toNat + 2 ^ hashOutputBits * rest.toNat))

theorem keysAnswer_toNat (parameter : Digest) (prf : HashOutput) (rest : KeyRest) :
    (keysAnswer parameter prf rest).toNat =
      parameter.toNat + 2 ^ digestBits * (prf.toNat + 2 ^ hashOutputBits * rest.toNat) := by
  rw [keysAnswer, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hp := parameter.isLt
  have hf := prf.isLt
  have hr := rest.isLt
  rw [shakeOutputBits_split, pow_add, pow_add]
  have h1 : prf.toNat + 2 ^ hashOutputBits * rest.toNat < 2 ^ hashOutputBits * 2 ^ keyRestBits := by
    have : rest.toNat + 1 ≤ 2 ^ keyRestBits := hr
    calc prf.toNat + 2 ^ hashOutputBits * rest.toNat < 2 ^ hashOutputBits + 2 ^ hashOutputBits * rest.toNat := by
          linarith
      _ = 2 ^ hashOutputBits * (rest.toNat + 1) := by ring
      _ ≤ 2 ^ hashOutputBits * 2 ^ keyRestBits := Nat.mul_le_mul_left _ this
  have : parameter.toNat + 2 ^ digestBits * (prf.toNat + 2 ^ hashOutputBits * rest.toNat) <
      2 ^ digestBits * (prf.toNat + 2 ^ hashOutputBits * rest.toNat + 1) := by
    rw [mul_add_one]
    linarith
  calc _ < 2 ^ digestBits * (prf.toNat + 2 ^ hashOutputBits * rest.toNat + 1) := this
    _ ≤ 2 ^ digestBits * (2 ^ hashOutputBits * 2 ^ keyRestBits) := Nat.mul_le_mul_left _ h1

theorem keyParameter_keysAnswer (parameter : Digest) (prf : HashOutput) (rest : KeyRest) :
    keyParameter (keysAnswer parameter prf rest) = parameter := by
  apply BitVec.eq_of_toNat_eq
  rw [keyParameter, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, keysAnswer_toNat]
  change (parameter.toNat + 2 ^ digestBits * _) % 2 ^ digestBits = parameter.toNat
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt parameter.isLt

theorem keyPrf_keysAnswer (parameter : Digest) (prf : HashOutput) (rest : KeyRest) :
    keyPrf (keysAnswer parameter prf rest) = prf := by
  apply BitVec.eq_of_toNat_eq
  rw [keyPrf, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, keysAnswer_toNat,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt parameter.isLt, Nat.zero_add,
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt prf.isLt

theorem keyRest_keysAnswer (parameter : Digest) (prf : HashOutput) (rest : KeyRest) :
    keyRest (keysAnswer parameter prf rest) = rest := by
  apply BitVec.eq_of_toNat_eq
  rw [keyRest, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, keysAnswer_toNat, pow_add,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt parameter.isLt, Nat.zero_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt prf.isLt, Nat.zero_add]
  exact Nat.mod_eq_of_lt rest.isLt

theorem keysAnswer_injective :
    Function.Injective (fun t : Digest × HashOutput × KeyRest => keysAnswer t.1 t.2.1 t.2.2) := by
  rintro ⟨p, f, r⟩ ⟨p', f', r'⟩ h
  have hp := congrArg keyParameter h
  have hf := congrArg keyPrf h
  have hr := congrArg keyRest h
  simp only [keyParameter_keysAnswer, keyPrf_keysAnswer, keyRest_keysAnswer] at hp hf hr
  rw [hp, hf, hr]

theorem keysAnswer_bijective :
    Function.Bijective (fun t : Digest × HashOutput × KeyRest => keysAnswer t.1 t.2.1 t.2.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨keysAnswer_injective, ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bitVec, Fintype.card_bitVec, Fintype.card_bitVec,
    Fintype.card_bitVec, ← pow_add, ← pow_add, ← shakeOutputBits_split]

noncomputable local instance keyTripleSampleable :
    SampleableType (Digest × HashOutput × KeyRest) := SampleableType.ofFintype _

noncomputable local instance keyPairSampleable : SampleableType (HashOutput × KeyRest) :=
  SampleableType.ofFintype _

/-- With `P` the first `n` bytes of a uniform 256-bit value, an independent uniform `SK.prf` and an
independent uniform rest, the key answer is uniform. -/
theorem evalDist_keysAnswer :
    (do
      let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
      let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
      let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
      pure (keysAnswer (truncateHash m1) prf rest)) =ᵈ ($ᵗ ShakeOutput : ProbComp ShakeOutput) := by
  let φ : Digest × HashOutput × KeyRest → ShakeOutput := fun t => keysAnswer t.1 t.2.1 t.2.2
  have hinner := SeedCoupling.evalDist_independent_uniform_pair (α := HashOutput) (β := KeyRest)
  have houter := SeedCoupling.evalDist_independent_uniform_pair (α := Digest)
    (β := HashOutput × KeyRest)
  calc (do
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        pure (keysAnswer (truncateHash m1) prf rest) : ProbComp ShakeOutput)
      = φ <$> ((truncateHash <$> ($ᵗ HashOutput : ProbComp HashOutput)) >>= fun d =>
          (do
            let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
            let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
            pure (prf, rest)) >>= fun pair => pure (d, pair)) := by
        simp [φ, map_bind]
    _ =ᵈ φ <$> (($ᵗ Digest : ProbComp Digest) >>= fun d =>
          ($ᵗ (HashOutput × KeyRest) : ProbComp (HashOutput × KeyRest)) >>= fun pair =>
            pure (d, pair)) := by
        refine EvalDistEq.map ?_ φ
        refine (evalDist_truncateHash_uniform.bind_left _).trans ?_
        exact EvalDistEq.bind_right _ fun d => hinner.bind_left _
    _ =ᵈ φ <$> ($ᵗ (Digest × HashOutput × KeyRest) :
          ProbComp (Digest × HashOutput × KeyRest)) := EvalDistEq.map houter φ
    _ =ᵈ ($ᵗ ShakeOutput : ProbComp ShakeOutput) :=
        SampleableType.map_uniformSample_evalDistEq_of_bijective keysAnswer_bijective

end leanSphincs.Security.SeedModel

namespace leanSphincs.Security.SeedCoupling

variable [Params]

section Update

variable {D R β : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
  [SampleableType (D → R)] [SampleableType R]

def swapEntry (x : D) (pair : (D → R) × R) : (D → R) × R :=
  (Function.update pair.1 x pair.2, pair.1 x)

theorem swapEntry_involutive (x : D) : Function.Involutive (swapEntry (R := R) x) := by
  rintro ⟨g, u⟩
  simp only [swapEntry, Function.update_self, Function.update_idem, Function.update_eq_self]

/-- Averaging over a uniform table is averaging over the table with one entry overwritten by an
independent uniform value. -/
theorem evalDist_update_uniform (x : D) (K : (D → R) → ProbComp β) :
    (($ᵗ (D → R) : ProbComp (D → R)) >>= K) =ᵈ
      (($ᵗ (D → R) : ProbComp (D → R)) >>= fun g =>
        ($ᵗ R : ProbComp R) >>= fun u => K (Function.update g x u)) := by
  let : SampleableType ((D → R) × R) := SampleableType.ofFintype _
  have hpair := evalDist_independent_uniform_pair (α := D → R) (β := R)
  have hswap : (swapEntry x <$> ($ᵗ ((D → R) × R) : ProbComp ((D → R) × R))) =ᵈ
      ($ᵗ ((D → R) × R) : ProbComp ((D → R) × R)) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective (swapEntry_involutive x).bijective
  calc (($ᵗ (D → R) : ProbComp (D → R)) >>= K)
      =ᵈ (($ᵗ (D → R) : ProbComp (D → R)) >>= fun g => ($ᵗ R : ProbComp R) >>= fun _ => K g) :=
        EvalDistEq.bind_right _ fun g => (OracleComp.EvalDistEq.bind_const _ (K g)).symm
    _ = ((do
          let g ← ($ᵗ (D → R) : ProbComp (D → R))
          let u ← ($ᵗ R : ProbComp R)
          pure (g, u)) >>= fun pair => K pair.1) := by simp only [bind_assoc, pure_bind]
    _ =ᵈ (($ᵗ ((D → R) × R) : ProbComp ((D → R) × R)) >>= fun pair => K pair.1) :=
        hpair.bind_left _
    _ =ᵈ ((swapEntry x <$> ($ᵗ ((D → R) × R) : ProbComp ((D → R) × R))) >>= fun pair => K pair.1) :=
        (hswap.bind_left _).symm
    _ =ᵈ (($ᵗ ((D → R) × R) : ProbComp ((D → R) × R)) >>= fun pair =>
          K (Function.update pair.1 x pair.2)) := by
        rw [bind_map_left]
        rfl
    _ =ᵈ ((do
          let g ← ($ᵗ (D → R) : ProbComp (D → R))
          let u ← ($ᵗ R : ProbComp R)
          pure (g, u)) >>= fun pair => K (Function.update pair.1 x pair.2)) :=
        (hpair.bind_left _).symm
    _ = _ := by simp only [bind_assoc, pure_bind]

end Update

end leanSphincs.Security.SeedCoupling
