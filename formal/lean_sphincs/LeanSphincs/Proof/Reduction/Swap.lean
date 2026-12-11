module

public import LeanSphincs.Proof.Reduction.Absorb

@[expose] public section

/-!
# Exchanging the secrets of the seed with the table of SHAKE256 answers

Over a uniform table of SHAKE256 answers and uniform material, swapping the secret parts of the answers of
the seed's derivations with the secrets of the material keeps the uniform law (`evalDist_swap`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Absorb

variable [Params]

open Short SeedModel

attribute [local instance] Classical.propDecidable

/-! ### The low bits of a 256-bit value -/

theorem digestBits_le_hashOutputBits : digestBits ≤ hashOutputBits := digestBits_le_output

/-- `v` with its first `n` bytes replaced by `d`. -/
def setLow (v : HashOutput) (d : Digest) : HashOutput :=
  BitVec.ofNat hashOutputBits (v.toNat / 2 ^ digestBits * 2 ^ digestBits + d.toNat)

theorem setLow_toNat (v : HashOutput) (d : Digest) :
    (setLow v d).toNat = v.toNat / 2 ^ digestBits * 2 ^ digestBits + d.toNat := by
  rw [setLow, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hD := digestBits_le_hashOutputBits
  have hv := v.isLt
  have hd := d.isLt
  have hsplit : 2 ^ hashOutputBits = 2 ^ (hashOutputBits - digestBits) * 2 ^ digestBits := by
    rw [← pow_add, Nat.sub_add_cancel hD]
  have hq : v.toNat / 2 ^ digestBits < 2 ^ (hashOutputBits - digestBits) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hsplit]
    exact hv
  have : (v.toNat / 2 ^ digestBits + 1) * 2 ^ digestBits ≤ 2 ^ hashOutputBits := by
    rw [hsplit]
    exact Nat.mul_le_mul_right _ hq
  rw [Nat.add_mul, one_mul] at this
  omega

theorem truncateHash_setLow (v : HashOutput) (d : Digest) : truncateHash (setLow v d) = d := by
  apply BitVec.eq_of_toNat_eq
  rw [truncateHash_toNat, setLow_toNat, Nat.mul_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt d.isLt

theorem setLow_setLow_truncateHash (v : HashOutput) (d : Digest) :
    setLow (setLow v d) (truncateHash v) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [setLow_toNat, setLow_toNat, truncateHash_toNat]
  have hd := d.isLt
  have h1 : (v.toNat / 2 ^ digestBits * 2 ^ digestBits + d.toNat) / 2 ^ digestBits =
      v.toNat / 2 ^ digestBits := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hd, Nat.zero_add]
  rw [h1, Nat.mul_comm, Nat.div_add_mod]

/-! ### The secret parts of the answers of the seed's derivations -/

theorem keygen_short (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    IsShort (keygenHashInput parameter domain seed) := by
  have := bound_ge; have := hashBytes_eq
  simp only [IsShort, keygenHashInput_length]
  omega

/-- The input of the derivation of a secret, as a short input. -/
def shortOf (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    TwoOracles.ShortIn IsShort :=
  ⟨keygenHashInput parameter domain seed, keygen_short parameter domain seed⟩

/-- Where a secret is in the table: the input of its derivation and its part of the answer. -/
def slotOf (seed : MasterSeed) (parameter : PublicParameter) (p : SecretPosition) :
    TwoOracles.ShortIn IsShort × Fin shakeSlots :=
  (shortOf parameter (secretDomain p) seed, secretSlot p)

theorem slotOf_injective (seed : MasterSeed) (parameter : PublicParameter) {p p' : SecretPosition}
    (h : slotOf seed parameter p = slotOf seed parameter p') : p = p' := by
  simp only [slotOf, Prod.mk.injEq, shortOf, Subtype.mk.injEq] at h
  exact secretDomain_slot_injective (keygenInput_injective h.1).2.1 h.2

/-! ### The exchange -/

variable (seed : MasterSeed) (parameter : PublicParameter)

/-- The table with the secrets of the material at the secret parts of the seed's derivations. -/
noncomputable def swapOut (gs : STab) (outs : SecretOutputs) : STab := fun input =>
  joinSlots fun j =>
    if h : ∃ p, slotOf seed parameter p = (input, j) then truncateHash (outs (Classical.choose h))
    else slotEquiv (gs input) j

/-- The material with the secret parts of the seed's derivations in place of its secrets. -/
noncomputable def swapIn (gs : STab) (outs : SecretOutputs) : SecretOutputs := fun p =>
  setLow (outs p) (slotEquiv (gs (slotOf seed parameter p).1) (slotOf seed parameter p).2)

theorem slotEquiv_swapOut (gs : STab) (outs : SecretOutputs) (input : TwoOracles.ShortIn IsShort)
    (j : Fin shakeSlots) :
    slotEquiv (swapOut seed parameter gs outs input) j =
      if h : ∃ p, slotOf seed parameter p = (input, j) then truncateHash (outs (Classical.choose h))
      else slotEquiv (gs input) j := by
  rw [swapOut, slotEquiv_joinSlots]

theorem swapOut_slot (gs : STab) (outs : SecretOutputs) (p : SecretPosition) :
    slotEquiv (swapOut seed parameter gs outs (slotOf seed parameter p).1) (slotOf seed parameter p).2 =
      truncateHash (outs p) := by
  have h : ∃ p', slotOf seed parameter p' = ((slotOf seed parameter p).1, (slotOf seed parameter p).2) :=
    ⟨p, rfl⟩
  rw [slotEquiv_swapOut, dite_eq_left h, slotOf_injective seed parameter (Classical.choose_spec h)]

theorem swapOut_swapOut (gs : STab) (outs : SecretOutputs) :
    swapOut seed parameter (swapOut seed parameter gs outs) (swapIn seed parameter gs outs) = gs := by
  funext input
  rw [← joinSlots_slotEquiv (gs input), swapOut]
  congr 1
  funext j
  by_cases h : ∃ p, slotOf seed parameter p = (input, j)
  · rw [dite_eq_left h]
    have hp := Classical.choose_spec h
    simp only [swapIn, hp, truncateHash_setLow]
  · rw [dite_eq_right h, slotEquiv_swapOut, dite_eq_right h]

theorem swapIn_swapIn (gs : STab) (outs : SecretOutputs) :
    swapIn seed parameter (swapOut seed parameter gs outs) (swapIn seed parameter gs outs) = outs := by
  funext p
  simp only [swapIn, swapOut_slot seed parameter gs outs p]
  exact setLow_setLow_truncateHash _ _

noncomputable def swapPairs (pair : STab × SecretOutputs) : STab × SecretOutputs :=
  (swapOut seed parameter pair.1 pair.2, swapIn seed parameter pair.1 pair.2)

theorem swapPairs_involutive : Function.Involutive (swapPairs seed parameter) := by
  intro pair
  simp only [swapPairs, swapOut_swapOut, swapIn_swapIn]

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType

/-- The exchange keeps the uniform law: over a uniform table and uniform secrets, reading the material
off the table at the seed is reading the table off the material. -/
theorem evalDist_swap {β : Type} (K : STab → SecretOutputs → ProbComp β) :
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
      K gs (swapIn seed parameter gs outs)) =ᵈ
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
      K (swapOut seed parameter gs outs) outs) := by
  let : SampleableType (STab × SecretOutputs) := SampleableType.ofFintype _
  have hpair := SeedCoupling.evalDist_independent_uniform_pair (α := STab) (β := SecretOutputs)
  have hpairs : ∀ (L : STab × SecretOutputs → ProbComp β),
      (do
        let gs ← ($ᵗ STab : ProbComp STab)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        L (gs, outs)) =ᵈ (($ᵗ (STab × SecretOutputs) : ProbComp _) >>= L) := by
    intro L
    calc _ = ((do
          let gs ← ($ᵗ STab : ProbComp STab)
          let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
          pure (gs, outs)) >>= L) := by simp only [bind_assoc, pure_bind]
      _ =ᵈ _ := hpair.bind_left L
  have hswap : (swapPairs seed parameter <$>
      ($ᵗ (STab × SecretOutputs) : ProbComp (STab × SecretOutputs))) =ᵈ
      ($ᵗ (STab × SecretOutputs) : ProbComp (STab × SecretOutputs)) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective (swapPairs_involutive seed parameter).bijective
  let K' : STab × SecretOutputs → ProbComp β := fun pair => K (swapOut seed parameter pair.1 pair.2) pair.2
  have hleft : ∀ gs outs, K gs (swapIn seed parameter gs outs) = K' (swapPairs seed parameter (gs, outs)) := by
    intro gs outs
    simp only [K', swapPairs, swapOut_swapOut]
  simp only [hleft]
  refine (hpairs (fun pair => K' (swapPairs seed parameter pair))).trans
    (EvalDistEq.trans ?_ (hpairs (fun pair => K' pair)).symm)
  calc _ = ((swapPairs seed parameter <$> ($ᵗ (STab × SecretOutputs) : ProbComp _)) >>= K') := by
        rw [bind_map_left]
    _ =ᵈ _ := hswap.bind_left K'

/-! ### The exchanged table -/

theorem swapOut_other (gs : STab) (outs : SecretOutputs) (input : TwoOracles.ShortIn IsShort)
    (hinput : ¬SeedGuess.SeedHit input.1 seed) : swapOut seed parameter gs outs input = gs input := by
  rw [← joinSlots_slotEquiv (gs input), swapOut]
  congr 1
  funext j
  rw [dite_eq_right]
  rintro ⟨p, hp⟩
  exact hinput ⟨parameter, secretDomain p, congrArg (fun slot => slot.1.1) hp⟩

/-! ### The key derivation -/

/-- The key derivation of the seed, as a short input. -/
def keysShort : TwoOracles.ShortIn IsShort := shortOf keyTag .keys seed

/-- The table with the answer `keys` at the key derivation of the seed. -/
noncomputable def setKeys (gs : STab) (keys : ShakeOutput) : STab :=
  Function.update gs (keysShort seed) keys

theorem slotOf_ne_keys (p : SecretPosition) : (slotOf seed parameter p).1 ≠ keysShort seed := by
  intro heq
  simp only [slotOf, shortOf, keysShort, Subtype.mk.injEq] at heq
  have hd := (keygenInput_injective heq).2.1
  rcases p with ⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level <;>
    simp [secretDomain] at hd

theorem setKeys_keys (gs : STab) (keys : ShakeOutput) : setKeys seed gs keys (keysShort seed) = keys :=
  Function.update_self _ _ _

theorem setKeys_other (gs : STab) (keys : ShakeOutput) {input : TwoOracles.ShortIn IsShort}
    (h : input ≠ keysShort seed) : setKeys seed gs keys input = gs input :=
  Function.update_of_ne h _ _

theorem secretOf_setKeys_swapOut (gs : STab) (outs : SecretOutputs) (keys : ShakeOutput)
    (p : SecretPosition) :
    secretOf (secretSlot p).val ((tableOf (setKeys seed (swapOut seed parameter gs outs) keys)).fn
      (keygenHashInput parameter (secretDomain p) seed)) = truncateHash (outs p) := by
  rw [tableOf_fn _ (keygen_short _ _ _), secretOf_eq (secretSlot p).isLt]
  have hne := slotOf_ne_keys seed parameter p
  simp only [slotOf, shortOf] at hne
  rw [setKeys_other seed _ keys hne]
  exact swapOut_slot seed parameter gs outs p

theorem setKeys_agreement (gs : STab) (material : Material) (keys : ShakeOutput) :
    @TableAgreement _ (tableOf (setKeys seed (swapOut seed (SeedModel.parameter material) gs material.2) keys))
      seed material :=
  ⟨fun lay tree leaf chain =>
      secretOf_setKeys_swapOut seed _ gs material.2 keys (.inl (lay, tree, leaf, chain)),
    fun index κ leaf => secretOf_setKeys_swapOut seed _ gs material.2 keys (.inr (.inl (index, κ, leaf))),
    fun level => secretOf_setKeys_swapOut seed _ gs material.2 keys (.inr (.inr level))⟩

theorem fn_keysInput_setKeys (gs : STab) (keys : ShakeOutput) :
    (tableOf (setKeys seed gs keys)).fn (keysInput seed) = keys := by
  rw [keysInput, tableOf_fn _ (keygen_short _ _ _)]
  exact setKeys_keys seed gs keys

theorem setKeys_swapOut_other (gs : STab) (outs : SecretOutputs) (keys : ShakeOutput)
    (input : TwoOracles.ShortIn IsShort) (hinput : ¬SeedGuess.SeedHit input.1 seed) :
    setKeys seed (swapOut seed parameter gs outs) keys input = gs input := by
  rw [setKeys_other seed _ _ (fun h => hinput ⟨keyTag, .keys, (congrArg Subtype.val h).symm⟩),
    swapOut_other seed parameter gs outs input hinput]

end leanSphincs.Security.Absorb
