module

public import XmssSecurity.Proof.ForgeryCases
public import XmssSecurity.Proof.ConsistentQueryBound
public import XmssSecurity.Proof.CappedEncodingGameTrace
public import XmssSecurity.Proof.Deterministic.Inputs
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import XmssSecurity.Proof.Bridge.Naturality
public import LeanXmss.Statement

-- XmssSecurity/Proof/Deterministic/TableSigner.lean
section

@[expose] public section

/-!
# The signer with a table of randomizer bases

`tableSign` reads a request's randomizer base from a table of hash outputs (`RandomizerOutputs`)
instead of deriving it, then tries `signingAttemptLimit` consecutive randomizers from that base
against the precomputed key (`tableSignFrom`), and returns `none` unless `Concrete.topSignedAt`
holds. `tableScheme` is the scheme with this signer, key generation and verification unchanged.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

noncomputable def signRequestEquiv : SignRequest ≃ (LeafIndex × Message) where
  toFun request := (request.leafIndex, request.message)
  invFun pair := ⟨pair.1, pair.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype SignRequest := Fintype.ofEquiv (LeafIndex × Message) signRequestEquiv.symm

/-- The randomizer bases `R0(idx, m)`, one full derivation answer per request. -/
abbrev RandomizerOutputs := SignRequest → HashOutput

noncomputable opaque randomizerOutputsSampleableType : SampleableType RandomizerOutputs :=
  SampleableType.ofFintype RandomizerOutputs

noncomputable local instance : SampleableType RandomizerOutputs := randomizerOutputsSampleableType

noncomputable def sampleRandomizerOutputs : ProbComp RandomizerOutputs := $ᵗ RandomizerOutputs

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- The trials `base + trial, base + trial + 1, ...` against the precomputed key, stopping at the first
admissible encoding. -/
def tableSignFrom (base : Randomness) (secretKey : XmssSecurity.SecretKey)
    (leafIndex : LeafIndex) (message : Message) : Nat → Nat → m (Option Signature)
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomness := base + BitVec.ofNat randomnessBits trial
      match ← Concrete.precomputedSignAttempt secretKey leafIndex message randomness with
      | some signature => return some signature
      | none => tableSignFrom base secretKey leafIndex message attempts (trial + 1)

/-- The signer with its randomizer base read from a table of the derivations' answers. -/
def tableSign (randomizers : RandomizerOutputs) (secretKey : XmssSecurity.SecretKey)
    (leafIndex : LeafIndex) (message : Message) : m (Option Signature) := do
  let result ← tableSignFrom ((randomizers ⟨leafIndex, message⟩).extractLsb' 0 randomnessBits)
    secretKey leafIndex message signingAttemptLimit 0
  return if Concrete.topSignedAt secretKey leafIndex then result else none

noncomputable def tableScheme (randomizers : RandomizerOutputs) : Scheme XmssSecurity.SecretKey where
  keygen := Concrete.scheme.keygen
  sign := fun sk leafIndex message => liftM (tableSign randomizers sk leafIndex message : OracleComp HashSpec _)
  verify := Concrete.scheme.verify

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Deterministic/World.lean
section

@[expose] public section

/-!
# Handlers of the oracle world

`worldHandler` answers the oracle world's uniform queries by sampling and its hash queries with a
given handler. A lifted probabilistic computation runs unchanged under it (`worldHandler_lift_prob`,
`worldHandler_sampling_bind`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

variable {State : Type}

noncomputable def worldHandler (hash : QueryImpl HashSpec (StateT State ProbComp)) :
    QueryImpl OracleWorld (StateT State ProbComp) :=
  ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT State ProbComp)) + hash

theorem worldHandler_lift_prob {α : Type} (hash : QueryImpl HashSpec (StateT State ProbComp))
    (computation : ProbComp α) :
    simulateQ (worldHandler hash) (liftM computation : OracleComp OracleWorld α) =
      (liftM computation : StateT State ProbComp α) := by
  rw [worldHandler, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, simulateQ_ofLift_eq_self]

theorem worldHandler_sampling_bind {α β : Type} (hash : QueryImpl HashSpec (StateT State ProbComp))
    (sampler : ProbComp α) (next : α → OracleComp OracleWorld β) (state : State) :
    (simulateQ (worldHandler hash) ((liftM sampler : OracleComp OracleWorld α) >>= next)).run state =
      (sampler >>= fun value => (simulateQ (worldHandler hash) (next value)).run state) := by
  rw [simulateQ_bind, worldHandler_lift_prob]
  simp only [StateT.run_bind, StateT.run_liftM, bind_assoc, pure_bind]


end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Deterministic/TrialSampling.lean
section

@[expose] public section

/-!
# A uniform table entry is a fresh randomizer

Lifted to the oracle world, the table signer's trials are the reference signer's bounded attempts
(`liftM_tableSignFrom`). The low `randomnessBits` bits of a uniform hash output are a uniform
randomizer base (`evalDist_randomizer`), so the table signer reading a uniform entry has the
reference signer's distribution (`evalDist_tableSign`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

attribute [local irreducible] Concrete.precomputedSignAttempt

variable {State : Type}

/-- Lifted to the oracle world, the table signer's trials are the reference signer's. -/
theorem liftM_tableSignFrom (base : Randomness) (secretKey : XmssSecurity.SecretKey)
    (leafIndex : LeafIndex) (message : Message) (attempts trial : Nat) :
    (liftM (tableSignFrom base secretKey leafIndex message attempts trial :
        OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld (Option Signature)) =
      Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base attempts trial := by
  induction attempts generalizing trial with
  | zero => simp [tableSignFrom, Concrete.precomputedSignBoundedAttempts]
  | succ attempts ih =>
      simp only [tableSignFrom, Concrete.precomputedSignBoundedAttempts, liftM_bind]
      apply bind_congr
      intro result
      cases result with
      | none => exact ih (trial + 1)
      | some signature => simp

def randomizerHalves : HashOutput ≃ (BitVec 128 × Randomness) where
  toFun output := (output.extractLsb' randomnessBits 128, output.extractLsb' 0 randomnessBits)
  invFun pair := pair.1 ++ pair.2
  left_inv output := BitVec.extractLsb'_append_extractLsb' (w := 128) (len := 128) (x := output)
  right_inv pair := by
    apply Prod.ext
    · exact BitVec.extractLsb'_append_eq_left
    · exact BitVec.extractLsb'_append_eq_right

noncomputable local instance : SampleableType Randomness := SampleableType.ofFintype Randomness

theorem evalDist_uniform_discard {A B : Type} [SampleableType A] (next : ProbComp B) :
    (do let _ ← $ᵗ A; next) =ᵈ (next) :=
  OracleComp.EvalDistEq.bind_const _ _

/-- The first 16 bytes of a uniform hash output are a uniform randomizer base. -/
theorem evalDist_randomizer :
    ((fun output : HashOutput => output.extractLsb' 0 randomnessBits) <$> ($ᵗ HashOutput)) =ᵈ
      (Concrete.signingRandomness) := by
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := HashOutput) (β := BitVec 128 × Randomness) randomizerHalves.bijective
  have hpair := evalDist_independent_uniform_pair (α := BitVec 128) (β := Randomness)
  calc
    _ =ᵈ (Prod.snd <$> (randomizerHalves <$> ($ᵗ HashOutput))) := by
      simp only [Functor.map_map]; rfl
    _ =ᵈ (Prod.snd <$> ($ᵗ (BitVec 128 × Randomness))) := h.map _
    _ =ᵈ (Prod.snd <$> (do
        let high ← $ᵗ (BitVec 128)
        let low ← $ᵗ Randomness
        pure (high, low))) := hpair.symm.map _
    _ =ᵈ _ := by
      simp only [map_bind, bind_pure_comp, Functor.map_map, id_map', Concrete.signingRandomness_eq]
      exact evalDist_uniform_discard (A := BitVec 128) ($ᵗ Randomness)

/-- A uniform table entry as the randomizer base gives the reference signer. -/
theorem evalDist_tableSign (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : XmssSecurity.SecretKey) (leafIndex : LeafIndex) (message : Message) (state : State) :
    (do
      let output ← ($ᵗ HashOutput : ProbComp HashOutput)
      (simulateQ (worldHandler hash) (liftM (tableSign (fun _ => output) secretKey leafIndex message :
        OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _)).run state) =ᵈ
      ((simulateQ (worldHandler hash) (Concrete.precomputedCappedSign secretKey leafIndex message)).run state) := by
  unfold tableSign Concrete.precomputedCappedSign
  simp only [liftM_bind, liftM_pure, liftM_tableSignFrom]
  rw [worldHandler_sampling_bind]
  refine EvalDistEq.trans (EvalDistEq.of_eq ?_) (evalDist_randomizer.bind_left _)
  rw [bind_map_left]

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Bridge/Derivation.lean
section

@[expose] public section

/-!
# The seed derivations of the real scheme

Every input of the real scheme that contains the scheme's seed `S`: the parameter, the 29 pair derivations
of each one-time key of both layers, the bottom randomizer base `R0(idx, m)` of every request and the
top one `R0_top(b, r)` of every top key and bottom root. Their answers are presampled into a
programmed cache; no tweakable hash input is one of them.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

open Seeded

/-- A bottom key and a pair of its chains. -/
abbrev BottomPos := LeafIndex × ChainPair
/-- A top key and a pair of its chains. -/
abbrev TopOtsPos := TopIndex × ChainPair
/-- A top key and the bottom root it signs. -/
abbrev TopRndPos := TopIndex × Digest

/-- Every derivation answer. -/
structure Derivations where
  param : HashOutput
  bottom : BottomPos → HashOutput
  top : TopOtsPos → HashOutput
  rnd : RandomizerOutputs
  topRnd : TopRndPos → HashOutput

def paramInput (seed : MasterSeed) : HashInput :=
  LeanXmss.keygenHashInput 0 .parameter seed

def bottomInput (parameter : PublicParameter) (seed : MasterSeed) (pos : BottomPos) : HashInput :=
  LeanXmss.keygenHashInput parameter (.oneTimeChainPair LeanXmss.bottomLayer pos.1 pos.2) seed

def topInput (parameter : PublicParameter) (seed : MasterSeed) (pos : TopOtsPos) : HashInput :=
  LeanXmss.keygenHashInput parameter (.oneTimeChainPair LeanXmss.topLayer (topKey pos.1) pos.2) seed

def rndInput (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest) : HashInput :=
  LeanXmss.randomizerHashInput parameter LeanXmss.bottomLayer request.leafIndex seed
    (HashSig.littleEndianBytes 32 request.message)

def topRndInput (parameter : PublicParameter) (seed : MasterSeed) (pos : TopRndPos) : HashInput :=
  LeanXmss.randomizerHashInput parameter LeanXmss.topLayer (topKey pos.1) seed
    (HashSig.littleEndianBytes 16 pos.2)

/-! ## Input layout -/

theorem paramInput_eq (seed : MasterSeed) :
    paramInput seed = bytesLE 16 0 ++ fieldBytes (tweakFields 5 0 0 0) ++ bytesLE 32 seed := rfl

theorem bottomInput_eq (parameter : PublicParameter) (seed : MasterSeed) (pos : BottomPos) :
    bottomInput parameter seed pos =
      bytesLE 16 parameter ++ fieldBytes (tweakFields 0 0 pos.2.val pos.1.val) ++ bytesLE 32 seed := by
  simp only [bottomInput, LeanXmss.keygenHashInput, LeanXmss.keygenDomainFields, LeanXmss.layerHi,
    LeanXmss.bottomLayer]
  rfl

theorem topInput_eq (parameter : PublicParameter) (seed : MasterSeed) (pos : TopOtsPos) :
    topInput parameter seed pos =
      bytesLE 16 parameter ++ fieldBytes (tweakFields 0 0 (topFlag + pos.2.val) pos.1.val) ++
        bytesLE 32 seed := by
  simp only [topInput, LeanXmss.keygenHashInput, LeanXmss.keygenDomainFields]
  have h : LeanXmss.layerHi LeanXmss.topLayer pos.2.val = topFlag + pos.2.val := by
    simp only [LeanXmss.layerHi, LeanXmss.topLayer, topFlag]
    omega
  rw [h]
  rfl

theorem rndInput_eq (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest) :
    rndInput parameter seed request =
      bytesLE 16 parameter ++ fieldBytes (tweakFields 7 0 0 request.leafIndex.val) ++
        (bytesLE 32 seed ++ bytesLE 32 request.message) := by
  simp only [rndInput, LeanXmss.randomizerHashInput, List.append_assoc]
  rfl

theorem topRndInput_eq (parameter : PublicParameter) (seed : MasterSeed) (pos : TopRndPos) :
    topRndInput parameter seed pos =
      bytesLE 16 parameter ++ fieldBytes (tweakFields 7 0 topFlag pos.1.val) ++
        (bytesLE 32 seed ++ bytesLE 16 pos.2) := by
  simp only [topRndInput, LeanXmss.randomizerHashInput, List.append_assoc]
  rfl

theorem tweakableHashInput_eq (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    tweakableHashInput parameter domain payload =
      bytesLE 16 parameter ++ fieldBytes (hashDomainFields domain) ++ (payload ++ domainSuffix domain) := by
  simp only [tweakableHashInput, tweakBytes, List.append_assoc]

/-- `P || A || payload` determines `P`, the address and the payload. -/
theorem prefix_inj {parameter parameter' : PublicParameter} {fields fields' : TweakFields}
    {payload payload' : HashInput}
    (h : bytesLE 16 parameter ++ fieldBytes fields ++ payload =
      bytesLE 16 parameter' ++ fieldBytes fields' ++ payload') :
    parameter = parameter' ∧ fields = fields' ∧ payload = payload' := by
  obtain ⟨hprefix, hpayload⟩ := List.append_inj h (by simp)
  obtain ⟨hparameter, hfields⟩ := List.append_inj hprefix (by simp)
  exact ⟨bytesLE_injective 16 hparameter, fieldBytes_injective hfields, hpayload⟩

theorem ofNat_inj {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem hi_of_fields {a b c d a' b' c' d' : Nat} (h : tweakFields a b c d = tweakFields a' b' c' d')
    (hc : c < 2 ^ 24) (hc' : c' < 2 ^ 24) : c = c' := ofNat_inj hc hc' (congrArg TweakFields.hi h)

theorem lo_of_fields {a b c d a' b' c' d' : Nat} (h : tweakFields a b c d = tweakFields a' b' c' d')
    (hd : d < 2 ^ 32) (hd' : d' < 2 ^ 32) : d = d' := ofNat_inj hd hd' (congrArg TweakFields.lo h)

theorem leaf_lt (index : LeafIndex) : index.val < 2 ^ 32 := index.isLt

theorem top_lt (key : TopIndex) : key.val < 2 ^ 32 := by
  have := key.isLt
  simp only [topLifetime, treeHeight] at this
  omega

theorem pair_lt (pair : ChainPair) : pair.val < 29 := pair.isLt

/-! ## Distinct inputs -/

/-- An input of the model's verification hashes. -/
def Tweakable (input : HashInput) : Prop :=
  ∃ parameter domain payload, input = tweakableHashInput parameter domain payload

theorem tweakable_tag {input : HashInput} (h : Tweakable input) {parameter : PublicParameter}
    {fields : TweakFields} {payload : HashInput}
    (hinput : input = bytesLE 16 parameter ++ fieldBytes fields ++ payload) :
    fields.tag = 1 ∨ fields.tag = 2 ∨ fields.tag = 3 ∨ fields.tag = 12 := by
  obtain ⟨parameter', domain, payload', rfl⟩ := h
  rw [tweakableHashInput_eq] at hinput
  have hfields := (prefix_inj hinput).2.1
  rw [← hfields, hashDomainFields_tag]
  cases domain <;> simp [hashDomainTag]

theorem not_tweakable_of_tag {input : HashInput} {parameter : PublicParameter} {fields : TweakFields}
    {payload : HashInput} (hinput : input = bytesLE 16 parameter ++ fieldBytes fields ++ payload)
    (htag : fields.tag = 0 ∨ fields.tag = 5 ∨ fields.tag = 7) : ¬Tweakable input := by
  intro h
  have := tweakable_tag h hinput
  rcases htag with htag | htag | htag <;> rw [htag] at this <;> revert this <;> decide

theorem paramInput_not_tweakable (seed : MasterSeed) : ¬Tweakable (paramInput seed) :=
  not_tweakable_of_tag (paramInput_eq seed) (by decide)

theorem bottomInput_not_tweakable (parameter : PublicParameter) (seed : MasterSeed) (pos : BottomPos) :
    ¬Tweakable (bottomInput parameter seed pos) :=
  not_tweakable_of_tag (bottomInput_eq parameter seed pos) (Or.inl rfl)

theorem topInput_not_tweakable (parameter : PublicParameter) (seed : MasterSeed) (pos : TopOtsPos) :
    ¬Tweakable (topInput parameter seed pos) :=
  not_tweakable_of_tag (topInput_eq parameter seed pos) (Or.inl rfl)

theorem rndInput_not_tweakable (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest) :
    ¬Tweakable (rndInput parameter seed request) :=
  not_tweakable_of_tag (rndInput_eq parameter seed request) (Or.inr (Or.inr rfl))

theorem topRndInput_not_tweakable (parameter : PublicParameter) (seed : MasterSeed) (pos : TopRndPos) :
    ¬Tweakable (topRndInput parameter seed pos) :=
  not_tweakable_of_tag (topRndInput_eq parameter seed pos) (Or.inr (Or.inr rfl))

theorem bottomInput_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (bottomInput parameter seed) := by
  intro left right h
  rw [bottomInput_eq, bottomInput_eq] at h
  have hf := (prefix_inj h).2.1
  have hhi := hi_of_fields hf (by have := pair_lt left.2; omega) (by have := pair_lt right.2; omega)
  have hlo := lo_of_fields hf (leaf_lt left.1) (leaf_lt right.1)
  exact Prod.ext (Fin.ext hlo) (Fin.ext hhi)

theorem topInput_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (topInput parameter seed) := by
  intro left right h
  rw [topInput_eq, topInput_eq] at h
  have hf := (prefix_inj h).2.1
  have hhi := hi_of_fields hf (by have := pair_lt left.2; simp only [topFlag]; omega)
    (by have := pair_lt right.2; simp only [topFlag]; omega)
  have hlo := lo_of_fields hf (top_lt left.1) (top_lt right.1)
  exact Prod.ext (Fin.ext hlo) (Fin.ext (by omega))

theorem rndInput_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (rndInput parameter seed) := by
  intro left right h
  rw [rndInput_eq, rndInput_eq] at h
  obtain ⟨-, hf, hpayload⟩ := prefix_inj h
  have hlo := lo_of_fields hf (leaf_lt left.leafIndex) (leaf_lt right.leafIndex)
  have hm := bytesLE_injective 32 (List.append_inj hpayload (by simp)).2
  cases left
  cases right
  simp only [SignRequest.mk.injEq]
  exact ⟨Fin.ext hlo, hm⟩

theorem topRndInput_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (topRndInput parameter seed) := by
  intro left right h
  rw [topRndInput_eq, topRndInput_eq] at h
  obtain ⟨-, hf, hpayload⟩ := prefix_inj h
  have hlo := lo_of_fields hf (top_lt left.1) (top_lt right.1)
  have hr := bytesLE_injective 16 (List.append_inj hpayload (by simp)).2
  exact Prod.ext (Fin.ext hlo) hr

theorem bottomInput_ne_param (parameter : PublicParameter) (seed seed' : MasterSeed) (pos : BottomPos) :
    bottomInput parameter seed pos ≠ paramInput seed' := by
  intro h
  rw [bottomInput_eq, paramInput_eq] at h
  have h' : BitVec.ofNat 5 0 = BitVec.ofNat 5 5 := congrArg TweakFields.tag (prefix_inj h).2.1
  exact absurd h' (by decide)

theorem topInput_ne_param (parameter : PublicParameter) (seed seed' : MasterSeed) (pos : TopOtsPos) :
    topInput parameter seed pos ≠ paramInput seed' := by
  intro h
  rw [topInput_eq, paramInput_eq] at h
  have h' : BitVec.ofNat 5 0 = BitVec.ofNat 5 5 := congrArg TweakFields.tag (prefix_inj h).2.1
  exact absurd h' (by decide)

theorem topInput_ne_bottom (parameter : PublicParameter) (seed : MasterSeed) (pos : TopOtsPos)
    (pos' : BottomPos) : topInput parameter seed pos ≠ bottomInput parameter seed pos' := by
  intro h
  rw [topInput_eq, bottomInput_eq] at h
  have hhi := hi_of_fields (prefix_inj h).2.1 (by have := pair_lt pos.2; simp only [topFlag]; omega)
    (by have := pair_lt pos'.2; omega)
  have := pair_lt pos'.2
  simp only [topFlag] at hhi
  omega

theorem rndInput_ne_keygen (parameter parameter' : PublicParameter) (seed seed' : MasterSeed)
    (request : SignRequest) (fields : TweakFields) (hfields : fields.tag = 0 ∨ fields.tag = 5) :
    rndInput parameter seed request ≠ bytesLE 16 parameter' ++ fieldBytes fields ++ bytesLE 32 seed' := by
  intro h
  rw [rndInput_eq] at h
  have h' : BitVec.ofNat 5 7 = fields.tag := congrArg TweakFields.tag (prefix_inj h).2.1
  rcases hfields with hf | hf <;> rw [hf] at h' <;> exact absurd h' (by decide)

theorem topRndInput_ne_keygen (parameter parameter' : PublicParameter) (seed seed' : MasterSeed)
    (pos : TopRndPos) (fields : TweakFields) (hfields : fields.tag = 0 ∨ fields.tag = 5) :
    topRndInput parameter seed pos ≠ bytesLE 16 parameter' ++ fieldBytes fields ++ bytesLE 32 seed' := by
  intro h
  rw [topRndInput_eq] at h
  have h' : BitVec.ofNat 5 7 = fields.tag := congrArg TweakFields.tag (prefix_inj h).2.1
  rcases hfields with hf | hf <;> rw [hf] at h' <;> exact absurd h' (by decide)

theorem topRndInput_ne_rnd (parameter : PublicParameter) (seed : MasterSeed) (pos : TopRndPos)
    (request : SignRequest) : topRndInput parameter seed pos ≠ rndInput parameter seed request := by
  intro h
  rw [topRndInput_eq, rndInput_eq] at h
  have := hi_of_fields (prefix_inj h).2.1 (by simp only [topFlag]; omega) (by omega)
  simp only [topFlag] at this
  omega

/-! ## Seed hits -/

theorem seedHit_of_prefix {parameter : PublicParameter} {fields : TweakFields} {seed : MasterSeed}
    {rest : HashInput} :
    DerivationSeedHit (bytesLE 16 parameter ++ fieldBytes fields ++ (bytesLE 32 seed ++ rest)) seed := by
  simp [DerivationSeedHit, List.drop_append, List.take_append]

theorem seedHit_of_prefix' {parameter : PublicParameter} {fields : TweakFields} {seed : MasterSeed} :
    DerivationSeedHit (bytesLE 16 parameter ++ fieldBytes fields ++ bytesLE 32 seed) seed := by
  have := seedHit_of_prefix (parameter := parameter) (fields := fields) (seed := seed) (rest := [])
  rwa [List.append_nil] at this

theorem paramInput_seedHit (seed : MasterSeed) : DerivationSeedHit (paramInput seed) seed := by
  rw [paramInput_eq]
  exact seedHit_of_prefix'

theorem bottomInput_seedHit (parameter : PublicParameter) (seed : MasterSeed) (pos : BottomPos) :
    DerivationSeedHit (bottomInput parameter seed pos) seed := by
  rw [bottomInput_eq]
  exact seedHit_of_prefix'

theorem topInput_seedHit (parameter : PublicParameter) (seed : MasterSeed) (pos : TopOtsPos) :
    DerivationSeedHit (topInput parameter seed pos) seed := by
  rw [topInput_eq]
  exact seedHit_of_prefix'

theorem rndInput_seedHit (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest) :
    DerivationSeedHit (rndInput parameter seed request) seed := by
  rw [rndInput_eq]
  exact seedHit_of_prefix

theorem topRndInput_seedHit (parameter : PublicParameter) (seed : MasterSeed) (pos : TopRndPos) :
    DerivationSeedHit (topRndInput parameter seed pos) seed := by
  rw [topRndInput_eq]
  exact seedHit_of_prefix

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Seeded/FreshTable.lean
section

@[expose] public section

/-!
# Querying fresh inputs in sequence

Querying distinct inputs absent from the cache, one by one, draws independent uniform outputs and
records them with `cacheFin` (`run_sequenceFin_fresh`), and `n` independent uniform draws are a
uniform `Fin n` table (`evalDist_sequenceFin_uniform`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

variable {D R : Type} [DecidableEq D]

def cacheFin : {n : Nat} → QueryCache (D →ₒ R) → (Fin n → D) → (Fin n → R) →
    QueryCache (D →ₒ R)
  | 0, cache, _, _ => cache
  | _ + 1, cache, inputs, outputs =>
      cacheFin (cache.cacheQuery (inputs 0) (outputs 0))
        (fun i => inputs i.succ) (fun i => outputs i.succ)

theorem cacheFin_apply_of_not_mem {n : Nat} (cache : QueryCache (D →ₒ R))
    (inputs : Fin n → D) (outputs : Fin n → R) (input : D)
    (hinput : ∀ i, input ≠ inputs i) : cacheFin cache inputs outputs input = cache input := by
  induction n generalizing cache with
  | zero => rfl
  | succ n ih =>
      rw [cacheFin, ih _ _ _ (fun i => hinput i.succ)]
      exact QueryCache.cacheQuery_of_ne cache (outputs 0) (hinput 0)

theorem cacheFin_apply {n : Nat} (cache : QueryCache (D →ₒ R))
    (inputs : Fin n → D) (hinj : Function.Injective inputs) (outputs : Fin n → R) (i : Fin n) :
    cacheFin cache inputs outputs (inputs i) = some (outputs i) := by
  induction n generalizing cache with
  | zero => exact i.elim0
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
          rw [cacheFin, cacheFin_apply_of_not_mem]
          · exact QueryCache.cacheQuery_self _ _ _
          · intro j h
            have := hinj h
            exact Fin.succ_ne_zero j this.symm
      | succ i =>
          exact ih _ _ (fun _ _ h => Fin.succ_injective _ (hinj h)) _ i

variable [SampleableType R]

/-- Distinct fresh inputs give independent full outputs and the cache that records them. -/
theorem run_sequenceFin_fresh {n : Nat} (inputs : Fin n → D)
    (hinj : Function.Injective inputs) (cache : QueryCache (D →ₒ R))
    (hfresh : ∀ i, cache (inputs i) = none) :
    (simulateQ randomOracle (Concrete.sequenceFin fun i =>
      (liftM ((D →ₒ R).query (inputs i)) : OracleComp (D →ₒ R) R))).run cache =
      (do
        let outputs ← Concrete.sequenceFin fun _ : Fin n => ($ᵗ R : ProbComp R)
        pure (outputs, cacheFin cache inputs outputs)) := by
  induction n generalizing cache with
  | zero => simp only [Concrete.sequenceFin, simulateQ_pure, StateT.run_pure, pure_bind, cacheFin]
  | succ n ih =>
      simp only [Concrete.sequenceFin, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [QueryImpl.withCaching_run_none _ (hfresh 0)]
      simp only [bind_map_left, simulateQ_pure, StateT.run_pure, bind_pure_comp, map_bind]
      change (($ᵗ R) >>= _) = (($ᵗ R) >>= _)
      apply bind_congr
      intro head
      have htail : ∀ i : Fin n, (cache.cacheQuery (inputs 0) head) (inputs i.succ) = none := by
        intro i
        rw [QueryCache.cacheQuery_of_ne]
        · exact hfresh i.succ
        · intro h
          exact Fin.succ_ne_zero i (hinj h)
      rw [ih (fun i => inputs i.succ) (fun _ _ h => Fin.succ_injective _ (hinj h)) _ htail]
      simp only [bind_pure_comp, Functor.map_map, cacheFin]
      rfl

theorem evalDist_sequenceFin_uniform [Fintype R] (n : Nat) :
    (Concrete.sequenceFin fun _ : Fin n => ($ᵗ R : ProbComp R)) =ᵈ ($ᵗ (Fin n → R)) := by
  classical
  induction n with
  | zero =>
      refine evalDistEq_iff_forall_prEvent_eq_output.mpr fun values => ?_
      have heq : values = Fin.elim0 := funext fun i => i.elim0
      simp [Concrete.sequenceFin, heq, Subsingleton.elim (default : Fin 0 → R) Fin.elim0,
        Finset.filter_singleton]

  | succ n ih =>
      calc
        _ =ᵈ (finHeadTailEquiv R n <$> (do
            let head ← $ᵗ R
            let tail ← $ᵗ (Fin n → R)
            pure (head, tail))) := by
          simp only [Concrete.sequenceFin, map_bind, finHeadTailEquiv,
            Equiv.coe_fn_mk, bind_pure_comp]
          refine EvalDistEq.bind_right _ fun head => (ih.map _).trans (.of_eq ?_)
          rw [Functor.map_map]
        _ =ᵈ (finHeadTailEquiv R n <$> ($ᵗ (R × (Fin n → R)))) :=
          evalDist_independent_uniform_pair.map _
        _ =ᵈ _ := SampleableType.map_uniformSample_evalDistEq_of_bijective
          (finHeadTailEquiv R n).bijective

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Seeded/FiniteTable.lean
section

@[expose] public section

/-!
# Querying a table of fresh inputs

`queryTable inputs` queries the random oracle at every `inputs j` for `j` in a finite type. On
distinct inputs absent from the cache it draws a uniform table and records it with `cacheTable`
(`evalDist_queryTable_fresh`). `Bridge.Program` draws the derivation table with it.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

variable (J R : Type) [Fintype J]

noncomputable def finTableEquiv : (Fin (Fintype.card J) → R) ≃ (J → R) where
  toFun values j := values (Fintype.equivFin J j)
  invFun values i := values ((Fintype.equivFin J).symm i)
  left_inv values := by funext i; simp
  right_inv values := by funext j; simp

variable {J R} {D : Type} [DecidableEq D]

noncomputable def cacheTable (cache : QueryCache (D →ₒ R)) (inputs : J → D) (outputs : J → R) :
    QueryCache (D →ₒ R) :=
  cacheFin cache (fun i => inputs ((Fintype.equivFin J).symm i))
    ((finTableEquiv J R).symm outputs)

theorem cacheTable_apply (cache : QueryCache (D →ₒ R)) (inputs : J → D)
    (hinj : Function.Injective inputs) (outputs : J → R) (j : J) :
    cacheTable cache inputs outputs (inputs j) = some (outputs j) := by
  have h := cacheFin_apply cache (fun i => inputs ((Fintype.equivFin J).symm i))
    (hinj.comp (Fintype.equivFin J).symm.injective) ((finTableEquiv J R).symm outputs)
    (Fintype.equivFin J j)
  rw [(Fintype.equivFin J).symm_apply_apply] at h
  simpa only [cacheTable, finTableEquiv, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply] using h

theorem cacheTable_apply_of_not_mem (cache : QueryCache (D →ₒ R)) (inputs : J → D)
    (outputs : J → R) (input : D) (hinput : ∀ j, input ≠ inputs j) :
    cacheTable cache inputs outputs input = cache input :=
  cacheFin_apply_of_not_mem _ _ _ _ (fun _ => hinput _)

noncomputable def queryTable (inputs : J → D) : OracleComp (D →ₒ R) (J → R) :=
  finTableEquiv J R <$> Concrete.sequenceFin fun i =>
    (liftM ((D →ₒ R).query (inputs ((Fintype.equivFin J).symm i))) : OracleComp (D →ₒ R) R)

variable [SampleableType R] [Fintype R] [SampleableType (J → R)]

theorem evalDist_queryTable_fresh (inputs : J → D) (hinj : Function.Injective inputs)
    (cache : QueryCache (D →ₒ R)) (hfresh : ∀ j, cache (inputs j) = none) :
    ((simulateQ randomOracle (queryTable inputs)).run cache) =ᵈ ((fun outputs => (outputs, cacheTable cache inputs outputs)) <$> ($ᵗ (J → R))) := by
  classical
  rw [queryTable, simulateQ_map, StateT.run_map,
    run_sequenceFin_fresh (fun i => inputs ((Fintype.equivFin J).symm i))
      (fun _ _ h => (Fintype.equivFin J).symm.injective (hinj h)) cache (fun _ => hfresh _)]
  simp only [bind_pure_comp, Functor.map_map]
  refine ((evalDist_sequenceFin_uniform _).map _).trans ?_
  have htable := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (finTableEquiv J R).bijective
  refine (EvalDistEq.of_eq ?_).trans
    (htable.map fun outputs => (outputs, cacheTable cache inputs outputs))
  rw [Functor.map_map]
  congr 1

  funext outputs
  simp only [cacheTable, Equiv.symm_apply_apply]

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Seeded/SeedGuessing.lean
section

@[expose] public section

/-!
# Guessing a uniform seed

`GuessBound hit` says each input names a uniform master seed with probability at most `2^-256`, as
`SeedHit` does (`guessBound_seedHit`). A list of inputs fixed independently of the seed then names
it with probability at most its length over `2^256` (`probEvent_seedHitLog_le`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

abbrev SeedHit := DerivationSeedHit

theorem probEvent_seedHit_le (input : HashInput) :
    Pr{let x ← uniformMasterSeed}[(SeedHit input) x] ≤ 1 / ((2 ^ 256 : Nat) : ℝ≥0∞) :=
  probEvent_derivationSeedHit_le input

/-- `hit input seed`, an input naming a seed, holds for at most one uniform seed in `2^256`. -/
def GuessBound (hit : HashInput → MasterSeed → Prop) : Prop :=
  ∀ input, Pr{let x ← uniformMasterSeed}[(hit input) x] ≤ 1 / ((2 ^ 256 : Nat) : ℝ≥0∞)

theorem guessBound_seedHit : GuessBound SeedHit := probEvent_seedHit_le

def SeedHitLog (hit : HashInput → MasterSeed → Prop) (inputs : List HashInput) (seed : MasterSeed) :
    Prop :=
  ∃ input ∈ inputs, hit input seed

/-- A list chosen independently of the seed contributes at most one 256-bit guess per input. -/
theorem probEvent_seedHitLog_le {hit : HashInput → MasterSeed → Prop} (hhit : GuessBound hit)
    (inputs : List HashInput) :
    Pr{let x ← uniformMasterSeed}[(SeedHitLog hit inputs) x] ≤ inputs.length / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  induction inputs with
  | nil =>
      have hempty : SeedHitLog hit [] = fun _ => False := by
        funext seed
        simp [SeedHitLog]
      simp [hempty]
  | cons input inputs ih =>
      have hevent : SeedHitLog hit (input :: inputs) = fun seed =>
          hit input seed ∨ SeedHitLog hit inputs seed := by
        funext seed
        simp [SeedHitLog]
      rw [hevent]
      calc
        _ ≤ Pr{let x ← uniformMasterSeed}[(hit input) x] + Pr{let x ← uniformMasterSeed}[(SeedHitLog hit inputs) x] :=
          prEvent_or_le _ _ _
        _ ≤ 1 / ((2 ^ 256 : Nat) : ℝ≥0∞) + inputs.length / ((2 ^ 256 : Nat) : ℝ≥0∞) :=
          add_le_add (hhit input) ih
        _ = _ := by simp [List.length_cons, Nat.cast_add, ENNReal.add_div, add_comm]

end XmssSecurity
end

end

-- XmssSecurity/Proof/Seeded/StoppedRun.lean
section

@[expose] public section

/-!
# Runs stopped before a bad query

`stopBefore bad` runs a computation and returns `none` at its first query satisfying `bad`. Under
`romImpl`, a stopped run that finishes satisfies an event no more often than the full run
(`probEvent_stopBefore_le`), and the full run's probability is at most the stopped run's plus the
probability that it stops (`probEvent_le_stopBefore_add_failure`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

theorem run'_lift_sample_bind {α β : Type} (computation : ProbComp α)
    (next : α → OracleComp OracleWorld β) (cache : QueryCache HashSpec) :
    (simulateQ romImpl ((liftM computation : OracleComp OracleWorld α) >>= next)).run' cache =
      (computation >>= fun result => (simulateQ romImpl (next result)).run' cache) := by
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind]
  have h : simulateQ romImpl (liftM computation : OracleComp OracleWorld α) =
      simulateQ (unifFwdImpl HashSpec) computation :=
    QueryImpl.simulateQ_add_liftM_left _ _ computation
  rw [h, unifFwdImpl.simulateQ_run]
  simp only [bind_map_left, map_bind]
  rfl

noncomputable def stopBefore {α : Type} (bad : OracleWorld.Domain → Prop)
    [DecidablePred bad] (computation : OracleComp OracleWorld α) :
    OracleComp OracleWorld (Option α) :=
  OracleComp.construct (fun value => pure (some value))
    (fun input _ next => if bad input then pure none else do
      let answer ← liftM (OracleWorld.query input)
      next answer) computation

theorem stopBefore_pure {α : Type} (bad : OracleWorld.Domain → Prop)
    [DecidablePred bad] (value : α) :
    stopBefore bad (pure value) = pure (some value) := rfl

theorem stopBefore_query_bind {α : Type} (bad : OracleWorld.Domain → Prop)
    [DecidablePred bad] (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α) :
    stopBefore bad (liftM (OracleWorld.query input) >>= next) =
      (if bad input then pure none else do
        let answer ← liftM (OracleWorld.query input)
        stopBefore bad (next answer)) := rfl

theorem run'_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) :
    (simulateQ romImpl (liftM (OracleWorld.query input) >>= next)).run' cache =
      ((romImpl input).run cache >>= fun result =>
        (simulateQ romImpl (next result.1)).run' result.2) := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

theorem probEvent_stopBefore_le {α : Type} (bad : OracleWorld.Domain → Prop)
    [DecidablePred bad] (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (event : α → Prop) :
    Pr{let value ← (simulateQ romImpl (stopBefore bad computation)).run' cache}[∃ a, value = some a ∧ event a] ≤
        Pr{let x ← (simulateQ romImpl computation).run' cache}[event x] := by
  classical
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value => simp [stopBefore_pure]
  | query_bind input next ih =>
      rw [stopBefore_query_bind]
      split
      · simp
      · simp only [run'_query_bind, OracleComp.prEvent_bind_eq_tsum]
        exact tsum_le_tsum fun result => mul_le_mul' le_rfl (ih result.1 result.2)

theorem probEvent_le_stopBefore_add_failure {α : Type} (bad : OracleWorld.Domain → Prop)
    [DecidablePred bad] (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (event : α → Prop) :
    Pr{let x ← (simulateQ romImpl computation).run' cache}[event x] ≤
      Pr{let value ← (simulateQ romImpl (stopBefore bad computation)).run' cache}[∃ a, value = some a ∧ event a] +
      Pr{let x ← (simulateQ romImpl (stopBefore bad computation)).run' cache}[x = none] := by
  classical
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value => simp [stopBefore_pure]
  | query_bind input next ih =>
      rw [stopBefore_query_bind]
      split
      · simp
      · simp only [run'_query_bind, OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum,
          ← tsum_add]
        exact tsum_le_tsum fun result =>
          (mul_le_mul' le_rfl (ih result.1 result.2)).trans_eq (mul_add ..)

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Seeded/CacheCoupling.lean
section

@[expose] public section

/-!
# Changing the cache outside the bad inputs

Two caches that agree outside the bad inputs (`AgreeOutside`) give the same run stopped before the
first bad hash query (`run'_stopBefore_eq`). So an event's probability from one cache is at most its
probability from the other plus the probability that the stopped run from the other stops
(`probEvent_cache_change_le`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

def hashBad (bad : HashInput → Prop) : OracleWorld.Domain → Prop
  | .inl _ => False
  | .inr input => bad input

instance (bad : HashInput → Prop) [DecidablePred bad] : DecidablePred (hashBad bad) :=
  fun input => match input with
    | .inl _ => isFalse id
    | .inr input => inferInstanceAs (Decidable (bad input))

def AgreeOutside (bad : HashInput → Prop) (left right : QueryCache HashSpec) : Prop :=
  ∀ input, ¬bad input → left input = right input

theorem AgreeOutside.cacheQuery {bad : HashInput → Prop} {left right : QueryCache HashSpec}
    (h : AgreeOutside bad left right) (input : HashInput) (answer : HashOutput) :
    AgreeOutside bad (left.cacheQuery input answer) (right.cacheQuery input answer) := by
  intro other hother
  by_cases heq : other = input
  · subst other; simp
  · simpa only [QueryCache.cacheQuery_of_ne _ _ heq] using h other hother

theorem run'_stopBefore_eq {α : Type} (bad : HashInput → Prop) [DecidablePred bad]
    (computation : OracleComp OracleWorld α) (left right : QueryCache HashSpec)
    (h : AgreeOutside bad left right) :
    (simulateQ romImpl (stopBefore (hashBad bad) computation)).run' left =
      (simulateQ romImpl (stopBefore (hashBad bad) computation)).run' right := by
  induction computation using OracleComp.inductionOn generalizing left right with
  | pure value => simp [stopBefore_pure]
  | query_bind input next ih =>
      rw [stopBefore_query_bind]
      by_cases hbad : hashBad bad input
      · simp [hbad]
      · simp only [ite_eq_right hbad, run'_query_bind]
        cases input with
        | inl input =>
            dsimp [OracleWorld] at next ih ⊢
            change ((fun answer => (answer, left)) <$> (liftM (unifSpec.query input) : ProbComp _) >>= _) =
              ((fun answer => (answer, right)) <$> (liftM (unifSpec.query input) : ProbComp _) >>= _)
            simp only [bind_map_left]
            congr 1
            funext answer
            exact ih answer left right h
        | inr input =>
            dsimp [OracleWorld] at next ih ⊢
            change ((randomOracle input).run left >>= _) = ((randomOracle input).run right >>= _)
            have heq := h input hbad
            cases hleft : left input with
            | none =>
                have hright : right input = none := heq.symm.trans hleft
                rw [QueryImpl.withCaching_run_none _ hleft, QueryImpl.withCaching_run_none _ hright]
                simp only [bind_map_left]
                congr 1
                funext answer
                exact ih answer _ _ (h.cacheQuery input answer)
            | some answer =>
                have hright : right input = some answer := heq.symm.trans hleft
                rw [QueryImpl.withCaching_run_some _ hleft, QueryImpl.withCaching_run_some _ hright]
                simp only [pure_bind]
                exact ih answer left right h

theorem probEvent_cache_change_le {α : Type} (bad : HashInput → Prop) [DecidablePred bad]
    (computation : OracleComp OracleWorld α) (left right : QueryCache HashSpec)
    (h : AgreeOutside bad left right) (event : α → Prop) :
    Pr{let x ← (simulateQ romImpl computation).run' left}[event x] ≤
      Pr{let x ← (simulateQ romImpl computation).run' right}[event x] +
      Pr{let x ← (simulateQ romImpl (stopBefore (hashBad bad) computation)).run' right}[x = none] := by
  have hbound := probEvent_le_stopBefore_add_failure (hashBad bad) computation left event
  rw [run'_stopBefore_eq bad computation left right h] at hbound
  exact hbound.trans (add_le_add
    (probEvent_stopBefore_le (hashBad bad) computation right event) le_rfl)

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Seeded/HashTrace.lean
section

@[expose] public section

/-!
# The trace of hash inputs

`traceHashes` logs a computation's hash inputs. The log's length is the count of
`countHashQueries` (`traceHashes_length`), hence within a `HashQueryBound`
(`traceHashes_length_le`), and the run stopped before a bad input stops exactly when the log holds
one (`probOutput_stopBefore_none`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

def prependHash (input : OracleWorld.Domain) (inputs : List HashInput) : List HashInput :=
  match input with
  | .inl _ => inputs
  | .inr input => input :: inputs

noncomputable def traceHashes {α : Type} (computation : OracleComp OracleWorld α) :
    OracleComp OracleWorld (α × List HashInput) :=
  OracleComp.construct (fun value => pure (value, []))
    (fun input _ next => do
      let answer ← liftM (OracleWorld.query input)
      let result ← next answer
      return (result.1, prependHash input result.2)) computation

theorem traceHashes_pure {α : Type} (value : α) :
    traceHashes (pure value) = pure (value, []) := rfl

theorem traceHashes_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α) :
    traceHashes (liftM (OracleWorld.query input) >>= next) = (do
      let answer ← liftM (OracleWorld.query input)
      let result ← traceHashes (next answer)
      return (result.1, prependHash input result.2)) := rfl

theorem traceHashes_length {α : Type} (computation : OracleComp OracleWorld α) :
    (fun result => (result.1, result.2.length)) <$> traceHashes computation =
      countHashQueries computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      simp only [traceHashes_query_bind, countHashQueries_query_bind, map_bind, map_pure]
      congr 1
      funext answer
      rw [← ih answer]
      simp only [bind_pure_comp, Functor.map_map]
      congr 1
      funext result
      cases input <;> simp [prependHash, Nat.add_comm]

theorem traceHashes_length_le {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (q : Nat) (hbound : HashQueryBound computation cache q)
    (result : α × List HashInput)
    (hresult : result ∈ support ((simulateQ romImpl (traceHashes computation)).run' cache)) :
    result.2.length ≤ q := by
  apply hbound (result.1, result.2.length)
  rw [← traceHashes_length, simulateQ_map, StateT.run'_eq, StateT.run_map,
    Functor.map_map, support_map]
  rw [StateT.run'_eq, support_map] at hresult
  obtain ⟨record, hrecord, rfl⟩ := hresult
  exact ⟨record, hrecord, rfl⟩

def TraceHits (bad : HashInput → Prop) (inputs : List HashInput) : Prop :=
  ∃ input ∈ inputs, bad input

theorem traceHits_prepend (bad : HashInput → Prop) (input : OracleWorld.Domain)
    (inputs : List HashInput) :
    TraceHits bad (prependHash input inputs) ↔ hashBad bad input ∨ TraceHits bad inputs := by
  cases input <;> simp [TraceHits, prependHash, hashBad]

theorem probOutput_stopBefore_none {α : Type} (bad : HashInput → Prop) [DecidablePred bad]
    (computation : OracleComp OracleWorld α) (cache : QueryCache HashSpec) :
    Pr{let x ← (simulateQ romImpl (stopBefore (hashBad bad) computation)).run' cache}[x = none] =
      Pr{let result ← (simulateQ romImpl (traceHashes computation)).run' cache}[TraceHits bad result.2] := by
  classical
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value => simp [stopBefore_pure, traceHashes_pure, TraceHits]
  | query_bind input next ih =>
      rw [stopBefore_query_bind, traceHashes_query_bind]
      by_cases hbad : hashBad bad input
      · rw [ite_eq_left hbad, run'_query_bind]
        simp [bind_pure_comp, simulateQ_map, StateT.run'_eq, StateT.run_map]
        simp only [traceHits_prepend, hbad, true_or]
        rw [← map_bind, OracleComp.prEvent_true_eq_one]
      · rw [ite_eq_right hbad, run'_query_bind, run'_query_bind]
        simp only [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
        apply tsum_congr
        intro result
        rw [ih result.1 result.2]
        simp only [bind_pure_comp, simulateQ_map, StateT.run'_eq, StateT.run_map,
          Functor.map_map, traceHits_prepend, hbad, false_or]

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Seeded/AdaptiveSeedGuessing.lean
section

@[expose] public section

/-!
# Guessing a uniform seed adaptively

A computation with at most `q` hash queries from `cache` hits an input naming a uniform seed with
probability at most `q / 2^256` (`probOutput_stopBefore_seed_le`): its hashes from `cache` do not
depend on the seed. So running it from seed-dependent caches that agree with `cache` outside the
seed's inputs changes an event's probability by at most `q / 2^256`
(`probEvent_random_cache_change_le`), which the bridge uses to drop entries naming a seed.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Seeded

open scoped Classical in
theorem probOutput_stopBefore_seed_le {hit : HashInput → MasterSeed → Prop} (hhit : GuessBound hit)
    {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (q : Nat) (hbound : HashQueryBound computation cache q) :
    Pr{let x ← (uniformMasterSeed >>= fun seed =>
      (simulateQ romImpl (stopBefore (hashBad (fun input => hit input seed)) computation)).run' cache)}[x = none] ≤
        q / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  classical
  let trace := (simulateQ romImpl (traceHashes computation)).run' cache
  calc
    _ = Pr{let x ← (uniformMasterSeed >>= fun seed =>
        (fun result => decide (SeedHitLog hit result.2 seed)) <$> trace)}[x = true] := by
      simp only [OracleComp.prEvent_bind_eq_tsum, probOutput_stopBefore_none, prEvent_map,
        decide_eq_true_eq]
      rfl
    _ = Pr{let x ← (trace >>= fun result =>
        (fun seed => decide (SeedHitLog hit result.2 seed)) <$> uniformMasterSeed)}[x = true] := by
      have hswap := OracleComp.EvalDistEq.bind_bind_swap uniformMasterSeed trace
        (fun seed result => (pure (decide (SeedHitLog hit result.2 seed)) : ProbComp Bool))
      simp only [bind_pure_comp] at hswap
      exact hswap.prEvent_eq (· = true)
    _ ≤ _ := by
      apply prEvent_bind_le_of_forall_le_of_support

      intro result hresult
      simp only [prEvent_map, decide_eq_true_eq]
      exact (probEvent_seedHitLog_le hhit result.2).trans
        (ENNReal.div_le_div
          (by exact_mod_cast traceHashes_length_le computation cache q hbound result hresult) le_rfl)

open scoped Classical in
theorem probEvent_random_cache_change_le {hit : HashInput → MasterSeed → Prop} (hhit : GuessBound hit)
    {α : Type} (computation : OracleComp OracleWorld α)
    (initial : MasterSeed → QueryCache HashSpec) (cache : QueryCache HashSpec)
    (hagree : ∀ seed, AgreeOutside (fun input => hit input seed) (initial seed) cache)
    (q : Nat) (hbound : HashQueryBound computation cache q) (event : α → Prop) :
    Pr{let x ← uniformMasterSeed >>= fun seed => (simulateQ romImpl computation).run' (initial seed)}[event x] ≤
      Pr{let x ← (simulateQ romImpl computation).run' cache}[event x] + q / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  classical
  let stopped := fun seed =>
    (simulateQ romImpl (stopBefore (hashBad (fun input => hit input seed)) computation)).run' cache
  calc
    _ ≤ Pr{let x ← uniformMasterSeed >>= fun _ => (simulateQ romImpl computation).run' cache}[event x] +
        Pr{let x ← uniformMasterSeed >>= stopped}[x = none] := by
      simp only [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum, ← tsum_add]
      exact tsum_le_tsum fun seed =>
        (mul_le_mul' le_rfl (probEvent_cache_change_le (fun input => hit input seed)
          computation (initial seed) cache (hagree seed) event)).trans_eq (mul_add ..)
    _ ≤ _ := by
      simpa [stopped] using add_le_add (le_refl (Pr{let x ← (simulateQ romImpl computation).run' cache}[event x]))
        (probOutput_stopBefore_seed_le hhit computation cache q hbound)

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Seeded/BudgetTransfer.lean
section

@[expose] public section

/-!
# A hash budget for every unguessed seed bounds the plain cache

`hashQueryBound_of_seed_caches`: if, for every seed that no listed input hits, a computation makes
at most `q` hash queries from a seed-dependent cache agreeing with `cache` outside that seed's hit
inputs, then it makes at most `q` from `cache`. The induction extends the list by each query, and
`exists_seed_not_hit` supplies an unguessed seed while fewer than `2^256` inputs are listed. The
bridge uses it to move a budget from the caches with programmed seed entries to the plain one.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Seeded

theorem exists_seed_not_hit {hit : HashInput → MasterSeed → Prop} (hhit : GuessBound hit)
    (inputs : List HashInput) (hsize : inputs.length < 2 ^ 256) :
    ∃ seed, ¬SeedHitLog hit inputs seed := by
  classical
  by_contra h
  have hall : ∀ seed, SeedHitLog hit inputs seed := by simpa using h
  have hone : Pr{let x ← uniformMasterSeed}[(SeedHitLog hit inputs) x] = 1 :=
    OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun seed _ => hall seed
  have hlt : (inputs.length : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) < 1 :=
    ENNReal.div_lt_of_lt_mul (by rw [one_mul]; exact_mod_cast hsize)
  exact (not_lt_of_ge (hone ▸ probEvent_seedHitLog_le hhit inputs)) hlt

theorem hashQueryBound_query_bind_of {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (q : Nat)
    (hcost : (if (fun input : OracleWorld.Domain => input matches .inr _) input then 1 else 0) ≤ q)
    (hnext : ∀ result ∈ support ((romImpl input).run cache),
      HashQueryBound (next result.1) result.2
        (q - (if (fun input : OracleWorld.Domain => input matches .inr _) input then 1 else 0))) :
    HashQueryBound (liftM (OracleWorld.query input) >>= next) cache q := by
  intro result hresult
  rw [countHashQueries_query_bind, run'_query_bind, mem_support_bind_iff] at hresult
  obtain ⟨step, hstep, htail⟩ := hresult
  simp only [bind_pure_comp, simulateQ_map, StateT.run'_eq, StateT.run_map,
    Functor.map_map, support_map] at htail
  obtain ⟨tail, htail, rfl⟩ := htail
  have h := hnext step hstep (tail.1.1,
    tail.1.2)
  have htail' : tail.1 ∈ support ((simulateQ romImpl
      (countHashQueries (next step.1))).run' step.2) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨tail, htail, rfl⟩
  have := h htail'
  cases input <;> simp_all
  omega

noncomputable def cacheAfter (cache : QueryCache HashSpec) (input : OracleWorld.Domain)
    (answer : OracleWorld.Range input) : QueryCache HashSpec :=
  match input with
  | .inl _ => cache
  | .inr input => match cache input with
    | none => cache.cacheQuery input answer
    | some _ => cache

theorem romImpl_support_cacheAfter (input : OracleWorld.Domain) (cache : QueryCache HashSpec)
    (result : OracleWorld.Range input × QueryCache HashSpec)
    (hresult : result ∈ support ((romImpl input).run cache)) :
    result.2 = cacheAfter cache input result.1 := by
  cases input with
  | inl input =>
      change result ∈ support ((fun answer => (answer, cache)) <$>
        (liftM (unifSpec.query input) : ProbComp _)) at hresult
      rw [support_map] at hresult
      obtain ⟨answer, _, rfl⟩ := hresult
      rfl
  | inr input =>
      change result ∈ support ((randomOracle input).run cache) at hresult
      cases hc : cache input with
      | none =>
          rw [QueryImpl.withCaching_run_none _ hc, support_map] at hresult
          obtain ⟨answer, _, rfl⟩ := hresult
          simp [cacheAfter, hc]
      | some answer =>
          rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hresult
          subst result
          simp [cacheAfter, hc]

theorem romImpl_support_transfer (bad : HashInput → Prop) (left right : QueryCache HashSpec)
    (h : AgreeOutside bad left right) (input : OracleWorld.Domain) (hinput : ¬hashBad bad input)
    (answer : OracleWorld.Range input)
    (hanswer : (answer, cacheAfter right input answer) ∈ support ((romImpl input).run right)) :
    (answer, cacheAfter left input answer) ∈ support ((romImpl input).run left) ∧
      AgreeOutside bad (cacheAfter left input answer) (cacheAfter right input answer) := by
  cases input with
  | inl input =>
      dsimp [OracleWorld] at answer hanswer ⊢
      constructor
      · change (answer, left) ∈ support ((fun answer => (answer, left)) <$>
          (liftM (unifSpec.query input) : ProbComp _))
        rw [support_map]
        exact ⟨answer, mem_support_query input answer, rfl⟩
      · exact h
  | inr input =>
      have heq := h input hinput
      dsimp [cacheAfter] at hanswer ⊢
      change (answer, _) ∈ support ((randomOracle input).run right) at hanswer
      change (answer, _) ∈ support ((randomOracle input).run left) ∧ _
      cases hl : left input with
      | none =>
          have hr : right input = none := heq.symm.trans hl
          simp only [hr] at hanswer ⊢
          constructor
          · rw [QueryImpl.withCaching_run_none _ hl, support_map]
            exact ⟨answer, mem_support_uniformSample _, rfl⟩
          · exact h.cacheQuery input answer
      | some value =>
          have hr : right input = some value := heq.symm.trans hl
          simp only [hr] at hanswer ⊢
          rw [QueryImpl.withCaching_run_some _ hr, support_pure, Set.mem_singleton_iff] at hanswer
          have ha : answer = value := congrArg Prod.fst hanswer
          subst answer
          exact ⟨by rw [QueryImpl.withCaching_run_some _ hl]; simp, h⟩

/-- A budget valid for every unguessed seed also bounds the ordinary consistent oracle. -/
theorem hashQueryBound_of_seed_caches {hit : HashInput → MasterSeed → Prop} (hhit : GuessBound hit)
    {α : Type} (computation : OracleComp OracleWorld α)
    (q : Nat) (inputs : List HashInput) (caches : MasterSeed → QueryCache HashSpec)
    (cache : QueryCache HashSpec) (hsize : inputs.length + q < 2 ^ 256)
    (hagree : ∀ seed, ¬SeedHitLog hit inputs seed →
      AgreeOutside (fun input => hit input seed) (caches seed) cache)
    (hbound : ∀ seed, ¬SeedHitLog hit inputs seed → HashQueryBound computation (caches seed) q) :
    HashQueryBound computation cache q := by
  induction computation using OracleComp.inductionOn generalizing q inputs caches cache with
  | pure value =>
      intro result hresult
      simp only [countHashQueries_pure, simulateQ_pure, StateT.run'_eq, StateT.run_pure,
        map_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact Nat.zero_le q
  | query_bind input next ih =>
      obtain ⟨seed, hseed⟩ := exists_seed_not_hit hhit inputs (by omega)
      obtain ⟨step, hstep⟩ := probComp_support_nonempty ((romImpl input).run (caches seed))
      have hcost := (hashQueryBound_query_bind input next (caches seed) q
        (hbound seed hseed) step hstep).1
      apply hashQueryBound_query_bind_of input next cache q hcost
      intro result hresult
      have hcache := romImpl_support_cacheAfter input cache result hresult
      rcases result with ⟨answer, nextCache⟩
      dsimp at hcache
      subst nextCache
      have havoid (seed : MasterSeed) (hseed : ¬SeedHitLog hit (prependHash input inputs) seed) :
          ¬hashBad (fun input => hit input seed) input ∧ ¬SeedHitLog hit inputs seed := by
        change ¬TraceHits (fun input => hit input seed) (prependHash input inputs) at hseed
        rw [traceHits_prepend] at hseed
        exact not_or.mp hseed
      have htransfer (seed : MasterSeed) (hseed : ¬SeedHitLog hit (prependHash input inputs) seed) :=
        romImpl_support_transfer (fun input => hit input seed) (caches seed) cache
          (hagree seed (havoid seed hseed).2) input (havoid seed hseed).1 answer hresult
      apply ih answer
        (q - (if (fun input : OracleWorld.Domain => input matches .inr _) input then 1 else 0))
        (prependHash input inputs) (fun seed => cacheAfter (caches seed) input answer)
        (cacheAfter cache input answer)
      · cases input <;> simp_all [prependHash]
      · intro seed hseed
        exact (htransfer seed hseed).2
      · intro seed hseed
        exact (hashQueryBound_query_bind input next (caches seed) q
          (hbound seed (havoid seed hseed).2) _ (htransfer seed hseed).1).2

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Seeded/Erasure.lean
section

@[expose] public section

/-!
# Erasing queries whose answers are known

`Erases known left right` says `right` is `left` with some queries removed whose answers `known`
fixes, the rest kept. Under the consistent oracle `romImpl`, from any cache extending `known`, the
two computations have the same distribution of output and final cache (`Erases.evalDist_run`), and
a hash budget of `left` bounds `right` (`Erases.hashQueryBound`). `Erases.lift_hash` lifts an
erasure of hash computations into the oracle world.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

variable {ι : Type} {spec : OracleSpec ι}

/-- Remove queries whose answers are already fixed, retaining every other query. -/
inductive Erases (known : QueryCache spec) {α : Type} :
    OracleComp spec α → OracleComp spec α → Prop
  | pure (value : α) : Erases known (pure value) (pure value)
  | query (input : spec.Domain) (left right : spec.Range input → OracleComp spec α)
      (next : ∀ answer, Erases known (left answer) (right answer)) :
      Erases known (liftM (spec.query input) >>= left) (liftM (spec.query input) >>= right)
  | skip (input : spec.Domain) (answer : spec.Range input)
      (hknown : known input = some answer) (next : spec.Range input → OracleComp spec α)
      (right : OracleComp spec α) (tail : Erases known (next answer) right) :
      Erases known (liftM (spec.query input) >>= next) right
  | cached (input : spec.Domain) (answer : spec.Range input)
      (hknown : known input = some answer) (left right : spec.Range input → OracleComp spec α)
      (tail : Erases known (left answer) (right answer)) :
      Erases known (liftM (spec.query input) >>= left) (liftM (spec.query input) >>= right)
  | trans {left middle right : OracleComp spec α}
      (first : Erases known left middle) (second : Erases known middle right) : Erases known left right

theorem Erases.refl {α : Type} (known : QueryCache spec) (computation : OracleComp spec α) :
    Erases known computation computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact .pure value
  | query_bind input next ih => exact .query input next next ih

theorem Erases.bind {α β : Type} {known : QueryCache spec} {left right : OracleComp spec α}
    (h : Erases known left right) (nextLeft nextRight : α → OracleComp spec β)
    (hnext : ∀ value, Erases known (nextLeft value) (nextRight value)) :
    Erases known (left >>= nextLeft) (right >>= nextRight) := by
  induction h generalizing β with
  | pure value => simpa only [pure_bind] using hnext value
  | query input left right _ ih =>
      simpa only [bind_assoc] using Erases.query input _ _ (fun answer => ih answer nextLeft nextRight hnext)
  | skip input answer hknown next right _ ih =>
      simpa only [bind_assoc] using Erases.skip input answer hknown _ _ (ih nextLeft nextRight hnext)
  | cached input answer hknown left right _ ih =>
      simpa only [bind_assoc] using Erases.cached input answer hknown _ _ (ih nextLeft nextRight hnext)
  | trans _ _ first second =>
      exact .trans (first nextLeft nextLeft (fun _ => Erases.refl known _))
        (second nextLeft nextRight hnext)

theorem Erases.map {α β : Type} {known : QueryCache spec} {left right : OracleComp spec α}
    (h : Erases known left right) (f : α → β) : Erases known (f <$> left) (f <$> right) := by
  simpa only [bind_pure_comp] using h.bind (fun a => Pure.pure (f a)) (fun a => Pure.pure (f a))
    (fun a => Erases.pure (f a))

theorem Erases.bind_known {α β : Type} {known : QueryCache spec} {left : OracleComp spec α}
    {value : α} (h : Erases known left (Pure.pure value)) (next : α → OracleComp spec β)
    (right : OracleComp spec β) (tail : Erases known (next value) right) :
    Erases known (left >>= next) right :=
  .trans (by simpa only [pure_bind] using h.bind next next (fun _ => Erases.refl known _)) tail

def worldKnown (known : QueryCache HashSpec) : QueryCache OracleWorld :=
  QueryCache.ofFn fun
    | .inl _ => none
    | .inr input => known input

theorem Erases.lift_hash {α : Type} {known : QueryCache HashSpec}
    {left right : OracleComp HashSpec α} (h : Erases known left right) :
    Erases (worldKnown known) (liftM left : OracleComp OracleWorld α) (liftM right) := by
  induction h with
  | pure value => simpa only [liftM_pure] using Erases.pure value
  | query input left right _ ih =>
      simp only [liftM_bind]
      change Erases _ (liftM (OracleWorld.query (.inr input)) >>= _)
        (liftM (OracleWorld.query (.inr input)) >>= _)
      exact Erases.query (known := worldKnown known) (Sum.inr input) _ _ ih
  | skip input answer hknown next right _ ih =>
      simp only [liftM_bind]
      change Erases _ (liftM (OracleWorld.query (.inr input)) >>= _) _
      exact Erases.skip (known := worldKnown known) (Sum.inr input) answer hknown _ _ ih
  | cached input answer hknown left right _ ih =>
      simp only [liftM_bind]
      change Erases _ (liftM (OracleWorld.query (.inr input)) >>= _)
        (liftM (OracleWorld.query (.inr input)) >>= _)
      exact Erases.cached (known := worldKnown known) (Sum.inr input) answer hknown _ _ ih
  | trans _ _ first second => exact .trans first second

theorem romImpl_preserves_known (known cache : QueryCache HashSpec) (h : known ≤ cache)
    (input : OracleWorld.Domain) (result : OracleWorld.Range input × QueryCache HashSpec)
    (hresult : result ∈ support ((romImpl input).run cache)) : known ≤ result.2 :=
  h.trans (romImpl_query_cache_le input cache result hresult)

theorem Erases.evalDist_run {α : Type} {known : QueryCache HashSpec}
    {left right : OracleComp OracleWorld α} (h : Erases (worldKnown known) left right)
    (cache : QueryCache HashSpec) (hcache : known ≤ cache) :
    ((simulateQ romImpl left).run cache) =ᵈ ((simulateQ romImpl right).run cache) := by
  induction h generalizing cache with
  | pure value => rfl
  | query input left right _ ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact OracleComp.EvalDistEq.bind_congr_of_support _ fun result hresult =>
        ih result.1 result.2 (romImpl_preserves_known known cache hcache input result hresult)
  | skip input answer hknown next right _ ih =>
      cases input with
      | inl input => simp [worldKnown] at hknown
      | inr input =>
          have hc : cache input = some answer := hcache hknown
          simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
          change ((randomOracle (spec := HashSpec) input).run cache >>= _) =ᵈ _

          rw [QueryImpl.withCaching_run_some _ hc, pure_bind]
          exact ih cache hcache
  | cached input answer hknown left right _ ih =>
      cases input with
      | inl input => simp [worldKnown] at hknown
      | inr input =>
          have hc : cache input = some answer := hcache hknown
          simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
          change ((randomOracle (spec := HashSpec) input).run cache >>= _) =ᵈ
            ((randomOracle (spec := HashSpec) input).run cache >>= _)
          rw [QueryImpl.withCaching_run_some _ hc, pure_bind, pure_bind]
          exact ih cache hcache
  | trans _ _ first second => exact (first cache hcache).trans (second cache hcache)

theorem Erases.hashQueryBound {α : Type} {known : QueryCache HashSpec}
    {left right : OracleComp OracleWorld α} (h : Erases (worldKnown known) left right)
    (cache : QueryCache HashSpec) (hcache : known ≤ cache) (q : Nat)
    (hbound : HashQueryBound left cache q) : HashQueryBound right cache q := by
  induction h generalizing cache q with
  | pure value => exact hbound
  | query input left right _ ih =>
      obtain ⟨step, hstep⟩ := probComp_support_nonempty ((romImpl input).run cache)
      have hcost := (hashQueryBound_query_bind input left cache q hbound step hstep).1
      apply hashQueryBound_query_bind_of input right cache q hcost
      intro result hresult
      exact ih result.1 result.2 (romImpl_preserves_known known cache hcache input result hresult) _
        (hashQueryBound_query_bind input left cache q hbound result hresult).2
  | skip input answer hknown next right _ ih =>
      cases input with
      | inl input => simp [worldKnown] at hknown
      | inr input =>
          have hc : cache input = some answer := hcache hknown
          have hstep : (answer, cache) ∈ support ((romImpl (.inr input)).run cache) := by
            change (answer, cache) ∈ support ((randomOracle (spec := HashSpec) input).run cache)
            rw [QueryImpl.withCaching_run_some _ hc]
            simp
          exact (ih cache hcache _ (hashQueryBound_query_bind _ _ _ _ hbound _ hstep).2).mono (Nat.sub_le _ _)
  | cached input answer hknown left right _ ih =>
      cases input with
      | inl input => simp [worldKnown] at hknown
      | inr input =>
          have hc : cache input = some answer := hcache hknown
          have hrun : (romImpl (.inr input)).run cache = Pure.pure (answer, cache) :=
            QueryImpl.withCaching_run_some _ hc
          have hstep : (answer, cache) ∈ support ((romImpl (.inr input)).run cache) := by
            rw [hrun]
            simp
          have hb := hashQueryBound_query_bind (.inr input) left cache q hbound _ hstep
          apply hashQueryBound_query_bind_of (.inr input) right cache q hb.1
          intro result hresult
          rw [hrun, mem_support_pure_iff] at hresult
          subst result
          exact ih cache hcache _ hb.2
  | trans _ _ first second => exact second cache hcache q (first cache hcache q hbound)

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Seeded/Presampling.lean
section

@[expose] public section

/-!
# Running a preparation first

Under the consistent oracle `romImpl`, sampling an uncached input's answer before a computation
leaves the distribution of its output unchanged (`evalDist_presample_fresh`, and
`evalDist_presample_query` for any input), and so does running any preparation first and continuing
from its cache (`evalDist_presample_computation`). Hence a hash budget from a cache still holds from
the cache after a preparation (`hashQueryBound_after_preparation`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

theorem cacheQuery_comm (cache : QueryCache HashSpec) (left right : HashInput)
    (h : left ≠ right) (a b : HashOutput) :
    (cache.cacheQuery left a).cacheQuery right b = (cache.cacheQuery right b).cacheQuery left a := by
  ext input
  by_cases hl : input = left
  · subst input
    simp [QueryCache.cacheQuery_of_ne, h]
  · by_cases hr : input = right
    · subst input
      simp [QueryCache.cacheQuery_of_ne, hl]
    · simp [QueryCache.cacheQuery_of_ne, hl, hr]

/-- An unobserved query may be sampled early, whether or not the computation later uses it. -/
theorem evalDist_presample_fresh {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (target : HashInput) (hfresh : cache target = none) :
    ((simulateQ romImpl computation).run' cache) =ᵈ (do
      let output ← $ᵗ HashOutput
      (simulateQ romImpl computation).run' (cache.cacheQuery target output)) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value =>
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind input next ih =>
      cases input with
      | inl input =>
          dsimp only [OracleWorld] at next ih ⊢
          have hrun (cache : QueryCache HashSpec) :
              (simulateQ romImpl (liftM (OracleWorld.query (.inl input)) >>= next)).run' cache =
                ((liftM (unifSpec.query input) : ProbComp _) >>= fun answer =>
                  (simulateQ romImpl (next answer)).run' cache) := by
            rw [run'_query_bind]
            change (((fun answer => (answer, cache)) <$> (liftM (unifSpec.query input) : ProbComp _)) >>= _) = _
            exact bind_map_left (m := ProbComp) (fun answer => (answer, cache))
              (liftM (unifSpec.query input) : ProbComp _)
              (fun result => (simulateQ romImpl (next result.1)).run' result.2)
          rw [hrun]
          refine EvalDistEq.trans (my := (do
            let answer ← (liftM (unifSpec.query input) : ProbComp _)
            let output ← $ᵗ HashOutput
            (simulateQ romImpl (next answer)).run' (cache.cacheQuery target output) : ProbComp _)) ?_ ?_
          · exact EvalDistEq.bind_right _ (fun answer => ih answer cache hfresh)
          · refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
            apply EvalDistEq.bind_right
            intro output
            rw [hrun]
      | inr input =>
          dsimp only [OracleWorld] at next ih ⊢
          have hrun (cache : QueryCache HashSpec) :
              (simulateQ romImpl (liftM (OracleWorld.query (.inr input)) >>= next)).run' cache =
                ((randomOracle (spec := HashSpec) input).run cache >>= fun result =>
                  (simulateQ romImpl (next result.1)).run' result.2) := run'_query_bind _ _ _
          by_cases heq : input = target
          · subst target
            rw [hrun, QueryImpl.withCaching_run_none _ hfresh, bind_map_left]
            apply EvalDistEq.bind_right
            intro output
            rw [hrun, QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self _ _ _), pure_bind]
          · have hfresh' (output : HashOutput) : (cache.cacheQuery input output) target = none := by
              rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm heq), hfresh]
            cases hinput : cache input with
            | some answer =>
                rw [hrun, QueryImpl.withCaching_run_some _ hinput, pure_bind]
                refine (ih answer cache hfresh).trans ?_
                apply EvalDistEq.bind_right
                intro output
                rw [hrun, QueryImpl.withCaching_run_some _ (by
                  rw [QueryCache.cacheQuery_of_ne _ _ heq, hinput]), pure_bind]
            | none =>
                rw [hrun, QueryImpl.withCaching_run_none _ hinput, bind_map_left]
                refine EvalDistEq.trans (my := (do
                  let answer ← $ᵗ HashOutput
                  let output ← $ᵗ HashOutput
                  (simulateQ romImpl (next answer)).run' ((cache.cacheQuery input answer).cacheQuery target output) : ProbComp _)) ?_ ?_
                · exact EvalDistEq.bind_right _ (fun answer => ih answer _ (hfresh' answer))
                · refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
                  apply EvalDistEq.bind_right
                  intro output
                  rw [hrun, QueryImpl.withCaching_run_none _ (by
                    rw [QueryCache.cacheQuery_of_ne _ _ heq, hinput]), bind_map_left]
                  apply EvalDistEq.bind_right
                  intro answer
                  rw [cacheQuery_comm cache input target heq]

theorem evalDist_presample_query {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (target : HashInput) :
    ((simulateQ romImpl computation).run' cache) =ᵈ ((randomOracle (spec := HashSpec) target).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2) := by
  cases hc : cache target with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, bind_map_left]
      exact evalDist_presample_fresh computation cache target hc
  | some output =>
      rw [QueryImpl.withCaching_run_some _ hc, pure_bind]

theorem evalDist_presample_computation {α β : Type} (computation : OracleComp OracleWorld α)
    (preparation : OracleComp OracleWorld β) (cache : QueryCache HashSpec) :
    ((simulateQ romImpl computation).run' cache) =ᵈ ((simulateQ romImpl preparation).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2) := by
  induction preparation using OracleComp.inductionOn generalizing cache with
  | pure value => simp
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      refine EvalDistEq.trans (my := ((romImpl input).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2 : ProbComp _)) ?_ ?_
      · cases input with
        | inl input =>
            refine (OracleComp.EvalDistEq.bind_const
              (liftM (unifSpec.query input) : ProbComp _) _).symm.trans (EvalDistEq.of_eq ?_)
            simp [romImpl, unifFwdImpl]

        | inr input => exact evalDist_presample_query computation cache input
      · exact EvalDistEq.bind_right _ (fun result => ih result.1 result.2)

theorem hashQueryBound_after_preparation {α β : Type} (computation : OracleComp OracleWorld α)
    (preparation : OracleComp OracleWorld β) (cache : QueryCache HashSpec) (q : Nat)
    (hbound : HashQueryBound computation cache q) (prepared : β × QueryCache HashSpec)
    (hprepared : prepared ∈ support ((simulateQ romImpl preparation).run cache)) :
    HashQueryBound computation prepared.2 q := by
  intro result hresult
  apply hbound result
  rw [OracleComp.support_eq_of_evalDistEq
    (evalDist_presample_computation (countHashQueries computation) preparation cache),
    mem_support_bind_iff]
  exact ⟨prepared, hprepared, hresult⟩

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Bridge/Basic.lean
section

@[expose] public section

/-!
# Deterministic executions, query counts and query domains

Generic facts about oracle computations under a cache: a computation every query of which the cache
answers (`Resolves`), one that makes the same number of queries on every path (`QueryCount`), and one
that queries only inputs of a given set (`OnlyQueries`).
-/

open OracleComp OracleSpec

namespace DeterministicSigning

variable {D R : Type}

/-- The first query of a computation and its continuation. -/
def headQuery {α : Type} : OracleComp (D →ₒ R) α → Option (D × (R → OracleComp (D →ₒ R) α))
  | .pure _ => none
  | .liftBind x k => some (x, k)

theorem query_bind_inj {α : Type} {x y : D} {f g : R → OracleComp (D →ₒ R) α}
    (h : (liftM ((D →ₒ R).query x) >>= f : OracleComp (D →ₒ R) α) = liftM ((D →ₒ R).query y) >>= g) :
    x = y ∧ f = g := by
  have := congrArg headQuery h
  change some (x, f) = some (y, g) at this
  simpa using this

theorem query_bind_ne_pure {α : Type} {x : D} {f : R → OracleComp (D →ₒ R) α} {a : α} :
    (liftM ((D →ₒ R).query x) >>= f : OracleComp (D →ₒ R) α) ≠ Pure.pure a := by
  intro h
  have := congrArg headQuery h
  exact Option.some_ne_none _ this

theorem Resolves.query_inv {α : Type} {cache : QueryCache (D →ₒ R)} {x : D}
    {next : R → OracleComp (D →ₒ R) α} {v : α}
    (h : Resolves cache (liftM ((D →ₒ R).query x) >>= next) v) :
    ∃ a, cache x = some a ∧ Resolves cache (next a) v := by
  generalize hc : (liftM ((D →ₒ R).query x) >>= next : OracleComp (D →ₒ R) α) = c at h
  cases h with
  | pure value => exact absurd hc query_bind_ne_pure
  | query input answer hanswer next' value tail =>
      obtain ⟨rfl, rfl⟩ := query_bind_inj hc
      exact ⟨answer, hanswer, tail⟩

theorem Resolves.pure_inv {α : Type} {cache : QueryCache (D →ₒ R)} {a v : α}
    (h : Resolves cache (Pure.pure a : OracleComp (D →ₒ R) α) v) : a = v := by
  generalize hc : (Pure.pure a : OracleComp (D →ₒ R) α) = c at h
  cases h with
  | pure value => exact (OracleComp.pure_inj _ _).1 hc
  | query input answer hanswer next' value tail => exact absurd hc.symm query_bind_ne_pure

theorem Resolves.bind {α β : Type} {cache : QueryCache (D →ₒ R)} {c : OracleComp (D →ₒ R) α}
    {f : α → OracleComp (D →ₒ R) β} {a : α} {v : β} (hc : Resolves cache c a)
    (hf : Resolves cache (f a) v) : Resolves cache (c >>= f) v := by
  induction hc with
  | pure value => simpa only [pure_bind] using hf
  | query input answer hanswer next value _ ih =>
      rw [bind_assoc]
      exact .query input answer hanswer _ v (ih hf)

theorem Resolves.of_bind {α β : Type} {cache : QueryCache (D →ₒ R)} {c : OracleComp (D →ₒ R) α}
    {f : α → OracleComp (D →ₒ R) β} {v : β} (h : Resolves cache (c >>= f) v) :
    ∃ a, Resolves cache c a ∧ Resolves cache (f a) v := by
  induction c using OracleComp.inductionOn generalizing v with
  | pure a => exact ⟨a, .pure a, by simpa only [pure_bind] using h⟩
  | query_bind x next ih =>
      rw [bind_assoc] at h
      obtain ⟨answer, hx, htail⟩ := h.query_inv
      obtain ⟨a, h1, h2⟩ := ih answer htail
      exact ⟨a, .query x answer hx next a h1, h2⟩

theorem Resolves.unique {α : Type} {cache : QueryCache (D →ₒ R)} {c : OracleComp (D →ₒ R) α}
    {v w : α} (h1 : Resolves cache c v) (h2 : Resolves cache c w) : v = w := by
  induction h1 with
  | pure value => exact h2.pure_inv
  | query input answer hanswer next value _ ih =>
      obtain ⟨answer', hx, htail⟩ := h2.query_inv
      rw [hanswer, Option.some.injEq] at hx
      subst answer'
      exact ih htail

theorem Resolves.sequenceFin {α : Type} {cache : QueryCache (D →ₒ R)} {n : Nat}
    {c : Fin n → OracleComp (D →ₒ R) α} {v : Fin n → α} (h : ∀ i, Resolves cache (c i) (v i)) :
    Resolves cache (XmssSecurity.Concrete.sequenceFin c) v := by
  induction n with
  | zero =>
      have hv : v = Fin.elim0 := funext fun i => i.elim0
      subst hv
      exact .pure _
  | succ n ih =>
      simp only [XmssSecurity.Concrete.sequenceFin]
      refine (h 0).bind ((ih (fun i => h i.succ)).bind ?_)
      have hv : (Fin.cases (v 0) fun i => v i.succ : Fin (n + 1) → α) = v := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [hv]
      exact .pure _

theorem Resolves.of_sequenceFin {α : Type} {cache : QueryCache (D →ₒ R)} {n : Nat}
    {c : Fin n → OracleComp (D →ₒ R) α} {v : Fin n → α}
    (h : Resolves cache (XmssSecurity.Concrete.sequenceFin c) v) : ∀ i, Resolves cache (c i) (v i) := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
      simp only [XmssSecurity.Concrete.sequenceFin] at h
      obtain ⟨head, hhead, h⟩ := h.of_bind
      obtain ⟨tail, htail, h⟩ := h.of_bind
      have hv := h.pure_inv
      intro i
      cases i using Fin.cases with
      | zero => rw [← hv]; exact hhead
      | succ i => rw [← hv]; exact ih htail i

theorem eval_liftM_query (f : QueryImpl (D →ₒ R) Id) (x : D) :
    evalWithAnswerFn f (liftM ((D →ₒ R).query x) : OracleComp (D →ₒ R) R) = f x :=
  evalWithAnswerFn_query f x

/-- A resolved computation evaluates to its value under any answer function that agrees with the
cache. -/
theorem Resolves.eval {α : Type} {cache : QueryCache (D →ₒ R)} {c : OracleComp (D →ₒ R) α}
    {v : α} (h : Resolves cache c v) (f : QueryImpl (D →ₒ R) Id)
    (hf : ∀ x a, cache x = some a → f x = a) : evalWithAnswerFn f c = v := by
  induction h with
  | pure value => rfl
  | query input answer hanswer next value _ ih =>
      rw [evalWithAnswerFn_bind, eval_liftM_query, hf input answer hanswer]
      exact ih

end DeterministicSigning

namespace XmssSecurity.Seeded

open DeterministicSigning

variable {D R : Type}

/-- An erasure of known queries resolves wherever its result resolves. -/
theorem Erases.resolves {α : Type} {known cache : QueryCache (D →ₒ R)}
    {left right : OracleComp (D →ₒ R) α} (h : Erases known left right) (hle : known ≤ cache)
    {v : α} (hr : Resolves cache right v) : Resolves cache left v := by
  induction h generalizing v with
  | pure value => exact hr
  | query input left right _ ih =>
      obtain ⟨answer, hx, htail⟩ := hr.query_inv
      exact .query input answer hx left v (ih answer htail)
  | skip input answer hknown next right _ ih =>
      exact .query input answer (hle hknown) next v (ih hr)
  | cached input answer hknown left right _ ih =>
      obtain ⟨answer', hx, htail⟩ := hr.query_inv
      rw [hle hknown, Option.some.injEq] at hx
      subst answer'
      exact .query input answer (hle hknown) left v (ih htail)
  | trans _ _ first second => exact first (second hr)

end XmssSecurity.Seeded

namespace XmssSecurity.Bridge

open DeterministicSigning

/-! ## Exact query counts -/

section QueryCount

variable {ι : Type} {spec : OracleSpec ι}

/-- Every path of the computation makes exactly `n` queries. -/
inductive QueryCount {α : Type} : OracleComp spec α → Nat → Prop
  | pure (a : α) : QueryCount (pure a) 0
  | query (x : spec.Domain) (next : spec.Range x → OracleComp spec α) (n : Nat)
      (h : ∀ a, QueryCount (next a) n) : QueryCount (liftM (spec.query x) >>= next) (n + 1)

theorem QueryCount.bind {α β : Type} {c : OracleComp spec α} {n m : Nat}
    (hc : QueryCount c n) {f : α → OracleComp spec β} (hf : ∀ a, QueryCount (f a) m) :
    QueryCount (c >>= f) (n + m) := by
  induction hc with
  | pure a => simpa only [pure_bind, Nat.zero_add] using hf a
  | query x next n _ ih =>
      rw [bind_assoc, show n + 1 + m = n + m + 1 by omega]
      exact .query x _ _ ih

theorem QueryCount.sequenceFin {α : Type} {k n : Nat} {c : Fin k → OracleComp spec α}
    (h : ∀ i, QueryCount (c i) n) : QueryCount (Concrete.sequenceFin c) (k * n) := by
  induction k with
  | zero =>
      simp only [Concrete.sequenceFin, Nat.zero_mul]
      exact .pure _
  | succ k ih =>
      simp only [Concrete.sequenceFin]
      have h' := (h 0).bind fun head => (ih fun i => h i.succ).bind
        (f := fun tail => (Pure.pure (Fin.cases head tail) : OracleComp spec (Fin (k + 1) → α)))
        fun tail => QueryCount.pure _
      have hn : n + (k * n + 0) = (k + 1) * n := by rw [Nat.add_zero, Nat.succ_mul, Nat.add_comm]
      exact hn ▸ h'

end QueryCount

/-- A resolved computation with an exact count runs, counted and lifted, to its value without
touching the cache. -/
theorem run_countHashQueries_lift_of_resolves {α : Type} {c : OracleComp HashSpec α} {n : Nat}
    (hcount : QueryCount c n) {cache : QueryCache HashSpec} {v : α} (hres : Resolves cache c v) :
    (simulateQ romImpl (countHashQueries (liftM c : OracleComp OracleWorld α))).run cache =
      pure ((v, n), cache) := by
  induction hcount generalizing v with
  | pure a =>
      rw [hres.pure_inv]
      rfl
  | query x next m h ih =>
      obtain ⟨answer, hanswer, htail⟩ := hres.query_inv
      rw [liftM_bind]
      change (simulateQ romImpl (countHashQueries
        (liftM (OracleWorld.query (.inr x)) >>= _))).run cache = _
      rw [countHashQueries_query_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind]
      change ((randomOracle (spec := HashSpec) x).run cache >>= _) = _
      rw [QueryImpl.withCaching_run_some _ hanswer, pure_bind, ih answer htail]
      simp only [pure_bind, StateT.run_pure]
      congr 2
      change (v, 1 + m) = (v, m + 1)
      rw [Nat.add_comm]

/-! ## Query domains -/

section OnlyQueries

variable {D R : Type}

/-- Every query of the computation, on every path, lies in `S`. -/
inductive OnlyQueries (S : D → Prop) {α : Type} : OracleComp (D →ₒ R) α → Prop
  | pure (a : α) : OnlyQueries S (pure a)
  | query (x : D) (hx : S x) (next : R → OracleComp (D →ₒ R) α)
      (h : ∀ a, OnlyQueries S (next a)) : OnlyQueries S (liftM ((D →ₒ R).query x) >>= next)

variable {S : D → Prop}

theorem OnlyQueries.bind {α β : Type} {c : OracleComp (D →ₒ R) α} (hc : OnlyQueries S c)
    {f : α → OracleComp (D →ₒ R) β} (hf : ∀ a, OnlyQueries S (f a)) : OnlyQueries S (c >>= f) := by
  induction hc with
  | pure a => simpa only [pure_bind] using hf a
  | query x hx next _ ih =>
      rw [bind_assoc]
      exact .query x hx _ ih

theorem OnlyQueries.map {α β : Type} {c : OracleComp (D →ₒ R) α} (hc : OnlyQueries S c)
    (g : α → β) : OnlyQueries S (g <$> c) := by
  rw [map_eq_bind_pure_comp]
  exact hc.bind fun a => .pure (g a)

theorem OnlyQueries.sequenceFin {α : Type} {n : Nat} {c : Fin n → OracleComp (D →ₒ R) α}
    (h : ∀ i, OnlyQueries S (c i)) : OnlyQueries S (Concrete.sequenceFin c) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
      simp only [Concrete.sequenceFin]
      exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _

theorem OnlyQueries.withQueryLog {α : Type} {c : OracleComp (D →ₒ R) α} (hc : OnlyQueries S c) :
    OnlyQueries S c.withQueryLog := by
  induction hc with
  | pure a => exact .pure _
  | query x hx next _ ih =>
      change OnlyQueries S (simulateQ loggingOracle (liftM ((D →ₒ R).query x) >>= next)).run
      rw [OracleComp.run_simulateQ_loggingOracle_query_bind]
      exact .query x hx _ fun a => (ih a).map _

theorem Resolves.congr {α : Type} {cache cache' : QueryCache (D →ₒ R)}
    {c : OracleComp (D →ₒ R) α} {v : α} (h : Resolves cache c v) (hc : OnlyQueries S c)
    (hagree : ∀ x, S x → cache' x = cache x) : Resolves cache' c v := by
  induction hc generalizing v with
  | pure a => rw [h.pure_inv]; exact .pure v
  | query x hx next _ ih =>
      obtain ⟨answer, hanswer, htail⟩ := h.query_inv
      exact .query x answer ((hagree x hx).trans hanswer) next v (ih answer htail)

/-- `E` laid over `C`: `E`'s entries, and `C`'s where `E` has none. -/
def overlay (E C : QueryCache (D →ₒ R)) : QueryCache (D →ₒ R) :=
  QueryCache.ofFn fun x => match E x with
    | some a => some a
    | none => C x

theorem overlay_of_none {E C : QueryCache (D →ₒ R)} {x : D} (hx : E x = none) :
    overlay E C x = C x := by
  simp [overlay, hx]

theorem overlay_empty (E : QueryCache (D →ₒ R)) : overlay E ∅ = E := by
  refine QueryCache.ext fun x => ?_
  cases h : E x <;> simp [overlay, h]

theorem overlay_cacheQuery [DecidableEq D] {E C : QueryCache (D →ₒ R)} {x : D} (hx : E x = none) (a : R) :
    (overlay E C).cacheQuery x a = overlay E (C.cacheQuery x a) := by
  refine QueryCache.ext fun y => ?_
  by_cases hy : y = x
  · subst y
    simp [overlay, hx]
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    simp only [overlay]
    cases E y <;> simp [QueryCache.cacheQuery_of_ne _ _ hy]

variable [SampleableType R]

/-- A computation that never queries `E`'s inputs runs over `E` laid on a cache as it runs on the
cache, with `E` laid over the result. -/
theorem OnlyQueries.run_overlay [DecidableEq D] {α : Type} {c : OracleComp (D →ₒ R) α} (hc : OnlyQueries S c)
    {E : QueryCache (D →ₒ R)} (hE : ∀ x, S x → E x = none) (C : QueryCache (D →ₒ R)) :
    (simulateQ randomOracle c).run (overlay E C) =
      (fun p => (p.1, overlay E p.2)) <$> (simulateQ randomOracle c).run C := by
  induction hc generalizing C with
  | pure a => simp
  | query x hx next _ ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      cases hC : C x with
      | none =>
          rw [QueryImpl.withCaching_run_none _ (by rw [overlay_of_none (hE x hx), hC]),
            QueryImpl.withCaching_run_none _ hC, bind_map_left, bind_map_left]
          apply bind_congr
          intro a
          rw [overlay_cacheQuery (hE x hx), ih a]
      | some a =>
          rw [QueryImpl.withCaching_run_some _ (by rw [overlay_of_none (hE x hx), hC]),
            QueryImpl.withCaching_run_some _ hC, pure_bind, pure_bind, ih a]

end OnlyQueries

/-! ## Logged runs -/

theorem randomOracle_run_cache_eq (input : HashInput) (initial middle : QueryCache HashSpec)
    (output : HashOutput)
    (hmem : (output, middle) ∈ support ((randomOracle (spec := HashSpec) input).run initial)) :
    middle = initial.cacheQuery input output := by
  cases hcached : initial input with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hcached, support_map, Set.mem_image] at hmem
      obtain ⟨sampled, _, heq⟩ := hmem
      cases heq
      rfl
  | some cached =>
      rw [QueryImpl.withCaching_run_some _ hcached, support_pure, Set.mem_singleton_iff] at hmem
      cases hmem
      refine QueryCache.ext fun candidate => ?_
      by_cases heq : candidate = input
      · subst candidate
        rw [QueryCache.cacheQuery_self, hcached]
      · rw [QueryCache.cacheQuery_of_ne _ _ heq]

/-- The cache after a logged run is the initial cache extended by the log. -/
theorem withQueryLog_finalCache {α : Type} (computation : OracleComp HashSpec α)
    (initial : QueryCache HashSpec) (result : (α × QueryLog HashSpec) × QueryCache HashSpec)
    (hmem : result ∈ support ((simulateQ randomOracle computation.withQueryLog).run initial)) :
    result.2 = extendHashCacheWithLog initial result.1.2 := by
  induction computation using OracleComp.inductionOn generalizing initial result with
  | pure value =>
      simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hmem
      subst result
      rfl
  | query_bind input next ih =>
      change result ∈ support ((simulateQ randomOracle
        ((simulateQ loggingOracle (liftM (OracleSpec.query input) >>= next)).run)).run initial) at hmem
      rw [OracleComp.run_simulateQ_loggingOracle_query_bind, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨output, middle⟩, hquery, hrest⟩ := hmem
      rw [simulateQ_map, StateT.run_map, support_map] at hrest
      obtain ⟨continuation, hcontinuation, rfl⟩ := hrest
      rw [extendHashCacheWithLog, ← randomOracle_run_cache_eq input initial middle output
        (by simpa only [simulateQ_spec_query] using hquery)]
      exact ih output middle continuation hcontinuation

theorem withQueryLog_run_forget {α : Type} (computation : OracleComp HashSpec α)
    (initial : QueryCache HashSpec) :
    (fun result : (α × QueryLog HashSpec) × QueryCache HashSpec => (result.1.1, result.2)) <$>
        (simulateQ randomOracle computation.withQueryLog).run initial =
      (simulateQ randomOracle computation).run initial := by
  rw [← StateT.run_map, ← simulateQ_map,
    show Prod.fst <$> computation.withQueryLog = computation from
      loggingOracle.fst_map_run_simulateQ computation]

/-- A log's entries at an input do not depend on the cache it extends. -/
theorem extendHashCacheWithLog_congr (log : QueryLog HashSpec) {left right : QueryCache HashSpec}
    {x : HashInput} (h : left x = right x) :
    extendHashCacheWithLog left log x = extendHashCacheWithLog right log x := by
  induction log generalizing left right with
  | nil => exact h
  | cons entry log ih =>
      apply ih
      by_cases hx : x = entry.1
      · subst x
        simp
      · simp [QueryCache.cacheQuery_of_ne _ _ hx, h]

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Bridge/Program.lean
section

@[expose] public section

/-!
# The programmed derivation cache

Answering every derivation of a seed up front is one uniform draw of a derivation table, recorded in
`progCache`. The cache holds only inputs naming the seed, and no tweakable input.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

noncomputable opaque bottomSampleable : SampleableType (BottomPos → HashOutput) :=
  SampleableType.ofFintype (BottomPos → HashOutput)

noncomputable opaque topOtsSampleable : SampleableType (TopOtsPos → HashOutput) :=
  SampleableType.ofFintype (TopOtsPos → HashOutput)

noncomputable opaque topRndSampleable : SampleableType (TopRndPos → HashOutput) :=
  SampleableType.ofFintype (TopRndPos → HashOutput)

noncomputable def sampleBottom : ProbComp (BottomPos → HashOutput) :=
  @uniformSample _ bottomSampleable

noncomputable def sampleTopOts : ProbComp (TopOtsPos → HashOutput) :=
  @uniformSample _ topOtsSampleable

noncomputable def sampleTopRnd : ProbComp (TopRndPos → HashOutput) :=
  @uniformSample _ topRndSampleable

/-- The parameter a derivation table fixes. -/
def Derivations.parameter (d : Derivations) : PublicParameter := truncateHash d.param

def paramCache (seed : MasterSeed) (param : HashOutput) : QueryCache HashSpec :=
  (∅ : QueryCache HashSpec).cacheQuery (paramInput seed) param

noncomputable def bottomCache (seed : MasterSeed) (d : Derivations) : QueryCache HashSpec :=
  cacheTable (paramCache seed d.param) (bottomInput d.parameter seed) d.bottom

noncomputable def topCache (seed : MasterSeed) (d : Derivations) : QueryCache HashSpec :=
  cacheTable (bottomCache seed d) (topInput d.parameter seed) d.top

noncomputable def rndCache (seed : MasterSeed) (d : Derivations) : QueryCache HashSpec :=
  cacheTable (topCache seed d) (rndInput d.parameter seed) d.rnd

/-- Every derivation of `seed`, answered by `d`. -/
noncomputable def progCache (seed : MasterSeed) (d : Derivations) : QueryCache HashSpec :=
  cacheTable (rndCache seed d) (topRndInput d.parameter seed) d.topRnd

/-! ## Entries -/

theorem paramCache_of_ne {seed : MasterSeed} {param : HashOutput} {x : HashInput}
    (hx : x ≠ paramInput seed) : paramCache seed param x = none := by
  rw [paramCache, QueryCache.cacheQuery_of_ne _ _ hx]
  rfl

theorem bottomCache_of_not {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hp : x ≠ paramInput seed) (hb : ∀ pos, x ≠ bottomInput d.parameter seed pos) :
    bottomCache seed d x = none := by
  rw [bottomCache, cacheTable_apply_of_not_mem _ _ _ _ hb, paramCache_of_ne hp]

theorem topCache_of_not {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hp : x ≠ paramInput seed) (hb : ∀ pos, x ≠ bottomInput d.parameter seed pos)
    (ht : ∀ pos, x ≠ topInput d.parameter seed pos) : topCache seed d x = none := by
  rw [topCache, cacheTable_apply_of_not_mem _ _ _ _ ht, bottomCache_of_not hp hb]

theorem rndCache_of_not {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hp : x ≠ paramInput seed) (hb : ∀ pos, x ≠ bottomInput d.parameter seed pos)
    (ht : ∀ pos, x ≠ topInput d.parameter seed pos) (hr : ∀ request, x ≠ rndInput d.parameter seed request) :
    rndCache seed d x = none := by
  rw [rndCache, cacheTable_apply_of_not_mem _ _ _ _ hr, topCache_of_not hp hb ht]

theorem progCache_of_not {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hp : x ≠ paramInput seed) (hb : ∀ pos, x ≠ bottomInput d.parameter seed pos)
    (ht : ∀ pos, x ≠ topInput d.parameter seed pos) (hr : ∀ request, x ≠ rndInput d.parameter seed request)
    (htr : ∀ pos, x ≠ topRndInput d.parameter seed pos) : progCache seed d x = none := by
  rw [progCache, cacheTable_apply_of_not_mem _ _ _ _ htr, rndCache_of_not hp hb ht hr]

theorem topRnd_ne_bottom (parameter : PublicParameter) (seed : MasterSeed) (pos : TopRndPos)
    (pos' : BottomPos) : topRndInput parameter seed pos ≠ bottomInput parameter seed pos' := by
  rw [bottomInput_eq]
  exact topRndInput_ne_keygen _ _ _ _ _ _ (Or.inl rfl)

theorem topRnd_ne_top (parameter : PublicParameter) (seed : MasterSeed) (pos : TopRndPos)
    (pos' : TopOtsPos) : topRndInput parameter seed pos ≠ topInput parameter seed pos' := by
  rw [topInput_eq]
  exact topRndInput_ne_keygen _ _ _ _ _ _ (Or.inl rfl)

theorem topRnd_ne_param (parameter : PublicParameter) (seed seed' : MasterSeed) (pos : TopRndPos) :
    topRndInput parameter seed pos ≠ paramInput seed' := by
  rw [paramInput_eq]
  exact topRndInput_ne_keygen _ _ _ _ _ _ (Or.inr rfl)

theorem rnd_ne_bottom (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest)
    (pos' : BottomPos) : rndInput parameter seed request ≠ bottomInput parameter seed pos' := by
  rw [bottomInput_eq]
  exact rndInput_ne_keygen _ _ _ _ _ _ (Or.inl rfl)

theorem rnd_ne_top (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest)
    (pos' : TopOtsPos) : rndInput parameter seed request ≠ topInput parameter seed pos' := by
  rw [topInput_eq]
  exact rndInput_ne_keygen _ _ _ _ _ _ (Or.inl rfl)

theorem rnd_ne_param (parameter : PublicParameter) (seed seed' : MasterSeed) (request : SignRequest) :
    rndInput parameter seed request ≠ paramInput seed' := by
  rw [paramInput_eq]
  exact rndInput_ne_keygen _ _ _ _ _ _ (Or.inr rfl)

theorem progCache_param (seed : MasterSeed) (d : Derivations) :
    progCache seed d (paramInput seed) = some d.param := by
  rw [progCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos h => topRnd_ne_param d.parameter seed seed pos h.symm,
    rndCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos h => rnd_ne_param d.parameter seed seed pos h.symm,
    topCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos h => topInput_ne_param d.parameter seed seed pos h.symm,
    bottomCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos h => bottomInput_ne_param d.parameter seed seed pos h.symm,
    paramCache, QueryCache.cacheQuery_self]

theorem progCache_bottom (seed : MasterSeed) (d : Derivations) (pos : BottomPos) :
    progCache seed d (bottomInput d.parameter seed pos) = some (d.bottom pos) := by
  rw [progCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos' h => topRnd_ne_bottom d.parameter seed pos' pos h.symm,
    rndCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos' h => rnd_ne_bottom d.parameter seed pos' pos h.symm,
    topCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos' h => topInput_ne_bottom d.parameter seed pos' pos h.symm,
    bottomCache, cacheTable_apply _ _ (bottomInput_injective _ _)]

theorem progCache_top (seed : MasterSeed) (d : Derivations) (pos : TopOtsPos) :
    progCache seed d (topInput d.parameter seed pos) = some (d.top pos) := by
  rw [progCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos' h => topRnd_ne_top d.parameter seed pos' pos h.symm,
    rndCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos' h => rnd_ne_top d.parameter seed pos' pos h.symm,
    topCache, cacheTable_apply _ _ (topInput_injective _ _)]

theorem progCache_rnd (seed : MasterSeed) (d : Derivations) (request : SignRequest) :
    progCache seed d (rndInput d.parameter seed request) = some (d.rnd request) := by
  rw [progCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos' h => topRndInput_ne_rnd d.parameter seed pos' request h.symm,
    rndCache, cacheTable_apply _ _ (rndInput_injective _ _)]

theorem progCache_topRnd (seed : MasterSeed) (d : Derivations) (pos : TopRndPos) :
    progCache seed d (topRndInput d.parameter seed pos) = some (d.topRnd pos) := by
  rw [progCache, cacheTable_apply _ _ (topRndInput_injective _ _)]

theorem progCache_tweakable {seed : MasterSeed} {d : Derivations} {x : HashInput} (hx : Tweakable x) :
    progCache seed d x = none :=
  progCache_of_not (fun h => paramInput_not_tweakable seed (h ▸ hx))
    (fun pos h => bottomInput_not_tweakable _ seed pos (h ▸ hx))
    (fun pos h => topInput_not_tweakable _ seed pos (h ▸ hx))
    (fun request h => rndInput_not_tweakable _ seed request (h ▸ hx))
    (fun pos h => topRndInput_not_tweakable _ seed pos (h ▸ hx))

/-- Every programmed entry names the seed. -/
theorem seedHit_of_progCache {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hx : progCache seed d x ≠ none) : DerivationSeedHit x seed := by
  by_contra hhit
  apply hx
  exact progCache_of_not (fun h => hhit (h ▸ paramInput_seedHit seed))
    (fun pos h => hhit (h ▸ bottomInput_seedHit _ seed pos))
    (fun pos h => hhit (h ▸ topInput_seedHit _ seed pos))
    (fun request h => hhit (h ▸ rndInput_seedHit _ seed request))
    (fun pos h => hhit (h ▸ topRndInput_seedHit _ seed pos))

theorem agreeOutside_overlay_progCache (seed : MasterSeed) (d : Derivations) (cache : QueryCache HashSpec) :
    AgreeOutside (fun input => SeedHit input seed) (overlay (progCache seed d) cache) cache := by
  intro x hx
  by_cases h : progCache seed d x = none
  · exact overlay_of_none h
  · exact absurd (seedHit_of_progCache h) hx

/-! ## Presampling -/

/-- Query every derivation of `seed`. -/
noncomputable def programDerivations (seed : MasterSeed) : OracleComp HashSpec Derivations := do
  let param ← Concrete.oracleHash (paramInput seed)
  let bottom ← queryTable (bottomInput (truncateHash param) seed)
  let top ← queryTable (topInput (truncateHash param) seed)
  let rnd ← queryTable (rndInput (truncateHash param) seed)
  let topRnd ← queryTable (topRndInput (truncateHash param) seed)
  return ⟨param, bottom, top, rnd, topRnd⟩

/-- A uniform derivation table. -/
noncomputable def drawDerivations : ProbComp Derivations := do
  let param ← $ᵗ HashOutput
  let bottom ← sampleBottom
  let top ← sampleTopOts
  let rnd ← sampleRandomizerOutputs
  let topRnd ← sampleTopRnd
  pure ⟨param, bottom, top, rnd, topRnd⟩

theorem evalDist_run_bind_of {α β σ : Type} {c : OracleComp HashSpec α} {cache : QueryCache HashSpec}
    {sampler : ProbComp σ} {g : σ → α × QueryCache HashSpec}
    (h : ((simulateQ randomOracle c).run cache) =ᵈ (g <$> sampler))
    (k : α → OracleComp HashSpec β) :
    ((simulateQ randomOracle (c >>= k)).run cache) =ᵈ
      (sampler >>= fun s => (simulateQ randomOracle (k (g s).1)).run (g s).2) := by
  rw [simulateQ_bind, StateT.run_bind]
  exact (h.bind_left _).trans (.of_eq (bind_map_left _ _ _))

/-- Answering the derivations one by one is drawing the table at once. -/
theorem evalDist_programDerivations (seed : MasterSeed) :
    ((simulateQ randomOracle (programDerivations seed)).run ∅) =ᵈ
      (do
        let param ← $ᵗ HashOutput
        let bottom ← sampleBottom
        let top ← sampleTopOts
        let rnd ← sampleRandomizerOutputs
        let topRnd ← sampleTopRnd
        pure ((⟨param, bottom, top, rnd, topRnd⟩ : Derivations),
          progCache seed ⟨param, bottom, top, rnd, topRnd⟩)) := by
  unfold programDerivations
  have hparam : ((simulateQ randomOracle (Concrete.oracleHash (paramInput seed) :
      OracleComp HashSpec HashOutput)).run ∅) =ᵈ
        ((fun param => (param, paramCache seed param)) <$> ($ᵗ HashOutput)) := by
    change ((randomOracle (spec := HashSpec) (paramInput seed)).run ∅) =ᵈ _
    rw [QueryImpl.withCaching_run_none _ (QueryCache.empty_apply _)]
    rfl
  refine (evalDist_run_bind_of hparam _).trans ?_
  apply EvalDistEq.bind_right
  intro param
  dsimp only
  refine (evalDist_run_bind_of (evalQ_fresh_bottom seed param) _).trans ?_
  apply EvalDistEq.bind_right
  intro bottom
  dsimp only
  refine (evalDist_run_bind_of (evalQ_fresh_top seed param bottom) _).trans ?_
  apply EvalDistEq.bind_right
  intro top
  dsimp only
  refine (evalDist_run_bind_of (evalQ_fresh_rnd seed param bottom top) _).trans ?_
  apply EvalDistEq.bind_right
  intro rnd
  dsimp only
  refine (evalDist_run_bind_of (evalQ_fresh_topRnd seed param bottom top rnd) _).trans ?_
  apply EvalDistEq.bind_right
  intro topRnd
  rw [simulateQ_pure, StateT.run_pure]
  unfold progCache rndCache topCache bottomCache Derivations.parameter
  dsimp only
  exact EvalDistEq.rfl
where
  evalQ_fresh_bottom (seed : MasterSeed) (param : HashOutput) :
      ((simulateQ randomOracle (queryTable (bottomInput (truncateHash param) seed))).run
        (paramCache seed param)) =ᵈ
      ((fun bottom => (bottom, cacheTable (paramCache seed param)
        (bottomInput (truncateHash param) seed) bottom)) <$> sampleBottom) :=
    letI := bottomSampleable
    evalDist_queryTable_fresh _ (bottomInput_injective _ _) _
      fun pos => paramCache_of_ne (bottomInput_ne_param (truncateHash param) seed seed pos)
  evalQ_fresh_top (seed : MasterSeed) (param : HashOutput) (bottom : BottomPos → HashOutput) :
      ((simulateQ randomOracle (queryTable (topInput (truncateHash param) seed))).run
        (cacheTable (paramCache seed param) (bottomInput (truncateHash param) seed) bottom)) =ᵈ
      ((fun top => (top, cacheTable (cacheTable (paramCache seed param)
        (bottomInput (truncateHash param) seed) bottom) (topInput (truncateHash param) seed) top)) <$>
          sampleTopOts) :=
    letI := topOtsSampleable
    evalDist_queryTable_fresh _ (topInput_injective _ _) _ fun pos => by
      rw [cacheTable_apply_of_not_mem _ _ _ _ fun pos' => topInput_ne_bottom (truncateHash param) seed pos pos',
        paramCache_of_ne (topInput_ne_param (truncateHash param) seed seed pos)]
  evalQ_fresh_rnd (seed : MasterSeed) (param : HashOutput) (bottom : BottomPos → HashOutput)
      (top : TopOtsPos → HashOutput) :
      ((simulateQ randomOracle (queryTable (rndInput (truncateHash param) seed))).run
        (cacheTable (cacheTable (paramCache seed param) (bottomInput (truncateHash param) seed) bottom)
          (topInput (truncateHash param) seed) top)) =ᵈ
      ((fun rnd => (rnd, cacheTable (cacheTable (cacheTable (paramCache seed param)
        (bottomInput (truncateHash param) seed) bottom) (topInput (truncateHash param) seed) top)
          (rndInput (truncateHash param) seed) rnd)) <$> sampleRandomizerOutputs) :=
    letI := randomizerOutputsSampleableType
    evalDist_queryTable_fresh _ (rndInput_injective _ _) _ fun request => by
      rw [cacheTable_apply_of_not_mem _ _ _ _ fun pos' => rnd_ne_top (truncateHash param) seed request pos',
        cacheTable_apply_of_not_mem _ _ _ _ fun pos' => rnd_ne_bottom (truncateHash param) seed request pos',
        paramCache_of_ne (rnd_ne_param (truncateHash param) seed seed request)]
  evalQ_fresh_topRnd (seed : MasterSeed) (param : HashOutput) (bottom : BottomPos → HashOutput)
      (top : TopOtsPos → HashOutput) (rnd : RandomizerOutputs) :
      ((simulateQ randomOracle (queryTable (topRndInput (truncateHash param) seed))).run
        (cacheTable (cacheTable (cacheTable (paramCache seed param)
          (bottomInput (truncateHash param) seed) bottom) (topInput (truncateHash param) seed) top)
            (rndInput (truncateHash param) seed) rnd)) =ᵈ
      ((fun topRnd => (topRnd, cacheTable (cacheTable (cacheTable (cacheTable (paramCache seed param)
        (bottomInput (truncateHash param) seed) bottom) (topInput (truncateHash param) seed) top)
          (rndInput (truncateHash param) seed) rnd) (topRndInput (truncateHash param) seed) topRnd)) <$>
            sampleTopRnd) :=
    letI := topRndSampleable
    evalDist_queryTable_fresh _ (topRndInput_injective _ _) _ fun pos => by
      rw [cacheTable_apply_of_not_mem _ _ _ _ fun request => topRndInput_ne_rnd (truncateHash param) seed pos request,
        cacheTable_apply_of_not_mem _ _ _ _ fun pos' => topRnd_ne_top (truncateHash param) seed pos pos',
        cacheTable_apply_of_not_mem _ _ _ _ fun pos' => topRnd_ne_bottom (truncateHash param) seed pos pos',
        paramCache_of_ne (topRnd_ne_param (truncateHash param) seed seed pos)]

theorem evalDist_programDerivations_draw (seed : MasterSeed) {α : Type}
    (k : Derivations × QueryCache HashSpec → ProbComp α) :
    ((simulateQ randomOracle (programDerivations seed)).run ∅ >>= k) =ᵈ
      (drawDerivations >>= fun d => k (d, progCache seed d)) := by
  refine ((evalDist_programDerivations seed).bind_left k).trans (.of_eq ?_)
  unfold drawDerivations
  simp only [bind_assoc, pure_bind]

theorem mem_support_drawDerivations (d : Derivations) : d ∈ support drawDerivations := by
  obtain ⟨param, bottom, top, rnd, topRnd⟩ := d
  have hu : ∀ {α : Type} (inst : SampleableType α) [Fintype α] (x : α), x ∈ support (@uniformSample α inst) :=
    fun inst _ x => @mem_support_uniformSample _ inst x
  unfold drawDerivations
  rw [mem_support_bind_iff]
  refine ⟨param, hu _ param, ?_⟩
  rw [mem_support_bind_iff]
  refine ⟨bottom, hu bottomSampleable bottom, ?_⟩
  rw [mem_support_bind_iff]
  refine ⟨top, hu topOtsSampleable top, ?_⟩
  rw [mem_support_bind_iff]
  refine ⟨rnd, hu randomizerOutputsSampleableType rnd, ?_⟩
  rw [mem_support_bind_iff]
  exact ⟨topRnd, hu topRndSampleable topRnd, by simp⟩

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Bridge/Honest.lean
section

@[expose] public section

/-!
# The honest preparation

The model's key generation over a derivation table computes every chain, leaf and node of both
layers and every top signature. After it, the cache resolves each of these computations to the value
the model's secret key stores.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

/-! ## The model key over a table -/

/-- The bottom chain starts: chain `i` of key `idx` is half `i mod 2` of derivation `(idx, i / 2)`. -/
def Derivations.secret (d : Derivations) : LeafIndex → ChainIndex → Digest :=
  fun index chain => hashHalf chain.val (d.bottom (index, chainPair chain))

def Derivations.topSecret (d : Derivations) : TopIndex → ChainIndex → Digest :=
  fun key chain => hashHalf chain.val (d.top (key, chainPair chain))

/-- The top randomizer base of key `b` signing root `r`. -/
def Derivations.topBase (d : Derivations) (key : TopIndex) (root : Digest) : Randomness :=
  truncateHash (d.topRnd (key, root))

/-- The model's key generation with the table's secrets and top bases. -/
def honestRun (d : Derivations) :
    OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))) :=
  Concrete.honestKeygen d.parameter d.secret d.topSecret fun key root => pure (d.topBase key root)

/-- The model key a logged run of `honestRun` gives. -/
noncomputable def modelSecretKey (d : Derivations)
    (result : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec) :
    XmssSecurity.SecretKey :=
  Concrete.precomputedSecretKey d.parameter d.secret d.topSecret result.1.2 (hashCacheOfLog result.2)

def modelPublicKey (d : Derivations)
    (result : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec) : PublicKey :=
  ⟨result.1.1, d.parameter⟩

/-! ## Tweakable computations -/

theorem onlyQueries_query {S : HashInput → Prop} {x : HashInput} (hx : S x) :
    OnlyQueries S (Concrete.oracleHash x : OracleComp HashSpec HashOutput) := by
  change OnlyQueries S (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput)
  rw [← bind_pure (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput)]
  exact .query x hx _ fun a => .pure a

theorem tweakableHash_tweakable (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    OnlyQueries Tweakable (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) :=
  (onlyQueries_query ⟨parameter, domain, payload, rfl⟩).bind fun _ => .pure _

theorem chainWalk_tweakable (parameter : PublicParameter) (index : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    OnlyQueries Tweakable (Concrete.chainWalk parameter index chain start steps value :
      OracleComp HashSpec Digest) := by
  induction steps with
  | zero => exact .pure _
  | succ steps ih =>
      rw [Concrete.chainWalk]
      refine ih.bind fun previous => ?_
      split
      · exact tweakableHash_tweakable _ _ _
      · exact .pure _

theorem topChainWalk_tweakable (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    OnlyQueries Tweakable (Concrete.topChainWalk parameter key chain start steps value :
      OracleComp HashSpec Digest) := by
  induction steps with
  | zero => exact .pure _
  | succ steps ih =>
      rw [Concrete.topChainWalk]
      refine ih.bind fun previous => ?_
      split
      · exact tweakableHash_tweakable _ _ _
      · exact .pure _

theorem treeNode_tweakable (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (levels : Nat) (node : MerkleNode) :
    OnlyQueries Tweakable (Concrete.treeNode parameter secret levels node : OracleComp HashSpec Digest) := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.treeNode_zero_eq]
      exact (OnlyQueries.sequenceFin fun chain => chainWalk_tweakable _ _ _ _ _ _).bind
        fun _ => tweakableHash_tweakable _ _ _
  | succ levels ih =>
      rw [Concrete.treeNode_succ_eq]
      refine (ih _).bind fun _ => (ih _).bind fun _ => ?_
      split
      · exact tweakableHash_tweakable _ _ _
      · exact .pure _

theorem topTreeNode_tweakable (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (levels : Nat) (node : TopNode) :
    OnlyQueries Tweakable (Concrete.topTreeNode parameter topSecret levels node :
      OracleComp HashSpec Digest) := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.topTreeNode]
      exact (OnlyQueries.sequenceFin fun chain => topChainWalk_tweakable _ _ _ _ _ _).bind
        fun _ => tweakableHash_tweakable _ _ _
  | succ levels ih =>
      rw [Concrete.topTreeNode]
      refine (ih _).bind fun _ => (ih _).bind fun _ => ?_
      split
      · exact tweakableHash_tweakable _ _ _
      · exact .pure _

theorem topSignFrom_tweakable (parameter : PublicParameter) (key : TopIndex) (root : Digest)
    (base : Randomness) (attempts trial : Nat) :
    OnlyQueries Tweakable (Concrete.topSignFrom parameter key root base attempts trial :
      OracleComp HashSpec (Option (Randomness × Encoding))) := by
  induction attempts generalizing trial with
  | zero => exact .pure _
  | succ attempts ih =>
      rw [Concrete.topSignFrom]
      refine (tweakableHash_tweakable _ _ _).bind fun digest => ?_
      split
      · exact .pure _
      · exact ih _

theorem honestRun_tweakable (d : Derivations) : OnlyQueries Tweakable (honestRun d) := by
  unfold honestRun Concrete.honestKeygen
  exact (OnlyQueries.sequenceFin fun key => (treeNode_tweakable _ _ _ _).bind fun _ =>
    (OnlyQueries.pure _).bind fun _ => topSignFrom_tweakable _ _ _ _ _ _).bind fun _ =>
      (topTreeNode_tweakable _ _ _ _).bind fun _ => .pure _

/-! ## The prepared cache -/

/-- `cache` is the cache after the logged run of `honestRun d` with result `result` from the
programmed cache of `seed`. -/
structure Prepared (seed : MasterSeed) (d : Derivations)
    (result : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec)
    (cache : QueryCache HashSpec) : Prop where
  resolves : Resolves cache (honestRun d) result.1
  prog_le : progCache seed d ≤ cache
  log_agree : ∀ x, Tweakable x → hashCacheOfLog result.2 x = cache x

/-- `resolves_of_run` and `cache_le_of_run` on `HashSpec`, checked on an abstract computation: they
take `HashInput →ₒ HashOutput`, and on `honestRun d` the kernel would unfold its `support` to match. -/
private theorem resolves_and_le_of_run {α : Type} (computation : OracleComp HashSpec α)
    (before : QueryCache HashSpec) (result : α × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ randomOracle computation).run before)) :
    Resolves result.2 computation result.1 ∧ before ≤ result.2 :=
  ⟨resolves_of_run computation before result h, cache_le_of_run computation before result h⟩

theorem prepared_of_mem (seed : MasterSeed) (d : Derivations)
    (result : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec)
    (cache : QueryCache HashSpec)
    (hmem : (result, cache) ∈ support
      ((simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d))) :
    Prepared seed d result cache where
  resolves := by
    have h : (result.1, cache) ∈ support ((simulateQ randomOracle (honestRun d)).run (progCache seed d)) := by
      rw [← withQueryLog_run_forget, support_map]
      exact ⟨(result, cache), hmem, rfl⟩
    exact (resolves_and_le_of_run _ _ _ h).1
  prog_le := by
    have h : (result.1, cache) ∈ support ((simulateQ randomOracle (honestRun d)).run (progCache seed d)) := by
      rw [← withQueryLog_run_forget, support_map]
      exact ⟨(result, cache), hmem, rfl⟩
    exact (resolves_and_le_of_run _ _ _ h).2
  log_agree := by
    intro x hx
    have hfinal := withQueryLog_finalCache _ _ _ hmem
    simp only at hfinal
    rw [hfinal, hashCacheOfLog]
    exact extendHashCacheWithLog_congr _ (progCache_tweakable hx).symm

namespace Prepared

variable {seed : MasterSeed} {d : Derivations}
  {result : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

/-- A tweakable computation the cache resolves replays from the log to the same value. -/
theorem replay_eq (h : Prepared seed d result cache) {α : Type} {c : OracleComp HashSpec α}
    (hc : OnlyQueries Tweakable c) {v : α} (hv : Resolves cache c v) :
    evalWithAnswerFn (Concrete.replayHash (hashCacheOfLog result.2)) c = v := by
  apply (Resolves.congr hv hc (fun x hx => h.log_agree x hx)).eval
  intro x a hx
  simp [Concrete.replayHash, hx]

end Prepared

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Bridge/Resolution.lean
section

@[expose] public section

/-!
# What the prepared cache resolves

Every chain prefix, leaf and in-range node of both layers, and every top grinding, resolves in the
prepared cache to the value the model's secret key stores.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

theorem chainWalk_split (parameter : PublicParameter) (index : LeafIndex) (chain : ChainIndex)
    (start s1 s2 : Nat) (value : Digest) :
    (Concrete.chainWalk parameter index chain start (s1 + s2) value : OracleComp HashSpec Digest) =
      Concrete.chainWalk parameter index chain start s1 value >>=
        Concrete.chainWalk parameter index chain (start + s1) s2 := by
  induction s2 with
  | zero => simp [Concrete.chainWalk]
  | succ s2 ih =>
      rw [show s1 + (s2 + 1) = s1 + s2 + 1 from rfl, Concrete.chainWalk, ih, bind_assoc]
      apply bind_congr
      intro x
      rw [Concrete.chainWalk]
      simp only [Nat.add_assoc]

theorem topChainWalk_split (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (start s1 s2 : Nat) (value : Digest) :
    (Concrete.topChainWalk parameter key chain start (s1 + s2) value : OracleComp HashSpec Digest) =
      Concrete.topChainWalk parameter key chain start s1 value >>=
        Concrete.topChainWalk parameter key chain (start + s1) s2 := by
  induction s2 with
  | zero => simp [Concrete.topChainWalk]
  | succ s2 ih =>
      rw [show s1 + (s2 + 1) = s1 + s2 + 1 from rfl, Concrete.topChainWalk, ih, bind_assoc]
      apply bind_congr
      intro x
      rw [Concrete.topChainWalk]
      simp only [Nat.add_assoc]

/-- The computation resolves to some value. -/
def Res {α : Type} (cache : QueryCache HashSpec) (c : OracleComp HashSpec α) : Prop :=
  ∃ v, Resolves cache c v

theorem Res.of_bind {α β : Type} {cache : QueryCache HashSpec} {c : OracleComp HashSpec α}
    {f : α → OracleComp HashSpec β} (h : Res cache (c >>= f)) : Res cache c := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨a, ha, -⟩ := hv.of_bind
  exact ⟨a, ha⟩

theorem treeNode_children {cache : QueryCache HashSpec} {parameter : PublicParameter}
    {secret : LeafIndex → ChainIndex → Digest} {levels : Nat} {node : MerkleNode}
    (h : Res cache (Concrete.treeNode parameter secret (levels + 1) node : OracleComp HashSpec Digest))
    (right : Bool) :
    Res cache (Concrete.treeNode parameter secret levels (Concrete.childNode node right) :
      OracleComp HashSpec Digest) := by
  obtain ⟨v, hv⟩ := h
  rw [Concrete.treeNode_succ_eq] at hv
  obtain ⟨left, hleft, hv⟩ := hv.of_bind
  obtain ⟨rightValue, hright, -⟩ := hv.of_bind
  cases right
  · exact ⟨left, hleft⟩
  · exact ⟨rightValue, hright⟩

theorem topTreeNode_children {cache : QueryCache HashSpec} {parameter : PublicParameter}
    {topSecret : TopIndex → ChainIndex → Digest} {levels : Nat} {node : TopNode}
    (h : Res cache (Concrete.topTreeNode parameter topSecret (levels + 1) node : OracleComp HashSpec Digest))
    (right : Bool) :
    Res cache (Concrete.topTreeNode parameter topSecret levels (Concrete.topChildNode node right) :
      OracleComp HashSpec Digest) := by
  obtain ⟨v, hv⟩ := h
  rw [Concrete.topTreeNode] at hv
  obtain ⟨left, hleft, hv⟩ := hv.of_bind
  obtain ⟨rightValue, hright, -⟩ := hv.of_bind
  cases right
  · exact ⟨left, hleft⟩
  · exact ⟨rightValue, hright⟩

theorem merkleNodeOfNat_child (j : Nat) :
    Concrete.merkleNodeOfNat j = Concrete.childNode (Concrete.merkleNodeOfNat (j / 2)) (j % 2 == 1) := by
  apply Fin.ext
  simp only [Concrete.merkleNodeOfNat, Concrete.childNode, lifetime, treeHeight]
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega

theorem topNodeOfNat_child (j : Nat) :
    Concrete.topNodeOfNat j = Concrete.topChildNode (Concrete.topNodeOfNat (j / 2)) (j % 2 == 1) := by
  apply Fin.ext
  simp only [Concrete.topNodeOfNat, Concrete.topChildNode, topLifetime, treeHeight]
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega

namespace Prepared

variable {seed : MasterSeed} {d : Derivations}
  {result : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

theorem steps (h : Prepared seed d result cache) :
    Resolves cache (Concrete.sequenceFin fun key => do
        let bottomRoot ← Concrete.treeNode d.parameter d.secret treeHeight (Concrete.bottomRootNode key)
        let base ← (pure (d.topBase key bottomRoot) : OracleComp HashSpec Randomness)
        Concrete.topSignFrom d.parameter key bottomRoot base signingAttemptLimit 0) result.1.2 ∧
      Resolves cache (Concrete.topTreeNode d.parameter d.topSecret treeHeight Concrete.rootNode) result.1.1 := by
  have hres := h.resolves
  unfold honestRun Concrete.honestKeygen at hres
  obtain ⟨ts, hts, hrest⟩ := hres.of_bind
  obtain ⟨root, hroot, hpure⟩ := hrest.of_bind
  have heq := hpure.pure_inv
  rw [← heq]
  exact ⟨hts, hroot⟩

theorem bottomRoot (h : Prepared seed d result cache) (key : TopIndex) :
    Res cache (Concrete.treeNode d.parameter d.secret treeHeight (Concrete.bottomRootNode key) :
      OracleComp HashSpec Digest) :=
  Res.of_bind ⟨_, h.steps.1.of_sequenceFin key⟩

theorem tree_res (h : Prepared seed d result cache) (m : Nat) (hm : m ≤ 16) (j : Nat)
    (hj : j < 2 ^ (16 + m)) :
    Res cache (Concrete.treeNode d.parameter d.secret (16 - m) (Concrete.merkleNodeOfNat j) :
      OracleComp HashSpec Digest) := by
  induction m generalizing j with
  | zero =>
      have hj' : j < topLifetime := by simp only [topLifetime, treeHeight]; simpa using hj
      have hnode : Concrete.merkleNodeOfNat j = Concrete.bottomRootNode ⟨j, hj'⟩ := by
        apply Fin.ext
        simp only [Concrete.merkleNodeOfNat, Concrete.bottomRootNode, lifetime, treeHeight]
        omega
      rw [hnode]
      exact h.bottomRoot _
  | succ m ih =>
      have hparent := ih (by omega) (j / 2) (Nat.div_lt_of_lt_mul (by
        rw [show 16 + (m + 1) = 16 + m + 1 by omega, pow_succ] at hj
        omega))
      rw [show 16 - m = 16 - (m + 1) + 1 by omega] at hparent
      rw [merkleNodeOfNat_child j]
      exact treeNode_children hparent _

theorem top_res (h : Prepared seed d result cache) (m : Nat) (hm : m ≤ 16) (j : Nat) (hj : j < 2 ^ m) :
    Res cache (Concrete.topTreeNode d.parameter d.topSecret (16 - m) (Concrete.topNodeOfNat j) :
      OracleComp HashSpec Digest) := by
  induction m generalizing j with
  | zero =>
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      exact ⟨_, h.steps.2⟩
  | succ m ih =>
      have hparent := ih (by omega) (j / 2) (Nat.div_lt_of_lt_mul (by
        rw [pow_succ] at hj
        omega))
      rw [show 16 - m = 16 - (m + 1) + 1 by omega] at hparent
      rw [topNodeOfNat_child j]
      exact topTreeNode_children hparent _

/-! ## Values -/

theorem tree (h : Prepared seed d result cache) (level : Nat) (hlevel : level ≤ 16) (j : Nat)
    (hj : j < 2 ^ (32 - level)) :
    Resolves cache (Concrete.treeNode d.parameter d.secret level (Concrete.merkleNodeOfNat j))
      ((modelSecretKey d result).treeValue ⟨level, by simp [treeHeight]; omega⟩ (Concrete.merkleNodeOfNat j)) := by
  have hres := h.tree_res (16 - level) (by omega) j (by
    rw [show 16 + (16 - level) = 32 - level by omega]
    exact hj)
  rw [show 16 - (16 - level) = level by omega] at hres
  obtain ⟨v, hv⟩ := hres
  have hval := h.replay_eq (treeNode_tweakable _ _ _ _) hv
  simp only [modelSecretKey, Concrete.precomputedSecretKey]
  rw [hval]
  exact hv

theorem topTree (h : Prepared seed d result cache) (level : Nat) (hlevel : level ≤ 16) (j : Nat)
    (hj : j < 2 ^ (16 - level)) :
    Resolves cache (Concrete.topTreeNode d.parameter d.topSecret level (Concrete.topNodeOfNat j))
      ((modelSecretKey d result).topTreeValue ⟨level, by simp [treeHeight]; omega⟩ (Concrete.topNodeOfNat j)) := by
  have hres := h.top_res (16 - level) (by omega) j hj
  rw [show 16 - (16 - level) = level by omega] at hres
  obtain ⟨v, hv⟩ := hres
  have hval := h.replay_eq (topTreeNode_tweakable _ _ _ _) hv
  simp only [modelSecretKey, Concrete.precomputedSecretKey]
  rw [hval]
  exact hv

theorem chain (h : Prepared seed d result cache) (index : LeafIndex) (chain : ChainIndex) (digit : Digit) :
    Resolves cache (Concrete.chainWalk d.parameter index chain 0 digit.val (d.secret index chain))
      ((modelSecretKey d result).chainValue index chain digit) := by
  have hleaf := h.tree 0 (by omega) index.val (lt_of_lt_of_eq index.isLt (by norm_num [lifetime, treeHeight]))
  have hnode : Concrete.merkleNodeOfNat index.val = index := by
    apply Fin.ext
    simp [Concrete.merkleNodeOfNat, Nat.mod_eq_of_lt index.isLt]
  rw [hnode, Concrete.treeNode_zero_eq] at hleaf
  obtain ⟨endpoints, hendpoints, -⟩ := hleaf.of_bind
  have hfull := hendpoints.of_sequenceFin chain
  have hsplit := chainWalk_split d.parameter index chain 0 digit.val (chainLength - 1 - digit.val)
    (d.secret index chain)
  have hd : digit.val + (chainLength - 1 - digit.val) = chainLength - 1 := by
    have := digit.isLt
    simp only [chainLength, winternitzBits] at this ⊢
    omega
  rw [hd] at hsplit
  rw [hsplit] at hfull
  obtain ⟨v, hv, -⟩ := hfull.of_bind
  have hval := h.replay_eq (chainWalk_tweakable _ _ _ _ _ _) hv
  simp only [modelSecretKey, Concrete.precomputedSecretKey]
  rw [hval]
  exact hv

theorem topChain (h : Prepared seed d result cache) (key : TopIndex) (chain : ChainIndex) (digit : Digit) :
    Resolves cache (Concrete.topChainWalk d.parameter key chain 0 digit.val (d.topSecret key chain))
      ((modelSecretKey d result).topChainValue key chain digit) := by
  have hleaf := h.topTree 0 (by omega) key.val (lt_of_lt_of_eq key.isLt (by norm_num [topLifetime, treeHeight]))
  have hnode : Concrete.topNodeOfNat key.val = key := by
    apply Fin.ext
    simp [Concrete.topNodeOfNat, Nat.mod_eq_of_lt key.isLt]
  rw [hnode, Concrete.topTreeNode] at hleaf
  obtain ⟨endpoints, hendpoints, -⟩ := hleaf.of_bind
  have hfull := hendpoints.of_sequenceFin chain
  have hsplit := topChainWalk_split d.parameter key chain 0 digit.val (chainLength - 1 - digit.val)
    (d.topSecret key chain)
  have hd : digit.val + (chainLength - 1 - digit.val) = chainLength - 1 := by
    have := digit.isLt
    simp only [chainLength, winternitzBits] at this ⊢
    omega
  rw [hd] at hsplit
  rw [hsplit] at hfull
  obtain ⟨v, hv, -⟩ := hfull.of_bind
  have hval := h.replay_eq (topChainWalk_tweakable _ _ _ _ _ _) hv
  simp only [modelSecretKey, Concrete.precomputedSecretKey]
  rw [hval]
  exact hv

/-- The bottom root of tree `b` the key stores. -/
noncomputable def root (_h : Prepared seed d result cache) (key : TopIndex) : Digest :=
  (modelSecretKey d result).treeValue ⟨16, by simp [treeHeight]⟩ (Concrete.bottomRootNode key)

theorem bottomRootNode_eq (key : TopIndex) :
    Concrete.bottomRootNode key = Concrete.merkleNodeOfNat key.val := by
  apply Fin.ext
  have := key.isLt
  simp only [Concrete.bottomRootNode, Concrete.merkleNodeOfNat, lifetime, topLifetime, treeHeight] at this ⊢
  omega

theorem topSign (h : Prepared seed d result cache) (key : TopIndex) :
    Resolves cache (Concrete.topSignFrom d.parameter key (h.root key) (d.topBase key (h.root key))
      signingAttemptLimit 0) (result.1.2 key) := by
  have hstep := h.steps.1.of_sequenceFin key
  obtain ⟨r, hr, hrest⟩ := hstep.of_bind
  have hroot := h.tree 16 le_rfl key.val (by simp [topLifetime, treeHeight])
  rw [← bottomRootNode_eq] at hroot
  have hreq : r = h.root key := hr.unique hroot
  subst hreq
  obtain ⟨base, hbase, hsign⟩ := hrest.of_bind
  rw [← hbase.pure_inv] at hsign
  exact hsign

theorem rootValue (h : Prepared seed d result cache) :
    (modelSecretKey d result).topTreeValue ⟨16, by simp [treeHeight]⟩ Concrete.rootNode = result.1.1 := by
  have hv := h.steps.2
  have hval := h.replay_eq (topTreeNode_tweakable _ _ _ _) hv
  simp only [modelSecretKey, Concrete.precomputedSecretKey]
  exact hval

end Prepared

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Bridge/TopBase.lean
section

@[expose] public section

/-!
# The top randomizer bases

Key generation reads the table of top randomizer bases once per top key, at the bottom root it has
just computed. A uniform table read that way is a uniform base per key: both are a fresh uniform
answer per request, the requests being distinct.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

open DeterministicSigning

set_option backward.isDefEq.respectTransparency false

/-- Requests for the base of key `b` at root `r`. -/
abbrev TableReq := TopRndPos →ₒ Randomness
/-- Requests for the base of key `b`. -/
abbrev KeyReq := TopIndex →ₒ Randomness

/-- Hash queries in a world with requests. -/
@[reducible] def hashQueryIn {κ : Type} (Req : OracleSpec κ) : HasQuery HashSpec (OracleComp (OracleWorld + Req)) :=
  ⟨fun x => liftM ((OracleWorld + Req).query (.inl (.inr x)))⟩

/-- Hash queries answered by the random oracle. -/
@[reducible] noncomputable def hashQueryState : HasQuery HashSpec (StateT (QueryCache HashSpec) ProbComp) :=
  ⟨fun x => randomOracle x⟩

/-- A hash computation in a world with requests. -/
def liftHash {κ : Type} (Req : OracleSpec κ) : QueryImpl HashSpec (OracleComp (OracleWorld + Req)) :=
  fun x => liftM ((OracleWorld + Req).query (.inl (.inr x)))

/-- Key generation requesting the base of each key at its root. -/
def keygenTable (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) :=
  @Concrete.honestKeygen (OracleComp (OracleWorld + TableReq)) _ (hashQueryIn TableReq) parameter secret
    topSecret fun key root => liftM ((OracleWorld + TableReq).query (.inr (key, root)))

/-- Key generation requesting the base of each key. -/
def keygenKey (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) :=
  @Concrete.honestKeygen (OracleComp (OracleWorld + KeyReq)) _ (hashQueryIn KeyReq) parameter secret
    topSecret fun key _ => liftM ((OracleWorld + KeyReq).query (.inr key))

/-- Key generation in the random oracle's state monad. -/
noncomputable def keygenState (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest)
    (topBase : TopIndex → Digest → StateT (QueryCache HashSpec) ProbComp Randomness) :=
  @Concrete.honestKeygen (StateT (QueryCache HashSpec) ProbComp) _ hashQueryState parameter secret topSecret
    topBase

/-! ## Naturality instances -/

theorem state_of_hash (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Digest → Randomness) :
    simulateQ randomOracle (Concrete.honestKeygen parameter secret topSecret
        fun key root => (pure (topBase key root) : OracleComp HashSpec Randomness)) =
      keygenState parameter secret topSecret fun key root => pure (topBase key root) := by
  have h := nat_honestKeygen (inst₁ := (inferInstance : HasQuery HashSpec (OracleComp HashSpec)))
    (inst₂ := hashQueryState) randomOracle (fun x => by
      change simulateQ randomOracle (liftM (HashSpec.query x) : OracleComp HashSpec _) = randomOracle x
      rw [simulateQ_spec_query]) parameter secret topSecret
    fun key root => (pure (topBase key root) : OracleComp HashSpec Randomness)
  simp only [simulateQ_pure] at h
  exact h

theorem state_of_req {κ : Type} {Req : OracleSpec κ} (reqImpl : QueryImpl Req (StateT (QueryCache HashSpec) ProbComp))
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest)
    (topBase : TopIndex → Digest → OracleComp (OracleWorld + Req) Randomness) :
    simulateQ (romImpl + reqImpl) (@Concrete.honestKeygen (OracleComp (OracleWorld + Req)) _ (hashQueryIn Req)
        parameter secret topSecret topBase) =
      keygenState parameter secret topSecret fun key root => simulateQ (romImpl + reqImpl) (topBase key root) :=
  nat_honestKeygen (inst₁ := hashQueryIn Req) (inst₂ := hashQueryState) (romImpl + reqImpl) (fun x => by
    change simulateQ (romImpl + reqImpl) (liftM ((OracleWorld + Req).query (.inl (.inr x))) :
      OracleComp (OracleWorld + Req) _) = randomOracle x
    rw [simulateQ_spec_query]
    rfl) parameter secret topSecret topBase

theorem liftHash_query {κ : Type} (Req : OracleSpec κ) (x : HashInput) :
    simulateQ (liftHash Req) (HasQuery.query (spec := HashSpec) (m := OracleComp HashSpec) x) =
      HasQuery.query (spec := HashSpec) (m := OracleComp (OracleWorld + Req)) (self := hashQueryIn Req) x := by
  change simulateQ (liftHash Req) (liftM (HashSpec.query x) : OracleComp HashSpec _) = _
  rw [simulateQ_spec_query]
  rfl


theorem treeNode_lift {κ : Type} (Req : OracleSpec κ) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (levels : Nat) (node : MerkleNode) :
    @Concrete.treeNode (OracleComp (OracleWorld + Req)) _ (hashQueryIn Req) parameter secret levels node =
      simulateQ (liftHash Req) (Concrete.treeNode parameter secret levels node) :=
  (nat_treeNode (inst₁ := inferInstance) (inst₂ := hashQueryIn Req) (liftHash Req) (liftHash_query Req)
    parameter secret levels node).symm

theorem topTreeNode_lift {κ : Type} (Req : OracleSpec κ) (parameter : PublicParameter)
    (topSecret : TopIndex → ChainIndex → Digest) (levels : Nat) (node : TopNode) :
    @Concrete.topTreeNode (OracleComp (OracleWorld + Req)) _ (hashQueryIn Req) parameter topSecret levels node =
      simulateQ (liftHash Req) (Concrete.topTreeNode parameter topSecret levels node) :=
  (nat_topTreeNode (inst₁ := inferInstance) (inst₂ := hashQueryIn Req) (liftHash Req) (liftHash_query Req)
    parameter topSecret levels node).symm

theorem topSignFrom_lift {κ : Type} (Req : OracleSpec κ) (parameter : PublicParameter) (key : TopIndex)
    (root : Digest) (base : Randomness) (attempts trial : Nat) :
    @Concrete.topSignFrom (OracleComp (OracleWorld + Req)) _ (hashQueryIn Req) parameter key root base attempts
        trial =
      simulateQ (liftHash Req) (Concrete.topSignFrom parameter key root base attempts trial) :=
  (nat_topSignFrom (inst₁ := inferInstance) (inst₂ := hashQueryIn Req) (liftHash Req) (liftHash_query Req)
    parameter key root base attempts trial).symm

/-! ## Distinct requests -/

theorem freshRequests_liftHash_bind {Request Answer α β : Type} (used : Set Request)
    (c : OracleComp HashSpec α) (k : α → OracleComp (OracleWorld + (Request →ₒ Answer)) β)
    (hk : ∀ a, FreshRequests used (k a)) :
    FreshRequests used (simulateQ (liftHash (Request →ₒ Answer)) c >>= k) := by
  induction c using OracleComp.inductionOn with
  | pure a => simpa only [simulateQ_pure, pure_bind] using hk a
  | query_bind x next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, bind_assoc]
      exact FreshRequests.base (.inr x) _ fun a => ih a

theorem freshRequests_steps {Request Answer R γ β : Type} {n : Nat} (req : Fin n → R → Request)
    (hreq : ∀ i j r r', req i r = req j r' → i = j)
    (g : Fin n → OracleComp HashSpec R) (h : Fin n → R → Answer → OracleComp HashSpec γ)
    (k : (Fin n → γ) → OracleComp (OracleWorld + (Request →ₒ Answer)) β)
    (hk : ∀ v used', FreshRequests used' (k v)) (used : Set Request) (hused : ∀ i r, req i r ∉ used) :
    FreshRequests used (Concrete.sequenceFin (fun i => simulateQ (liftHash _) (g i) >>= fun r =>
      liftM ((OracleWorld + (Request →ₒ Answer)).query (.inr (req i r))) >>= fun x =>
        simulateQ (liftHash _) (h i r x)) >>= k) := by
  induction n generalizing used with
  | zero =>
      simp only [Concrete.sequenceFin, pure_bind]
      exact hk _ _
  | succ n ih =>
      simp only [Concrete.sequenceFin, bind_assoc]
      refine freshRequests_liftHash_bind _ _ _ fun r => ?_
      refine FreshRequests.request _ (hused 0 r) _ fun x => ?_
      refine freshRequests_liftHash_bind _ _ _ fun y => ?_
      have := ih (fun i => req i.succ) (fun i j r r' heq => Fin.succ_injective _ (hreq _ _ _ _ heq))
        (fun i => g i.succ) (fun i => h i.succ) (fun tail => k (Fin.cases y tail))
        (fun v used' => hk _ _) (insert (req 0 r) used) (fun i r' hmem => by
          rcases Set.mem_insert_iff.mp hmem with heq | hmem
          · exact Fin.succ_ne_zero i (hreq _ _ _ _ heq)
          · exact hused _ _ hmem)
      simpa only [bind_assoc, pure_bind] using this

theorem freshRequests_keygenTable (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) :
    FreshRequests ∅ (keygenTable parameter secret topSecret) := by
  unfold keygenTable Concrete.honestKeygen
  simp only [treeNode_lift, topTreeNode_lift, topSignFrom_lift]
  exact freshRequests_steps (fun key root => (key, root)) (fun i j r r' h => (Prod.mk.inj h).1) _ _ _
    (fun v used' => freshRequests_liftHash_bind _ _ _ fun _ => .pure _) ∅ (fun _ _ h => h)

theorem freshRequests_keygenKey (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) :
    FreshRequests ∅ (keygenKey parameter secret topSecret) := by
  unfold keygenKey Concrete.honestKeygen
  simp only [treeNode_lift, topTreeNode_lift, topSignFrom_lift]
  exact freshRequests_steps (fun key _ => key) (fun i j r r' h => h) _ _ _
    (fun v used' => freshRequests_liftHash_bind _ _ _ fun _ => .pure _) ∅ (fun _ _ h => h)

/-! ## Table against fresh bases -/

/-- A table entry's first half is the base. -/
def signTable (_pos : TopRndPos) (tape : HashOutput) : StateT (QueryCache HashSpec) ProbComp Randomness :=
  pure (truncateHash tape)

def signKey (_key : TopIndex) (tape : Randomness) : StateT (QueryCache HashSpec) ProbComp Randomness :=
  pure tape

theorem tableRun_keygenTable (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (table : TopRndPos → HashOutput) :
    tableRun romImpl signTable table (keygenTable parameter secret topSecret) =
      simulateQ randomOracle (Concrete.honestKeygen parameter secret topSecret
        fun key root => (pure (truncateHash (table (key, root))) : OracleComp HashSpec Randomness)) := by
  rw [state_of_hash]
  refine (state_of_req (Req := TableReq) (fun pos => signTable pos (table pos)) parameter secret topSecret
    fun key root => liftM ((OracleWorld + TableReq).query (.inr (key, root)))).trans ?_
  congr 1

theorem tableRun_keygenKey (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (table : TopIndex → Randomness) :
    tableRun romImpl signKey table (keygenKey parameter secret topSecret) =
      simulateQ randomOracle (Concrete.honestKeygen parameter secret topSecret
        fun key _ => (pure (table key) : OracleComp HashSpec Randomness)) := by
  rw [state_of_hash]
  refine (state_of_req (Req := KeyReq) (fun key => signKey key (table key)) parameter secret topSecret
    fun key _ => liftM ((OracleWorld + KeyReq).query (.inr key))).trans ?_
  congr 1

theorem keygenState_eq_table (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest)
    (topBase : TopIndex → Digest → StateT (QueryCache HashSpec) ProbComp Randomness) :
    keygenState parameter secret topSecret topBase =
      simulateQ (romImpl + fun (pos : TopRndPos) => topBase pos.1 pos.2)
        (keygenTable parameter secret topSecret) := by
  refine Eq.symm ((state_of_req (Req := TableReq) (fun (pos : TopRndPos) => topBase pos.1 pos.2) parameter
    secret topSecret fun key root => liftM ((OracleWorld + TableReq).query (.inr (key, root)))).trans ?_)
  congr 1
  funext key root
  rw [simulateQ_spec_query]
  rfl

theorem freshRun_keygenTable (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) :
    freshRun romImpl signTable (keygenTable parameter secret topSecret) =
      keygenState parameter secret topSecret fun key root => (do
        let tape ← liftM ($ᵗ HashOutput : ProbComp HashOutput)
        signTable (key, root) tape) := by
  refine (state_of_req (Req := TableReq) (fun pos => do
    let tape ← liftM ($ᵗ HashOutput : ProbComp HashOutput)
    signTable pos tape) parameter secret topSecret
    fun key root => liftM ((OracleWorld + TableReq).query (.inr (key, root)))).trans ?_
  congr 1

theorem freshRun_keygenKey (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) :
    freshRun romImpl signKey (keygenKey parameter secret topSecret) =
      keygenState parameter secret topSecret fun key _ => (do
        let tape ← liftM ($ᵗ Randomness : ProbComp Randomness)
        signKey key tape) := by
  refine (state_of_req (Req := KeyReq) (fun key => do
    let tape ← liftM ($ᵗ Randomness : ProbComp Randomness)
    signKey key tape) parameter secret topSecret
    fun key _ => liftM ((OracleWorld + KeyReq).query (.inr key))).trans ?_
  congr 1

theorem evalDist_freshRun_table_key (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (cache : QueryCache HashSpec) :
    ((freshRun romImpl signTable (keygenTable parameter secret topSecret)).run cache) =ᵈ
      ((freshRun romImpl signKey (keygenKey parameter secret topSecret)).run cache) := by
  rw [freshRun_keygenTable, freshRun_keygenKey, keygenState_eq_table, keygenState_eq_table]
  apply evalDistEq_simulateQ_run
  intro input state
  cases input with
  | inl input => rfl
  | inr pos =>
      change (((do
          let tape ← liftM ($ᵗ HashOutput : ProbComp HashOutput)
          pure (truncateHash tape)) : StateT (QueryCache HashSpec) ProbComp Randomness).run state) =ᵈ
        (((do
          let tape ← liftM ($ᵗ Randomness : ProbComp Randomness)
          pure tape) : StateT (QueryCache HashSpec) ProbComp Randomness).run state)
      simp only [StateT.run_bind, StateT.run_liftM, bind_assoc, pure_bind, StateT.run_pure]
      calc ((($ᵗ HashOutput : ProbComp HashOutput) >>= fun x => pure (truncateHash x, state) :
              ProbComp (Randomness × QueryCache HashSpec)))
          =ᵈ (((truncateHash <$> ($ᵗ HashOutput : ProbComp HashOutput)) >>= fun d => pure (d, state) :
              ProbComp (Randomness × QueryCache HashSpec))) := by rw [bind_map_left]
        _ =ᵈ ((($ᵗ Digest : ProbComp Digest) >>= fun d => pure (d, state) :
              ProbComp (Randomness × QueryCache HashSpec))) :=
          Rom.evalDist_truncate_uniformHashOutput.bind_left _
        _ =ᵈ _ := (SampleableType.uniformSample_evalDistEq_of_inst (A := Digest) _ _).bind_left _

/-- Reading a uniform table at each key's own root is a uniform base per key. -/
theorem evalDist_topBase (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) {β : Type}
    (k : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec → ProbComp β) :
    (sampleTopRnd >>= fun table => (simulateQ randomOracle (Concrete.honestKeygen parameter secret topSecret
        fun key root => (pure (truncateHash (table (key, root))) : OracleComp HashSpec Randomness))).run ∅ >>= k) =ᵈ
      (Concrete.sampleTopBase >>= fun topBase => (simulateQ randomOracle (Concrete.honestKeygen parameter secret
        topSecret fun key _ => (pure (topBase key) : OracleComp HashSpec Randomness))).run ∅ >>= k) := by
  simp_rw [← tableRun_keygenTable, ← tableRun_keygenKey]
  have h1 : (sampleTopRnd >>= fun table =>
      (tableRun romImpl signTable table (keygenTable parameter secret topSecret)).run ∅) =ᵈ
        ((freshRun romImpl signTable (keygenTable parameter secret topSecret)).run ∅) :=
    letI := topRndSampleable
    (freshRequests_keygenTable parameter secret topSecret).evalDist_tableRun romImpl signTable ∅
  have h2 : (Concrete.sampleTopBase >>= fun table =>
      (tableRun romImpl signKey table (keygenKey parameter secret topSecret)).run ∅) =ᵈ
        ((freshRun romImpl signKey (keygenKey parameter secret topSecret)).run ∅) := by
    let : SampleableType (TopIndex → Randomness) := SampleableType.ofFintype (TopIndex → Randomness)
    refine EvalDistEq.trans ?_
      ((freshRequests_keygenKey parameter secret topSecret).evalDist_tableRun romImpl signKey ∅)
    unfold Concrete.sampleTopBase
    exact (SampleableType.uniformSample_evalDistEq_of_inst _ _).bind_left _
  calc _ =ᵈ ((sampleTopRnd >>= fun table =>
          (tableRun romImpl signTable table (keygenTable parameter secret topSecret)).run ∅) >>= k) := by
        rw [bind_assoc]
    _ =ᵈ ((freshRun romImpl signTable (keygenTable parameter secret topSecret)).run ∅ >>= k) :=
        h1.bind_left _
    _ =ᵈ ((freshRun romImpl signKey (keygenKey parameter secret topSecret)).run ∅ >>= k) :=
        (evalDist_freshRun_table_key _ _ _ _).bind_left _
    _ =ᵈ ((Concrete.sampleTopBase >>= fun table =>
          (tableRun romImpl signKey table (keygenKey parameter secret topSecret)).run ∅) >>= k) :=
        h2.symm.bind_left _
    _ = _ := by rw [bind_assoc]

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Bridge/Keygen.lean
section

@[expose] public section

/-!
# The prepared key is the model's key

Over a uniform derivation table, the parameter, the chain starts of both layers and the top bases are
uniform and independent, and the model key built from the run equals the model's key generation.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

/-! ## Chain starts from pair derivations -/

/-- The two halves of a derivation start chains `2t` and `2t + 1`. -/
def pairEquiv (K : Type) : (K × ChainPair → HashOutput) ≃ (K → ChainIndex → Digest) where
  toFun outputs key chain := hashHalf chain.val (outputs (key, chainPair chain))
  invFun starts pos := Rom.hashOutputEquivDigestPair.symm
    (starts pos.1 ⟨2 * pos.2.val + 1, by have := pos.2.isLt; simp [numChains] at *; omega⟩,
     starts pos.1 ⟨2 * pos.2.val, by have := pos.2.isLt; simp [numChains] at *; omega⟩)
  left_inv outputs := by
    funext pos
    obtain ⟨key, t⟩ := pos
    have h1 : ∀ h, chainPair (⟨2 * t.val + 1, h⟩ : ChainIndex) = t := fun h =>
      Fin.ext (by simp only [chainPair]; omega)
    have h0 : ∀ h, chainPair (⟨2 * t.val, h⟩ : ChainIndex) = t := fun h =>
      Fin.ext (by simp only [chainPair]; omega)
    simp only [hashHalf, h1, h0, show (2 * t.val + 1) % 2 ≠ 0 by omega, show 2 * t.val % 2 = 0 by omega,
      ite_true, ite_false]
    exact Rom.hashOutputEquivDigestPair.symm_apply_apply (outputs (key, t))
  right_inv starts := by
    funext key chain
    simp only [hashHalf]
    have hc := chain.isLt
    rcases Nat.mod_two_eq_zero_or_one chain.val with h | h
    · rw [ite_eq_left h]
      have := congrArg Prod.snd (Rom.hashOutputEquivDigestPair.apply_symm_apply
        (starts key ⟨2 * (chainPair chain).val + 1, by simp [chainPair, numChains] at *; omega⟩,
         starts key ⟨2 * (chainPair chain).val, by simp [chainPair, numChains] at *; omega⟩))
      refine this.trans (congrArg _ (Fin.ext ?_))
      simp only [chainPair]
      omega
    · rw [ite_eq_right (by omega)]
      have := congrArg Prod.fst (Rom.hashOutputEquivDigestPair.apply_symm_apply
        (starts key ⟨2 * (chainPair chain).val + 1, by simp [chainPair, numChains] at *; omega⟩,
         starts key ⟨2 * (chainPair chain).val, by simp [chainPair, numChains] at *; omega⟩))
      refine this.trans (congrArg _ (Fin.ext ?_))
      simp only [chainPair]
      omega

theorem secret_eq (d : Derivations) : d.secret = pairEquiv LeafIndex d.bottom := rfl

theorem topSecret_eq (d : Derivations) : d.topSecret = pairEquiv TopIndex d.top := rfl

/-! ## Samplers -/

theorem evalDist_bind_of_map {α β γ : Type} {s : ProbComp α} {t : ProbComp β} (f : α → β)
    (h : (f <$> s) =ᵈ t) (F : β → ProbComp γ) :
    (t >>= F) =ᵈ (s >>= fun a => F (f a)) :=
  (h.symm.bind_left F).trans (.of_eq (bind_map_left _ _ _))

theorem evalDist_samplePublicParameter : (Concrete.samplePublicParameter) =ᵈ ($ᵗ Digest) := by
  unfold Concrete.samplePublicParameter
  exact EvalDistEq.of_forall_prEvent_eq fun p =>
    SampleableType.prEvent_uniformSample_inst_irrel (α := Digest) _ _ p

theorem evalDist_samplePublicParameter_bind {γ : Type} (F : PublicParameter → ProbComp γ) :
    (Concrete.samplePublicParameter >>= F) =ᵈ (($ᵗ HashOutput : ProbComp HashOutput) >>= fun x => F (truncateHash x)) :=
  evalDist_bind_of_map truncateHash
    (Rom.evalDist_truncate_uniformHashOutput.trans evalDist_samplePublicParameter.symm) F

theorem evalDist_sampleSecret_bind {γ : Type} (F : (LeafIndex → ChainIndex → Digest) → ProbComp γ) :
    (Concrete.sampleSecret >>= F) =ᵈ (sampleBottom >>= fun b => F (pairEquiv LeafIndex b)) := by
  refine evalDist_bind_of_map (pairEquiv LeafIndex) ?_ F
  let := bottomSampleable
  let : SampleableType (LeafIndex → ChainIndex → Digest) := SampleableType.ofFintype _
  rw [show sampleBottom = $ᵗ (BottomPos → HashOutput) from rfl]
  refine (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (pairEquiv LeafIndex).bijective).trans ?_
  unfold Concrete.sampleSecret
  exact EvalDistEq.of_forall_prEvent_eq fun p =>
    SampleableType.prEvent_uniformSample_inst_irrel (α := LeafIndex → ChainIndex → Digest) _ _ p

theorem evalDist_sampleTopSecret_bind {γ : Type} (F : (TopIndex → ChainIndex → Digest) → ProbComp γ) :
    (Concrete.sampleTopSecret >>= F) =ᵈ (sampleTopOts >>= fun b => F (pairEquiv TopIndex b)) := by
  refine evalDist_bind_of_map (pairEquiv TopIndex) ?_ F
  let := topOtsSampleable
  let : SampleableType (TopIndex → ChainIndex → Digest) := SampleableType.ofFintype _
  rw [show sampleTopOts = $ᵗ (TopOtsPos → HashOutput) from rfl]
  refine (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (pairEquiv TopIndex).bijective).trans ?_
  unfold Concrete.sampleTopSecret
  exact EvalDistEq.of_forall_prEvent_eq fun p =>
    SampleableType.prEvent_uniformSample_inst_irrel (α := TopIndex → ChainIndex → Digest) _ _ p

theorem evalDist_drop_randomizers {γ : Type} (X : ProbComp γ) :
    (sampleRandomizerOutputs >>= fun _ => X) =ᵈ (X) :=
  OracleComp.EvalDistEq.bind_const _ _

/-! ## Logged runs from the empty cache -/

theorem evalDist_logged {α β : Type} (c : OracleComp HashSpec α)
    (G : α → QueryCache HashSpec → QueryCache HashSpec → ProbComp β) :
    ((simulateQ randomOracle c.withQueryLog).run ∅ >>= fun p => G p.1.1 (hashCacheOfLog p.1.2) p.2) =ᵈ
      ((simulateQ randomOracle c).run ∅ >>= fun p => G p.1 p.2 p.2) := by
  rw [← withQueryLog_run_forget c ∅, bind_map_left]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro p hp
  have hfinal := withQueryLog_finalCache c ∅ p hp
  rw [hashCacheOfLog, ← hfinal]

theorem run_lift_sample_bind {α β : Type} (c : ProbComp α) (next : α → OracleComp OracleWorld β)
    (cache : QueryCache HashSpec) :
    (simulateQ romImpl ((liftM c : OracleComp OracleWorld α) >>= next)).run cache =
      c >>= fun a => (simulateQ romImpl (next a)).run cache := by
  rw [simulateQ_bind, StateT.run_bind]
  have h : simulateQ romImpl (liftM c : OracleComp OracleWorld α) = simulateQ (unifFwdImpl HashSpec) c :=
    QueryImpl.simulateQ_add_liftM_left _ _ c
  rw [h, unifFwdImpl.simulateQ_run, bind_map_left]

theorem run_lift_hash_bind {α β : Type} (c : OracleComp HashSpec α) (next : α → OracleComp OracleWorld β)
    (cache : QueryCache HashSpec) :
    (simulateQ romImpl ((liftM c : OracleComp OracleWorld α) >>= next)).run cache =
      (simulateQ randomOracle c).run cache >>= fun r => (simulateQ romImpl (next r.1)).run r.2 := by
  rw [simulateQ_bind, StateT.run_bind]
  have h : simulateQ romImpl (liftM c : OracleComp OracleWorld α) = simulateQ randomOracle c :=
    QueryImpl.simulateQ_add_liftM_right _ _ c
  rw [h]

/-! ## The key distribution -/

/-- The game after key generation, on the model key a run of key generation gives. -/
noncomputable def keyCont {β : Type} (H : PublicKey → XmssSecurity.SecretKey → QueryCache HashSpec → ProbComp β)
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest)
    (p : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec) : ProbComp β :=
  H ⟨p.1.1, parameter⟩ (Concrete.precomputedSecretKey parameter secret topSecret p.1.2 p.2) p.2

/-- The prepared model key over a uniform table has the model's key distribution. -/
theorem evalDist_keygen {β : Type} (H : PublicKey → XmssSecurity.SecretKey → QueryCache HashSpec → ProbComp β) :
    (drawDerivations >>= fun d => (simulateQ randomOracle (honestRun d).withQueryLog).run ∅ >>= fun p =>
        H (modelPublicKey d p.1) (modelSecretKey d p.1) p.2) =ᵈ
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅ >>= fun k => H k.1.1 k.1.2 k.2) := by
  have hleft : ∀ d : Derivations, ((simulateQ randomOracle (honestRun d).withQueryLog).run ∅ >>= fun p =>
      H (modelPublicKey d p.1) (modelSecretKey d p.1) p.2) =ᵈ
        ((simulateQ randomOracle (honestRun d)).run ∅ >>= keyCont H d.parameter d.secret d.topSecret) :=
    fun d => evalDist_logged (honestRun d) fun (res : Digest × (TopIndex → Option (Randomness × Encoding)))
      cacheOfLog cache =>
      H ⟨res.1, d.parameter⟩ (Concrete.precomputedSecretKey d.parameter d.secret d.topSecret res.2 cacheOfLog) cache
  refine (EvalDistEq.bind_right _ hleft).trans ?_
  unfold Concrete.precomputedKeygen
  simp only [run_lift_sample_bind, run_lift_hash_bind, bind_assoc, simulateQ_pure, StateT.run_pure, pure_bind]
  have hright : ∀ (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
      (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness),
      ((simulateQ randomOracle (Concrete.honestKeygen parameter secret topSecret
          fun key _ => (pure (topBase key) : OracleComp HashSpec Randomness)).withQueryLog).run ∅ >>= fun r =>
        H ⟨r.1.1.1, parameter⟩ (Concrete.precomputedSecretKey parameter secret topSecret r.1.1.2
          (hashCacheOfLog r.1.2)) r.2) =ᵈ
      ((simulateQ randomOracle (Concrete.honestKeygen parameter secret topSecret
          fun key _ => (pure (topBase key) : OracleComp HashSpec Randomness))).run ∅ >>=
        keyCont H parameter secret topSecret) :=
    fun parameter secret topSecret topBase => evalDist_logged _
      fun (res : Digest × (TopIndex → Option (Randomness × Encoding))) cacheOfLog cache =>
      H ⟨res.1, parameter⟩ (Concrete.precomputedSecretKey parameter secret topSecret res.2 cacheOfLog) cache
  refine EvalDistEq.trans ?_ (evalDist_samplePublicParameter_bind _).symm
  unfold drawDerivations
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro param
  refine EvalDistEq.trans ?_ (evalDist_sampleSecret_bind _).symm
  apply EvalDistEq.bind_right
  intro bottom
  refine EvalDistEq.trans ?_ (evalDist_sampleTopSecret_bind _).symm
  apply EvalDistEq.bind_right
  intro top
  simp only [honestRun, Derivations.parameter, Derivations.topBase, secret_eq, topSecret_eq]
  refine (evalDist_drop_randomizers _).trans ((evalDist_topBase _ _ _ _).trans ?_)
  apply EvalDistEq.bind_right
  intro topBase
  exact (hright _ _ _ topBase).symm

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Deterministic/MemoErasure.lean
section

@[expose] public section

/-!
# Memoization erases known signing queries

`runSigning` answers a computation's requests with a hash computation `sign`. When a cache fixes the
result of `sign` at every request (`Resolves`), the memoized run is the plain run with only queries
that cache answers removed (`erases_memoize`), so `Erases.evalDist_run` gives both the same
distribution.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

open DeterministicSigning

variable {Request Answer : Type} [DecidableEq Request]

theorem erases_pure_of_resolves {α : Type} {known : QueryCache HashSpec}
    {computation : OracleComp HashSpec α} {value : α} (h : Resolves known computation value) :
    Erases known computation (pure value) := by
  induction h with
  | pure value => exact .pure value
  | query input answer hanswer next value _ ih => exact Erases.skip (known := known) input answer hanswer next _ ih

theorem keeps_bind_of_resolves {α β : Type} {known : QueryCache HashSpec}
    {computation : OracleComp HashSpec α} {value : α} (h : Resolves known computation value)
    (left right : α → OracleComp OracleWorld β)
    (htail : Erases (worldKnown known) (left value) (right value)) :
    Erases (worldKnown known) ((liftM computation : OracleComp OracleWorld α) >>= left)
      (liftM computation >>= right) := by
  induction h with
  | pure value => simpa only [liftM_pure, pure_bind] using htail
  | query input answer hanswer next value _ ih =>
      simp only [liftM_bind, bind_assoc]
      change Erases _ (liftM (OracleWorld.query (.inr input)) >>= _)
        (liftM (OracleWorld.query (.inr input)) >>= _)
      exact Erases.cached (known := worldKnown known) (Sum.inr input) answer hanswer _ _ (ih htail)

def runSigning {α : Type} (sign : Request → OracleComp HashSpec Answer)
    (computation : OracleComp (OracleWorld + (Request →ₒ Answer)) α) : OracleComp OracleWorld α :=
  simulateQ ((QueryImpl.ofLift OracleWorld (OracleComp OracleWorld)) +
    (fun request => (liftM (sign request) : OracleComp OracleWorld Answer))) computation

theorem erases_memoize {α : Type} (known : QueryCache HashSpec)
    (sign : Request → OracleComp HashSpec Answer) (replies : Request → Answer)
    (hknown : ∀ request, Resolves known (sign request) (replies request))
    (computation : OracleComp (OracleWorld + (Request →ₒ Answer)) α)
    (cache : QueryCache (Request →ₒ Answer))
    (hcache : ∀ request answer, cache request = some answer → answer = replies request) :
    Erases (worldKnown known) (runSigning sign computation)
      (runSigning sign (memoize computation cache)) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value => exact .pure value
  | query_bind input next ih =>
      cases input with
      | inl input =>
          rw [memoize_base]
          change Erases _ (liftM (OracleWorld.query input) >>= fun answer => runSigning sign (next answer))
            (liftM (OracleWorld.query input) >>= fun answer => runSigning sign (memoize (next answer) cache))
          exact .query input _ _ (fun answer => ih answer cache hcache)
      | inr input =>
          rw [memoize_request]
          cases hc : cache input with
          | some answer =>
              have ha := hcache input answer hc
              subst answer
              change Erases _ ((liftM (sign input) : OracleComp OracleWorld Answer) >>=
                fun answer => runSigning sign (next answer)) _
              exact (erases_pure_of_resolves (hknown input)).lift_hash.bind_known _ _
                (ih (replies input) cache hcache)
          | none =>
              change Erases _ ((liftM (sign input) : OracleComp OracleWorld Answer) >>=
                fun answer => runSigning sign (next answer))
                  (liftM (sign input) >>= fun answer => runSigning sign
                    (memoize (next answer) (cache.cacheQuery input answer)))
              apply keeps_bind_of_resolves (hknown input)
              apply ih
              intro request answer hanswer
              by_cases heq : request = input
              · subst request
                rw [QueryCache.cacheQuery_self] at hanswer
                exact (Option.some.inj hanswer).symm
              · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hanswer
                exact hcache request answer hanswer

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Deterministic/LoggedSigning.lean
section

@[expose] public section

/-!
# Signing with a request log

`loggedRun` answers a computation's signing requests with a signer, forwards its oracle-world
queries, and returns the log of requests and answers. Running `withRequestLog` with a
hash-computation signer (`runSigning`) is `loggedRun` (`runSigning_withRequestLog`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

open DeterministicSigning

variable {Request Answer : Type} [DecidableEq Request]

def loggedRun {α : Type} (sign : Request → OracleComp OracleWorld Answer)
    (computation : OracleComp (OracleWorld + (Request →ₒ Answer)) α) :
    OracleComp OracleWorld (α × QueryLog (Request →ₒ Answer)) :=
  (simulateQ ((fun input => liftM (liftM (OracleWorld.query input) : OracleComp OracleWorld _)) + QueryImpl.withLogging sign) computation).run

omit [DecidableEq Request] in
theorem runSigning_withRequestLog {α : Type} (sign : Request → OracleComp HashSpec Answer)
    (computation : OracleComp (OracleWorld + (Request →ₒ Answer)) α) :
    runSigning sign (withRequestLog computation) = loggedRun (fun request => liftM (sign request)) computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      cases input with
      | inl input =>
          simp only [withRequestLog_base, runSigning, simulateQ_bind, simulateQ_spec_query,
            QueryImpl.add_apply_inl, loggedRun, WriterT.run_bind, WriterT.run_liftM, bind_map_left]
          change ((liftM (OracleWorld.query input) : OracleComp OracleWorld _) >>= _) =
            ((liftM (OracleWorld.query input) : OracleComp OracleWorld _) >>= _)
          apply bind_congr
          intro answer
          simpa [loggedRun, runSigning] using ih answer
      | inr input =>
          simp only [withRequestLog_request, runSigning, simulateQ_bind, simulateQ_spec_query,
            QueryImpl.add_apply_inr, simulateQ_map, loggedRun, WriterT.run_bind,
            QueryImpl.run_withLogging_apply, bind_assoc, pure_bind]
          change (liftM (sign input) >>= _) = (liftM (sign input) >>= _)
          apply bind_congr
          intro answer
          simpa only [runSigning, loggedRun, List.singleton_append] using
            congrArg (fun computation : OracleComp OracleWorld (α × QueryLog (Request →ₒ Answer)) =>
              (fun result => (result.1, ⟨input, answer⟩ :: result.2)) <$> computation) (ih answer)

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Deterministic/Preparation.lean
section

@[expose] public section

/-!
# Preparing every signature in advance

`prepareSigning` runs a signer on every request of a finite type through the random oracle, after
which the cache resolves each request to the prepared answer (`resolves_prepareSigning`).
Presampling it and erasing the queries it fixes shows that memoization keeps the output distribution
of a signing run (`evalDist_runSigning_memoize`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

open DeterministicSigning

/-- Preparing finitely many deterministic computations fixes every result in the final cache. -/
theorem resolves_sequenceFin {α : Type} {n : Nat} (computations : Fin n → OracleComp HashSpec α)
    (before : QueryCache HashSpec) (result : (Fin n → α) × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ randomOracle (Concrete.sequenceFin computations)).run before)) :
    ∀ i, Resolves result.2 (computations i) (result.1 i) := by
  induction n generalizing before with
  | zero => intro i; exact i.elim0
  | succ n ih =>
      simp only [Concrete.sequenceFin, simulateQ_bind, StateT.run_bind,
        simulateQ_pure, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at h
      obtain ⟨head, hhead, tail, htail, rfl⟩ := h
      intro i
      cases i using Fin.cases with
      | zero =>
          exact (resolves_of_run (computations 0) before head hhead).mono
            (cache_le_of_run (Concrete.sequenceFin fun i => computations i.succ) head.2 tail htail)
      | succ i => exact ih (fun i => computations i.succ) head.2 tail htail i

variable {Request Answer : Type} [Fintype Request] [DecidableEq Request]

noncomputable def prepareSigning (sign : Request → OracleComp HashSpec Answer) :
    OracleComp HashSpec (Request → Answer) :=
  (fun values request => values (Fintype.equivFin Request request)) <$>
    Concrete.sequenceFin (fun i => sign ((Fintype.equivFin Request).symm i))

omit [DecidableEq Request] in
theorem resolves_prepareSigning (sign : Request → OracleComp HashSpec Answer)
    (before : QueryCache HashSpec) (result : (Request → Answer) × QueryCache HashSpec)
    (h : result ∈ support ((simulateQ randomOracle (prepareSigning sign)).run before)) :
    ∀ request, Resolves result.2 (sign request) (result.1 request) := by
  simp only [prepareSigning, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at h
  obtain ⟨raw, hraw, rfl⟩ := h
  intro request
  have h := resolves_sequenceFin (fun i => sign ((Fintype.equivFin Request).symm i)) before raw hraw
    (Fintype.equivFin Request request)
  simpa only [Equiv.symm_apply_apply] using h

/-- Memoization preserves the output distribution of any complete continuation. -/
theorem evalDist_runSigning_memoize {α : Type} (sign : Request → OracleComp HashSpec Answer)
    (computation : OracleComp (OracleWorld + (Request →ₒ Answer)) α) (cache : QueryCache HashSpec) :
    ((simulateQ romImpl (runSigning sign computation)).run' cache) =ᵈ ((simulateQ romImpl (runSigning sign (memoize computation ∅))).run' cache) := by
  let preparation : OracleComp OracleWorld (Request → Answer) := liftM (prepareSigning sign)
  refine (evalDist_presample_computation _ preparation cache).trans (EvalDistEq.trans ?_
    (evalDist_presample_computation (runSigning sign (memoize computation ∅)) preparation cache).symm)
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro prepared hprepared
  have hrun : simulateQ romImpl preparation = simulateQ randomOracle (prepareSigning sign) :=
    QueryImpl.simulateQ_add_liftM_right _ _ _
  rw [hrun] at hprepared
  have hknown := resolves_prepareSigning sign cache prepared hprepared
  have herases := erases_memoize prepared.2 sign prepared.1 hknown computation ∅
    (fun request answer h => by simp at h)
  rw [StateT.run'_eq, StateT.run'_eq]
  exact (herases.evalDist_run prepared.2 le_rfl).map _

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Deterministic/TranscriptReduction.lean
section

@[expose] public section

/-!
# Memoization keeps a win

`sourceGame` runs the adversary with its signing requests logged, then checks the forgery against
the log (`transcriptWin`). `transcriptReduction` runs two games at once: its first output is the
memoized source game (`fst_transcriptReduction`), its second the source game of `memoAdversary`
(`snd_transcriptReduction`), and a win of the first is a win of the second, the forwarded log being
a sublist of the full one (`transcriptReduction_win`). With the table signer, the source game is the
rest of the security game (`runSigning_sourceGame`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

open DeterministicSigning

noncomputable def memoAdversary (adversary : Adversary) : Adversary where
  main := fun publicKey => memoize (adversary.main publicKey) ∅

def transcriptWin (forgery : Forgery) (log : QueryLog SigningSpec) (verified : Bool) : Bool :=
  decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

theorem transcriptWin_mono (forgery : Forgery) (original forwarded : QueryLog SigningSpec)
    (h : forwarded.Sublist original) (verified : Bool) (hwin : transcriptWin forgery original verified = true) :
    transcriptWin forgery forwarded verified = true := by
  simp only [transcriptWin, Bool.and_eq_true, decide_eq_true_eq] at hwin ⊢
  refine ⟨⟨List.Nodup.sublist (h.map _) hwin.1.1, ?_⟩, hwin.2⟩
  rintro ⟨entry, hentry, heq⟩
  exact hwin.1.2 ⟨entry, h.subset hentry, heq⟩

noncomputable def finishGame (publicKey : PublicKey) (result : Forgery × QueryLog SigningSpec) :
    OracleComp OracleWorld Bool := do
  let verified ← liftM (Concrete.verify publicKey result.1.leafIndex result.1.message result.1.signature : OracleComp HashSpec Bool)
  return transcriptWin result.1 result.2 verified

noncomputable def sourceGame (publicKey : PublicKey) (adversary : Adversary) :
    OracleComp (OracleWorld + SigningSpec) Bool :=
  withRequestLog (adversary.main publicKey) >>= fun result => baseLift (finishGame publicKey result)

noncomputable def transcriptReduction (publicKey : PublicKey) (adversary : Adversary) :
    OracleComp (OracleWorld + SigningSpec) (Bool × Bool) := do
  let result ← withRequestLog (memoize (withRequestLog (adversary.main publicKey)) ∅)
  let verified ← baseLift (liftM
    (Concrete.verify publicKey result.1.1.leafIndex result.1.1.message result.1.1.signature : OracleComp HashSpec Bool) :
      OracleComp OracleWorld Bool)
  return (transcriptWin result.1.1 result.1.2 verified, transcriptWin result.1.1 result.2 verified)

theorem runSigning_sourceGame (randomizers : RandomizerOutputs) (secretKey : XmssSecurity.SecretKey)
    (publicKey : PublicKey) (adversary : Adversary) :
    runSigning (fun (request : SignRequest) => tableSign randomizers secretKey request.leafIndex request.message) (sourceGame publicKey adversary) =
      gameRest (tableScheme randomizers) adversary publicKey secretKey := by
  simp only [sourceGame, runSigning, simulateQ_bind, simulateQ_baseLift, simulateQ_ofLift_eq_self]
  rw [show simulateQ (QueryImpl.ofLift OracleWorld (OracleComp OracleWorld) +
      fun (request : SignRequest) => liftM (tableSign randomizers secretKey request.leafIndex request.message : OracleComp HashSpec (Option Signature)))
      (withRequestLog (adversary.main publicKey)) =
        loggedRun (fun (request : SignRequest) => liftM (tableSign randomizers secretKey request.leafIndex request.message : OracleComp HashSpec (Option Signature)))
          (adversary.main publicKey) from runSigning_withRequestLog _ _]
  unfold loggedRun gameRest finishGame transcriptWin
  rfl

theorem fst_transcriptReduction (publicKey : PublicKey) (adversary : Adversary) :
    Prod.fst <$> transcriptReduction publicKey adversary = memoize (sourceGame publicKey adversary) ∅ := by
  unfold transcriptReduction sourceGame
  rw [memoize_baseLift_bind]
  conv_rhs => rw [← fst_withRequestLog (memoize (withRequestLog (adversary.main publicKey)) ∅)]
  simp only [map_bind, bind_map_left, map_pure, finishGame, baseLift, simulateQ_bind, simulateQ_pure]

theorem snd_transcriptReduction (publicKey : PublicKey) (adversary : Adversary) :
    Prod.snd <$> transcriptReduction publicKey adversary = sourceGame publicKey (memoAdversary adversary) := by
  unfold transcriptReduction sourceGame memoAdversary
  rw [← withRequestLog_memoize_forget (adversary.main publicKey) ∅]
  simp only [map_bind, bind_map_left, map_pure, finishGame, baseLift, simulateQ_bind, simulateQ_pure]

theorem transcriptReduction_win (publicKey : PublicKey) (adversary : Adversary)
    (result : Bool × Bool) (hresult : result ∈ support (transcriptReduction publicKey adversary)) :
    result.1 = true → result.2 = true := by
  simp only [transcriptReduction, mem_support_bind_iff, mem_support_pure_iff] at hresult
  obtain ⟨logs, hlogs, verified, _, rfl⟩ := hresult
  exact transcriptWin_mono _ _ _ (memoize_log_sublist _ ∅ logs hlogs) verified

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Deterministic/MemoGame.lean
section

@[expose] public section

/-!
# Memoizing the adversary can only help it

`evaluateSource` runs a computation with a signer under the lazy random oracle from a given cache.
In the source game, the memoized adversary (`memoAdversary`) wins at least as often as the original
(`prob_sourceGame_le_memo`): memoizing the whole game keeps its distribution
(`evalDist_runSigning_memoize`), and a win against the full request log stays a win against the
forwarded one (`transcriptReduction_win`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

open DeterministicSigning

noncomputable def evaluateSource {α : Type} (sign : SignRequest → OracleComp HashSpec (Option Signature))
    (computation : OracleComp (OracleWorld + SigningSpec) α) (cache : QueryCache HashSpec) : ProbComp α :=
  (simulateQ romImpl (runSigning sign computation)).run' cache

theorem evaluateSource_map {α β : Type} (sign : SignRequest → OracleComp HashSpec (Option Signature))
    (computation : OracleComp (OracleWorld + SigningSpec) α) (cache : QueryCache HashSpec) (f : α → β) :
    evaluateSource sign (f <$> computation) cache = f <$> evaluateSource sign computation cache := by
  simp only [evaluateSource, runSigning, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

theorem evaluateSource_support {α : Type} (sign : SignRequest → OracleComp HashSpec (Option Signature))
    (computation : OracleComp (OracleWorld + SigningSpec) α) (cache : QueryCache HashSpec) :
    support (evaluateSource sign computation cache) ⊆ support computation := by
  unfold evaluateSource runSigning
  rw [← QueryImpl.simulateQ_compose]
  exact support_simulateQ_run'_subset _ _ _

theorem prob_sourceGame_le_memo (sign : SignRequest → OracleComp HashSpec (Option Signature))
    (publicKey : PublicKey) (adversary : Adversary) (cache : QueryCache HashSpec) :
    Pr{let x ← evaluateSource sign (sourceGame publicKey adversary) cache}[x = true] ≤
      Pr{let x ← evaluateSource sign (sourceGame publicKey (memoAdversary adversary)) cache}[x = true] := by
  unfold evaluateSource
  refine le_of_eq_of_le ((evalDist_runSigning_memoize sign (sourceGame publicKey adversary)
    cache).prEvent_eq (· = true)) ?_
  change Pr{let x ← evaluateSource sign (memoize (sourceGame publicKey adversary) ∅) cache}[x = true] ≤
    Pr{let x ← evaluateSource sign (sourceGame publicKey (memoAdversary adversary)) cache}[x = true]
  rw [← fst_transcriptReduction, ← snd_transcriptReduction, evaluateSource_map, evaluateSource_map]
  simp only [prEvent_map]

  apply prEvent_mono_of_support
  intro result hresult hwin
  exact transcriptReduction_win publicKey adversary result (evaluateSource_support sign _ cache hresult) hwin

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Deterministic/ReferenceSource.lean
section

@[expose] public section

/-!
# The source game with the reference signer

`runWorldSigning` answers signing requests with an oracle-world computation. With
`Concrete.precomputedCappedSign` as the signer, the source game is the rest of the security game
after key generation (`runWorldSigning_sourceGame`), and simulating such a run with a handler
simulates the computation with the handler and the simulated signer (`simulateQ_runWorldSigning`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

open DeterministicSigning

def runWorldSigning {α : Type} (sign : SignRequest → OracleComp OracleWorld (Option Signature))
    (computation : OracleComp (OracleWorld + SigningSpec) α) : OracleComp OracleWorld α :=
  simulateQ (QueryImpl.ofLift OracleWorld (OracleComp OracleWorld) + sign) computation

theorem runWorldSigning_withRequestLog {α : Type} (sign : SignRequest → OracleComp OracleWorld (Option Signature))
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    runWorldSigning sign (withRequestLog computation) = loggedRun sign computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      cases input with
      | inl input =>
          simp only [withRequestLog_base, runWorldSigning, simulateQ_bind, simulateQ_spec_query,
            QueryImpl.add_apply_inl, loggedRun, WriterT.run_bind, WriterT.run_liftM, bind_map_left]
          change ((liftM (OracleWorld.query input) : OracleComp OracleWorld _) >>= _) =
            ((liftM (OracleWorld.query input) : OracleComp OracleWorld _) >>= _)
          apply bind_congr
          intro answer
          simpa [loggedRun, runWorldSigning] using ih answer
      | inr input =>
          simp only [withRequestLog_request, runWorldSigning, simulateQ_bind, simulateQ_spec_query,
            QueryImpl.add_apply_inr, simulateQ_map, loggedRun, WriterT.run_bind,
            QueryImpl.run_withLogging_apply, bind_assoc, pure_bind]
          apply bind_congr
          intro answer
          simpa only [runWorldSigning, loggedRun, List.singleton_append] using
            congrArg (fun computation : OracleComp OracleWorld (α × QueryLog SigningSpec) =>
              (fun result => (result.1, ⟨input, answer⟩ :: result.2)) <$> computation) (ih answer)

theorem runWorldSigning_sourceGame (secretKey : XmssSecurity.SecretKey)
    (publicKey : PublicKey) (adversary : Adversary) :
    runWorldSigning (fun (request : SignRequest) => Concrete.precomputedCappedSign secretKey request.leafIndex request.message) (sourceGame publicKey adversary) =
      gameRest Concrete.scheme adversary publicKey secretKey := by
  unfold sourceGame
  rw [runWorldSigning, simulateQ_bind]
  change (runWorldSigning (fun (request : SignRequest) => Concrete.precomputedCappedSign secretKey request.leafIndex request.message) (withRequestLog (adversary.main publicKey)) >>=
    fun result => runWorldSigning (fun (request : SignRequest) => Concrete.precomputedCappedSign secretKey request.leafIndex request.message) (baseLift (finishGame publicKey result))) = _
  rw [runWorldSigning_withRequestLog]
  have hlift (result) : runWorldSigning (fun (request : SignRequest) => Concrete.precomputedCappedSign secretKey request.leafIndex request.message) (baseLift (finishGame publicKey result)) =
      finishGame publicKey result := by
    rw [runWorldSigning, simulateQ_baseLift, simulateQ_ofLift_eq_self]
  simp_rw [hlift]
  unfold loggedRun gameRest finishGame transcriptWin
  rfl

theorem simulateQ_runWorldSigning {α State : Type}
    (handler : QueryImpl OracleWorld (StateT State ProbComp))
    (sign : SignRequest → OracleComp OracleWorld (Option Signature))
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    simulateQ handler (runWorldSigning sign computation) =
      simulateQ (handler + fun message => simulateQ handler (sign message)) computation := by
  rw [runWorldSigning, ← QueryImpl.simulateQ_compose]
  apply congrArg (fun implementation => simulateQ implementation computation)
  funext input
  cases input with
  | inl input =>
      change simulateQ handler (liftM (OracleWorld.query input) : OracleComp OracleWorld _) = handler input
      exact simulateQ_spec_query handler input
  | inr input => rfl

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Deterministic/RequestSampling.lean
section

@[expose] public section

/-!
# The table signer is the reference signer on fresh requests

`tableSign` reads its randomizer base from a table of derivation answers, one entry per request
(`tableSign_own`). On a computation whose signing requests are fresh, a uniform table makes it
the reference signer `Concrete.precomputedCappedSign`, which samples its base afresh at each request
(`evalDist_tableRequests`, through `FreshRequests.evalDist_tableRun` and `evalDist_tableSign`). The
memoized adversary's source game has fresh requests (`freshRequests_sourceGame_memo`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

open DeterministicSigning

noncomputable local instance : SampleableType RandomizerOutputs := randomizerOutputsSampleableType

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- A request reads only its own entry of the table. -/
theorem tableSign_own (randomizers : RandomizerOutputs) (secretKey : XmssSecurity.SecretKey) (message : SignRequest) :
    (tableSign randomizers secretKey message.leafIndex message.message : m (Option Signature)) =
      tableSign (fun _ => randomizers message) secretKey message.leafIndex message.message := rfl

attribute [local irreducible] tableSign

variable {State : Type}

noncomputable def requestKernel (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : XmssSecurity.SecretKey) (message : SignRequest) (tape : HashOutput) :
    StateT State ProbComp (Option Signature) :=
  simulateQ (worldHandler hash) (liftM (tableSign (fun _ => tape) secretKey message.leafIndex message.message :
    OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld (Option Signature))

theorem simulateQ_runSigning {α : Type} (handler : QueryImpl OracleWorld (StateT State ProbComp))
    (sign : SignRequest → OracleComp HashSpec (Option Signature))
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    simulateQ handler (runSigning sign computation) =
      simulateQ (handler + fun (message : SignRequest) => simulateQ handler (liftM (sign message) : OracleComp OracleWorld _)) computation := by
  rw [runSigning, ← QueryImpl.simulateQ_compose]
  apply congrArg (fun implementation => simulateQ implementation computation)
  funext input
  cases input with
  | inl input =>
      change simulateQ handler (liftM (OracleWorld.query input) : OracleComp OracleWorld _) = handler input
      exact simulateQ_spec_query handler input
  | inr input => rfl

theorem tableRun_lift_requests {α Tape : Type}
    (handler : QueryImpl OracleWorld (StateT State ProbComp))
    (kernel : SignRequest → Tape → OracleComp HashSpec (Option Signature))
    (sign : SignRequest → OracleComp HashSpec (Option Signature))
    (tapes : SignRequest → Tape)
    (hsign : ∀ message, kernel message (tapes message) = sign message)
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    tableRun handler (fun (message : SignRequest) tape => simulateQ handler
      (liftM (kernel message tape) : OracleComp OracleWorld (Option Signature))) tapes computation =
      simulateQ handler (runSigning sign computation) := by
  rw [simulateQ_runSigning]
  unfold tableRun
  apply congrArg (fun implementation => simulateQ implementation computation)
  funext input
  cases input with
  | inl input => rfl
  | inr message =>
      exact congrArg (fun signing : OracleComp HashSpec (Option Signature) =>
        simulateQ handler (liftM signing : OracleComp OracleWorld (Option Signature))) (hsign message)

theorem tableRun_requests {α : Type} (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : XmssSecurity.SecretKey) (tapes : RandomizerOutputs)
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    tableRun (worldHandler hash) (requestKernel hash secretKey) tapes computation =
      simulateQ (worldHandler hash) (runSigning (fun (message : SignRequest) => tableSign tapes secretKey message.leafIndex message.message) computation) :=
  tableRun_lift_requests (worldHandler hash)
    (fun (message : SignRequest) tape => tableSign (fun _ => tape) secretKey message.leafIndex message.message)
    (fun (message : SignRequest) => tableSign tapes secretKey message.leafIndex message.message) tapes
    (fun (message : SignRequest) => (tableSign_own (m := OracleComp HashSpec) tapes secretKey message).symm)
    computation

theorem evalDist_freshRun_of_kernel {α Tape : Type} [SampleableType Tape]
    (handler : QueryImpl OracleWorld (StateT State ProbComp))
    (kernel : SignRequest → Tape → StateT State ProbComp (Option Signature))
    (sign : SignRequest → StateT State ProbComp (Option Signature))
    (hkernel : ∀ message state, (do
      let tape ← ($ᵗ Tape : ProbComp Tape)
      (kernel message tape).run state) =ᵈ ((sign message).run state))
    (computation : OracleComp (OracleWorld + SigningSpec) α) (state : State) :
    ((freshRun handler kernel computation).run state) =ᵈ ((simulateQ (handler + sign) computation).run state) := by
  unfold freshRun
  apply evalDistEq_simulateQ_run
  intro input state
  cases input with
  | inl input => rfl
  | inr message =>
      change (((do
        let tape ← liftM ($ᵗ Tape : ProbComp Tape)
        kernel message tape) : StateT State ProbComp (Option Signature)).run state) =ᵈ _
      simp only [StateT.run_bind, StateT.run_liftM, bind_assoc, pure_bind]
      exact hkernel message state

theorem evalDist_freshRequests {α : Type} (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : XmssSecurity.SecretKey) (computation : OracleComp (OracleWorld + SigningSpec) α) (state : State) :
    ((freshRun (worldHandler hash) (requestKernel hash secretKey) computation).run state) =ᵈ ((simulateQ ((worldHandler hash) + fun (message : SignRequest) => simulateQ (worldHandler hash)
        (Concrete.precomputedCappedSign secretKey message.leafIndex message.message)) computation).run state) :=
  evalDist_freshRun_of_kernel (worldHandler hash) (requestKernel hash secretKey)
    (fun (message : SignRequest) => simulateQ (worldHandler hash)
      (Concrete.precomputedCappedSign secretKey message.leafIndex message.message))
    (fun message state => evalDist_tableSign hash secretKey message.leafIndex message.message state)
    computation state

theorem evalDist_tableRequests {α : Type} {used : Set SignRequest}
    (hash : QueryImpl HashSpec (StateT State ProbComp)) (secretKey : XmssSecurity.SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α) (hfresh : FreshRequests used computation) (state : State) :
    (do
      let randomizers ← sampleRandomizerOutputs
      (simulateQ (worldHandler hash) (runSigning (fun (message : SignRequest) => tableSign randomizers secretKey message.leafIndex message.message) computation)).run state) =ᵈ
      ((simulateQ ((worldHandler hash) + fun (message : SignRequest) => simulateQ (worldHandler hash)
        (Concrete.precomputedCappedSign secretKey message.leafIndex message.message)) computation).run state) := by
  simp_rw [← tableRun_requests]
  exact (hfresh.evalDist_tableRun (worldHandler hash) (requestKernel hash secretKey) state).trans
    (evalDist_freshRequests hash secretKey computation state)

theorem freshRequests_sourceGame_memo (publicKey : PublicKey) (adversary : Adversary) :
    FreshRequests ∅ (sourceGame publicKey (memoAdversary adversary)) := by
  have h : FreshRequests ∅ (memoize (adversary.main publicKey) ∅) := by
    simpa only [QueryCache.empty_apply, ne_eq, not_true_eq_false, Set.ofPred_false] using
      freshRequests_memoize (adversary.main publicKey) ∅
  unfold sourceGame memoAdversary
  apply h.withRequestLog.bind
  intro result used
  rw [← bind_pure (baseLift (finishGame publicKey result))]
  exact freshRequests_base_bind used (finishGame publicKey result) _ (fun value => .pure value)

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Bridge/Real.lean
section

@[expose] public section

/-!
# The real scheme's honest computations

With every derivation programmed, a real tree node is the model's node with the derivation queries
erased. The real key generation makes exactly `K = 13,434,881` hash calls: the seed hash, then
`K - 1` from the scheme's seed `S`.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

/-- The hash calls of the real key generation: the seed hash, the parameter and the top tree. -/
def keygenQueries : Nat := 2 + 2 ^ 16 * (29 + 174 + 1) + 2 ^ 16 - 1

theorem keygenQueries_eq : keygenQueries = 13434881 := by decide

/-- The real key generation from the scheme's seed `S`, after the seed hash. -/
def realKeygen (seed : MasterSeed) : OracleComp HashSpec (HashSig.PublicKey × LeanXmss.SchemeSeedKey) :=
  (do
    let parameter ← LeanXmss.deriveKey 0 .parameter seed
    let root ← LeanXmss.KeyGenerationAndSigning.treeNodeWithHash parameter LeanXmss.topLayer seed LeanXmss.layerHeight 0
    return (⟨root, parameter⟩, ⟨seed, parameter⟩) : OracleComp LeanXmss.HashSpec _)

theorem keygenFromSeed_eq (keySeed : MasterSeed) :
    LeanXmss.KeyGenerationAndSigning.keygenFromSeedWithHash keySeed =
      (LeanXmss.schemeSeed keySeed : OracleComp LeanXmss.HashSpec MasterSeed) >>= realKeygen := rfl

/-! ## Counts -/

theorem queryCount_oracleHash (x : HashInput) :
    QueryCount (Concrete.oracleHash x : OracleComp HashSpec HashOutput) 1 := by
  change QueryCount (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput) 1
  rw [← bind_pure (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput)]
  exact .query x _ 0 fun a => .pure a

theorem queryCount_realHash (parameter : PublicParameter) (domain : LeanXmss.HashDomain)
    (payload : HashInput) :
    QueryCount (LeanXmss.Verification.tweakableHashWithHash parameter domain payload :
      OracleComp LeanXmss.HashSpec HashSig.Digest) 1 := by
  unfold LeanXmss.Verification.tweakableHashWithHash LeanXmss.Verification.thWithHash
  have h := (queryCount_oracleHash (LeanXmss.tweakableHashInput parameter domain payload)).bind
    (f := fun output => (pure (HashSig.truncateHash output) : OracleComp HashSpec HashSig.Digest))
    fun _ => QueryCount.pure _
  exact h

theorem queryCount_realChainWalk (parameter : PublicParameter) (lay : LeanXmss.Layer)
    (key : LeanXmss.KeyIndex) (chain : ChainIndex) (start steps : Nat)
    (hsteps : start + steps ≤ chainLength - 1) (value : Digest) :
    QueryCount (LeanXmss.Verification.chainWalkWithHash parameter lay key chain start steps value :
      OracleComp LeanXmss.HashSpec HashSig.Digest) steps := by
  induction steps with
  | zero => exact .pure _
  | succ steps ih =>
      rw [LeanXmss.Verification.chainWalkWithHash]
      refine (ih (by omega)).bind fun previous => ?_
      rw [dite_eq_left (show start + steps < HashSig.chainLength - 1 by
        simp only [chainLength, winternitzBits, HashSig.chainLength, HashSig.winternitzBits] at hsteps ⊢
        omega)]
      exact queryCount_realHash _ _ _

theorem queryCount_otsSecrets (parameter : PublicParameter) (lay : LeanXmss.Layer)
    (key : LeanXmss.KeyIndex) (seed : MasterSeed) :
    QueryCount (LeanXmss.KeyGenerationAndSigning.otsSecretsWithHash parameter lay key seed :
      OracleComp LeanXmss.HashSpec (LeanXmss.ChainIndex → HashSig.Digest)) 29 := by
  unfold LeanXmss.KeyGenerationAndSigning.otsSecretsWithHash
  rw [sequenceFin_eq]
  have h := (QueryCount.sequenceFin (n := 1) fun pair : ChainPair =>
    queryCount_oracleHash (LeanXmss.keygenHashInput parameter (.oneTimeChainPair lay key pair)
        seed)).bind
      (f := fun outputs => (pure fun chainIdx : LeanXmss.ChainIndex =>
        LeanXmss.hashHalfForChain chainIdx.val (outputs (LeanXmss.chainPair chainIdx)) :
          OracleComp HashSpec (LeanXmss.ChainIndex → HashSig.Digest))) fun _ => QueryCount.pure _
  exact h

/-- The hash calls of a real node at `level`, its subtree's one-time keys included. -/
def nodeQueries (level : Nat) : Nat := 2 ^ level * (29 + 174 + 1) + 2 ^ level - 1

theorem queryCount_realTreeNode (parameter : PublicParameter) (lay : LeanXmss.Layer) (seed : MasterSeed)
    (level node : Nat) :
    QueryCount (LeanXmss.KeyGenerationAndSigning.treeNodeWithHash parameter lay seed level node :
      OracleComp LeanXmss.HashSpec HashSig.Digest) (nodeQueries level) := by
  induction level generalizing node with
  | zero =>
      rw [LeanXmss.KeyGenerationAndSigning.treeNodeWithHash]
      unfold LeanXmss.KeyGenerationAndSigning.oneTimePublicKeyWithHash
          LeanXmss.Verification.leafHashWithHash
      simp only [sequenceFin_eq, bind_assoc]
      rw [show nodeQueries 0 = 29 + (numChains * 3 + 1) by decide]
      refine (queryCount_otsSecrets parameter lay _ seed).bind fun secrets => ?_
      refine (QueryCount.sequenceFin fun chain => queryCount_realChainWalk parameter lay _ chain 0
        (HashSig.chainLength - 1) (by decide) (secrets chain)).bind fun endpoints => ?_
      exact queryCount_realHash _ _ _
  | succ level ih =>
      rw [LeanXmss.KeyGenerationAndSigning.treeNodeWithHash]
      have hcount : nodeQueries (level + 1) = nodeQueries level + (nodeQueries level + 1) := by
        simp only [nodeQueries, pow_succ]
        have : 1 ≤ 2 ^ level := Nat.one_le_two_pow
        omega
      rw [hcount]
      exact (ih (2 * node)).bind fun _ => (ih (2 * node + 1)).bind fun _ => queryCount_realHash _ _ _

theorem queryCount_realKeygen (seed : MasterSeed) :
    QueryCount (realKeygen seed) (keygenQueries - 1) := by
  unfold realKeygen LeanXmss.deriveKey LeanXmss.Verification.thWithHash
  rw [bind_assoc, show keygenQueries - 1 = 1 + (0 + (nodeQueries LeanXmss.layerHeight + 0)) by decide]
  refine (queryCount_oracleHash _).bind fun output => (QueryCount.pure _).bind fun parameter => ?_
  exact (queryCount_realTreeNode _ _ _ _ _).bind fun _ => .pure _

/-! ## Erasing the derivations -/

theorem otsSecrets_bottom (seed : MasterSeed) (d : Derivations) (index : LeafIndex) :
    Resolves (progCache seed d) (LeanXmss.KeyGenerationAndSigning.otsSecretsWithHash d.parameter LeanXmss.bottomLayer index seed :
      OracleComp LeanXmss.HashSpec (LeanXmss.ChainIndex → HashSig.Digest)) (d.secret index) := by
  unfold LeanXmss.KeyGenerationAndSigning.otsSecretsWithHash
  rw [sequenceFin_eq]
  refine (Resolves.sequenceFin (v := fun pair => d.bottom (index, pair)) fun pair => ?_).bind (.pure _)
  have h := progCache_bottom seed d (index, pair)
  change Resolves _ (liftM (HashSpec.query (bottomInput d.parameter seed (index, pair))) :
    OracleComp HashSpec HashOutput) _
  rw [← bind_pure (liftM (HashSpec.query _) : OracleComp HashSpec HashOutput)]
  exact .query _ _ h _ _ (.pure _)

theorem otsSecrets_top (seed : MasterSeed) (d : Derivations) (key : TopIndex) :
    Resolves (progCache seed d) (LeanXmss.KeyGenerationAndSigning.otsSecretsWithHash d.parameter LeanXmss.topLayer (topKey key) seed :
      OracleComp LeanXmss.HashSpec (LeanXmss.ChainIndex → HashSig.Digest)) (d.topSecret key) := by
  unfold LeanXmss.KeyGenerationAndSigning.otsSecretsWithHash
  rw [sequenceFin_eq]
  refine (Resolves.sequenceFin (v := fun pair => d.top (key, pair)) fun pair => ?_).bind (.pure _)
  have h := progCache_top seed d (key, pair)
  change Resolves _ (liftM (HashSpec.query (topInput d.parameter seed (key, pair))) :
    OracleComp HashSpec HashOutput) _
  rw [← bind_pure (liftM (HashSpec.query _) : OracleComp HashSpec HashOutput)]
  exact .query _ _ h _ _ (.pure _)

theorem leafKey_bottom (j : Nat) :
    (⟨j % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩ : LeanXmss.KeyIndex) = Concrete.merkleNodeOfNat j := by
  apply Fin.ext
  simp [Concrete.merkleNodeOfNat, LeanXmss.lifetime, lifetime, LeanXmss.layerCount, LeanXmss.layerHeight,
    treeHeight]

theorem leafKey_top (j : Nat) (hj : j < 2 ^ 16) :
    (⟨j % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩ : LeanXmss.KeyIndex) =
      topKey (Concrete.topNodeOfNat j) := by
  apply Fin.ext
  simp only [topKey, Concrete.topNodeOfNat, LeanXmss.lifetime, LeanXmss.layerCount, LeanXmss.layerHeight,
    topLifetime, treeHeight]
  omega

/-- A real bottom node is the model's with its derivations erased. -/
theorem erases_treeNode_bottom (seed : MasterSeed) (d : Derivations) (level : Nat) (hlevel : level ≤ 16)
    (j : Nat) (hj : j < 2 ^ (32 - level)) :
    Erases (progCache seed d) (LeanXmss.KeyGenerationAndSigning.treeNodeWithHash d.parameter LeanXmss.bottomLayer seed level j :
        OracleComp LeanXmss.HashSpec HashSig.Digest)
      (Concrete.treeNode d.parameter d.secret level (Concrete.merkleNodeOfNat j)) := by
  induction level generalizing j with
  | zero =>
      rw [LeanXmss.KeyGenerationAndSigning.treeNode_eq_zero, Concrete.treeNode_zero_eq,
          leafKey_bottom j]
      unfold LeanXmss.KeyGenerationAndSigning.oneTimePublicKeyWithHash Concrete.leafAt
          Concrete.oneTimePublicKey
      rw [bind_assoc]
      apply (erases_pure_of_resolves (otsSecrets_bottom seed d _)).bind_known
      simp only [sequenceFin_eq, chainWalk_bottom, leafHash_bottom]
      exact .refl _ _
  | succ level ih =>
      rw [LeanXmss.KeyGenerationAndSigning.treeNode_eq_succ, Concrete.treeNode_succ_eq]
      simp only [dite_eq_left (show level < treeHeight by simp only [treeHeight]; omega)]
      have hj2 : 2 * j + 1 < 2 ^ (32 - level) := by
        rw [show 32 - level = 32 - (level + 1) + 1 by omega, pow_succ]
        omega
      have hjlt : j < 4294967296 := by
        have := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (show 32 - (level + 1) ≤ 32 by omega))
        simpa using this
      have hleft : Concrete.childNode (Concrete.merkleNodeOfNat j) false = Concrete.merkleNodeOfNat (2 * j) := by
        apply Fin.ext
        simp [Concrete.childNode, Concrete.merkleNodeOfNat, lifetime, treeHeight, Nat.mod_eq_of_lt hjlt]
      have hright : Concrete.childNode (Concrete.merkleNodeOfNat j) true =
          Concrete.merkleNodeOfNat (2 * j + 1) := by
        apply Fin.ext
        simp [Concrete.childNode, Concrete.merkleNodeOfNat, lifetime, treeHeight, Nat.mod_eq_of_lt hjlt]
      rw [hleft, hright]
      refine (ih (by omega) (2 * j) (by omega)).bind _ _ fun left =>
        (ih (by omega) (2 * j + 1) hj2).bind _ _ fun right => ?_
      have hnode := nodeHash_bottom d.parameter ⟨level, by simp only [treeHeight]; omega⟩
        (Concrete.merkleNodeOfNat j) left right
      have hval : (Concrete.merkleNodeOfNat j).val = j := by
        simp [Concrete.merkleNodeOfNat, lifetime, treeHeight, Nat.mod_eq_of_lt hjlt]
      rw [hval] at hnode
      rw [← hnode]
      exact .refl _ _

/-- A real top node is the model's with its derivations erased. -/
theorem erases_treeNode_top (seed : MasterSeed) (d : Derivations) (level : Nat) (hlevel : level ≤ 16)
    (j : Nat) (hj : j < 2 ^ (16 - level)) :
    Erases (progCache seed d) (LeanXmss.KeyGenerationAndSigning.treeNodeWithHash d.parameter LeanXmss.topLayer seed level j :
        OracleComp LeanXmss.HashSpec HashSig.Digest)
      (Concrete.topTreeNode d.parameter d.topSecret level (Concrete.topNodeOfNat j)) := by
  induction level generalizing j with
  | zero =>
      rw [LeanXmss.KeyGenerationAndSigning.treeNode_eq_zero, Concrete.topTreeNode, leafKey_top j
          (by simpa using hj)]
      unfold LeanXmss.KeyGenerationAndSigning.oneTimePublicKeyWithHash Concrete.topLeafAt Concrete.topOneTimePublicKey
      rw [bind_assoc]
      apply (erases_pure_of_resolves (otsSecrets_top seed d _)).bind_known
      simp only [sequenceFin_eq, chainWalk_top, leafHash_top]
      exact .refl _ _
  | succ level ih =>
      rw [LeanXmss.KeyGenerationAndSigning.treeNode_eq_succ, Concrete.topTreeNode]
      simp only [dite_eq_left (show level < treeHeight by simp only [treeHeight]; omega)]
      have hj2 : 2 * j + 1 < 2 ^ (16 - level) := by
        rw [show 16 - level = 16 - (level + 1) + 1 by omega, pow_succ]
        omega
      have hjlt : j < 65536 := by
        have := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (show 16 - (level + 1) ≤ 16 by omega))
        simpa using this
      have hleft : Concrete.topChildNode (Concrete.topNodeOfNat j) false = Concrete.topNodeOfNat (2 * j) := by
        apply Fin.ext
        simp [Concrete.topChildNode, Concrete.topNodeOfNat, topLifetime, treeHeight, Nat.mod_eq_of_lt hjlt]
      have hright : Concrete.topChildNode (Concrete.topNodeOfNat j) true =
          Concrete.topNodeOfNat (2 * j + 1) := by
        apply Fin.ext
        simp [Concrete.topChildNode, Concrete.topNodeOfNat, topLifetime, treeHeight, Nat.mod_eq_of_lt hjlt]
      rw [hleft, hright]
      refine (ih (by omega) (2 * j) (by omega)).bind _ _ fun left =>
        (ih (by omega) (2 * j + 1) hj2).bind _ _ fun right => ?_
      have hnode := nodeHash_top d.parameter ⟨level, by simp only [treeHeight]; omega⟩
        (Concrete.topNodeOfNat j) left right
      have hval : (Concrete.topNodeOfNat j).val = j := by
        simp [Concrete.topNodeOfNat, topLifetime, treeHeight, Nat.mod_eq_of_lt hjlt]
      rw [hval] at hnode
      rw [← hnode]
      exact .refl _ _

/-! ## Under the prepared cache -/

namespace Prepared

variable {seed : MasterSeed} {d : Derivations}
  {result : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

theorem realBottomNode (h : Prepared seed d result cache) (level : Nat) (hlevel : level ≤ 16) (j : Nat)
    (hj : j < 2 ^ (32 - level)) :
    Resolves cache (LeanXmss.KeyGenerationAndSigning.treeNodeWithHash d.parameter
        LeanXmss.bottomLayer seed level j :
        OracleComp LeanXmss.HashSpec HashSig.Digest)
      ((modelSecretKey d result).treeValue ⟨level, by simp [treeHeight]; omega⟩ (Concrete.merkleNodeOfNat j)) :=
  (erases_treeNode_bottom seed d level hlevel j hj).resolves h.prog_le (h.tree level hlevel j hj)

theorem realTopNode (h : Prepared seed d result cache) (level : Nat) (hlevel : level ≤ 16) (j : Nat)
    (hj : j < 2 ^ (16 - level)) :
    Resolves cache (LeanXmss.KeyGenerationAndSigning.treeNodeWithHash d.parameter LeanXmss.topLayer
        seed level j :
        OracleComp LeanXmss.HashSpec HashSig.Digest)
      ((modelSecretKey d result).topTreeValue ⟨level, by simp [treeHeight]; omega⟩ (Concrete.topNodeOfNat j)) :=
  (erases_treeNode_top seed d level hlevel j hj).resolves h.prog_le (h.topTree level hlevel j hj)

/-- The real key generation from `S` resolves to the model's public key. -/
theorem realKeygen (h : Prepared seed d result cache) :
    Resolves cache (Bridge.realKeygen seed)
      ((⟨result.1.1, d.parameter⟩ : HashSig.PublicKey), (⟨seed, d.parameter⟩ : LeanXmss.SchemeSeedKey)) := by
  unfold Bridge.realKeygen LeanXmss.deriveKey LeanXmss.Verification.thWithHash
  rw [bind_assoc]
  have hparam : cache (paramInput seed) = some d.param := h.prog_le (progCache_param seed d)
  change Resolves cache (liftM (HashSpec.query (paramInput seed)) >>= _) _
  refine .query _ _ hparam _ _ ?_
  rw [pure_bind]
  have hroot := h.realTopNode 16 le_rfl 0 (by decide)
  have hnode : Concrete.topNodeOfNat 0 = Concrete.rootNode := rfl
  rw [hnode, h.rootValue] at hroot
  exact hroot.bind (.pure _)

end Prepared

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Bridge/Reference.lean
section

@[expose] public section

/-!
# From the table signer to the model's signer

For a fixed key and cache: memoizing the adversary's repeated requests can only help it, and then
every request is fresh, so a uniform table of randomizer bases is a fresh uniform base per request,
the model's signer. The budget transfers the same way.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Seeded

open DeterministicSigning

theorem worldHandler_randomOracle : worldHandler randomOracle = romImpl := rfl

theorem prob_table_le_memo (adversary : Adversary) (randomizers : RandomizerOutputs)
    (publicKey : PublicKey) (secretKey : XmssSecurity.SecretKey) (cache : QueryCache HashSpec) :
    Pr{let x ← (simulateQ romImpl (gameRest (tableScheme randomizers) adversary publicKey secretKey)).run' cache}[x = true] ≤
      Pr{let x ← ((simulateQ romImpl
        (gameRest (tableScheme randomizers) (memoAdversary adversary) publicKey secretKey)).run' cache)}[x = true] := by
  rw [← runSigning_sourceGame, ← runSigning_sourceGame]
  exact prob_sourceGame_le_memo _ _ _ _

variable {State : Type}

/-- A uniform table of randomizer bases is the model's signer, once requests are memoized. -/
theorem evalDist_table_memo_run (hash : QueryImpl HashSpec (StateT State ProbComp)) (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : XmssSecurity.SecretKey) (state : State) :
    (do
      let randomizers ← sampleRandomizerOutputs
      (simulateQ (worldHandler hash)
        (gameRest (tableScheme randomizers) (memoAdversary adversary) publicKey secretKey)).run state) =ᵈ
      ((simulateQ (worldHandler hash)
        (gameRest Concrete.scheme (memoAdversary adversary) publicKey secretKey)).run state) := by
  have hleft (randomizers : RandomizerOutputs) := runSigning_sourceGame randomizers secretKey publicKey
    (memoAdversary adversary)
  simp_rw [← hleft]
  rw [← runWorldSigning_sourceGame, simulateQ_runWorldSigning]
  exact evalDist_tableRequests hash secretKey (sourceGame publicKey (memoAdversary adversary))
    (freshRequests_sourceGame_memo _ _) state

theorem evalDist_table_memo (adversary : Adversary) (publicKey : PublicKey)
    (secretKey : XmssSecurity.SecretKey) (cache : QueryCache HashSpec) :
    (do
      let randomizers ← sampleRandomizerOutputs
      (simulateQ romImpl
        (gameRest (tableScheme randomizers) (memoAdversary adversary) publicKey secretKey)).run' cache) =ᵈ
      ((simulateQ romImpl (gameRest Concrete.scheme (memoAdversary adversary) publicKey secretKey)).run' cache) := by
  have h := evalDist_table_memo_run randomOracle adversary publicKey secretKey cache
  rw [worldHandler_randomOracle] at h
  have heq := h.map Prod.fst
  simpa only [StateT.run'_eq, map_bind] using heq

end XmssSecurity.Seeded
end

end

-- XmssSecurity/Proof/Bridge/Signer.lean
section

@[expose] public section

/-!
# The real signer

Under the prepared cache the real signer is the model's table signer: it derives the same randomizer
base, makes the same trials, and everything it recomputes after a codeword (the chains, the paths,
the bottom root and the whole top signature) is cached, so it erases to the stored values.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

theorem xor_one_lt {n k : Nat} (hn : n < 2 ^ k) (hk : 1 ≤ k) : Nat.xor n 1 < 2 ^ k :=
  Nat.xor_lt_two_pow hn (Nat.one_lt_two_pow (by omega))

namespace Prepared

variable {seed : MasterSeed} {d : Derivations}
  {result : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

theorem realTopSignFrom (h : Prepared seed d result cache) (key : TopIndex) (base : Randomness)
    (attempts trial : Nat) (res : Option (Randomness × Encoding))
    (hmodel : Resolves cache (Concrete.topSignFrom d.parameter key (h.root key) base attempts trial) res) :
    Resolves cache (LeanXmss.KeyGenerationAndSigning.otsSignFromWithHash d.parameter LeanXmss.topLayer (topKey key) seed
        (HashSig.littleEndianBytes 16 (h.root key)) base attempts trial :
          OracleComp LeanXmss.HashSpec (Option (HashSig.Randomizer × (LeanXmss.ChainIndex → HashSig.Digest))))
      (res.map fun p => (p.1, fun chain => (modelSecretKey d result).topChainValue key chain (p.2 chain))) := by
  induction attempts generalizing trial res with
  | zero =>
      rw [← hmodel.pure_inv]
      exact .pure _
  | succ attempts ih =>
      rw [Concrete.topSignFrom] at hmodel
      rw [LeanXmss.KeyGenerationAndSigning.otsSignFromWithHash]
      rw [messageDigest_top]
      obtain ⟨digest, hdigest, hrest⟩ := hmodel.of_bind
      refine hdigest.bind ?_
      rw [decode_eq]
      cases hdec : TargetSum.decodeDigest digest with
      | none =>
          rw [hdec] at hrest
          exact ih _ _ hrest
      | some encoding =>
          rw [hdec] at hrest
          rw [← hrest.pure_inv]
          refine ((otsSecrets_top seed d key).mono h.prog_le).bind ?_
          rw [sequenceFin_eq]
          refine (Resolves.sequenceFin fun chain => ?_).bind (.pure _)
          rw [chainWalk_top]
          exact h.topChain key chain (encoding chain)

theorem realTopPath (h : Prepared seed d result cache) (key : TopIndex) :
    Resolves cache (LeanXmss.KeyGenerationAndSigning.treePathWithHash d.parameter LeanXmss.topLayer seed (topKey key) :
        OracleComp LeanXmss.HashSpec (Fin LeanXmss.layerHeight → HashSig.Digest))
      (fun level => (modelSecretKey d result).topTreeValue level.castSucc (Concrete.topPathNode key level)) := by
  unfold LeanXmss.KeyGenerationAndSigning.treePathWithHash
  rw [sequenceFin_eq]
  refine Resolves.sequenceFin fun level => ?_
  have hlevel : level.val < 16 := level.isLt
  have hb : key.val / 2 ^ level.val < 2 ^ (16 - level.val) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show 16 - level.val + level.val = 16 by omega]
    exact lt_of_lt_of_eq key.isLt (by norm_num [topLifetime, treeHeight])
  exact h.realTopNode level.val (by omega) _ (xor_one_lt hb (by omega))

theorem realBottomPath (h : Prepared seed d result cache) (index : LeafIndex) :
    Resolves cache (LeanXmss.KeyGenerationAndSigning.treePathWithHash d.parameter
        LeanXmss.bottomLayer seed index :
        OracleComp LeanXmss.HashSpec (Fin LeanXmss.layerHeight → HashSig.Digest))
      (fun level => (modelSecretKey d result).treeValue level.castSucc (Concrete.authenticationPathNode index level)) := by
  unfold LeanXmss.KeyGenerationAndSigning.treePathWithHash
  rw [sequenceFin_eq]
  refine Resolves.sequenceFin fun level => ?_
  have hlevel : level.val < 16 := level.isLt
  have hb : index.val / 2 ^ level.val < 2 ^ (32 - level.val) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show 32 - level.val + level.val = 32 by omega]
    exact lt_of_lt_of_eq index.isLt (by norm_num [lifetime, treeHeight])
  exact h.realBottomNode level.val (by omega) _ (xor_one_lt hb (by omega))

/-- The real top signature of bottom tree `b`, as the key stores it. -/
theorem realTopLayer (h : Prepared seed d result cache) (key : TopIndex) :
    Resolves cache (LeanXmss.KeyGenerationAndSigning.signLayerWithHash ⟨seed, d.parameter⟩ LeanXmss.topLayer (topKey key)
        (HashSig.littleEndianBytes 16 (h.root key)) :
          OracleComp LeanXmss.HashSpec (Option LeanXmss.LayerSignature))
      (((modelSecretKey d result).topSigned key).map fun _ => layerToReal (Concrete.topPart (modelSecretKey d result) key)) := by
  unfold LeanXmss.KeyGenerationAndSigning.signLayerWithHash LeanXmss.KeyGenerationAndSigning.otsSignWithHash LeanXmss.Verification.thWithHash
  simp only [bind_assoc, pure_bind]
  have hbase : cache (topRndInput d.parameter seed (key, h.root key)) = some (d.topRnd (key, h.root key)) :=
    h.prog_le (progCache_topRnd seed d (key, h.root key))
  change Resolves cache (liftM (HashSpec.query (topRndInput d.parameter seed (key, h.root key))) >>= _) _
  refine .query _ _ hbase _ _ ?_
  have hgrind := h.realTopSignFrom key _ signingAttemptLimit 0 _ (h.topSign key)
  refine hgrind.bind ?_
  cases hsigned : result.1.2 key with
  | none =>
      have : (modelSecretKey d result).topSigned key = none := hsigned
      rw [this]
      exact .pure _
  | some signed =>
      obtain ⟨randomness, encoding⟩ := signed
      have hsk : (modelSecretKey d result).topSigned key = some (randomness, encoding) := hsigned
      refine (h.realTopPath key).bind ?_
      rw [hsk]
      simp only [Option.map_some, Concrete.topPart, hsk, layerToReal]
      exact .pure _


theorem erases_otsSignFrom_bottom (h : Prepared seed d result cache) (index : LeafIndex) (message : Message)
    (base : Randomness)
    (K : Option (HashSig.Randomizer × (LeanXmss.ChainIndex → HashSig.Digest)) →
      OracleComp LeanXmss.HashSpec (Option LeanXmss.Signature))
    (hnone : K none = pure none)
    (hsome : ∀ (randomness : Randomness) (encoding : Encoding),
      Resolves cache (K (some (randomness, fun chain =>
          (modelSecretKey d result).chainValue index chain (encoding chain))))
        (Option.map (toRealSig index) (if Concrete.topSignedAt (modelSecretKey d result) index then
          some (Concrete.precomputedSignWithEncoding (modelSecretKey d result) index randomness encoding)
          else none)))
    (attempts trial : Nat) :
    Erases cache ((LeanXmss.KeyGenerationAndSigning.otsSignFromWithHash d.parameter
        LeanXmss.bottomLayer index seed
        (HashSig.littleEndianBytes 32 message) base attempts trial : OracleComp LeanXmss.HashSpec
            _) >>= K)
      (Option.map (toRealSig index) <$> ((tableSignFrom base (modelSecretKey d result) index message
        attempts trial : OracleComp HashSpec (Option Signature)) >>= fun r =>
          pure (if Concrete.topSignedAt (modelSecretKey d result) index then r else none))) := by
  induction attempts generalizing trial with
  | zero =>
      simp only [LeanXmss.KeyGenerationAndSigning.otsSignFromWithHash, tableSignFrom, pure_bind, hnone, ite_self, map_pure,
        Option.map_none]
      exact .pure _
  | succ attempts ih =>
      rw [LeanXmss.KeyGenerationAndSigning.otsSignFromWithHash, tableSignFrom]
      simp only [Concrete.precomputedSignAttempt, bind_assoc, map_bind]
      rw [messageDigest_bottom]
      refine (Erases.refl cache _).bind _ _ fun digest => ?_
      rw [decode_eq]
      cases hdec : TargetSum.decodeDigest digest with
      | none =>
          simp only [pure_bind]
          simpa only [map_bind] using ih (trial + 1)
      | some encoding =>
          simp only [pure_bind, map_pure, bind_assoc]
          apply erases_pure_of_resolves
          refine ((otsSecrets_bottom seed d index).mono h.prog_le).bind ?_
          rw [sequenceFin_eq]
          refine (Resolves.sequenceFin (v := fun chain =>
            (modelSecretKey d result).chainValue index chain (encoding chain)) fun chain => ?_).bind ?_
          · rw [chainWalk_bottom]
            exact h.chain index chain (encoding chain)
          · exact hsome _ encoding

theorem bottomKey_lt (index : LeafIndex) : (topKeyOf index).val < 2 ^ (32 - 16) :=
  lt_of_lt_of_eq (topKeyOf index).isLt (by norm_num [topLifetime, treeHeight])

theorem signLayer_bottom (secretKey : LeanXmss.SchemeSeedKey) (key :
    LeanXmss.KeyIndex)
    (message : HashInput) :
    (LeanXmss.KeyGenerationAndSigning.signLayerWithHash secretKey LeanXmss.bottomLayer key message :
        OracleComp LeanXmss.HashSpec (Option LeanXmss.LayerSignature)) = (do
      let base ← LeanXmss.deriveRandomizer secretKey.parameter LeanXmss.bottomLayer key secretKey.schemeSeed message
      let result ← LeanXmss.KeyGenerationAndSigning.otsSignFromWithHash secretKey.parameter LeanXmss.bottomLayer key secretKey.schemeSeed
        message base LeanXmss.randomizerAttemptLimit 0
      match result with
      | some (randomness, values) => do
          let path ← LeanXmss.KeyGenerationAndSigning.treePathWithHash secretKey.parameter LeanXmss.bottomLayer secretKey.schemeSeed key
          return some ⟨randomness, values, path⟩
      | none => return none) := by
  rw [LeanXmss.KeyGenerationAndSigning.signLayerWithHash,
      LeanXmss.KeyGenerationAndSigning.otsSignWithHash, bind_assoc]
  apply bind_congr
  intro base
  apply bind_congr
  intro result
  rcases result with _ | ⟨randomness, values⟩ <;> rfl

theorem root_resolves (h : Prepared seed d result cache) (index : LeafIndex) :
    Resolves cache (LeanXmss.KeyGenerationAndSigning.treeNodeWithHash d.parameter LeanXmss.bottomLayer seed LeanXmss.layerHeight
        (topKey (topKeyOf index)).val : OracleComp LeanXmss.HashSpec HashSig.Digest)
      (h.root (topKeyOf index)) := by
  have hroot := h.realBottomNode 16 le_rfl (topKeyOf index).val (bottomKey_lt index)
  unfold Prepared.root
  rw [Prepared.bottomRootNode_eq]
  exact hroot

/-- The real signer erases to the table signer, its signatures translated. -/
theorem erases_sign (h : Prepared seed d result cache) (index : LeafIndex) (message : Message) :
    Erases cache (LeanXmss.KeyGenerationAndSigning.signWithHash ⟨seed, d.parameter⟩ index message :
        OracleComp LeanXmss.HashSpec (Option LeanXmss.Signature))
      (Option.map (toRealSig index) <$> (tableSign d.rnd (modelSecretKey d result) index message :
        OracleComp HashSpec (Option Signature))) := by
  rw [LeanXmss.KeyGenerationAndSigning.signWithHash]
  simp only [keyAt_bottom, keyAt_top, signLayer_bottom, LeanXmss.deriveRandomizer, LeanXmss.Verification.thWithHash, bind_assoc,
    pure_bind]
  unfold tableSign
  have hR0 : cache (rndInput d.parameter seed ⟨index, message⟩) = some (d.rnd ⟨index, message⟩) :=
    h.prog_le (progCache_rnd seed d ⟨index, message⟩)
  change Erases cache (liftM (HashSpec.query (rndInput d.parameter seed ⟨index, message⟩)) >>= _) _
  refine .skip _ _ hR0 _ _ ?_
  refine erases_otsSignFrom_bottom h index message _ _ ?_ ?_ signingAttemptLimit 0
  · rfl
  · intro randomness encoding
    simp only [bind_assoc]
    refine (h.realBottomPath index).bind ?_
    simp only [pure_bind]
    refine (h.root_resolves index).bind ?_
    refine (h.realTopLayer (topKeyOf index)).bind ?_
    cases hsigned : (modelSecretKey d result).topSigned (topKeyOf index) with
    | none =>
        have hat : Concrete.topSignedAt (modelSecretKey d result) index = false := by
          simp [Concrete.topSignedAt, hsigned]
        simp only [Option.map_none, hat]
        exact .pure _
    | some signed =>
        have hat : Concrete.topSignedAt (modelSecretKey d result) index = true := by
          simp [Concrete.topSignedAt, hsigned]
        simp only [Option.map_some, hat, ite_true]
        apply Resolves.pure

end Prepared

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Bridge/Game.lean
section

@[expose] public section

/-!
# The real game as the model's

The statement's adversary is a model adversary whose signing requests and answers are translated.
Under the prepared cache, the real game after key generation erases to the model's game with the
table signer: the transcripts correspond entry by entry, and the forgery wins in one exactly when its
translation wins in the other.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

/-! ## Logged simulations with translated logs -/

theorem Erases.simulateQ_writer_map {ι κ : Type} {source : OracleSpec ι} {target : OracleSpec κ}
    {α L L' : Type} (known : QueryCache target)
    (left : QueryImpl source (WriterT (List L) (OracleComp target)))
    (right : QueryImpl source (WriterT (List L') (OracleComp target))) (g : L' → L)
    (h : ∀ input, Erases known (left input).run
      ((fun p => (p.1, p.2.map g)) <$> (right input).run))
    (computation : OracleComp source α) :
    Erases known (simulateQ left computation).run
      ((fun p => (p.1, p.2.map g)) <$> (simulateQ right computation).run) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      simp only [simulateQ_pure, WriterT.run_pure', map_pure]
      exact .pure _
  | query_bind input next ih =>
      simp only [simulateQ_query_bind, WriterT.run_bind', map_bind]
      show Erases known ((left input).run >>= fun x =>
          Prod.map id (x.2 ++ ·) <$> (simulateQ left (next x.1)).run)
        ((right input).run >>= fun a => (fun p => (p.1, p.2.map g)) <$>
          (Prod.map id (a.2 ++ ·) <$> (simulateQ right (next a.1)).run))
      have hright : ((right input).run >>= fun a => (fun p => (p.1, p.2.map g)) <$>
            (Prod.map id (a.2 ++ ·) <$> (simulateQ right (next a.1)).run)) =
          ((fun p => (p.1, p.2.map g)) <$> (right input).run) >>= fun a =>
            Prod.map id (a.2 ++ ·) <$> ((fun p => (p.1, p.2.map g)) <$>
              (simulateQ right (next a.1)).run) := by
        rw [bind_map_left]
        apply bind_congr
        intro a
        simp only [Functor.map_map]
        congr 1
        funext q
        simp [List.map_append]
      rw [hright]
      exact (h input).bind _ _ fun a => (ih a.1).map _


theorem Erases.of_eq {ι : Type} {spec : OracleSpec ι} {α : Type} {known : QueryCache spec}
    {left right : OracleComp spec α} (h : left = right) : Erases known left right :=
  h ▸ .refl known left

theorem liftM_hash_map {α β : Type} (f : α → β) (c : OracleComp HashSpec α) :
    (liftM (f <$> c) : OracleComp OracleWorld β) = f <$> (liftM c : OracleComp OracleWorld α) := by
  rw [map_eq_bind_pure_comp, liftM_bind, map_eq_bind_pure_comp]
  simp only [Function.comp_def, liftM_pure]

/-! ## The adversary -/

def toModelReq (request : LeanXmss.SigningRequest) : SignRequest := ⟨request.leafIndex, request.message⟩

def toRealReq (request : SignRequest) : LeanXmss.SigningRequest := ⟨request.leafIndex,
    request.message⟩

/-- A real forgery as the model's: its signature's leaf index moves to the claim. -/
def toModelForgery (forgery : LeanXmss.Forgery) : Forgery :=
  ⟨forgery.signature.leafIndex, forgery.message, toModelSig forgery.signature⟩

/-- Answer the statement adversary's queries with the model's oracles, translating each signature. -/
def adversaryImpl :
    QueryImpl (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpec) (OracleComp (OracleWorld +
        SigningSpec))
  | .inl input => liftM ((OracleWorld + SigningSpec).query (.inl input))
  | .inr request => Option.map (toRealSig request.leafIndex) <$>
      liftM ((OracleWorld + SigningSpec).query (.inr (toModelReq request)))

/-- The statement's adversary as a model adversary. -/
noncomputable def toModelAdversary (adversary : LeanXmss.Security.Adversary) : Adversary where
  main publicKey := toModelForgery <$> simulateQ adversaryImpl (adversary.main (toRealPk publicKey))

/-- A model transcript entry as the real one. -/
def toRealEntry (entry : (_ : SignRequest) × Option Signature) :
    (_ : LeanXmss.SigningRequest) × Option LeanXmss.Signature :=
  ⟨toRealReq entry.1, entry.2.map (toRealSig entry.1.leafIndex)⟩

theorem valid_map (log : QueryLog SigningSpec) :
    LeanXmss.SigningTranscript.NoLeafIndexReusedVcv (log.map toRealEntry) ↔ SigningTranscript.Valid
        log := by
  simp only [LeanXmss.SigningTranscript.NoLeafIndexReusedVcv, SigningTranscript.Valid, List.map_map]
  rfl

theorem contains_map (log : QueryLog SigningSpec) (forgery : LeanXmss.Forgery) :
    LeanXmss.SigningTranscript.Contains (log.map toRealEntry) forgery ↔
      SigningTranscript.Contains log (toModelForgery forgery) := by
  rcases forgery with ⟨fmessage, fsignature⟩
  simp only [LeanXmss.SigningTranscript.Contains, Common.SufCma.SignerReturnedForgery, SigningTranscript.Contains,
    List.mem_map]
  constructor
  · rintro ⟨_, ⟨entry, hentry, rfl⟩, hmessage, hsignature⟩
    obtain ⟨request, answer⟩ := entry
    cases answer with
    | none => simp [toRealEntry] at hsignature
    | some signature =>
        simp only [toRealEntry, Option.map_some, Option.some.injEq] at hsignature
        refine ⟨⟨request, some signature⟩, hentry, ?_, ?_⟩
        · subst hsignature
          simp only [toModelForgery, Forgery.request, toRealSig_leafIndex]
          rw [← hmessage]
          rfl
        · subst hsignature
          simp [toModelForgery]
  · rintro ⟨entry, hentry, hrequest, hsignature⟩
    refine ⟨toRealEntry entry, ⟨entry, hentry, rfl⟩, ?_, ?_⟩
    · simp only [toRealEntry, toRealReq]
      rw [hrequest]
      rfl
    · simp only [toRealEntry, hsignature, Option.map_some]
      rw [hrequest]
      simp [Forgery.request, toModelForgery]

/-! ## The real game -/

/-- The real game after key generation. -/
noncomputable def realRest (adversary : LeanXmss.Security.Adversary) (publicKey : HashSig.PublicKey)
    (secretKey : LeanXmss.SchemeSeedKey) : OracleComp LeanXmss.OracleWorld
        Bool := do
  let ((forgery, log) : LeanXmss.Forgery × QueryLog LeanXmss.SigningOracleSpec) ←
    (simulateQ (QueryImpl.ofLift LeanXmss.OracleWorld
      (WriterT (QueryLog LeanXmss.SigningOracleSpec) (OracleComp LeanXmss.OracleWorld)) +
        LeanXmss.Security.signingOracle secretKey) (adversary.main publicKey)).run
  let verified ← liftM (LeanXmss.Verification.verifyWithHash publicKey forgery.message forgery.signature :
    OracleComp LeanXmss.HashSpec Bool)
  return decide (LeanXmss.SigningTranscript.NoLeafIndexReusedVcv log ∧ ¬LeanXmss.SigningTranscript.Contains log forgery) &&
    verified

theorem gameCore_eq (adversary : LeanXmss.Security.Adversary) :
    LeanXmss.Security.gameCore adversary = (do
      let seed ← liftM HashSig.uniformMasterSeed
      let keys ← liftM (LeanXmss.KeyGenerationAndSigning.keygenFromSeedWithHash seed)
      realRest adversary keys.1 keys.2) := rfl

namespace Prepared

variable {seed : MasterSeed} {d : Derivations}
  {result : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

theorem erases_oracles (h : Prepared seed d result cache) (input : (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpec).Domain) :
    Erases (worldKnown cache)
      ((QueryImpl.ofLift LeanXmss.OracleWorld
        (WriterT (QueryLog LeanXmss.SigningOracleSpec) (OracleComp LeanXmss.OracleWorld)) +
          LeanXmss.Security.signingOracle ⟨seed, d.parameter⟩) input).run
      ((fun p => (p.1, p.2.map toRealEntry)) <$>
        (((forwardOracles + signingOracle (tableScheme d.rnd) (modelSecretKey d result)) ∘ₛ adversaryImpl)
          input).run) := by
  cases input with
  | inl input =>
      simp only [QueryImpl.add_apply_inl, QueryImpl.apply_compose, adversaryImpl, simulateQ_spec_query,
        forwardOracles, QueryImpl.ofLift_apply]
      show Erases _ ((fun a => (a, ([] : QueryLog LeanXmss.SigningOracleSpec))) <$>
          (liftM (OracleWorld.query input) : OracleComp OracleWorld _))
        ((fun p => (p.1, p.2.map toRealEntry)) <$> ((fun a => (a, ([] : QueryLog SigningSpec))) <$>
          (liftM (OracleWorld.query input) : OracleComp OracleWorld _)))
      rw [Functor.map_map]
      exact .refl _ _
  | inr request =>
      simp only [QueryImpl.add_apply_inr, QueryImpl.apply_compose, adversaryImpl, simulateQ_map,
        simulateQ_spec_query, WriterT.run_map', LeanXmss.Security.signingOracle, signingOracle,
        QueryImpl.run_withLogging_apply, tableScheme]
      have key := (h.erases_sign request.leafIndex request.message).lift_hash.bind
        (fun u => (pure (u, [(⟨request, u⟩ : (r : LeanXmss.SigningRequest) × Option LeanXmss.Signature)]) :
          OracleComp OracleWorld _))
        (fun u => (pure (u, [(⟨request, u⟩ : (r : LeanXmss.SigningRequest) × Option LeanXmss.Signature)]) :
          OracleComp OracleWorld _)) fun u => .pure _
      convert key using 1
      · rfl
      simp only [liftM_hash_map, map_bind, bind_map_left, map_pure, Prod.map_apply, id_eq, List.map_cons,
        List.map_nil]
      rfl



theorem erases_rest (h : Prepared seed d result cache) (adversary : LeanXmss.Security.Adversary) :
    Erases (worldKnown cache)
      (realRest adversary ⟨result.1.1, d.parameter⟩ ⟨seed, d.parameter⟩)
      (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary) (modelPublicKey d result)
        (modelSecretKey d result)) := by
  unfold realRest Seeded.gameRest toModelAdversary
  simp only [simulateQ_map, WriterT.run_map', ← QueryImpl.simulateQ_compose]
  have hsim := Erases.simulateQ_writer_map (worldKnown cache) _ _ toRealEntry h.erases_oracles
    (adversary.main (toRealPk (modelPublicKey d result)))
  refine Erases.trans (hsim.bind _ _ fun _ => Erases.refl _ _) (Erases.of_eq ?_)
  rw [bind_map_left, bind_map_left]
  apply bind_congr
  intro p
  simp only [tableScheme, Concrete.scheme, valid_map, contains_map]
  rw [verify_real]
  rfl

end Prepared

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Bridge/Reduction.lean
section

@[expose] public section

/-!
# From the real experiment to the table game

The real game from a uniform scheme seed `S` (`innerGame`; `SchemeSeed` reaches it from the real
experiment). Presampling every derivation and the model's key generation before it changes nothing;
afterwards the real key generation is cached and the rest of the real game erases to the model's game
with the table signer. A budget of `q - 1` from `S` leaves `q - K` hash calls after key generation.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

/-- The model's key generation over the table, after programming the derivations. -/
noncomputable def preparation (seed : MasterSeed) :
    OracleComp HashSpec (Derivations × ((Digest × (TopIndex → Option (Randomness × Encoding))) ×
      QueryLog HashSpec)) := do
  let d ← programDerivations seed
  let result ← (honestRun d).withQueryLog
  return (d, result)

theorem run_preparation (seed : MasterSeed) :
    ((simulateQ randomOracle (preparation seed)).run ∅) =ᵈ
      (do
        let d ← drawDerivations
        let r ← (simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d)
        pure ((d, r.1), r.2)) := by
  unfold preparation
  rw [simulateQ_bind, StateT.run_bind]
  refine (evalDist_programDerivations_draw seed _).trans (.of_eq ?_)
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]

theorem mem_support_preparation (seed : MasterSeed) (d : Derivations)
    (r : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec)
    (cache : QueryCache HashSpec)
    (hr : (r, cache) ∈ support ((simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d))) :
    ((d, r), cache) ∈ support ((simulateQ randomOracle (preparation seed)).run ∅) := by
  rw [OracleComp.support_eq_of_evalDistEq (run_preparation seed), mem_support_bind_iff]
  refine ⟨d, mem_support_drawDerivations d, ?_⟩
  rw [mem_support_bind_iff]
  exact ⟨(r, cache), hr, by simp⟩

/-- The table game reached from a seed: the derivations drawn, the model key prepared from the
programmed cache, then the model's game with the table signer. -/
noncomputable def tableGame (adversary : LeanXmss.Security.Adversary) (seed : MasterSeed) : ProbComp Bool := do
  let d ← drawDerivations
  let r ← (simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d)
  (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary)
    (modelPublicKey d r.1) (modelSecretKey d r.1))).run' r.2

/-- The real game from the scheme's seed `S`. -/
noncomputable def realAfterSeed (adversary : LeanXmss.Security.Adversary) (seed : MasterSeed) :
    OracleComp OracleWorld Bool :=
  (liftM (realKeygen seed) : OracleComp OracleWorld _) >>= fun keys => realRest adversary keys.1 keys.2

/-- The real game with `S` sampled uniformly rather than hashed from the key's seed. -/
noncomputable def innerGame (adversary : LeanXmss.Security.Adversary) : OracleComp OracleWorld Bool :=
  (liftM uniformMasterSeed : OracleComp OracleWorld _) >>= realAfterSeed adversary

theorem erases_afterKeygen (adversary : LeanXmss.Security.Adversary) {seed : MasterSeed} {d : Derivations}
    {result : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec}
    {cache : QueryCache HashSpec} (h : Prepared seed d result cache) :
    Erases (worldKnown cache) (realAfterSeed adversary seed)
      (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary) (modelPublicKey d result)
        (modelSecretKey d result)) :=
  (erases_pure_of_resolves (computation := realKeygen seed) h.realKeygen).lift_hash.bind_known _ _
    (h.erases_rest adversary)

theorem lift_hash_romImpl {α : Type} (c : OracleComp HashSpec α) :
    simulateQ romImpl (liftM c : OracleComp OracleWorld α) = simulateQ randomOracle c :=
  QueryImpl.simulateQ_add_liftM_right _ _ c

/-- The inner game's winning distribution is the table game's. -/
theorem evalDist_innerGame (adversary : LeanXmss.Security.Adversary) :
    ((simulateQ romImpl (innerGame adversary)).run' ∅) =ᵈ (uniformMasterSeed >>= tableGame adversary) := by
  rw [innerGame, run'_lift_sample_bind]
  apply EvalDistEq.bind_right
  intro seed
  refine (evalDist_presample_computation _ (liftM (preparation seed) : OracleComp OracleWorld _) ∅).trans ?_
  rw [lift_hash_romImpl]
  refine ((run_preparation seed).bind_left _).trans ?_
  unfold tableGame
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro d
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro r hr
  have h := prepared_of_mem seed d r.1 r.2 hr
  rw [StateT.run'_eq, StateT.run'_eq]
  exact ((erases_afterKeygen adversary h).evalDist_run r.2 le_rfl).map _

theorem probOutput_countHashQueries (computation : OracleComp OracleWorld Bool) :
    Pr{let result ← (simulateQ romImpl (countHashQueries computation)).run' ∅}[result.1 = true] =
      Pr{let x ← (simulateQ romImpl computation).run' ∅}[x = true] := by
  have h := congrArg (fun c : OracleComp OracleWorld Bool => (simulateQ romImpl c).run' ∅)
    (countHashQueries_forget computation)
  simp only [simulateQ_map, StateT.run'_map'] at h
  rw [← h]
  exact (prEvent_map _ Prod.fst (· = true)).symm

/-- The inner game's winning probability is the table game's. -/
theorem innerGame_eq_tableGame (adversary : LeanXmss.Security.Adversary) :
    Pr{let x ← (simulateQ romImpl (innerGame adversary)).run' ∅}[x = true] =
      Pr{let x ← uniformMasterSeed >>= tableGame adversary}[x = true] :=
  (evalDist_innerGame adversary).prEvent_eq (· = true)

/-! ## Budgets -/

/-- The real budget `q` less the seed hash bounds the real game from every scheme seed. -/
def SeededBudget (adversary : LeanXmss.Security.Adversary) (q : Nat) : Prop :=
  ∀ seed, HashQueryBound (realAfterSeed adversary seed) ∅ (q - 1)

/-- The real budget `q` leaves `q - K` hash calls for the table game after key generation. -/
theorem afterKeygen_budget (adversary : LeanXmss.Security.Adversary) (q : Nat)
    (hbound : SeededBudget adversary q) (seed : MasterSeed) (d : Derivations)
    (r : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec)
    (cache : QueryCache HashSpec)
    (hr : (r, cache) ∈ support ((simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d))) :
    keygenQueries ≤ q ∧
      HashQueryBound (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary) (modelPublicKey d r)
        (modelSecretKey d r)) cache (q - keygenQueries) := by
  have hprep := hashQueryBound_after_preparation _ (liftM (preparation seed) : OracleComp OracleWorld _) ∅
    (q - 1) (hbound seed) ((d, r), cache) (by
      rw [lift_hash_romImpl]
      exact mem_support_preparation seed d r cache hr)
  have h := prepared_of_mem seed d r cache hr
  have hrun := run_countHashQueries_lift_of_resolves (c := realKeygen seed) (queryCount_realKeygen seed)
    h.realKeygen
  have hfirst := hashQueryBound_bind (realKeygen seed) (fun keys => realRest adversary keys.1 keys.2) cache
    (q - 1) hprep (((⟨r.1.1, d.parameter⟩, ⟨seed, d.parameter⟩), keygenQueries - 1), cache)
    (by rw [hrun]; simp)
  have hK : keygenQueries - 1 ≤ q - 1 := hfirst.1
  have hK' := keygenQueries_eq
  refine ⟨by omega, ?_⟩
  rw [show q - keygenQueries = q - 1 - (keygenQueries - 1) by omega]
  exact (h.erases_rest adversary).hashQueryBound cache le_rfl _ hfirst.2

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Bridge/SchemeSeed.lean
section

@[expose] public section

/-!
# The scheme's seed

Key generation first hashes the key's seed `S_0` into the scheme's seed `S = H("leanXMSS" || S_0)`.
The answer is uniform, so the real game is the inner game from a uniform `S`, over a cache whose one
entry names `S_0`. Dropping that entry costs at most one `2^-256` guess of `S_0` per hash call after the
seed hash.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

/-- The input names the key's seed: it is the seed hash's input. -/
def KeySeedHit (input : HashInput) (keySeed : MasterSeed) : Prop :=
  input = LeanXmss.seedHashInput keySeed

theorem guessBound_keySeedHit : GuessBound KeySeedHit := by
  intro input
  classical
  by_cases hexists : ∃ keySeed, KeySeedHit input keySeed
  · obtain ⟨keySeed, hkey⟩ := hexists
    have hevent : KeySeedHit input = fun other => other = keySeed := by
      funext other
      exact propext ⟨fun h => bytesLE_injective 32 (List.append_cancel_left (h.symm.trans hkey)),
        fun h => h ▸ hkey⟩
    rw [hevent]
    simp [uniformMasterSeed, MasterSeed, SampleableType.prEvent_uniformSample_eq_singleton]
  · have hempty : KeySeedHit input = fun _ => False := by
      funext keySeed
      exact propext ⟨fun h => hexists ⟨keySeed, h⟩, False.elim⟩
    simp [hempty]

/-- The cache after the seed hash of `S_0` answered `S`. -/
def keySeedCache (keySeed seed : MasterSeed) : QueryCache HashSpec :=
  (∅ : QueryCache HashSpec).cacheQuery (LeanXmss.seedHashInput keySeed) seed

theorem agreeOutside_keySeedCache (keySeed seed : MasterSeed) :
    AgreeOutside (fun input => KeySeedHit input keySeed) (keySeedCache keySeed seed) ∅ :=
  fun _ hx => QueryCache.cacheQuery_of_ne _ _ hx

/-- The real game: sample `S_0`, hash it into `S`, then play the real game from `S`. -/
theorem gameCore_eq_seedHash (adversary : LeanXmss.Security.Adversary) :
    (LeanXmss.Security.gameCore adversary : OracleComp OracleWorld Bool) =
      (liftM uniformMasterSeed : OracleComp OracleWorld _) >>= fun keySeed =>
        liftM (OracleWorld.query (.inr (LeanXmss.seedHashInput keySeed))) >>= realAfterSeed adversary := by
  rw [gameCore_eq]
  refine congrArg (fun k => (liftM uniformMasterSeed : OracleComp OracleWorld _) >>= k)
    (funext fun keySeed => ?_)
  rw [keygenFromSeed_eq, liftM_bind, bind_assoc]
  rfl

theorem run_seedHash (keySeed : MasterSeed) :
    (romImpl (.inr (LeanXmss.seedHashInput keySeed))).run ∅ =
      (fun seed => (seed, keySeedCache keySeed seed)) <$> ($ᵗ HashOutput : ProbComp HashOutput) :=
  QueryImpl.withCaching_run_none _ (QueryCache.empty_apply _)

theorem evalDist_sampleMasterSeed : (uniformMasterSeed) =ᵈ ($ᵗ HashOutput : ProbComp HashOutput) := by
  unfold uniformMasterSeed
  exact EvalDistEq.of_forall_prEvent_eq fun p =>
    SampleableType.prEvent_uniformSample_inst_irrel (α := HashOutput) _ _ p

/-- The real budget leaves `q - 1` hash calls after the seed hash, from every scheme seed. -/
theorem seededBudget (adversary : LeanXmss.Security.Adversary) (q : Nat) (hq : q < 2 ^ 256)
    (hbound : LeanXmss.Security.HasHashQueryBound adversary q) : SeededBudget adversary q := by
  intro seed
  have hgame : HashQueryBound (LeanXmss.Security.gameCore adversary : OracleComp OracleWorld Bool) ∅ q := by
    simp only [HashQueryBound, simulateQ_countHashQueries]
    exact hbound
  rw [gameCore_eq_seedHash] at hgame
  refine hashQueryBound_of_seed_caches guessBound_keySeedHit _ (q - 1) [] (keySeedCache · seed) ∅
    (by simp only [List.length_nil]; omega) (fun keySeed _ => agreeOutside_keySeedCache keySeed seed)
    fun keySeed _ => ?_
  have hkey := hashQueryBound_of_sampling_bind uniformMasterSeed _ ∅ q hgame keySeed (by
    rw [OracleComp.support_eq_of_evalDistEq evalDist_sampleMasterSeed]
    exact mem_support_uniformSample HashOutput)
  exact (hashQueryBound_query_bind _ _ ∅ q hkey (seed, keySeedCache keySeed seed) (by
    rw [run_seedHash, support_map]
    exact ⟨seed, mem_support_uniformSample HashOutput, rfl⟩)).2

/-- Replacing the seed hash by a uniform `S` costs one guess of `S_0` per later hash call. -/
theorem forgeAdvantage_le_inner (adversary : LeanXmss.Security.Adversary) (q : Nat)
    (hbound : SeededBudget adversary q) :
    LeanXmss.Security.forgeAdvantage adversary ≤
      Pr{let x ← (simulateQ romImpl (innerGame adversary)).run' ∅}[x = true] +
        ((q - 1 : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  have hadv : LeanXmss.Security.forgeAdvantage adversary =
      Pr{let x ← (simulateQ romImpl (LeanXmss.Security.gameCore adversary : OracleComp OracleWorld Bool)).run' ∅}[x = true] := by
    unfold LeanXmss.Security.forgeAdvantage LeanXmss.Security.experiment
    rw [← probOutput_countHashQueries, simulateQ_countHashQueries]
    rfl
  have hreal : ((simulateQ romImpl (LeanXmss.Security.gameCore adversary : OracleComp OracleWorld Bool)).run' ∅) =ᵈ
      (uniformMasterSeed >>= fun seed => uniformMasterSeed >>= fun keySeed =>
        (simulateQ romImpl (realAfterSeed adversary seed)).run' (keySeedCache keySeed seed)) := by
    rw [gameCore_eq_seedHash, run'_lift_sample_bind]
    simp only [run'_query_bind, run_seedHash, bind_map_left]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact evalDist_sampleMasterSeed.symm.bind_left _
  rw [hadv]
  refine (hreal.prEvent_eq (· = true)).trans_le ?_
  rw [innerGame, run'_lift_sample_bind]
  apply OracleComp.prEvent_bind_congr_le_add
  intro seed _
  exact probEvent_random_cache_change_le guessBound_keySeedHit _ (keySeedCache · seed) ∅
    (fun keySeed => agreeOutside_keySeedCache keySeed seed) (q - 1) (hbound seed) _

end XmssSecurity.Bridge
end

end

-- XmssSecurity/Proof/Bridge/Seed.lean
section

@[expose] public section

/-!
# Eliminating the seed

The model's key generation never queries a derivation, so it runs over the programmed cache as over
the empty one, with the programmed entries laid on top. Those entries all name the scheme's seed `S`:
dropping them costs at most one `2^-256` guess of `S` per hash call after key generation.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

theorem run_progCache (seed : MasterSeed) (d : Derivations) :
    (simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d) =
      (fun p => (p.1, overlay (progCache seed d) p.2)) <$>
        (simulateQ randomOracle (honestRun d).withQueryLog).run ∅ := by
  conv_lhs => rw [← overlay_empty (progCache seed d)]
  exact OnlyQueries.run_overlay (honestRun_tweakable d).withQueryLog (E := progCache seed d)
    (fun x hx => progCache_tweakable hx) ∅

/-- The table game with the programmed derivations dropped from the cache. -/
noncomputable def cleanGame (adversary : LeanXmss.Security.Adversary) : ProbComp Bool := do
  let d ← drawDerivations
  let p ← (simulateQ randomOracle (honestRun d).withQueryLog).run ∅
  (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary)
    (modelPublicKey d p.1) (modelSecretKey d p.1))).run' p.2

theorem mem_support_progCache {seed : MasterSeed} {d : Derivations}
    {p : ((Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec) × QueryCache HashSpec}
    (hp : p ∈ support ((simulateQ randomOracle (honestRun d).withQueryLog).run ∅)) :
    (p.1, overlay (progCache seed d) p.2) ∈
      support ((simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d)) := by
  rw [run_progCache, support_map]
  exact ⟨p, hp, rfl⟩

/-- The real budget, after key generation, from the clean cache. -/
theorem cleanBudget (adversary : LeanXmss.Security.Adversary) (q : Nat) (hq : q < 2 ^ 256)
    (hbound : SeededBudget adversary q) (d : Derivations)
    {p : ((Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec) × QueryCache HashSpec}
    (hp : p ∈ support ((simulateQ randomOracle (honestRun d).withQueryLog).run ∅)) :
    keygenQueries ≤ q ∧
      HashQueryBound (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary) (modelPublicKey d p.1)
        (modelSecretKey d p.1)) p.2 (q - keygenQueries) := by
  refine ⟨(afterKeygen_budget adversary q hbound 0 d p.1 _ (mem_support_progCache hp)).1, ?_⟩
  exact hashQueryBound_of_seed_caches guessBound_seedHit _ (q - keygenQueries) []
    (fun seed => overlay (progCache seed d) p.2) p.2 (by simp only [List.length_nil]; omega)
    (fun seed _ => agreeOutside_overlay_progCache seed d p.2)
    (fun seed _ => (afterKeygen_budget adversary q hbound seed d p.1 _ (mem_support_progCache hp)).2)

/-- Dropping the programmed entries costs a seed guess per hash call after key generation. -/
theorem tableGame_le_clean (adversary : LeanXmss.Security.Adversary) (q : Nat) (hq : q < 2 ^ 256)
    (hbound : SeededBudget adversary q) :
    Pr{let x ← uniformMasterSeed >>= tableGame adversary}[x = true] ≤
      Pr{let x ← cleanGame adversary}[x = true] + ((q - keygenQueries : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  have hswap : (uniformMasterSeed >>= tableGame adversary) =ᵈ (do
      let d ← drawDerivations
      let p ← (simulateQ randomOracle (honestRun d).withQueryLog).run ∅
      let seed ← uniformMasterSeed
      (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary)
        (modelPublicKey d p.1) (modelSecretKey d p.1))).run' (overlay (progCache seed d) p.2)) := by
    unfold tableGame
    simp_rw [run_progCache, bind_map_left]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro d
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  refine (hswap.prEvent_eq (· = true)).trans_le ?_
  unfold cleanGame
  apply OracleComp.prEvent_bind_congr_le_add
  intro d _
  apply OracleComp.prEvent_bind_congr_le_add
  intro p hp
  exact probEvent_random_cache_change_le guessBound_seedHit _ (fun seed => overlay (progCache seed d) p.2) p.2
    (fun seed => agreeOutside_overlay_progCache seed d p.2) (q - keygenQueries)
    (cleanBudget adversary q hq hbound d hp).2 _

end XmssSecurity.Bridge
end

end
