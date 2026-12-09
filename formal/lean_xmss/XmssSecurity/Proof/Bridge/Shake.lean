module

public import LeanXmss.Statement
public import Common.UniformBytes
public import Common.AdvBudget
public import VCVio.OracleComp.QueryTracking.RandomOracle.HiddenSeed

/-!
# Eliminating SHAKE256

Key generation and the signer call SHAKE256 only on inputs that end with the secret key `S`:
`keysTag || A_keys || S` and `P || A_prf(e) || S`. Written as a label (the input without `S`) and
`S`, these calls are VCVio's hidden-seed derivations (`SecretEncoding`): the honest parts query
labels (`labGame`), and the real game answers a label `l` at the public point `l || S`. The ideal
game answers labels from an independent table and never reads `S`; the two differ only when the
adversary's own SHAKE256 call ends with `S`, at most `q` guesses of 256 bits
(`real_le_ideal`).

In parts:

* Moving the secret key
* Labels
* The game with labels
* Its SHAKE256 calls
* The real game against the ideal one
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.ShakeBridge

open LeanXmss HashSig Common.TwoHash

/-! ## Moving the secret key

`relabel S` answers every SHAKE256 call at its input with the last 32 bytes replaced by `S`. The
algorithms derive with `S'` what they derive with `S` once relabelled. -/

/-- A label: the 40 bytes of a SHAKE256 input before the secret key's 32. -/
abbrev Label := Vector UInt8 40

/-- The first 40 bytes of a SHAKE256 input, zeros past its end. -/
def labelOf (input : HashInput) : Label := Vector.ofFn fun i ↦ input.getD i 0

theorem labelOf_append (label rest : HashInput) (hlabel : label.length = 40) :
    (labelOf (label ++ rest)).toList = label := by
  apply List.ext_getElem (by simp [hlabel])
  intro i hi _
  simp only [labelOf, Vector.getElem_toList, Vector.getElem_ofFn]
  simp only [Vector.length_toList] at hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
    List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- Keccak-256 as asked; SHAKE256 at the input's label followed by `S`. -/
def relabel (secretKey : SecretKey) : QueryImpl TwoHash (OracleComp TwoHash)
  | .inl input => HasQuery.query (spec := HashSpec) (m := OracleComp TwoHash) input
  | .inr call => HasQuery.query (spec := ShakeCallSpec) (m := OracleComp TwoHash)
      ((labelOf call.1).toList ++ secretKey.bytes.toList, call.2)

attribute [local irreducible] Codeword.decode

variable (secretKey : SecretKey)

namespace Verification

open LeanXmss.Verification

theorem relabel_oracleHash (input : HashInput) :
    simulateQ (relabel secretKey) (oracleHashWithHash (m := OracleComp TwoHash) input) =
      oracleHashWithHash input := by
  rw [oracleHashWithHash, KeyGenerationAndSigning.simulateQ_hashQuery]
  rfl

theorem relabel_th (parameter : PublicParameter) (fields : AddressFields) (payload : HashInput) :
    simulateQ (relabel secretKey) (thWithHash (m := OracleComp TwoHash) parameter fields payload) =
      thWithHash parameter fields payload := by
  simp only [thWithHash, simulateQ_bind, simulateQ_pure, relabel_oracleHash]

theorem relabel_chainWalk (parameter : PublicParameter) (key : LeafIndex) (chainIdx : ChainIndex)
    (start steps : ℕ) (value : Digest) :
    simulateQ (relabel secretKey) (chainWalkWithHash (m := OracleComp TwoHash) parameter key
      chainIdx start steps value) = chainWalkWithHash parameter key chainIdx start steps value := by
  simp only [chainWalkWithHash, LeanXmss.simulateQ_walkChain, tweakableHashWithHash, relabel_th]

theorem relabel_leafHash (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    simulateQ (relabel secretKey) (leafHashWithHash (m := OracleComp TwoHash) parameter key
      endpoints) = leafHashWithHash parameter key endpoints :=
  relabel_th _ _ _ _

theorem relabel_messageDigest (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomizer) :
    simulateQ (relabel secretKey) (messageDigestWithHash (m := OracleComp TwoHash) parameter root
      key message randomness) = messageDigestWithHash parameter root key message randomness := by
  simp only [messageDigestWithHash, simulateQ_bind, simulateQ_pure, relabel_oracleHash]

theorem relabel_otsLeaf (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomizer) (values : ChainIndex → Digest) :
    simulateQ (relabel secretKey) (otsLeafWithHash (m := OracleComp TwoHash) parameter root key
      message randomness values) = otsLeafWithHash parameter root key message randomness values := by
  simp only [otsLeafWithHash, simulateQ_bind, relabel_messageDigest]
  congr 1; funext digest
  rcases Codeword.decode digest with _ | encoding
  · simp
  · simp only [simulateQ_bind, LeanXmss.simulateQ_sequenceFin, recoverChainWithHash,
      relabel_chainWalk, relabel_leafHash, simulateQ_pure]

theorem relabel_treeFold (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) (levels : ℕ) (value : Digest) :
    simulateQ (relabel secretKey) (treeFoldWithHash (m := OracleComp TwoHash) parameter key path
      levels value) = treeFoldWithHash parameter key path levels value := by
  simp only [treeFoldWithHash, LeanXmss.simulateQ_foldPath, tweakableHashWithHash, relabel_th]

theorem relabel_verify (publicKey : PublicKeyFields) (message : Message)
    (signature : SignatureFields) :
    simulateQ (relabel secretKey) (verifyWithHash (m := OracleComp TwoHash) publicKey message
      signature) = verifyWithHash publicKey message signature := by
  simp only [verifyWithHash, simulateQ_bind, relabel_otsLeaf]
  congr 1; funext leaf
  rcases leaf with _ | leaf
  · simp
  · simp only [simulateQ_bind, relabel_treeFold, simulateQ_pure]

end Verification

namespace KeyGenerationAndSigning

open LeanXmss.Verification LeanXmss.KeyGenerationAndSigning Verification

theorem relabel_shake (label : HashInput) (hlabel : label.length = 40) (other : SecretKey)
    (read : ShakeRead) :
    simulateQ (relabel secretKey) (shakeWithHash (m := OracleComp TwoHash)
      (label ++ other.bytes.toList) read) =
      shakeWithHash (label ++ secretKey.bytes.toList) read := by
  rw [shakeWithHash, simulateQ_shakeQuery]
  simp only [relabel]
  rw [labelOf_append _ _ hlabel]
  rfl

theorem relabel_deriveKeys (other : SecretKey) :
    simulateQ (relabel secretKey) (deriveKeysWithHash (m := OracleComp TwoHash) other) =
      deriveKeysWithHash secretKey := by
  simp only [deriveKeysWithHash, keysInput, simulateQ_map]
  rw [relabel_shake _ _ (by simp [keysTag, addressBytes, bigEndianBytes])]

theorem relabel_otsSecrets (parameter : PublicParameter) (key : LeafIndex) (other : SecretKey) :
    simulateQ (relabel secretKey) (otsSecretsWithHash (m := OracleComp TwoHash) parameter key
      other) = otsSecretsWithHash parameter key secretKey := by
  simp only [otsSecretsWithHash, otsInput, thInput, hasherInput, simulateQ_map]
  rw [relabel_shake _ _ (by simp [littleEndianBytes, addressBytes, bigEndianBytes])]

theorem relabel_oneTimePublicKey (parameter : PublicParameter) (key : LeafIndex)
    (other : SecretKey) :
    simulateQ (relabel secretKey) (oneTimePublicKeyWithHash (m := OracleComp TwoHash) parameter
      key other) = oneTimePublicKeyWithHash parameter key secretKey := by
  simp only [oneTimePublicKeyWithHash, simulateQ_bind, LeanXmss.simulateQ_sequenceFin,
    relabel_otsSecrets, relabel_chainWalk]

theorem relabel_otsSignFrom (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (other : SecretKey) (message : Message) (base : Randomizer) :
    ∀ attempts trial : ℕ,
      simulateQ (relabel secretKey) (otsSignFromWithHash (m := OracleComp TwoHash) parameter root
        key other message base attempts trial) =
        otsSignFromWithHash parameter root key secretKey message base attempts trial
  | 0, _ => by simp [otsSignFromWithHash_zero]
  | attempts + 1, trial => by
    simp only [otsSignFromWithHash_succ, simulateQ_bind, relabel_messageDigest]
    congr 1; funext digest
    rcases Codeword.decode digest with _ | encoding
    · exact relabel_otsSignFrom parameter root key other message base attempts _
    · simp only [simulateQ_bind, simulateQ_pure, relabel_otsSecrets,
        LeanXmss.simulateQ_sequenceFin, relabel_chainWalk]

theorem relabel_randomizerBase (prfKey : List UInt8) (parameter : PublicParameter)
    (message : Message) (key : LeafIndex) :
    simulateQ (relabel secretKey) (randomizerBaseWithHash (m := OracleComp TwoHash) prfKey
      parameter message key) = randomizerBaseWithHash prfKey parameter message key := by
  simp only [randomizerBaseWithHash, simulateQ_bind, simulateQ_pure, relabel_oracleHash]

theorem relabel_otsSign (parameter : PublicParameter) (prfKey : List UInt8) (root : Digest)
    (key : LeafIndex) (other : SecretKey) (message : Message) :
    simulateQ (relabel secretKey) (otsSignWithHash (m := OracleComp TwoHash) parameter prfKey root
      key other message) = otsSignWithHash parameter prfKey root key secretKey message := by
  simp only [otsSignWithHash, simulateQ_bind, relabel_randomizerBase, relabel_otsSignFrom]

theorem relabel_treeNode (parameter : PublicParameter) (other : SecretKey) (level index : ℕ) :
    simulateQ (relabel secretKey) (treeNodeWithHash (m := OracleComp TwoHash) parameter other level
      index) = treeNodeWithHash parameter secretKey level index := by
  simp only [treeNodeWithHash, LeanXmss.simulateQ_buildTree, simulateQ_bind,
    relabel_oneTimePublicKey, relabel_leafHash, tweakableHashWithHash, relabel_th]

theorem relabel_treePath (parameter : PublicParameter) (other : SecretKey) (key : LeafIndex) :
    simulateQ (relabel secretKey) (treePathWithHash (m := OracleComp TwoHash) parameter other
      key) = treePathWithHash parameter secretKey key := by
  simp only [treePathWithHash, LeanXmss.simulateQ_sequenceFin, relabel_treeNode]

/-- The signer key with another secret key. -/
def withSecretKey (key : SignerKey) : SignerKey := { key with secretKey := secretKey }

theorem relabel_keygen (other : SecretKey) :
    simulateQ (relabel secretKey) (keygenWithHash (m := OracleComp TwoHash) other) =
      (fun keys ↦ (keys.1, withSecretKey other keys.2)) <$> keygenWithHash secretKey := by
  simp only [keygenWithHash, deriveSignerKey, simulateQ_bind, simulateQ_pure, relabel_deriveKeys,
    relabel_treeNode, map_bind, map_pure, withSecretKey, bind_assoc, pure_bind]

theorem keygen_withSecretKey :
    keygenWithHash (m := OracleComp TwoHash) secretKey =
      (fun keys ↦ (keys.1, withSecretKey secretKey keys.2)) <$> keygenWithHash secretKey := by
  simp only [keygenWithHash, deriveSignerKey, map_bind, map_pure, withSecretKey, bind_assoc,
    pure_bind]

theorem relabel_sign (key : SignerKey) (index : LeafIndex) (message : Message) :
    simulateQ (relabel secretKey) (signWithHash (m := OracleComp TwoHash) key index message) =
      signWithHash (withSecretKey secretKey key) index message := by
  simp only [signWithHash, simulateQ_bind, relabel_otsSign, withSecretKey]
  congr 1; funext signed
  rcases signed with _ | ⟨randomness, values⟩
  · simp
  · simp only [simulateQ_bind, simulateQ_pure, relabel_treePath]

end KeyGenerationAndSigning

/-! ## Labels

The honest parts query a SHAKE256 label `l` as a derivation (`lab`); under the secret key `S` the
real game reads it at the public point `l || S` (`encoding`). -/

/-- The public oracles: Keccak-256, SHAKE256. -/
abbrev Pub := RoSpec HashOutput ShakeOutput

/-- The world with SHAKE256 labels: coins, the public oracles, and derivations. -/
abbrev LWorld := Pub.withDerivations Label ShakeOutput

/-- A label `l` is read at the SHAKE256 input `l || S`. -/
def encoding : SecretEncoding Pub SecretKey Label ShakeOutput where
  enc secretKey label := .inr (label.toList ++ secretKey.bytes.toList)
  range_eq _ _ := rfl
  injective _ _ _ h := Vector.toList_inj.mp (List.append_cancel_right (Sum.inr.inj h))

/-- Keccak-256 public; SHAKE256 the derivation of the input's label, read as the call reads it. -/
def lab : QueryImpl TwoHash (OracleComp LWorld)
  | .inl input => liftM (LWorld.query (.inl (.inr (.inl input))))
  | .inr call => cut call.2 <$> (liftM (LWorld.query (.inr (labelOf call.1))) :
      OracleComp LWorld ShakeOutput)

theorem derive_lab (t : TwoHash.Domain) :
    simulateQ (encoding.deriveImpl secretKey) (lab t) =
      simulateQ (hashW cut) (relabel secretKey t) := by
  rcases t with input | ⟨input, read⟩
  · simp only [lab, relabel]
    simp [SecretEncoding.deriveImpl]
    rfl
  · simp only [lab, relabel]
    simp [SecretEncoding.deriveImpl, encoding]
    rfl

theorem derive_simulateQ_lab {α : Type} (computation : OracleComp TwoHash α) :
    simulateQ (encoding.deriveImpl secretKey) (simulateQ lab computation) =
      simulateQ (hashW cut) (simulateQ (relabel secretKey) computation) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  exact congrArg (simulateQ · computation) (funext (derive_lab secretKey))

/-! ## The game with labels -/

/-- A writer simulation, then a simulation of what it runs, is the writer simulation of the
composed steps. -/
theorem simulateQ_writer_run {ι ι₁ ι₂ : Type} {spec : OracleSpec ι} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {L : Type} [EmptyCollection L] [Append L] [LawfulAppend L]
    (D : QueryImpl spec₁ (OracleComp spec₂)) (so : QueryImpl spec (WriterT L (OracleComp spec₁)))
    (so' : QueryImpl spec (WriterT L (OracleComp spec₂)))
    (h : ∀ t, simulateQ D (so t).run = (so' t).run) {α : Type} (oa : OracleComp spec α) :
    simulateQ D (simulateQ so oa).run = (simulateQ so' oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, WriterT.run_bind', h, ih, simulateQ_map]

noncomputable abbrev scheme := RandomPermutationModel.schemeWithHash

/-- The secret key of the game with labels; it reads none of it. -/
def secretKey0 : SecretKey := ⟨Vector.replicate 32 0⟩

variable (main : PublicKeyFields →
  OracleComp (World HashOutput ShakeOutput + SigningOracleSpecFields) ForgeryFields)

/-- The ROM game after the secret key's draw. -/
noncomputable def realRest : OracleComp (World HashOutput ShakeOutput) Bool := do
  let (pk, sk) ← simulateQ (hashW cut) (scheme.keygen secretKey)
  let ((forgery, log) : ForgeryFields × QueryLog SigningOracleSpecFields) ←
    (simulateQ (QueryImpl.ofLift (World HashOutput ShakeOutput)
      (WriterT (QueryLog SigningOracleSpecFields) (OracleComp (World HashOutput ShakeOutput))) +
      signingOracle cut scheme sk) (main pk)).run
  let verified ← simulateQ (hashW cut) (scheme.verify pk forgery)
  return scheme.win log forgery && verified

theorem romGame_eq : romGame cut scheme main = liftM scheme.sample >>= fun secretKey ↦
    realRest secretKey main := rfl

/-- The adversary's queries of the world, forwarded. -/
def forwardL : QueryImpl (World HashOutput ShakeOutput)
    (WriterT (QueryLog SigningOracleSpecFields) (OracleComp LWorld)) :=
  fun t ↦ (liftM (LWorld.query (.inl t)) : OracleComp LWorld _)

/-- The signer with labels. -/
noncomputable def signingL (sk : SignerKey) : QueryImpl SigningOracleSpecFields
    (WriterT (QueryLog SigningOracleSpecFields) (OracleComp LWorld)) :=
  QueryImpl.withLogging fun request ↦ simulateQ lab (scheme.sign sk request)

/-- **The game with labels**: the honest parts query labels, from the secret key `secretKey0`. -/
noncomputable def labGame : OracleComp LWorld Bool := do
  let (pk, sk) ← simulateQ lab (scheme.keygen secretKey0)
  let ((forgery, log) : ForgeryFields × QueryLog SigningOracleSpecFields) ←
    (simulateQ (forwardL + signingL sk) (main pk)).run
  let verified ← simulateQ lab (scheme.verify pk forgery)
  return scheme.win log forgery && verified

theorem derive_labGame :
    simulateQ (encoding.deriveImpl secretKey) (labGame main) = realRest secretKey main := by
  unfold labGame realRest
  simp only [simulateQ_bind, simulateQ_pure, derive_simulateQ_lab]
  rw [show scheme.keygen secretKey0 = KeyGenerationAndSigning.keygenWithHash secretKey0 from rfl,
    KeyGenerationAndSigning.relabel_keygen, simulateQ_map, bind_map_left]
  conv_rhs => rw [show scheme.keygen secretKey = KeyGenerationAndSigning.keygenWithHash secretKey
    from rfl, KeyGenerationAndSigning.keygen_withSecretKey, simulateQ_map, bind_map_left]
  refine bind_congr fun keys ↦ ?_
  dsimp only
  rw [simulateQ_writer_run _ _ (QueryImpl.ofLift (World HashOutput ShakeOutput)
      (WriterT (QueryLog SigningOracleSpecFields) (OracleComp (World HashOutput ShakeOutput))) +
      signingOracle cut scheme (KeyGenerationAndSigning.withSecretKey secretKey keys.2))]
  · refine bind_congr fun result ↦ ?_
    rw [show scheme.verify keys.1 result.1 = LeanXmss.Verification.verifyWithHash keys.1
      result.1.message result.1.signature from rfl, Verification.relabel_verify]
  · rintro (t | request)
    · simp [forwardL, SecretEncoding.deriveImpl]
      rfl
    · simp only [signingL, signingOracle, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply,
        simulateQ_bind, simulateQ_pure, derive_simulateQ_lab]
      rw [show scheme.sign _ request = KeyGenerationAndSigning.signWithHash _ request.leafIndex
        request.message from rfl, KeyGenerationAndSigning.relabel_sign]
      rfl

/-! ## Its SHAKE256 calls

The honest parts call SHAKE256 only through labels: the game's public SHAKE256 calls are the
adversary's own. -/

/-- A query of the world's first summand, by a predicate on it. -/
def OnW {ιW ιS : Type} (pW : ιW → Prop) : ιW ⊕ ιS → Prop
  | .inl w => pW w
  | .inr _ => False

instance {ιW ιS : Type} (pW : ιW → Prop) [DecidablePred pW] :
    DecidablePred (OnW (ιS := ιS) pW)
  | .inl w => inferInstanceAs (Decidable (pW w))
  | .inr _ => inferInstanceAs (Decidable False)

/-- An adversary's SHAKE256 call. -/
abbrev AdvShake (t : (World HashOutput ShakeOutput).Domain) : Prop := (t matches .inr (.inr _)) = true

/-- A public SHAKE256 call of the game with labels. -/
abbrev ShakeQuery (t : LWorld.Domain) : Prop := (t matches .inl (.inr (.inr _))) = true

theorem lab_bound {α : Type} (computation : OracleComp TwoHash α) :
    IsQueryBoundP (simulateQ lab computation) ShakeQuery 0 := by
  induction computation using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    have h0 : IsQueryBoundP (lab t) ShakeQuery 0 := by
      rcases t with input | call
      · simp [lab, ShakeQuery]
      · simp [lab, ShakeQuery, isQueryBoundP_map_iff]
    simpa using isQueryBoundP_bind h0 fun u _ ↦ ih u

/-- A computation of the world and requests, its world queries forwarded and its requests
answered without `pV`-queries, makes as many `pV`-queries as it makes `pW`-queries. -/
theorem writer_run_bound {ιW ιS ιV : Type} {W : OracleSpec ιW} {S : OracleSpec ιS}
    {V : OracleSpec ιV} (pW : ιW → Prop) [DecidablePred pW] (pV : ιV → Prop) [DecidablePred pV]
    {L : Type} [EmptyCollection L] [Append L] [LawfulAppend L]
    (so : QueryImpl (W + S) (WriterT L (OracleComp V)))
    (hfwd : ∀ t, IsQueryBoundP (so (.inl t)).run pV (if pW t then 1 else 0))
    (hsign : ∀ t, IsQueryBoundP (so (.inr t)).run pV 0) {α : Type} (comp : OracleComp (W + S) α) :
    ∀ q, IsQueryBoundP comp (OnW pW) q → IsQueryBoundP (simulateQ so comp).run pV q := by
  induction comp using OracleComp.inductionOn with
  | pure value => exact fun _ _ ↦ by simp
  | query_bind t next ih =>
    intro q hq
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_query_bind]
    change IsQueryBoundP ((so t).run >>= fun x ↦ (fun y ↦ (y.1, x.2 ++ y.2)) <$>
      (simulateQ so (next x.1)).run) pV q
    rcases t with w | r
    · by_cases hw : pW w
      · have hpos : 0 < q := hq.1.resolve_left (not_not.2 hw)
        have hnext : ∀ u, IsQueryBoundP (next u) (OnW pW) (q - 1) := fun u ↦ by
          simpa [OnW, hw] using hq.2 u
        refine (isQueryBoundP_bind (hfwd w) fun x _ ↦
          (isQueryBoundP_map_iff _ _ _).2 (ih x.1 _ (hnext x.1))).mono ?_
        simp only [hw, ite_true]
        omega
      · have hnext : ∀ u, IsQueryBoundP (next u) (OnW pW) q := fun u ↦ by
          simpa [OnW, hw] using hq.2 u
        refine (isQueryBoundP_bind (hfwd w) fun x _ ↦
          (isQueryBoundP_map_iff _ _ _).2 (ih x.1 _ (hnext x.1))).mono ?_
        simp [hw]
    · have hnext : ∀ u, IsQueryBoundP (next u) (OnW pW) q := fun u ↦ by
        simpa [OnW] using hq.2 u
      exact (isQueryBoundP_bind (hsign r) fun x _ ↦
        (isQueryBoundP_map_iff _ _ _).2 (ih x.1 _ (hnext x.1))).mono (by omega)

theorem labGame_bound (q : ℕ) (hq : ∀ pk, IsQueryBoundP (main pk) (OnW AdvShake) q) :
    IsQueryBoundP (labGame main) ShakeQuery q := by
  have hpure : ∀ {α : Type} (computation : OracleComp TwoHash α) {β : Type} (f : α → β),
      IsQueryBoundP (simulateQ lab computation >>= fun a ↦ (pure (f a) : OracleComp LWorld β))
        ShakeQuery 0 := fun computation _ f ↦
    (isQueryBoundP_bind (n := 0) (m := 0) (lab_bound computation) fun _ _ ↦ by simp)
  unfold labGame
  refine (isQueryBoundP_bind (n := 0) (m := q) (lab_bound _) fun keys _ ↦ ?_).mono (by omega)
  obtain ⟨pk, sk⟩ := keys
  dsimp only
  refine (isQueryBoundP_bind (n := q) (m := 0) (writer_run_bound AdvShake ShakeQuery _
    (fun t ↦ ?_) (fun request ↦ ?_) (main pk) q (hq pk)) fun result _ ↦ ?_).mono (by omega)
  · rcases t with n | input | input <;> simp [forwardL, AdvShake, ShakeQuery]
  · simp only [signingL, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply]
    exact hpure _ _
  · exact hpure _ _

/-! ## The real game against the ideal one -/

/-- A public point names at most one secret key: its last 32 bytes. -/
theorem guess_le (t : Pub.Domain) :
    Pr{let secretKey ← sampleSecretKeyVcv}[t ∈ Set.range (encoding.enc secretKey)] ≤
      ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [sampleSecretKeyVcv, prEvent_map]
  refine (HashSig.probEvent_uniformBytes_le 32 _ fun x y hx hy ↦ ?_).trans (by norm_num)
  obtain ⟨l, hl⟩ := hx
  obtain ⟨l', hl'⟩ := hy
  have h : l.toList ++ x.toList = l'.toList ++ y.toList := Sum.inr.inj (hl.trans hl'.symm)
  exact Vector.toList_inj.mp (List.append_inj' h (by simp)).2

theorem run'_realRest :
    (simulateQ Pub.romImpl (liftM scheme.sample >>= fun secretKey ↦ realRest secretKey main)).run'
        ∅ =
      sampleSecretKeyVcv >>= fun secretKey ↦
        Prod.fst <$> (simulateQ (encoding.realImpl secretKey) (labGame main)).run ∅ := by
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run,
    bind_map_left, map_bind]
  refine bind_congr fun secretKey ↦ ?_
  rw [SecretEncoding.realImpl, QueryImpl.simulateQ_compose, derive_labGame]

/-- **SHAKE256 eliminated**: the ROM game is won at most as often as the game with labels against
the ideal derivations, plus a guess of the 256-bit secret key per SHAKE256 call of the
adversary. -/
theorem real_le_ideal (q : ℕ) (hq : ∀ pk, IsQueryBoundP (main pk) (OnW AdvShake) q) :
    Pr{let r ← romExperiment cut scheme main}[r.1 = true] ≤
      Pr{let z ← (simulateQ (SecretEncoding.idealImpl Pub Label ShakeOutput)
        (labGame main)).run (∅, ∅)}[z.1 = true] + q * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [prob_romExperiment, romGame_eq, run'_realRest]
  have h := encoding.prEvent_realImpl_le_add_mul (ms := sampleSecretKeyVcv) guess_le
    (p := ShakeQuery) (fun _ _ ↦ rfl) (labGame_bound main q hq) (fun _ z ↦ z.1 = true)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
  · congr 1
    dsimp only
    exact OracleComp.prEvent_bind_const _ _

/-! ## The labels drawn in advance

The ideal game's two lazy oracles are one on the joint cache (`collapse`). The labels form a
finite part of it, drawn in advance as a uniform table `g` (`Common.run'_romImpl_evalDistEq_eager`);
a table entry is never cached, so the labels are then lookups in `g` (`eager_run`). -/

/-- The derivations' oracle. -/
abbrev LabSpec := Label →ₒ ShakeOutput

/-- Coins, then the public oracles and the labels as one. -/
abbrev JWorld := Common.EagerSpec Pub Label ShakeOutput

/-- The labels' world, reassociated. -/
def assoc : QueryImpl LWorld (OracleComp JWorld)
  | .inl (.inl n) => liftM (JWorld.query (.inl n))
  | .inl (.inr t) => liftM (JWorld.query (.inr (.inl t)))
  | .inr l => liftM (JWorld.query (.inr (.inr l)))

theorem collapse {α : Type} (oa : OracleComp LWorld α)
    (st : SecretEncoding.SplitCache Pub Label ShakeOutput) :
    Prod.map id (QueryCache.addEquiv Pub LabSpec) <$>
        (simulateQ (SecretEncoding.idealImpl Pub Label ShakeOutput) oa).run st =
      (simulateQ (Pub + LabSpec).romImpl (simulateQ assoc oa)).run
        (QueryCache.addEquiv Pub LabSpec st) := by
  rw [← QueryImpl.simulateQ_compose]
  refine map_run_simulateQ_eq_of_query_map_eq _ _ _ (fun t st ↦ ?_) oa st
  rcases t with (n | t) | l
  · simp [QueryImpl.apply_compose, assoc, SecretEncoding.idealImpl, unifFwdImpl]
  · simp only [QueryImpl.apply_compose, assoc, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, QueryImpl.add_apply_inr]
    rw [← QueryImpl.run_parallelStateT_randomOracle_map_eq]
    simp [SecretEncoding.idealImpl, QueryImpl.parallelStateT, Functor.map_map, Prod.map]
  · simp only [QueryImpl.apply_compose, assoc, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, QueryImpl.add_apply_inr]
    rw [← QueryImpl.run_parallelStateT_randomOracle_map_eq]
    simp [SecretEncoding.idealImpl, QueryImpl.parallelStateT, Functor.map_map, Prod.map]

/-- Every label. -/
abbrev AllLabels (_ : Label) : Prop := True

/-- Coins and public queries forwarded; a label read in the table `g`. -/
def labT (g : {l : Label // AllLabels l} → ShakeOutput) :
    QueryImpl LWorld (OracleComp (World HashOutput ShakeOutput))
  | .inl t => liftM ((World HashOutput ShakeOutput).query t)
  | .inr l => pure (g ⟨l, trivial⟩)

theorem eager_run (g : {l : Label // AllLabels l} → ShakeOutput) {α : Type}
    (oa : OracleComp LWorld α) (c : Pub.QueryCache) :
    Prod.map id QueryCache.fst <$>
        (simulateQ (Common.eagerImpl AllLabels g) (simulateQ assoc oa)).run
          (QueryCache.addEquiv Pub LabSpec (c, ∅)) =
      (simulateQ Pub.romImpl (simulateQ (labT g) oa)).run c := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine map_run_simulateQ_eq_of_query_map_eq_inv' _ _
    (fun s : (Pub + LabSpec).QueryCache ↦ ∀ l, s (.inr l) = none) QueryCache.fst
    (fun t s hs y hy ↦ ?_) (fun t s hs ↦ ?_) oa _ (fun _ ↦ rfl)
  · rcases t with (n | t) | l
    · simp [QueryImpl.apply_compose, assoc, Common.eagerImpl, Common.unifFwd_run] at hy
      obtain ⟨_, rfl⟩ := hy
      exact hs
    · simp only [QueryImpl.apply_compose, assoc, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, Common.eagerImpl] at hy
      rcases Common.mem_support_randomOracle_run hy with h | ⟨v, h⟩
      · rw [h]; exact hs
      · intro l; rw [h, QueryCache.cacheQuery_of_ne _ _ (by simp)]; exact hs l
    · simp [QueryImpl.apply_compose, assoc, Common.eagerImpl] at hy
      rw [hy]; exact hs
  · rcases t with (n | t) | l
    · simp [QueryImpl.apply_compose, assoc, labT, Common.eagerImpl, unifFwdImpl]
    · simp only [QueryImpl.apply_compose, assoc, labT, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, Common.eagerImpl, QueryImpl.add_apply_inr]
      have key : s = QueryCache.addEquiv Pub LabSpec (s.fst, s.snd) :=
        ((QueryCache.addEquiv Pub LabSpec).apply_symm_apply s).symm
      have hfst : ∀ (x : Pub.QueryCache) (y : LabSpec.QueryCache),
          (QueryCache.addEquiv Pub LabSpec (x, y)).fst = x := fun _ _ ↦ rfl
      conv_lhs => rw [key, ← QueryImpl.run_parallelStateT_randomOracle_map_eq]
      simp [QueryImpl.parallelStateT, Functor.map_map, Prod.map, hfst]
    · simp [QueryImpl.apply_compose, assoc, labT, Common.eagerImpl, hs l]

/-- **The labels drawn in advance**: the ideal game is the public random oracles' game with the
labels read in a uniform table. -/
theorem ideal_eq_table :
    Pr{let z ← (simulateQ (SecretEncoding.idealImpl Pub Label ShakeOutput)
        (labGame main)).run (∅, ∅)}[z.1 = true] =
      Pr{let b ← ($ᵗ ({l : Label // AllLabels l} → ShakeOutput) : ProbComp _) >>= fun g ↦
        (simulateQ Pub.romImpl (simulateQ (labT g) (labGame main))).run' ∅}[b = true] := by
  have h := congrArg (fun p ↦ Prod.fst <$> p) (collapse (labGame main) (∅, ∅))
  simp only [Functor.map_map, Prod.map_fst, id_eq, QueryCache.addEquiv_empty] at h
  rw [show Pr{let z ← (simulateQ (SecretEncoding.idealImpl Pub Label ShakeOutput)
      (labGame main)).run (∅, ∅)}[z.1 = true] = Pr{let b ← Prod.fst <$>
        (simulateQ (SecretEncoding.idealImpl Pub Label ShakeOutput) (labGame main)).run (∅, ∅)}[
          b = true] by simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind],
    h, ← StateT.run'_eq]
  refine ((Common.run'_romImpl_evalDistEq_eager AllLabels _ _).prEvent_eq _).trans ?_
  refine congrArg (fun mx : ProbComp Bool ↦ Pr{let b ← mx}[b = true]) (bind_congr fun g ↦ ?_)
  have h2 := congrArg (fun p ↦ Prod.fst <$> p) (eager_run g (labGame main) ∅)
  simp only [Functor.map_map, Prod.map_fst, id_eq, QueryCache.addEquiv_empty] at h2
  rw [StateT.run'_eq, StateT.run'_eq, h2]

/-! ## The adversary's SHAKE256, internalized

After the labels, only the adversary calls the public SHAKE256 oracle. Its lazy answers can be
drawn by the adversary itself, with a cache of its own (`intS`): the game becomes one in the world
of coins and Keccak-256 alone (`internalize_run`). -/

/-- The public SHAKE256 oracle. -/
abbrev ShakeP := List UInt8 →ₒ ShakeOutput

/-- Coins and Keccak-256 forwarded; SHAKE256 a lazy random oracle on a cache of its own, drawn
with coins. -/
noncomputable def intS : QueryImpl (World HashOutput ShakeOutput)
    (StateT ShakeP.QueryCache (OracleComp OracleWorld))
  | .inl n => liftM (OracleWorld.query (.inl n))
  | .inr (.inl m) => liftM (OracleWorld.query (.inr m))
  | .inr (.inr m) => StateT.mk fun c ↦ liftM ((ShakeP.randomOracle m).run c)

theorem internalize_run {α : Type} (oa : OracleComp (World HashOutput ShakeOutput) α)
    (cS : ShakeP.QueryCache) (cK : HashSpec.QueryCache) :
    (fun z ↦ (z.1.1, QueryCache.addEquiv HashSpec ShakeP (z.2, z.1.2))) <$>
        (simulateQ HashSpec.romImpl ((simulateQ intS oa).run cS)).run cK =
      (simulateQ Pub.romImpl oa).run (QueryCache.addEquiv HashSpec ShakeP (cK, cS)) := by
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map]
  have h := map_run_simulateQ_eq_of_query_map_eq
    (HashSpec.romImpl.mapStateTBase intS).flattenStateT Pub.romImpl
    (fun p ↦ QueryCache.addEquiv HashSpec ShakeP (p.2, p.1)) (fun t p ↦ ?_) oa (cS, cK)
  · rw [← h]
    rfl
  · obtain ⟨cS, cK⟩ := p
    rcases t with n | m | m
    · simp [intS, unifFwdImpl]
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, intS]
      rw [show (Pub.romImpl (.inr (.inl m))) = Pub.randomOracle (.inl m) from rfl,
        ← QueryImpl.run_parallelStateT_randomOracle_map_eq]
      simp [QueryImpl.parallelStateT, Functor.map_map, Prod.map]
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, intS]
      rw [show (Pub.romImpl (.inr (.inr m))) = Pub.randomOracle (.inr m) from rfl,
        ← QueryImpl.run_parallelStateT_randomOracle_map_eq]
      simp [QueryImpl.parallelStateT, Functor.map_map, Prod.map,
        OracleSpec.simulateQ_romImpl_liftM_run]

/-! ## The game with one hash

With the labels read in `g` and SHAKE256 internalized, the game is one of coins and Keccak-256
(`game1`): the honest parts read SHAKE256 in `g` (`tabH`), the adversary `adv1` draws its own. -/

variable (g : {l : Label // AllLabels l} → ShakeOutput)

/-- Keccak-256 queried, SHAKE256 read in the table `g`. -/
def tabH : QueryImpl TwoHash (OracleComp HashSpec)
  | .inl m => liftM (HashSpec.query m)
  | .inr call => pure (cut call.2 (g ⟨labelOf call.1, trivial⟩))

theorem honest_run {α : Type} (computation : OracleComp TwoHash α) (c : ShakeP.QueryCache) :
    (simulateQ intS (simulateQ (labT g) (simulateQ lab computation))).run c =
      (·, c) <$> (liftM (simulateQ (tabH g) computation) : OracleComp OracleWorld α) := by
  induction computation using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with m | call
    · simp [lab, labT, intS, tabH, ih]
      rfl
    · simp [lab, labT, tabH, ih]

/-- A computation lifted into the left summand. -/
def liftLeft {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {β : Type}
    (X : OracleComp spec₁ β) : OracleComp (spec₁ + spec₂) β :=
  X.liftComp (spec₁ + spec₂)

/-- The adversary's SHAKE256 calls answered by a lazy random oracle of its own. -/
noncomputable def intA : QueryImpl (World HashOutput ShakeOutput + SigningOracleSpecFields)
    (StateT ShakeP.QueryCache (OracleComp (OracleWorld + SigningOracleSpecFields)))
  | .inl t => StateT.mk fun c ↦ liftLeft ((intS t).run c)
  | .inr request => liftM ((OracleWorld + SigningOracleSpecFields).query (.inr request))

/-- **The one-hash adversary**: the adversary with its SHAKE256 internalized. -/
noncomputable def adv1 (pk : PublicKeyFields) :
    OracleComp (OracleWorld + SigningOracleSpecFields) ForgeryFields :=
  (simulateQ intA (main pk)).run' ∅

/-- The signer with SHAKE256 read in `g`. -/
noncomputable def signing1 (sk : SignerKey) : QueryImpl SigningOracleSpecFields
    (WriterT (QueryLog SigningOracleSpecFields) (OracleComp OracleWorld)) :=
  QueryImpl.withLogging fun request ↦ liftM (simulateQ (tabH g) (scheme.sign sk request))

/-- **The game with one hash**, against a one-hash adversary. -/
noncomputable def game1
    (main1 : PublicKeyFields → OracleComp (OracleWorld + SigningOracleSpecFields) ForgeryFields) :
    OracleComp OracleWorld Bool := do
  let (pk, sk) ← (liftM (simulateQ (tabH g) (scheme.keygen secretKey0)) : OracleComp OracleWorld _)
  let ((forgery, log) : ForgeryFields × QueryLog SigningOracleSpecFields) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningOracleSpecFields) (OracleComp OracleWorld)) + signing1 g sk)
      (main1 pk)).run
  let verified ← (liftM (simulateQ (tabH g) (scheme.verify pk forgery)) : OracleComp OracleWorld _)
  return scheme.win log forgery && verified

theorem run_writer_liftComp (sk : SignerKey) {β : Type} (X : OracleComp OracleWorld β) :
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningOracleSpecFields) (OracleComp OracleWorld)) + signing1 g sk)
        (liftLeft X)).run = (·, ∅) <$> X := by
  have h := QueryImpl.simulateQ_add_liftComp_left (QueryImpl.ofLift OracleWorld
    (WriterT (QueryLog SigningOracleSpecFields) (OracleComp OracleWorld))) (signing1 g sk) X
  exact (congrArg WriterT.run h).trans (Common.SufCma.run_simulateQ_ofLift_writer X)

/-- The signer with labels read in `g`. -/
noncomputable def signingT (sk : SignerKey) : QueryImpl SigningOracleSpecFields
    (WriterT (QueryLog SigningOracleSpecFields) (OracleComp (World HashOutput ShakeOutput))) :=
  QueryImpl.withLogging fun request ↦ simulateQ (labT g) (simulateQ lab (scheme.sign sk request))

/-- The adversary's world queries, forwarded. -/
def forward2 : QueryImpl (World HashOutput ShakeOutput)
    (WriterT (QueryLog SigningOracleSpecFields) (OracleComp (World HashOutput ShakeOutput))) :=
  QueryImpl.ofLift _ _

theorem adversary_run (sk : SignerKey) (pk : PublicKeyFields) (c : ShakeP.QueryCache) :
    (simulateQ intS (simulateQ (labT g) (simulateQ (forwardL + signingL sk) (main pk)).run)).run c =
      (fun z ↦ ((z.1.1, z.2), z.1.2)) <$> (simulateQ (QueryImpl.ofLift OracleWorld
        (WriterT (QueryLog SigningOracleSpecFields) (OracleComp OracleWorld)) + signing1 g sk)
          ((simulateQ intA (main pk)).run c)).run := by
  rw [simulateQ_writer_run (labT g) (forwardL + signingL sk) (forward2 + signingT g sk)]
  · have h := Common.SufCma.simulateQ_state_writer_comm intA (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningOracleSpecFields) (OracleComp OracleWorld)) + signing1 g sk)
      (QueryImpl.id' OracleWorld) (forward2 + signingT g sk) intS ?_ (main pk) c
    · rw [simulateQ_id'] at h
      rw [h, Functor.map_map]
      simp
    · rintro (t | request) s
      · simp only [intA, StateT.run_mk, QueryImpl.add_apply_inl, forward2, QueryImpl.ofLift_apply]
        rw [simulateQ_id', run_writer_liftComp, Common.SufCma.run_liftM_query_writer]
        simp [Functor.map_map]
      · rw [simulateQ_id']
        simp [intA, forward2, signingT, signing1, honest_run]
  · rintro (t | request)
    · simp [forwardL, forward2, labT]
      rfl
    · simp only [signingL, signingT, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply,
        simulateQ_bind, simulateQ_pure]

theorem intS_labGame :
    (simulateQ intS (simulateQ (labT g) (labGame main))).run' ∅ = game1 g (adv1 main) := by
  unfold labGame game1 adv1
  simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, honest_run,
    bind_map_left, map_bind]
  refine bind_congr fun keys ↦ ?_
  obtain ⟨pk, sk⟩ := keys
  dsimp only
  rw [adversary_run, bind_map_left, simulateQ_map, WriterT.run_map, bind_map_left]
  refine bind_congr fun result ↦ ?_
  simp

/-- **The game with one hash**: with the labels read in `g`, the game of the public random
oracles is the one-hash game against `adv1`. -/
theorem labT_eq_game1 :
    (simulateQ Pub.romImpl (simulateQ (labT g) (labGame main))).run' ∅ =
      (simulateQ HashSpec.romImpl (game1 g (adv1 main))).run' ∅ := by
  have h := congrArg (fun p ↦ Prod.fst <$> p) (internalize_run (simulateQ (labT g) (labGame main))
    ∅ ∅)
  simp only [Functor.map_map, QueryCache.addEquiv_empty] at h
  rw [StateT.run'_eq, ← h, ← intS_labGame, StateT.run'_eq, StateT.run'_eq, simulateQ_map,
    StateT.run_map, Functor.map_map]

/-- **SHAKE256 eliminated**: the ROM game is won at most as often as the one-hash game over a
uniform table of the labels' answers against `adv1`, plus a guess of the secret key per SHAKE256 call
of the adversary. -/
theorem real_le_game1 (q : ℕ) (hq : ∀ pk, IsQueryBoundP (main pk) (OnW AdvShake) q) :
    Pr{let r ← romExperiment cut scheme main}[r.1 = true] ≤
      Pr{let b ← ($ᵗ ({l : Label // AllLabels l} → ShakeOutput) : ProbComp _) >>= fun g ↦
        (simulateQ HashSpec.romImpl (game1 g (adv1 main))).run' ∅}[b = true] +
        q * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
  refine (real_le_ideal main q hq).trans (le_of_eq ?_)
  rw [ideal_eq_table]
  simp_rw [labT_eq_game1]

/-! ## The one-hash algorithms

Under `tabH g` the algorithms are themselves over Keccak-256 alone, SHAKE256 read in `g`
(`TabM g`). -/

/-- Keccak-256 queried, SHAKE256 read in the table `g`: `OracleComp HashSpec` with SHAKE256's
answers in `g`. -/
def TabM (_ : {l : Label // AllLabels l} → ShakeOutput) : Type → Type := OracleComp HashSpec

instance : Monad (TabM g) := inferInstanceAs (Monad (OracleComp HashSpec))

instance : LawfulMonad (TabM g) := inferInstanceAs (LawfulMonad (OracleComp HashSpec))

instance : HasQuery HashSpec (TabM g) := inferInstanceAs (HasQuery HashSpec (OracleComp HashSpec))

instance : HasQuery ShakeCallSpec (TabM g) :=
  ⟨fun call ↦ (pure (cut call.2 (g ⟨labelOf call.1, trivial⟩)) : OracleComp HashSpec _)⟩

namespace Tab

open LeanXmss.Verification LeanXmss.KeyGenerationAndSigning

theorem oracleHash (input : HashInput) :
    simulateQ (tabH g) (oracleHashWithHash (m := OracleComp TwoHash) input) =
      oracleHashWithHash (m := OracleComp HashSpec) input := by
  rw [oracleHashWithHash, simulateQ_hashQuery]
  rfl

theorem th (parameter : PublicParameter) (fields : AddressFields) (payload : HashInput) :
    simulateQ (tabH g) (thWithHash (m := OracleComp TwoHash) parameter fields payload) =
      thWithHash (m := OracleComp HashSpec) parameter fields payload := by
  simp only [thWithHash, simulateQ_bind, simulateQ_pure, oracleHash]

theorem chainWalk (parameter : PublicParameter) (key : LeafIndex) (chainIdx : ChainIndex)
    (start steps : ℕ) (value : Digest) :
    simulateQ (tabH g) (chainWalkWithHash (m := OracleComp TwoHash) parameter key chainIdx start
      steps value) =
      chainWalkWithHash (m := OracleComp HashSpec) parameter key chainIdx start steps value := by
  simp only [chainWalkWithHash, LeanXmss.simulateQ_walkChain, tweakableHashWithHash, th]

theorem leafHash (parameter : PublicParameter) (key : LeafIndex) (endpoints : ChainIndex → Digest) :
    simulateQ (tabH g) (leafHashWithHash (m := OracleComp TwoHash) parameter key endpoints) =
      leafHashWithHash (m := OracleComp HashSpec) parameter key endpoints :=
  th _ _ _ _

theorem messageDigest (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomizer) :
    simulateQ (tabH g) (messageDigestWithHash (m := OracleComp TwoHash) parameter root key message
      randomness) =
      messageDigestWithHash (m := OracleComp HashSpec) parameter root key message randomness := by
  simp only [messageDigestWithHash, simulateQ_bind, simulateQ_pure, oracleHash]

theorem otsLeaf (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomizer) (values : ChainIndex → Digest) :
    simulateQ (tabH g) (otsLeafWithHash (m := OracleComp TwoHash) parameter root key message
      randomness values) =
      otsLeafWithHash (m := OracleComp HashSpec) parameter root key message randomness values := by
  simp only [otsLeafWithHash, simulateQ_bind, messageDigest]
  congr 1; funext digest
  rcases Codeword.decode digest with _ | encoding
  · simp
  · simp only [simulateQ_bind, LeanXmss.simulateQ_sequenceFin, recoverChainWithHash, chainWalk,
      leafHash, simulateQ_pure]

theorem treeFold (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) (levels : ℕ) (value : Digest) :
    simulateQ (tabH g) (treeFoldWithHash (m := OracleComp TwoHash) parameter key path levels
      value) = treeFoldWithHash (m := OracleComp HashSpec) parameter key path levels value := by
  simp only [treeFoldWithHash, LeanXmss.simulateQ_foldPath, tweakableHashWithHash, th]

theorem verify (publicKey : PublicKeyFields) (message : Message) (signature : SignatureFields) :
    simulateQ (tabH g) (verifyWithHash (m := OracleComp TwoHash) publicKey message signature) =
      verifyWithHash (m := OracleComp HashSpec) publicKey message signature := by
  simp only [verifyWithHash, simulateQ_bind, otsLeaf]
  congr 1; funext leaf
  rcases leaf with _ | leaf
  · simp
  · simp only [simulateQ_bind, treeFold, simulateQ_pure]

theorem shake (input : HashInput) (read : ShakeRead) :
    simulateQ (tabH g) (shakeWithHash (m := OracleComp TwoHash) input read) =
      shakeWithHash (m := TabM g) input read := by
  rw [shakeWithHash, simulateQ_shakeQuery]
  rfl

theorem deriveKeys (secretKey : SecretKey) :
    simulateQ (tabH g) (deriveKeysWithHash (m := OracleComp TwoHash) secretKey) =
      deriveKeysWithHash (m := TabM g) secretKey := by
  simp only [deriveKeysWithHash, simulateQ_map, shake]
  rfl

theorem otsSecrets (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) :
    simulateQ (tabH g) (otsSecretsWithHash (m := OracleComp TwoHash) parameter key secretKey) =
      otsSecretsWithHash (m := TabM g) parameter key secretKey := by
  simp only [otsSecretsWithHash, simulateQ_map, shake]
  rfl

theorem oneTimePublicKey (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) :
    simulateQ (tabH g) (oneTimePublicKeyWithHash (m := OracleComp TwoHash) parameter key
      secretKey) =
      oneTimePublicKeyWithHash (m := TabM g) parameter key secretKey := by
  simp only [oneTimePublicKeyWithHash, simulateQ_bind, LeanXmss.simulateQ_sequenceFin, otsSecrets,
    chainWalk]
  rfl

theorem otsSignFrom (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (secretKey : SecretKey) (message : Message) (base : Randomizer) :
    ∀ attempts trial : ℕ,
      simulateQ (tabH g) (otsSignFromWithHash (m := OracleComp TwoHash) parameter root key secretKey
        message base attempts trial) =
        otsSignFromWithHash (m := TabM g) parameter root key secretKey
          message base attempts trial
  | 0, _ => by simp only [otsSignFromWithHash_zero, simulateQ_pure]; rfl
  | attempts + 1, trial => by
    simp only [otsSignFromWithHash_succ, simulateQ_bind, messageDigest]
    refine bind_congr fun digest ↦ ?_
    rcases Codeword.decode digest with _ | encoding
    · exact otsSignFrom parameter root key secretKey message base attempts _
    · simp only [simulateQ_bind, simulateQ_pure, otsSecrets, LeanXmss.simulateQ_sequenceFin,
        chainWalk]
      rfl

theorem randomizerBase (prfKey : List UInt8) (parameter : PublicParameter) (message : Message)
    (key : LeafIndex) :
    simulateQ (tabH g) (randomizerBaseWithHash (m := OracleComp TwoHash) prfKey parameter message
      key) = randomizerBaseWithHash (m := TabM g) prfKey parameter message key := by
  simp only [randomizerBaseWithHash, simulateQ_bind, simulateQ_pure, oracleHash]
  rfl

theorem otsSign (parameter : PublicParameter) (prfKey : List UInt8) (root : Digest)
    (key : LeafIndex) (secretKey : SecretKey) (message : Message) :
    simulateQ (tabH g) (otsSignWithHash (m := OracleComp TwoHash) parameter prfKey root key
      secretKey message) =
      otsSignWithHash (m := TabM g) parameter prfKey root key secretKey
        message := by
  simp only [otsSignWithHash, simulateQ_bind, randomizerBase, otsSignFrom]
  rfl

theorem treeNode (parameter : PublicParameter) (secretKey : SecretKey) (level index : ℕ) :
    simulateQ (tabH g) (treeNodeWithHash (m := OracleComp TwoHash) parameter secretKey level
      index) = treeNodeWithHash (m := TabM g) parameter secretKey level
        index := by
  simp only [treeNodeWithHash, LeanXmss.simulateQ_buildTree, simulateQ_bind, oneTimePublicKey,
    leafHash, tweakableHashWithHash, th]
  rfl

theorem treePath (parameter : PublicParameter) (secretKey : SecretKey) (key : LeafIndex) :
    simulateQ (tabH g) (treePathWithHash (m := OracleComp TwoHash) parameter secretKey key) =
      treePathWithHash (m := TabM g) parameter secretKey key := by
  simp only [treePathWithHash, LeanXmss.simulateQ_sequenceFin, treeNode]
  rfl

theorem keygen (secretKey : SecretKey) :
    simulateQ (tabH g) (keygenWithHash (m := OracleComp TwoHash) secretKey) =
      keygenWithHash (m := TabM g) secretKey := by
  simp only [keygenWithHash, deriveSignerKey, simulateQ_bind, simulateQ_pure, deriveKeys, treeNode]
  rfl

theorem sign (key : SignerKey) (index : LeafIndex) (message : Message) :
    simulateQ (tabH g) (signWithHash (m := OracleComp TwoHash) key index message) =
      signWithHash (m := TabM g) key index message := by
  simp only [signWithHash, simulateQ_bind, otsSign]
  refine bind_congr fun signed ↦ ?_
  rcases signed with _ | ⟨randomness, values⟩
  · simp only [simulateQ_pure]; rfl
  · simp only [simulateQ_bind, simulateQ_pure, treePath]; rfl

end Tab

end XmssSecurity.ShakeBridge

end
