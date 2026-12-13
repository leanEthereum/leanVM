module

public import XmssSecurity.Proof.Bridge.Seed
public import XmssSecurity.Proof.Bridge.Prf
public import HashSignatures.Codec

/-!
# The real game as the model's

The one-hash game (`ShakeBridge.game1K`) reads the chain starts of `P`'s one-time keys in the table
`g` (`startsOf`): under it, key generation is the model's (`tab_treeNode`), and once the model's key
generation has run over the programmed randomizer bases of `SK.prf`, the real signer erases to the
table signer (`Prepared.erases_sign`), the adversary's ticks counted alike (`evalDist_game1K`).
The randomizer bases name `SK.prf`, inputs of 118 bytes: dropping them changes an event of the game
by at most one guess of `SK.prf` per expected extra-shaped query of the clean game
(`tableGame_event_le`), so the win by as much and the ticks' expectation by at most `q + V` times as
much, `q` the adversary's own calls and `V` the verification's (`tableGame_le_clean`). `P`, `SK.prf`
and the chain starts are uniform (`evalDist_keys`, `evalDist_startsOf`): the one-hash game, plus a
guess per expected tick, is at most the clean game plus `2 + (q + V) 2^-256` guesses per expected
extra-shaped query (`game1_le_clean`).

In parts:

* The real algorithms over a table
* The real signer under the prepared cache
* The real game under the prepared cache
* Presampling the randomizer bases
* The one-hash adversary's own calls, translated
* The table signer makes no extra-shaped query
* The table game, its ticks counted
* Dropping the randomizer bases
* The keys and the chain starts are uniform
* From the one-hash game to the clean table game
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning ShakeBridge LeanXmss.KeyGenerationAndSigning Common.QueryCount

set_option backward.isDefEq.respectTransparency false

/-- A table of the SHAKE256 labels' answers. -/
abbrev Table := {l : Label // AllLabels l} → LeanXmss.ShakeOutput

/-! ## The real algorithms over a table -/

section Algorithms

variable (g : Table)

/-- The chain starts of `P`'s one-time keys that the table `g` gives. -/
def startsOf (parameter : PublicParameter) : LeafIndex → ChainIndex → Digest :=
  fun key ↦ HashSig.digestsOfPayload LeanXmss.chainCount
    (LeanXmss.cut LeanXmss.ShakeRead.oneTimeKey (g ⟨otsLabel parameter key, trivial⟩)).toList

theorem tab_otsSecrets (parameter : PublicParameter) (key : LeafIndex) :
    simulateQ (tabH g) (otsSecretsWithHash (m := OracleComp LeanXmss.TwoHash) parameter key
      secretKey0) = pure (startsOf g parameter key) := by
  simp only [otsSecretsWithHash, simulateQ_map, shakeWithHash, simulateQ_shakeQuery, tabH,
    labelOf_otsInput, map_pure]
  rfl

theorem leafKey_eq (j : Nat) :
    (⟨j % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩ : LeanXmss.LeafIndex) =
      Concrete.merkleNodeOfNat j :=
  rfl

/-- Over a table, a real tree node is the model's, with the table's chain starts. -/
theorem tab_treeNode (parameter : PublicParameter) (level : Nat) (hlevel : level ≤ 32) (j : Nat)
    (hj : j < 2 ^ (32 - level)) :
    simulateQ (tabH g) (treeNodeWithHash (m := OracleComp LeanXmss.TwoHash) parameter secretKey0
      level j) = (Concrete.treeNode parameter (startsOf g parameter) level
        (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest) := by
  induction level generalizing j with
  | zero =>
      rw [treeNode_eq_zero, Concrete.treeNode_zero_eq, leafKey_eq j]
      unfold oneTimePublicKeyWithHash Concrete.leafAt Concrete.oneTimePublicKey
      simp only [simulateQ_bind, bind_assoc, tab_otsSecrets, pure_bind, LeanXmss.simulateQ_sequenceFin,
        Tab.chainWalk, Tab.leafHash]
      simp only [sequenceFin_eq, chainWalk_eq, leafHash_eq]
      rfl
  | succ level ih =>
      rw [treeNode_eq_succ, Concrete.treeNode_succ_eq]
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
      have hval : (Concrete.merkleNodeOfNat j).val = j := by
        simp [Concrete.merkleNodeOfNat, lifetime, treeHeight, Nat.mod_eq_of_lt hjlt]
      have hnode := nodeHash_eq parameter ⟨level, by simp only [treeHeight]; omega⟩
        (Concrete.merkleNodeOfNat j)
      rw [hval] at hnode
      simp only [simulateQ_bind, ih (by omega) (2 * j) (by omega), ih (by omega) (2 * j + 1) hj2,
        hleft, hright, Tab.th, LeanXmss.Verification.tweakableHashWithHash]
      refine bind_congr fun left ↦ bind_congr fun right ↦ ?_
      exact hnode left right

/-- Over a table, real key generation's root is the model's honest key generation. -/
theorem tab_root (parameter : PublicParameter) :
    simulateQ (tabH g) (treeNodeWithHash (m := OracleComp LeanXmss.TwoHash) parameter secretKey0
      LeanXmss.logLifetime 0) =
      (Concrete.honestKeygen parameter (startsOf g parameter) : OracleComp HashSpec Digest) :=
  tab_treeNode g parameter 32 le_rfl 0 (by decide)

end Algorithms

/-! ## The real signer under the prepared cache

Under the prepared cache, the real signer over a table derives the programmed randomizer base,
makes the same trials as the table signer, and everything it recomputes after a codeword (the chains
and the path) is cached. -/

theorem xor_one_lt {n k : Nat} (hn : n < 2 ^ k) (hk : 1 ≤ k) : Nat.xor n 1 < 2 ^ k :=
  Nat.xor_lt_two_pow hn (Nat.one_lt_two_pow (by omega))

theorem scheme_sign (sk : LeanXmss.SignerKey) (request : LeanXmss.SigningRequest) :
    scheme.sign sk request = signWithHash sk request.leafIndex request.message := rfl

theorem scheme_verify (pk : LeanXmss.PublicKeyFields) (forgery : LeanXmss.ForgeryFields) :
    scheme.verify pk forgery =
      LeanXmss.Verification.verifyWithHash pk forgery.message forgery.signature := rfl

namespace Prepared

variable {g : Table} {prf : PrfKey} {d : Derivations} {result : Digest × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

theorem realNode (h : Prepared prf d result cache) (hd : startsOf g d.parameter = d.secret)
    (level : Nat) (hlevel : level ≤ 32) (j : Nat) (hj : j < 2 ^ (32 - level)) :
    Resolves cache (simulateQ (tabH g) (treeNodeWithHash (m := OracleComp LeanXmss.TwoHash)
        d.parameter secretKey0 level j))
      ((modelSecretKey d result).treeValue ⟨level, by simp [treeHeight]; omega⟩
        (Concrete.merkleNodeOfNat j)) := by
  rw [tab_treeNode g _ level hlevel j hj, hd]
  exact h.tree level hlevel j hj

theorem realPath (h : Prepared prf d result cache) (hd : startsOf g d.parameter = d.secret)
    (index : LeafIndex) :
    Resolves cache (simulateQ (tabH g) (treePathWithHash (m := OracleComp LeanXmss.TwoHash)
        d.parameter secretKey0 index))
      (fun level => (modelSecretKey d result).treeValue level.castSucc
        (Concrete.authenticationPathNode index level)) := by
  unfold treePathWithHash
  rw [LeanXmss.simulateQ_sequenceFin, sequenceFin_eq]
  refine Resolves.sequenceFin fun level => ?_
  have hlevel : level.val < 32 := level.isLt
  have hb : index.val / 2 ^ level.val < 2 ^ (32 - level.val) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show 32 - level.val + level.val = 32 by omega]
    exact lt_of_lt_of_eq index.isLt (by norm_num [lifetime, treeHeight])
  exact h.realNode hd level.val (by omega) _ (xor_one_lt hb (by omega))

theorem erases_otsSignFrom (h : Prepared prf d result cache)
    (hd : startsOf g d.parameter = d.secret) (index : LeafIndex) (message : Message)
    (base : Randomness)
    (K : Option (HashSig.Randomizer × (LeanXmss.ChainIndex → HashSig.Digest)) →
      OracleComp LeanXmss.HashSpec (Option LeanXmss.SignatureFields))
    (hnone : K none = pure none)
    (hsome : ∀ (randomness : Randomness) (encoding : Encoding),
      Resolves cache (K (some (randomness, fun chain =>
          (modelSecretKey d result).chainValue index chain (encoding chain))))
        (some (toRealSig index
          (Concrete.precomputedSignWithEncoding (modelSecretKey d result) index randomness encoding))))
    (attempts trial : Nat) :
    Erases cache (simulateQ (tabH g) (otsSignFromWithHash (m := OracleComp LeanXmss.TwoHash)
        d.parameter result.1 index secretKey0 message base attempts trial) >>= K)
      (Option.map (toRealSig index) <$> (tableSignFrom base (modelSecretKey d result) index message
        attempts trial : OracleComp HashSpec (Option Signature))) := by
  induction attempts generalizing trial with
  | zero =>
      simp only [otsSignFromWithHash_zero, simulateQ_pure, tableSignFrom, pure_bind, hnone, map_pure,
        Option.map_none]
      exact .pure _
  | succ attempts ih =>
      rw [otsSignFromWithHash_succ, tableSignFrom]
      simp only [simulateQ_bind, Tab.messageDigest, Concrete.precomputedSignAttempt, bind_assoc,
        map_bind]
      rw [messageDigest_eq]
      refine (Erases.refl cache _).bind _ _ fun digest => ?_
      rw [decode_eq]
      cases hdec : TargetSum.decodeDigest digest with
      | none =>
          simp only [pure_bind]
          exact ih (trial + 1)
      | some encoding =>
          simp only [pure_bind, map_pure, bind_assoc, simulateQ_bind, simulateQ_pure, tab_otsSecrets,
            LeanXmss.simulateQ_sequenceFin, Tab.chainWalk]
          apply erases_pure_of_resolves
          rw [sequenceFin_eq]
          refine (Resolves.sequenceFin (v := fun chain =>
            (modelSecretKey d result).chainValue index chain (encoding chain)) fun chain => ?_).bind ?_
          · rw [chainWalk_eq, hd]
            exact h.chain index chain (encoding chain)
          · exact hsome _ encoding

/-- The real signer over a table erases to the table signer, its signatures translated. -/
theorem erases_sign (h : Prepared prf d result cache) (hd : startsOf g d.parameter = d.secret)
    (index : LeafIndex) (message : Message) :
    Erases cache (simulateQ (tabH g) (signWithHash (m := OracleComp LeanXmss.TwoHash)
        ⟨secretKey0, d.parameter, prf.toList, result.1⟩ index message))
      (Option.map (toRealSig index) <$> (tableSign d.rnd (modelSecretKey d result) index message :
        OracleComp HashSpec (Option Signature))) := by
  simp only [signWithHash, otsSignWithHash, randomizerBaseWithHash, simulateQ_bind, Tab.oracleHash,
    bind_assoc, pure_bind]
  unfold tableSign
  have hR0 : cache (rndInput d.parameter prf ⟨index, message⟩) = some (d.rnd ⟨index, message⟩) :=
    h.prog_le (progCache_rnd prf d ⟨index, message⟩)
  change Erases cache (liftM (HashSpec.query (rndInput d.parameter prf ⟨index, message⟩)) >>= _) _
  refine .skip _ _ hR0 _ _ ?_
  refine erases_otsSignFrom h hd index message _ _ ?_ ?_ signingAttemptLimit 0
  · simp
  · intro randomness encoding
    simp only [simulateQ_bind, simulateQ_pure]
    exact (h.realPath hd index).bind (.pure _)

end Prepared

/-! ## The real game under the prepared cache -/

/-- The one-hash game after key generation. -/
noncomputable def realRest1 (g : Table) (main1 : Adversary1) (publicKey : LeanXmss.PublicKeyFields)
    (secretKey : LeanXmss.SignerKey) : OracleComp LeanXmss.OracleWorld Bool := do
  let ((forgery, log) : LeanXmss.ForgeryFields × QueryLog LeanXmss.SigningOracleSpecFields) ←
    (simulateQ (QueryImpl.ofLift LeanXmss.OracleWorld
      (WriterT (QueryLog LeanXmss.SigningOracleSpecFields) (OracleComp LeanXmss.OracleWorld)) +
        signing1 g secretKey) (main1 publicKey)).run
  let verified ← liftM (LeanXmss.Verification.verifyWithHash publicKey forgery.message
    forgery.signature : OracleComp LeanXmss.HashSpec Bool)
  return decide (LeanXmss.SigningTranscript.NoLeafIndexReusedFields log ∧
      ¬LeanXmss.SigningTranscript.Contains log forgery) && verified

/-- The one-hash game: the model's key generation over the table's chain starts, then the rest. -/
theorem game1K_eq (g : Table) (parameter : PublicParameter) (prf : PrfKey) (main1 : Adversary1) :
    game1K g (parameter, prf.toList) main1 =
      ((liftM (Concrete.honestKeygen parameter (startsOf g parameter) : OracleComp HashSpec Digest) :
        OracleComp OracleWorld Digest) >>= fun root =>
        realRest1 g main1 ⟨root, parameter⟩ ⟨secretKey0, parameter, prf.toList, root⟩ :
          OracleComp OracleWorld Bool) := by
  unfold game1K realRest1
  rw [tab_root]
  refine bind_congr fun root ↦ bind_congr fun result ↦ ?_
  obtain ⟨forgery, log⟩ := result
  dsimp only
  rw [scheme_verify, Tab.verify]
  rfl

namespace Prepared

variable {g : Table} {prf : PrfKey} {d : Derivations} {result : Digest × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

theorem erases_oracles (h : Prepared prf d result cache) (hd : startsOf g d.parameter = d.secret)
    (input : (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpecFields).Domain) :
    Erases (worldKnown cache)
      ((QueryImpl.ofLift LeanXmss.OracleWorld
        (WriterT (QueryLog LeanXmss.SigningOracleSpecFields) (OracleComp LeanXmss.OracleWorld)) +
          signing1 g ⟨secretKey0, d.parameter, prf.toList, result.1⟩) input).run
      ((fun p => (p.1, p.2.map toRealEntry)) <$>
        (((forwardOracles + signingOracle (tableScheme d.rnd) (modelSecretKey d result)) ∘ₛ
          adversaryImpl) input).run) := by
  cases input with
  | inl input =>
      simp only [QueryImpl.add_apply_inl, QueryImpl.apply_compose, adversaryImpl, simulateQ_spec_query,
        forwardOracles, QueryImpl.ofLift_apply]
      show Erases _ ((fun a => (a, ([] : QueryLog LeanXmss.SigningOracleSpecFields))) <$>
          (liftM (OracleWorld.query input) : OracleComp OracleWorld _))
        ((fun p => (p.1, p.2.map toRealEntry)) <$> ((fun a => (a, ([] : QueryLog SigningSpec))) <$>
          (liftM (OracleWorld.query input) : OracleComp OracleWorld _)))
      rw [Functor.map_map]
      exact .refl _ _
  | inr request =>
      simp only [QueryImpl.add_apply_inr, QueryImpl.apply_compose, adversaryImpl, simulateQ_map,
        simulateQ_spec_query, WriterT.run_map', signing1, signingOracle,
        QueryImpl.run_withLogging_apply, tableScheme, scheme_sign]
      have key := (h.erases_sign hd request.leafIndex request.message).lift_hash.bind
        (fun u => (pure (u, [(⟨request, u⟩ :
            (_ : LeanXmss.SigningRequest) × Option LeanXmss.SignatureFields)]) :
          OracleComp OracleWorld _))
        (fun u => (pure (u, [(⟨request, u⟩ :
            (_ : LeanXmss.SigningRequest) × Option LeanXmss.SignatureFields)]) :
          OracleComp OracleWorld _)) fun u => .pure _
      convert key using 1
      · rfl
      simp only [liftM_hash_map, map_bind, bind_map_left, map_pure, Prod.map_apply, id_eq, List.map_cons,
        List.map_nil]
      rfl

theorem erases_rest (h : Prepared prf d result cache) (hd : startsOf g d.parameter = d.secret)
    (main1 : Adversary1) :
    Erases (worldKnown cache)
      (realRest1 g main1 ⟨result.1, d.parameter⟩ ⟨secretKey0, d.parameter, prf.toList, result.1⟩)
      (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary main1) (modelPublicKey d result)
        (modelSecretKey d result)) := by
  unfold realRest1 Seeded.gameRest toModelAdversary
  simp only [simulateQ_map, WriterT.run_map', ← QueryImpl.simulateQ_compose]
  have hsim := Erases.simulateQ_writer_map (worldKnown cache) _ _ toRealEntry (h.erases_oracles hd)
    (main1 (toRealPk (modelPublicKey d result)))
  refine Erases.trans (hsim.bind _ _ fun _ => Erases.refl _ _) (Erases.of_eq ?_)
  rw [bind_map_left, bind_map_left]
  apply bind_congr
  intro p
  simp only [tableScheme, Concrete.scheme, valid_map, contains_map]
  rw [verify_real]
  rfl

/-- Under the prepared cache, the one-hash game erases to the model's game with the table
signer. -/
theorem erases_game (h : Prepared prf d result cache) (hd : startsOf g d.parameter = d.secret)
    (main1 : Adversary1) :
    Erases (worldKnown cache) (game1K g (d.parameter, prf.toList) main1)
      (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary main1) (modelPublicKey d result)
        (modelSecretKey d result)) := by
  rw [game1K_eq, hd]
  exact (erases_pure_of_resolves (computation := honestRun d) h.resolves).lift_hash.bind_known _ _
    (h.erases_rest hd main1)

end Prepared

/-! ## Presampling the randomizer bases -/

/-- The model's key generation over the table, after programming the randomizer bases. -/
noncomputable def preparation (prf : PrfKey) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    OracleComp HashSpec (Derivations × (Digest × QueryLog HashSpec)) := do
  let d ← programDerivations prf parameter secret
  let result ← (honestRun d).withQueryLog
  return (d, result)

theorem run_preparation (prf : PrfKey) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    ((simulateQ randomOracle (preparation prf parameter secret)).run ∅) =ᵈ
      (do
        let rnd ← sampleRandomizerOutputs
        let r ← (simulateQ randomOracle (honestRun ⟨parameter, secret, rnd⟩).withQueryLog).run
          (progCache prf ⟨parameter, secret, rnd⟩)
        pure (((⟨parameter, secret, rnd⟩ : Derivations), r.1), r.2)) := by
  unfold preparation
  rw [simulateQ_bind, StateT.run_bind]
  refine ((evalDist_programDerivations prf parameter secret).bind_left _).trans (.of_eq ?_)
  simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure]

/-- A computation querying only inputs of `S` leaves the cache unchanged off `S`. -/
theorem OnlyQueries.run_apply_of_not {S : HashInput → Prop} {α : Type}
    {c : OracleComp HashSpec α} (hc : OnlyQueries S c) (C : QueryCache HashSpec)
    {p : α × QueryCache HashSpec} (hp : p ∈ support ((simulateQ randomOracle c).run C))
    {x : HashInput} (hx : ¬S x) : p.2 x = C x := by
  induction hc generalizing C with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      rw [hp]
  | query y hy next _ ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hp
      obtain ⟨a, ha, hp⟩ := hp
      rw [ih a.1 a.2 hp]
      have hne : x ≠ y := fun h => hx (h ▸ hy)
      cases hC : C y with
      | none =>
          rw [QueryImpl.withCaching_run_none _ hC, support_map] at ha
          obtain ⟨u, -, rfl⟩ := ha
          exact QueryCache.cacheQuery_of_ne _ _ hne
      | some u =>
          rw [QueryImpl.withCaching_run_some _ hC, support_pure, Set.mem_singleton_iff] at ha
          rw [ha]

/-- The prepared cache holds no tick. -/
theorem prepared_tick_none (prf : PrfKey) (d : Derivations)
    {p : (Digest × QueryLog HashSpec) × QueryCache HashSpec}
    (hp : p ∈ support ((simulateQ randomOracle (honestRun d).withQueryLog).run (progCache prf d))) :
    p.2 tickInput = none := by
  rw [run_progCache, support_map] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  have hrnd : ∀ request, tickInput ≠ rndInput d.parameter prf request := fun request h => by
    have := length_rndInput d.parameter prf request
    rw [← h] at this
    simp at this
  have hnot : ¬Tweakable tickInput := fun h => by
    obtain ⟨⟨_, _, _, h⟩, _⟩ := h
    have := congrArg List.length h
    simp only [tickInput, List.length_nil, length_tweakableHashInput] at this
    omega
  dsimp only
  rw [overlay_of_none (progCache_of_not hrnd)]
  exact OnlyQueries.run_apply_of_not (honestRun_tweakable d).withQueryLog ∅ hp' hnot

/-! ## The one-hash adversary's own calls, translated -/

/-- The one-hash adversary's own hash calls: at most `q` on every path. -/
def OwnBound1 (main1 : Adversary1) (q : Nat) : Prop :=
  ∀ pk, IsQueryBoundP (main1 pk) (fun input => input matches .inl (.inr _)) q

theorem realOwn_iff (t : (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpecFields).Domain) :
    (t matches .inl (.inr _)) = true ↔ OnWorld IsWorldHashQuery t := by
  rcases t with (_ | _) | _ <;> simp [OnWorld, IsWorldHashQuery]

/-- The translation forwards each world query once and adds none. -/
theorem adversaryImpl_own (p : OracleWorld.Domain → Prop) [DecidablePred p] {α : Type}
    (computation : OracleComp (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpecFields) α) :
    ∀ n : ℕ, IsQueryBoundP computation (OnWorld p) n →
      IsQueryBoundP (simulateQ adversaryImpl computation) (OnWorld p) n := by
  induction computation using OracleComp.inductionOn with
  | pure value => intro n _; exact isQueryBoundP_pure _ _ _
  | query_bind input next ih =>
      intro n h
      rw [isQueryBoundP_query_bind_iff] at h
      rw [simulateQ_query_bind]
      cases input with
      | inl input =>
          change IsQueryBoundP (liftM ((OracleWorld + SigningSpec).query (.inl input)) >>= fun u =>
            simulateQ adversaryImpl (next u)) _ n
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨h.1, fun answer => ih answer _ (h.2 answer)⟩
      | inr request =>
          change IsQueryBoundP ((Option.map (toRealSig request.leafIndex) <$>
            liftM ((OracleWorld + SigningSpec).query (.inr (toModelReq request)))) >>= fun u =>
              simulateQ adversaryImpl (next u)) _ n
          rw [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff,
            ite_eq_right (not_onWorld_inr _ _)]
          have hnext := fun answer => h.2 answer
          rw [ite_eq_right (not_onWorld_inr _ _)] at hnext
          exact ⟨Or.inl (not_onWorld_inr _ _), fun answer => by
            simpa only [Function.comp_apply, pure_bind] using ih _ n (hnext _)⟩

/-! ## The table signer makes no extra-shaped query -/

theorem not_extraShape_encodingHashInput (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (message : Message) (randomness : Randomness) :
    ¬ExtraShape (Concrete.encodingHashInput parameter root leafIndex message randomness) := by
  rintro (h | h)
  · simp [Concrete.length_encodingHashInput] at h
  · have := congrArg List.length h
    simp [Concrete.length_encodingHashInput] at this

theorem precomputedSignAttempt_extra_zero (secretKey : XmssSecurity.SecretKey) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) :
    IsQueryBoundP (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature)) (fun x => hashBad ExtraShape (.inr x)) 0 := by
  unfold Concrete.precomputedSignAttempt Concrete.encodingHash Concrete.oracleHash
  rw [HasQuery.instOfMonadLift_query, bind_assoc, isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (not_extraShape_encodingHashInput _ _ _ _ _), fun u => ?_⟩
  simp only [pure_bind]
  split <;> exact isQueryBoundP_pure _ _ _

theorem tableSignFrom_extra_zero (base : Randomness) (secretKey : XmssSecurity.SecretKey)
    (leafIndex : LeafIndex) (message : Message) :
    ∀ attempts trial, IsQueryBoundP (tableSignFrom base secretKey leafIndex message attempts trial :
      OracleComp HashSpec (Option Signature)) (fun x => hashBad ExtraShape (.inr x)) 0
  | 0, _ => isQueryBoundP_pure _ _ _
  | attempts + 1, trial => by
      rw [tableSignFrom]
      refine isQueryBoundP_bind_zero _ _ (precomputedSignAttempt_extra_zero _ _ _ _) fun result => ?_
      split
      · exact isQueryBoundP_pure _ _ _
      · exact tableSignFrom_extra_zero base secretKey leafIndex message attempts (trial + 1)

theorem tableSign_extra_zero (randomizers : RandomizerOutputs) (secretKey : XmssSecurity.SecretKey)
    (request : SignRequest) :
    IsQueryBoundP (liftM (tableSign randomizers secretKey request.leafIndex request.message :
      OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _) (hashBad ExtraShape) 0 :=
  IsQueryBoundP.liftComp_subSpec (q := hashBad ExtraShape) (fun _ => Iff.rfl)
    (tableSignFrom_extra_zero _ _ _ _ _ _)

/-! ## The table game, its ticks counted -/

/-- The model's game after key generation over the derivations `d`, with the table signer. -/
noncomputable def gameRestOf (main1 : Adversary1) (d : Derivations)
    (result : Digest × QueryLog HashSpec) : OracleComp OracleWorld Bool :=
  Seeded.gameRest (tableScheme d.rnd) (toModelAdversary main1) (modelPublicKey d result)
    (modelSecretKey d result)

/-- The game after key generation makes at most the adversary's own calls and the verification's
ticks. -/
theorem gameRestOf_tick (main1 : Adversary1) (q : Nat) (hown : OwnBound1 main1 q) (d : Derivations)
    (result : Digest × QueryLog HashSpec) :
    IsQueryBoundP (gameRestOf main1 d result) Tick (q + verifyHashCalls) := by
  unfold gameRestOf Seeded.gameRest
  refine (isQueryBoundP_bind (n := q) (m := verifyHashCalls + 0)
    (writer_run_bound Tick Tick _ (fun t => ?_) (fun request => ?_) _ q ?_) fun result _ => ?_).mono
      (by omega)
  · change IsQueryBoundP ((fun a => (a, (∅ : QueryLog SigningSpec))) <$>
      (liftM (OracleWorld.query t) : OracleComp OracleWorld _)) Tick _
    rw [isQueryBoundP_map_iff, ← bind_pure (liftM _), isQueryBoundP_query_bind_iff]
    refine ⟨?_, fun _ => isQueryBoundP_pure _ _ _⟩
    by_cases h : Tick t <;> simp [h]
  · simp only [QueryImpl.add_apply_inr, signingOracle, QueryImpl.run_withLogging_apply, tableScheme]
    exact isQueryBoundP_bind_zero _ _ ((tableSign_extra_zero d.rnd _ request).of_imp
      fun _ h => tick_extraShape h) fun _ => isQueryBoundP_pure _ _ _
  · have h := adversaryImpl_own IsWorldHashQuery _ q
      ((isQueryBoundP_congr_pred realOwn_iff).mp (hown (toRealPk (modelPublicKey d result))))
    unfold toModelAdversary
    rw [isQueryBoundP_map_iff]
    refine h.of_imp fun t ht => ?_
    rcases t with (_ | x) | _
    · exact absurd ht id
    · exact rfl
    · exact absurd ht id
  · refine isQueryBoundP_bind (n := verifyHashCalls) (m := 0) (IsQueryBoundP.of_imp (fun t ht => ?_)
      (isQueryBoundP_liftM_of_total _ _ (total_verify _ _ _ _))) fun _ _ => isQueryBoundP_pure _ _ _
    rcases t with _ | _
    · exact absurd ht id
    · exact rfl

/-- The table game: the randomizer bases of `SK.prf` drawn and programmed, the model key prepared
over them, then the model's game with the table signer, its ticks counted. -/
noncomputable def tableGame (main1 : Adversary1) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (prf : PrfKey) : ProbComp (Bool × ℕ) := do
  let rnd ← sampleRandomizerOutputs
  let r ← (simulateQ randomOracle (honestRun ⟨parameter, secret, rnd⟩).withQueryLog).run
    (progCache prf ⟨parameter, secret, rnd⟩)
  (simulateQ romImpl (counted Tick (gameRestOf main1 ⟨parameter, secret, rnd⟩ r.1))).run' r.2

theorem lift_hash_romImpl {α : Type} (c : OracleComp HashSpec α) :
    simulateQ romImpl (liftM c : OracleComp OracleWorld α) = simulateQ randomOracle c :=
  QueryImpl.simulateQ_add_liftM_right _ _ c

/-- The one-hash game, its ticks counted, is the table game over the table's chain starts. -/
theorem evalDist_game1K (g : Table) (parameter : PublicParameter) (prf : PrfKey)
    (main1 : Adversary1) :
    ((simulateQ romImpl (counted Tick (game1K g (parameter, prf.toList) main1))).run' ∅) =ᵈ
      tableGame main1 parameter (startsOf g parameter) prf := by
  refine (evalDist_presample_computation _
    (liftM (preparation prf parameter (startsOf g parameter)) : OracleComp OracleWorld _) ∅).trans ?_
  rw [lift_hash_romImpl]
  refine ((run_preparation prf _ _).bind_left _).trans ?_
  unfold tableGame
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro rnd
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro r hr
  have h := prepared_of_mem prf _ r.1 r.2 hr
  rw [StateT.run'_eq, StateT.run'_eq]
  refine (((h.erases_game (g := g) rfl main1).counted Tick fun t ht => ?_).evalDist_run r.2 le_rfl).map _
  rcases t with _ | x
  · exact absurd ht id
  · show r.2 x = none
    rw [show x = tickInput from ht]
    exact prepared_tick_none prf _ hr

/-! ## Dropping the randomizer bases -/

/-- A game's win probability plus one `2^-256` guess per expected tick. -/
noncomputable def tickValue (game : ProbComp (Bool × ℕ)) : ℝ≥0∞ :=
  Pr{let x ← game}[x.1 = true] +
    1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * ∑' x, Pr{let y ← game}[y = x] * (x.2 : ℝ≥0∞)

theorem tickValue_congr {game game' : ProbComp (Bool × ℕ)} (h : game =ᵈ game') :
    tickValue game = tickValue game' := by
  unfold tickValue
  rw [h.prEvent_eq]
  exact congrArg _ (congrArg _ (tsum_congr fun x => by rw [h.prEvent_eq (· = x)]))

theorem tickValue_bind {α : Type} (mx : ProbComp α) (f : α → ProbComp (Bool × ℕ)) :
    tickValue (mx >>= f) = ∑' a, Pr{let x ← mx}[x = a] * tickValue (f a) := by
  unfold tickValue
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.tsum_prEvent_bind_mul, ← ENNReal.tsum_mul_left,
    ← tsum_add]
  exact tsum_congr fun a => by ring

/-- The model's game from the clean cache, for fixed `P` and chain starts, its ticks counted. -/
noncomputable def cleanGameAt (main1 : Adversary1) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) : ProbComp (Bool × ℕ) := do
  let rnd ← sampleRandomizerOutputs
  let p ← (simulateQ randomOracle (honestRun ⟨parameter, secret, rnd⟩).withQueryLog).run ∅
  (simulateQ romImpl (counted Tick (gameRestOf main1 ⟨parameter, secret, rnd⟩ p.1))).run' p.2

/-- The clean game's expected extra-shaped queries, for fixed `P` and chain starts. -/
noncomputable def cleanExtraAt (main1 : Adversary1) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) : ℝ≥0∞ :=
  ∑' rnd, Pr{let x ← sampleRandomizerOutputs}[x = rnd] *
    ∑' p, Pr{let x ← (simulateQ randomOracle (honestRun ⟨parameter, secret, rnd⟩).withQueryLog).run ∅}[x = p] *
      expectedSimulatedQueryCount romImpl (hashBad ExtraShape)
        (gameRestOf main1 ⟨parameter, secret, rnd⟩ p.1) p.2

theorem prEvent_bind_le_add_tsum {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (p : β → Prop) (e : α → ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let x ← f a}[p x] ≤ Pr{let x ← g a}[p x] + e a) :
    Pr{let x ← mx >>= f}[p x] ≤ Pr{let x ← mx >>= g}[p x] + ∑' a, Pr{let x ← mx}[x = a] * e a := by
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · exact (mul_le_mul' le_rfl (h a ha)).trans_eq (mul_add ..)
  · simp [(prEvent_eq_zero_of_not_mem_support _) ha]

/-- One draw of the bases and one prepared run: dropping the programmed bases costs a guess of
`SK.prf` per expected extra-shaped query. -/
theorem cacheChange_at (main1 : Adversary1) (d : Derivations)
    (p : (Digest × QueryLog HashSpec) × QueryCache HashSpec) (event : Bool × ℕ → Prop) :
    Pr{let x ← samplePrf >>= fun prf => (simulateQ romImpl (counted Tick (gameRestOf main1 d p.1))).run'
        (overlay (progCache prf d) p.2)}[event x] ≤
      Pr{let x ← (simulateQ romImpl (counted Tick (gameRestOf main1 d p.1))).run' p.2}[event x] +
        1 / ((2 ^ 256 : Nat) : ℝ≥0∞) *
          expectedSimulatedQueryCount romImpl (hashBad ExtraShape) (gameRestOf main1 d p.1) p.2 := by
  have hagree : ∀ prf, AgreeOutside (fun input => PrfHit input prf) (overlay (progCache prf d) p.2) p.2 :=
    fun prf => agreeOutside_overlay_progCache prf d p.2
  have h := probEvent_sampled_cache_change_le shapedGuessBound_prfHit
    (counted Tick (gameRestOf main1 d p.1)) (fun prf => overlay (progCache prf d) p.2) p.2 hagree event
  rwa [expectedSimulatedQueryCount_counted] at h

/-- Dropping the programmed randomizer bases changes an event of the counted game by at most a
guess of `SK.prf` per expected extra-shaped query of the clean game. -/
theorem tableGame_event_le (main1 : Adversary1) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (event : Bool × ℕ → Prop) :
    Pr{let x ← samplePrf >>= tableGame main1 parameter secret}[event x] ≤
      Pr{let x ← cleanGameAt main1 parameter secret}[event x] +
        1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * cleanExtraAt main1 parameter secret := by
  have hswap : (samplePrf >>= tableGame main1 parameter secret) =ᵈ (do
      let rnd ← sampleRandomizerOutputs
      let p ← (simulateQ randomOracle (honestRun ⟨parameter, secret, rnd⟩).withQueryLog).run ∅
      let prf ← samplePrf
      (simulateQ romImpl (counted Tick (gameRestOf main1 ⟨parameter, secret, rnd⟩ p.1))).run'
          (overlay (progCache prf ⟨parameter, secret, rnd⟩) p.2)) := by
    unfold tableGame
    simp_rw [run_progCache, bind_map_left]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro rnd
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  refine (hswap.prEvent_eq event).trans_le ?_
  refine (prEvent_bind_le_add_tsum _ _ _ _ _ fun rnd _ => prEvent_bind_le_add_tsum _ _ _ _ _ fun p _ =>
    cacheChange_at main1 ⟨parameter, secret, rnd⟩ p event).trans (le_of_eq ?_)
  rw [cleanExtraAt, ← ENNReal.tsum_mul_left]
  refine congrArg _ (tsum_congr fun rnd => ?_)
  simp only [← ENNReal.tsum_mul_left]
  exact tsum_congr fun p => by ring

/-- **Dropping the randomizer bases**: the win and the expected ticks move by at most a guess of
`SK.prf` per expected extra-shaped query of the clean game, the ticks by at most `q + V` such guesses
each. -/
theorem tableGame_le_clean (main1 : Adversary1) (q : Nat) (hown : OwnBound1 main1 q)
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    tickValue (samplePrf >>= tableGame main1 parameter secret) ≤
      tickValue (cleanGameAt main1 parameter secret) +
        1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * (1 + (q + verifyHashCalls : ℕ) * (1 / ((2 ^ 256 : Nat) : ℝ≥0∞))) *
          cleanExtraAt main1 parameter secret := by
  have hbound : ∀ x ∈ support (samplePrf >>= tableGame main1 parameter secret),
      x.2 ≤ q + verifyHashCalls := by
    intro x hx
    simp only [tableGame, mem_support_bind_iff] at hx
    obtain ⟨_, -, rnd, -, r, -, hx⟩ := hx
    exact counted_snd_le romImpl Tick _ _ r.2 (gameRestOf_tick main1 q hown _ _) x hx
  have hcount := tsum_count_le_of_tail (samplePrf >>= tableGame main1 parameter secret)
    (cleanGameAt main1 parameter secret) Prod.snd (q + verifyHashCalls)
    (1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * cleanExtraAt main1 parameter secret) hbound
    fun k => tableGame_event_le main1 parameter secret fun x => k < x.2
  have hwin := tableGame_event_le main1 parameter secret fun x => x.1 = true
  unfold tickValue
  calc _ ≤ (Pr{let x ← cleanGameAt main1 parameter secret}[x.1 = true] +
          1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * cleanExtraAt main1 parameter secret) +
        1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * (∑' x, Pr{let y ← cleanGameAt main1 parameter secret}[y = x] *
          (x.2 : ℝ≥0∞) + ((q + verifyHashCalls : ℕ) : ℝ≥0∞) *
            (1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * cleanExtraAt main1 parameter secret)) :=
        add_le_add hwin (mul_le_mul' le_rfl hcount)
    _ = _ := by ring

/-! ## The keys and the chain starts are uniform -/

open Classical in
/-- A uniform function read at an injective family of points is a uniform function. -/
theorem evalDist_comp_uniform {α β R : Type} [Fintype α] [Fintype β] [DecidableEq β] [Fintype R]
    [Nonempty R] [SampleableType (α → R)] [SampleableType (β → R)] (f : β → α)
    (hf : Function.Injective f) :
    ((fun h : α → R => h ∘ f) <$> ($ᵗ (α → R) : ProbComp (α → R))) =ᵈ
      ($ᵗ (β → R) : ProbComp (β → R)) := by
  let e : (α → R) ≃ (β → R) × ({a // a ∉ Set.range f} → R) :=
    ((Equiv.arrowCongr (Equiv.sumCompl (· ∈ Set.range f)).symm (Equiv.refl R)).trans
      (Equiv.sumArrowEquivProdArrow _ _ R)).trans
      (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective f hf).symm (Equiv.refl R)) (Equiv.refl _))
  have he : ∀ h, (e h).1 = h ∘ f := fun h => funext fun b => by simp [e]
  let : SampleableType ({a // a ∉ Set.range f} → R) := SampleableType.ofFintype _
  let : SampleableType ((β → R) × ({a // a ∉ Set.range f} → R)) := SampleableType.ofFintype _
  calc ((fun h : α → R => h ∘ f) <$> ($ᵗ (α → R) : ProbComp (α → R)))
      = Prod.fst <$> (e <$> ($ᵗ (α → R) : ProbComp (α → R))) := by
        simp only [Functor.map_map, he]
    _ =ᵈ Prod.fst <$> ($ᵗ ((β → R) × ({a // a ∉ Set.range f} → R)) : ProbComp _) :=
      (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).map _
    _ =ᵈ Prod.fst <$> (do
        let x ← ($ᵗ (β → R) : ProbComp (β → R))
        let y ← ($ᵗ ({a // a ∉ Set.range f} → R) : ProbComp _)
        pure (x, y)) := Common.evalDist_independent_uniform_pair.symm.map _
    _ =ᵈ ($ᵗ (β → R) : ProbComp (β → R)) := by
      simp only [map_bind, map_pure]
      exact (EvalDistEq.bind_right _ fun x => OracleComp.EvalDistEq.bind_const _ _).trans
        (.of_eq (bind_pure _))

theorem cut_oneTimeKey (output : LeanXmss.ShakeOutput) :
    LeanXmss.cut LeanXmss.ShakeRead.oneTimeKey output = output := by
  apply Vector.toList_inj.mp
  rw [LeanXmss.cut, toList_shakeOutputOf_of_length _ _ (by simp [LeanXmss.ShakeRead.bytes]),
    List.take_of_length_le (by simp [LeanXmss.ShakeRead.bytes])]

/-- The chain starts a SHAKE256 answer gives. -/
def shakeStarts (output : LeanXmss.ShakeOutput) : ChainIndex → Digest :=
  HashSig.digestsOfPayload LeanXmss.chainCount
    (LeanXmss.cut LeanXmss.ShakeRead.oneTimeKey output).toList

theorem shakeStarts_bijective : Function.Bijective shakeStarts := by
  refine ⟨fun v w h => ?_, fun f => ⟨⟨(HashSig.digestsPayload f).toArray, by
    simp [HashSig.digestsPayload_length]; rfl⟩, ?_⟩⟩
  · have hd : HashSig.digestsOfPayload LeanXmss.chainCount v.toList =
        HashSig.digestsOfPayload LeanXmss.chainCount w.toList := by
      simpa only [shakeStarts, cut_oneTimeKey] using h
    have hv := HashSig.digestsPayload_digestsOfPayload (n := LeanXmss.chainCount) (bytes := v.toList)
      (by simp)
    have hw := HashSig.digestsPayload_digestsOfPayload (n := LeanXmss.chainCount) (bytes := w.toList)
      (by simp)
    rw [hd] at hv
    exact Vector.toList_inj.mp (hv.symm.trans hw)
  · simp only [shakeStarts, cut_oneTimeKey]
    exact HashSig.digestsOfPayload_digestsPayload f

/-- The labels of `P`'s one-time keys. -/
def otsAt (parameter : PublicParameter) (key : LeafIndex) : {l : Label // AllLabels l} :=
  ⟨otsLabel parameter key, trivial⟩

theorem otsLabel_toList (parameter : PublicParameter) (key : LeafIndex) :
    (otsLabel parameter key).toList = bytesLE 18 parameter ++ fieldBytes (tweakFields 5 key.val 0 0) := by
  simp only [otsLabel, otsInput, HashSig.hasherInput]
  rw [labelOf_append _ _ (by simp [HashSig.littleEndianBytes, LeanXmss.keygenDomainAddress,
    HashSig.address, HashSig.bigEndian])]
  exact congrArg (bytesLE 18 parameter ++ ·) (address_eq_fieldBytes 5 key.val 0 0)

theorem otsLabel_injective (parameter : PublicParameter) : Function.Injective (otsLabel parameter) := by
  intro key key' h
  have h' := congrArg Vector.toList h
  rw [otsLabel_toList, otsLabel_toList] at h'
  have hk := congrArg BitVec.toNat (congrArg TweakFields.keyPair
    (fieldBytes_injective (List.append_cancel_left h')))
  have hl : key.val < 2 ^ 32 := key.isLt
  have hr : key'.val < 2 ^ 32 := key'.isLt
  simp only [tweakFields, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at hk
  exact Fin.ext hk

theorem otsAt_injective (parameter : PublicParameter) : Function.Injective (otsAt parameter) := by
  intro a b h
  apply otsLabel_injective parameter
  have h' := congrArg Subtype.val h
  simpa only [otsAt] using h'

/-- **The chain starts are uniform**: for a uniform table, the chain starts it gives `P`'s
one-time keys are uniform. -/
theorem evalDist_startsOf (parameter : PublicParameter) {β : Type}
    (F : (LeafIndex → ChainIndex → Digest) → ProbComp β) :
    (($ᵗ Table : ProbComp Table) >>= fun g => F (startsOf g parameter)) =ᵈ
      (Concrete.sampleSecret >>= F) := by
  let : SampleableType (LeafIndex → LeanXmss.ShakeOutput) := SampleableType.ofFintype _
  let : SampleableType (LeafIndex → ChainIndex → Digest) := SampleableType.ofFintype _
  let e : (LeafIndex → LeanXmss.ShakeOutput) ≃ (LeafIndex → ChainIndex → Digest) :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.ofBijective _ shakeStarts_bijective)
  have hat := otsAt_injective parameter
  have hstarts : ∀ g : Table, startsOf g parameter = e (g ∘ otsAt parameter) := fun _ => funext fun _ => rfl
  simp only [hstarts]
  rw [← bind_map_left (fun g : Table => e (g ∘ otsAt parameter))]
  have hmap : ((fun g : Table => e (g ∘ otsAt parameter)) <$> ($ᵗ Table : ProbComp Table)) =ᵈ
      ($ᵗ (LeafIndex → ChainIndex → Digest) : ProbComp _) := by
    have h := ((evalDist_comp_uniform (otsAt parameter) hat).map e).trans
      (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective)
    rwa [Functor.map_map] at h
  have hsecret : ($ᵗ (LeafIndex → ChainIndex → Digest) : ProbComp _) =ᵈ Concrete.sampleSecret := by
    unfold Concrete.sampleSecret
    exact EvalDistEq.of_forall_prEvent_eq fun p =>
      SampleableType.prEvent_uniformSample_inst_irrel (α := LeafIndex → ChainIndex → Digest) _ _ p
  exact (hmap.trans hsecret).bind_left F

/-- A SHAKE256 answer laid out as `P || SK.prf || rest`. -/
def keysOutput (t : PublicParameter × PrfKey × Vector UInt8 1246) : LeanXmss.ShakeOutput :=
  ⟨(HashSig.littleEndianBytes 18 t.1 ++ t.2.1.toList ++ t.2.2.toList).toArray, by
    simp [HashSig.length_littleEndianBytes, LeanXmss.chainCount]⟩

theorem keysOutput_toList (t : PublicParameter × PrfKey × Vector UInt8 1246) :
    (keysOutput t).toList = HashSig.littleEndianBytes 18 t.1 ++ t.2.1.toList ++ t.2.2.toList := by
  simp [keysOutput]

theorem take_cut_keys (v : LeanXmss.ShakeOutput) :
    (LeanXmss.cut LeanXmss.ShakeRead.keys v).toList.take 50 = v.toList.take 50 := by
  have h := take_toList_shakeOutputOf LeanXmss.ShakeRead.keys (v.toList.take 50) (by simp)
  rwa [List.length_take, Vector.length_toList,
    show min 50 (18 * LeanXmss.chainCount) = 50 by simp [LeanXmss.chainCount]] at h

theorem keysOfOutput_keysOutput (t : PublicParameter × PrfKey × Vector UInt8 1246) :
    keysOfOutput (LeanXmss.cut LeanXmss.ShakeRead.keys (keysOutput t)) = (t.1, t.2.1.toList) := by
  have hlen := HashSig.length_littleEndianBytes 18 t.1
  have h50 : (keysOutput t).toList.take 50 = HashSig.littleEndianBytes 18 t.1 ++ t.2.1.toList := by
    rw [keysOutput_toList, List.take_left' (by simp [hlen])]
  show (HashSig.ofLittleEndianBytes 18
      (((LeanXmss.cut LeanXmss.ShakeRead.keys (keysOutput t)).toList.take 50).take 18),
    ((LeanXmss.cut LeanXmss.ShakeRead.keys (keysOutput t)).toList.take 50).drop 18) = _
  rw [take_cut_keys, h50, List.take_left' hlen, List.drop_left' hlen,
    HashSig.ofLittleEndianBytes_littleEndianBytes]

theorem keysOutput_bijective : Function.Bijective keysOutput := by
  refine ⟨?_, fun v => ?_⟩
  · rintro ⟨p, k, r⟩ ⟨p', k', r'⟩ h
    have h' := congrArg Vector.toList h
    rw [keysOutput_toList, keysOutput_toList] at h'
    dsimp only at h'
    have hl := HashSig.length_littleEndianBytes 18 p
    have hl' := HashSig.length_littleEndianBytes 18 p'
    obtain ⟨h1, h3⟩ := List.append_inj h' (by simp [hl, hl'])
    obtain ⟨h1, h2⟩ := List.append_inj h1 (by rw [hl, hl'])
    have hp : p = p' := by
      have := congrArg (HashSig.ofLittleEndianBytes 18) h1
      rwa [HashSig.ofLittleEndianBytes_littleEndianBytes,
        HashSig.ofLittleEndianBytes_littleEndianBytes] at this
    rw [hp, Vector.toList_inj.mp h2, Vector.toList_inj.mp h3]
  · have hlen : v.toList.length = 1296 := by simp [LeanXmss.chainCount]
    refine ⟨(HashSig.ofLittleEndianBytes 18 (v.toList.take 18),
      ⟨((v.toList.drop 18).take 32).toArray, by simp [hlen]⟩,
      ⟨(v.toList.drop 50).toArray, by simp [hlen]⟩), ?_⟩
    apply Vector.toList_inj.mp
    rw [keysOutput_toList]
    dsimp only
    rw [HashSig.littleEndianBytes_ofLittleEndianBytes (by simp [hlen])]
    simp only [Vector.toList_mk]
    rw [show 50 = 18 + 32 from rfl, ← List.drop_drop, List.append_assoc, List.take_append_drop,
      List.take_append_drop]

/-- **The keys are uniform**: `P` and `SK.prf`, read from a uniform SHAKE256 answer, are
uniform and independent. -/
theorem evalDist_keys {β : Type} (F : PublicParameter × List UInt8 → ProbComp β) :
    (($ᵗ LeanXmss.ShakeOutput : ProbComp _) >>= fun v =>
        F (keysOfOutput (LeanXmss.cut LeanXmss.ShakeRead.keys v))) =ᵈ
      (Concrete.samplePublicParameter >>= fun parameter => samplePrf >>= fun prf =>
        F (parameter, prf.toList)) := by
  let : SampleableType PublicParameter := SampleableType.ofFintype _
  let : SampleableType (PrfKey × Vector UInt8 1246) := SampleableType.ofFintype _
  let : SampleableType (PublicParameter × PrfKey × Vector UInt8 1246) := SampleableType.ofFintype _
  calc _ =ᵈ (keysOutput <$> ($ᵗ (PublicParameter × PrfKey × Vector UInt8 1246) : ProbComp _)) >>=
        fun v => F (keysOfOutput (LeanXmss.cut LeanXmss.ShakeRead.keys v)) :=
        (SampleableType.map_uniformSample_evalDistEq_of_bijective keysOutput_bijective).symm.bind_left _
    _ = ($ᵗ (PublicParameter × PrfKey × Vector UInt8 1246) : ProbComp _) >>= fun t =>
        F (t.1, t.2.1.toList) := by
        simp only [bind_map_left, keysOfOutput_keysOutput]
    _ =ᵈ (do
        let parameter ← ($ᵗ PublicParameter : ProbComp _)
        let rest ← ($ᵗ (PrfKey × Vector UInt8 1246) : ProbComp _)
        pure (parameter, rest)) >>= fun t => F (t.1, t.2.1.toList) :=
        Common.evalDist_independent_uniform_pair.symm.bind_left _
    _ =ᵈ (do
        let parameter ← ($ᵗ PublicParameter : ProbComp _)
        let rest ← (do
          let prf ← ($ᵗ PrfKey : ProbComp _)
          let tail ← ($ᵗ (Vector UInt8 1246) : ProbComp _)
          pure (prf, tail))
        pure (parameter, rest)) >>= fun t => F (t.1, t.2.1.toList) :=
        EvalDistEq.bind_left (EvalDistEq.bind_right _ fun _ =>
          Common.evalDist_independent_uniform_pair.symm.bind_left _) _
    _ =ᵈ _ := by
        simp only [bind_assoc, pure_bind]
        refine (EvalDistEq.bind_right _ fun parameter => EvalDistEq.bind_right _ fun prf =>
          OracleComp.EvalDistEq.bind_const _ _).trans ?_
        refine EvalDistEq.bind_left ?_ _
        unfold Concrete.samplePublicParameter
        exact EvalDistEq.of_forall_prEvent_eq fun p =>
          SampleableType.prEvent_uniformSample_inst_irrel (α := PublicParameter) _ _ p

/-! ## From the one-hash game to the clean table game -/

theorem tsum_mul_eq_of_evalDistEq {β : Type} {mx my : ProbComp β} (h : mx =ᵈ my) (f : β → ℝ≥0∞) :
    ∑' r, Pr{let x ← mx}[x = r] * f r = ∑' r, Pr{let x ← my}[x = r] * f r :=
  tsum_congr fun r => by rw [h.prEvent_eq (· = r)]

/-- A uniform table's chain starts weigh as uniform chain starts. -/
theorem tsum_startsOf (parameter : PublicParameter) (h : (LeafIndex → ChainIndex → Digest) → ℝ≥0∞) :
    ∑' g, Pr{let x ← ($ᵗ Table : ProbComp Table)}[x = g] * h (startsOf g parameter) =
      ∑' secret, Pr{let x ← Concrete.sampleSecret}[x = secret] * h secret := by
  calc _ = ∑' secret, Pr{let x ← ($ᵗ Table : ProbComp Table) >>= fun g =>
          (pure (startsOf g parameter) : ProbComp _)}[x = secret] * h secret := by
        rw [OracleComp.tsum_prEvent_bind_mul]
        simp only [OracleComp.tsum_prEvent_pure_mul]
    _ = ∑' secret, Pr{let x ← Concrete.sampleSecret >>= fun secret =>
          (pure secret : ProbComp _)}[x = secret] * h secret :=
        tsum_mul_eq_of_evalDistEq (evalDist_startsOf parameter fun secret => (pure secret : ProbComp _)) h
    _ = _ := by rw [bind_pure]

/-- The clean game's expected extra-shaped queries after key generation. -/
noncomputable def cleanExtraQueries (main1 : Adversary1) : ℝ≥0∞ :=
  ∑' parameter, Pr{let x ← Concrete.samplePublicParameter}[x = parameter] *
    ∑' secret, Pr{let x ← Concrete.sampleSecret}[x = secret] * cleanExtraAt main1 parameter secret

theorem run'_fst_counted {β : Type} (computation : OracleComp OracleWorld β) (cache : QueryCache HashSpec) :
    Prod.fst <$> (simulateQ romImpl (counted Tick computation)).run' cache =
      (simulateQ romImpl computation).run' cache := by
  conv_rhs => rw [← counted_forget Tick computation]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

theorem cleanGame_eq_at (main1 : Adversary1) :
    cleanGame main1 = Concrete.samplePublicParameter >>= fun parameter =>
      Concrete.sampleSecret >>= fun secret => Prod.fst <$> cleanGameAt main1 parameter secret := by
  simp only [cleanGame, cleanGameAt, drawDerivations, gameRestOf, bind_assoc, pure_bind, map_bind,
    run'_fst_counted]

/-- The clean game's ticks are among its extra-shaped queries. -/
theorem tickValue_cleanGameAt_le (main1 : Adversary1) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    tickValue (cleanGameAt main1 parameter secret) ≤
      Pr{let x ← Prod.fst <$> cleanGameAt main1 parameter secret}[x = true] +
        1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * cleanExtraAt main1 parameter secret := by
  unfold tickValue
  rw [prEvent_map]
  refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
  unfold cleanGameAt cleanExtraAt
  rw [OracleComp.tsum_prEvent_bind_mul]
  refine tsum_le_tsum fun rnd => mul_le_mul' le_rfl ?_
  rw [OracleComp.tsum_prEvent_bind_mul]
  refine tsum_le_tsum fun p => mul_le_mul' le_rfl ?_
  rw [StateT.run'_eq, OracleComp.tsum_prEvent_map_mul, ← expectedSimulatedQueryCount_eq_counted]
  exact expectedSimulatedQueryCount_mono romImpl (fun _ ht => tick_extraShape ht) _ _

/-- **The one-hash game is at most the clean table game**, its ticks and the guesses of `SK.prf`
paid at `2^-256` per expected extra-shaped query of the clean game, the ticks' cross term at most
`q + V` such guesses each. -/
theorem game1_le_clean (main1 : Adversary1) (q : Nat) (hown : OwnBound1 main1 q) :
    tickValue (($ᵗ Table : ProbComp _) >>= fun g ↦
        (simulateQ romImpl (counted Tick (game1 g main1))).run' ∅) ≤
      Pr{let x ← cleanGame main1}[x = true] +
        1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * (2 + (q + verifyHashCalls : ℕ) * (1 / ((2 ^ 256 : Nat) : ℝ≥0∞))) *
          cleanExtraQueries main1 := by
  set ε := 1 / ((2 ^ 256 : Nat) : ℝ≥0∞)
  set K := ε * (1 + ((q + verifyHashCalls : ℕ) : ℝ≥0∞) * ε)
  have hchain : (($ᵗ Table : ProbComp _) >>= fun g ↦
      (simulateQ romImpl (counted Tick (game1 g main1))).run' ∅) =ᵈ
      (Concrete.samplePublicParameter >>= fun parameter => ($ᵗ Table : ProbComp _) >>= fun g =>
        samplePrf >>= tableGame main1 parameter (startsOf g parameter)) := by
    refine (game1_split (counted Tick) main1).trans ?_
    refine (evalDist_keys fun keys => ($ᵗ Table : ProbComp _) >>= fun g ↦
      (simulateQ romImpl (counted Tick (game1K g keys main1))).run' ∅).trans ?_
    refine EvalDistEq.bind_right _ fun parameter => ?_
    exact (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
      (EvalDistEq.bind_right _ fun g => EvalDistEq.bind_right _ fun prf =>
        evalDist_game1K g parameter prf main1)
  rw [tickValue_congr hchain, tickValue_bind]
  calc _ ≤ ∑' parameter, Pr{let x ← Concrete.samplePublicParameter}[x = parameter] *
        ∑' g, Pr{let x ← ($ᵗ Table : ProbComp Table)}[x = g] *
          (Pr{let x ← Prod.fst <$> cleanGameAt main1 parameter (startsOf g parameter)}[x = true] +
            (ε + K) * cleanExtraAt main1 parameter (startsOf g parameter)) := by
        refine tsum_le_tsum fun parameter => mul_le_mul' le_rfl ?_
        rw [tickValue_bind]
        refine tsum_le_tsum fun g => mul_le_mul' le_rfl ?_
        refine (tableGame_le_clean main1 q hown parameter _).trans ?_
        refine (add_le_add (tickValue_cleanGameAt_le main1 parameter _) le_rfl).trans (le_of_eq ?_)
        ring
    _ = ∑' parameter, Pr{let x ← Concrete.samplePublicParameter}[x = parameter] *
        ∑' secret, Pr{let x ← Concrete.sampleSecret}[x = secret] *
          (Pr{let x ← Prod.fst <$> cleanGameAt main1 parameter secret}[x = true] +
            (ε + K) * cleanExtraAt main1 parameter secret) := by
        refine tsum_congr fun parameter => congrArg (_ * ·) ?_
        exact tsum_startsOf parameter fun secret =>
          Pr{let x ← Prod.fst <$> cleanGameAt main1 parameter secret}[x = true] +
            (ε + K) * cleanExtraAt main1 parameter secret
    _ = (∑' parameter, Pr{let x ← Concrete.samplePublicParameter}[x = parameter] *
          ∑' secret, Pr{let x ← Concrete.sampleSecret}[x = secret] *
            Pr{let x ← Prod.fst <$> cleanGameAt main1 parameter secret}[x = true]) +
          (ε + K) * cleanExtraQueries main1 := by
        rw [cleanExtraQueries]
        simp only [mul_add, tsum_add, mul_left_comm _ (ε + K), ENNReal.tsum_mul_left]
    _ = _ := by
        rw [cleanGame_eq_at, OracleComp.prEvent_bind_eq_tsum]
        simp only [OracleComp.prEvent_bind_eq_tsum]
        congr 1
        simp only [K]
        ring

end XmssSecurity.Bridge
end
