module

public import XmssSecurity.Proof.Bridge.Real

/-!
# The one-hash game's hash calls

Static bounds on the honest hash calls over a table: key generation makes `keygenQueries`, a
signature at most `realSignCalls` (its randomizer base, its `2^32` trials, the chains and the path
it rebuilds), and verification `realVerifyCalls`. With the adversary's own calls and requests
bounded, so is the whole one-hash game (`seededBudget`). The one-hash adversary `adv1` makes at
most the adversary's own hash calls, and its requests (`adv1_own`, `adv1_requests`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning ShakeBridge LeanXmss.KeyGenerationAndSigning

set_option backward.isDefEq.respectTransparency false

local notation "RH" => OracleComp LeanXmss.HashSpec

attribute [local irreducible] LeanXmss.Codeword.decode

theorem QueryCount.total {ι : Type} {spec : OracleSpec ι} {α : Type} {c : OracleComp spec α} {n : Nat}
    (h : QueryCount c n) : IsTotalQueryBound c n := by
  induction h with
  | pure a => exact isQueryBound_pure _ _ _ _
  | query x next n _ ih =>
      rw [isTotalQueryBound_query_bind_iff]
      exact ⟨Nat.succ_pos _, fun a => by simpa using ih a⟩

theorem tbind {ι : Type} {spec : OracleSpec ι} {α β : Type} {first : OracleComp spec α}
    {next : α → OracleComp spec β} {a b n : Nat}
    (h1 : IsTotalQueryBound first a) (h2 : ∀ value, IsTotalQueryBound (next value) b) (h : a + b ≤ n) :
    IsTotalQueryBound (first >>= next) n :=
  (isTotalQueryBound_bind h1 h2).mono h

theorem tpure {ι : Type} {spec : OracleSpec ι} {α : Type} (a : α) (n : Nat) :
    IsTotalQueryBound (pure a : OracleComp spec α) n :=
  isQueryBound_pure _ _ _ _

theorem nodeQueries_le {level : Nat} (h : level ≤ 32) : nodeQueries level ≤ nodeQueries 32 := by
  have hp : 2 ^ level ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) h
  have h1 : 1 ≤ 2 ^ level := Nat.one_le_two_pow
  simp only [nodeQueries]
  have := Nat.mul_le_mul_right (216 + 1) hp
  omega

/-! ## The honest computations -/

theorem queryCount_realHash (parameter : PublicParameter) (domain : LeanXmss.HashDomain)
    (payload : HashInput) :
    QueryCount (LeanXmss.Verification.tweakableHashWithHash parameter domain payload :
      RH HashSig.Digest) 1 := by
  unfold LeanXmss.Verification.tweakableHashWithHash LeanXmss.Verification.thWithHash
  exact (queryCount_oracleHash _).bind
    (f := fun output => (pure (HashSig.truncateHash output) : OracleComp HashSpec HashSig.Digest))
    fun _ => QueryCount.pure _

theorem queryCount_messageDigest (parameter : HashSig.PublicParameter) (root : HashSig.Digest)
    (key : LeanXmss.LeafIndex) (message : HashSig.Message) (randomness : HashSig.Randomizer) :
    QueryCount (LeanXmss.Verification.messageDigestWithHash parameter root key message randomness :
      RH HashSig.Digest) 1 := by
  unfold LeanXmss.Verification.messageDigestWithHash
  exact (queryCount_oracleHash (LeanXmss.digestInput randomness parameter root message key)).bind
    (f := fun output => (pure (HashSig.truncateHash output) : OracleComp HashSpec HashSig.Digest))
    fun _ => QueryCount.pure _

theorem queryCount_realChainWalk (parameter : PublicParameter) (key : LeanXmss.LeafIndex)
    (chain : ChainIndex) (start steps : Nat) (hsteps : start + steps ≤ chainLength - 1)
    (value : Digest) :
    QueryCount (LeanXmss.Verification.chainWalkWithHash parameter key chain start steps value :
      RH HashSig.Digest) steps := by
  induction steps with
  | zero => exact .pure _
  | succ steps ih =>
      rw [LeanXmss.Verification.chainWalk_eq_succ]
      refine (ih (by omega)).bind fun previous => ?_
      rw [dite_eq_left (show start + steps < HashSig.chainLength - 1 by
        simp only [chainLength, winternitzBits, HashSig.chainLength, HashSig.winternitzBits] at hsteps ⊢
        omega)]
      exact queryCount_realHash _ _ _

theorem total_realChainWalk (parameter : PublicParameter) (key : LeanXmss.LeafIndex)
    (chain : ChainIndex) (start steps : Nat) (hsteps : start + steps ≤ chainLength - 1)
    (value : Digest) :
    IsTotalQueryBound (LeanXmss.Verification.chainWalkWithHash parameter key chain start steps value :
      RH HashSig.Digest) 3 :=
  (queryCount_realChainWalk parameter key chain start steps hsteps value).total.mono (by
    simp only [chainLength, winternitzBits] at hsteps; omega)

theorem total_chains {f : LeanXmss.ChainIndex → RH HashSig.Digest}
    (h : ∀ chain, IsTotalQueryBound (f chain) 3) :
    IsTotalQueryBound (HashSig.OverPermutation.sequenceFin f) 216 := by
  rw [sequenceFin_eq]
  exact total_sequenceFin 3 f h

variable (g : Table)

/-- The hash calls of a one-time signature over a table: the trials, then the chains. -/
theorem total_otsSignFrom (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : HashSig.Message) (base : HashSig.Randomizer) :
    ∀ attempts trial, IsTotalQueryBound (simulateQ (tabH g) (otsSignFromWithHash
      (m := OracleComp LeanXmss.TwoHash) parameter root key secretKey0 message base attempts trial))
        (attempts + 216)
  | 0, _ => by
      rw [otsSignFromWithHash_zero, simulateQ_pure]
      exact tpure _ _
  | attempts + 1, trial => by
      rw [otsSignFromWithHash_succ, simulateQ_bind, Tab.messageDigest]
      refine tbind (queryCount_messageDigest parameter root key message _).total
        (b := attempts + 216) (fun digest => ?_) (by omega)
      rcases LeanXmss.Codeword.decode digest with _ | encoding
      · exact total_otsSignFrom parameter root key message base attempts (trial + 1)
      · simp only [simulateQ_bind, simulateQ_pure, tab_otsSecrets, pure_bind,
          LeanXmss.simulateQ_sequenceFin, Tab.chainWalk]
        refine tbind (total_chains fun chain => total_realChainWalk _ _ _ 0 _ ?_ _) (b := 0)
          (fun _ => tpure _ _) (by omega)
        have := (encoding chain).isLt
        simp only [HashSig.chainLength, HashSig.winternitzBits, chainLength, winternitzBits] at this ⊢
        omega

theorem total_treeNode (parameter : PublicParameter) (level j : Nat) (hlevel : level ≤ 32)
    (hj : j < 2 ^ (32 - level)) :
    IsTotalQueryBound (simulateQ (tabH g) (treeNodeWithHash (m := OracleComp LeanXmss.TwoHash)
      parameter secretKey0 level j)) (nodeQueries 32) := by
  rw [tab_treeNode g parameter level hlevel j hj]
  exact (queryCount_treeNode _ _ _ (by simp only [treeHeight]; omega) _).total.mono
    (nodeQueries_le hlevel)

theorem total_treePath (parameter : PublicParameter) (key : LeafIndex) :
    IsTotalQueryBound (simulateQ (tabH g) (treePathWithHash (m := OracleComp LeanXmss.TwoHash)
      parameter secretKey0 key)) (32 * nodeQueries 32) := by
  unfold treePathWithHash
  rw [LeanXmss.simulateQ_sequenceFin, sequenceFin_eq]
  refine (total_sequenceFin (nodeQueries 32) _ fun level => ?_).mono ?_
  · have hlevel : level.val < 32 := level.isLt
    have hb : key.val / 2 ^ level.val < 2 ^ (32 - level.val) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        show 32 - level.val + level.val = 32 by omega]
      exact lt_of_lt_of_eq key.isLt (by norm_num [lifetime, treeHeight])
    exact total_treeNode g _ _ _ (by omega) (xor_one_lt hb (by omega))
  · simp only [LeanXmss.logLifetime, le_refl]

/-- A signature over a table: the randomizer base, the trials, the chains and the path. -/
def realSignCalls : Nat := 1 + (2 ^ 32 + 216) + 32 * nodeQueries 32

theorem total_sign (parameter : PublicParameter) (prfKey : List UInt8) (root : Digest)
    (index : LeafIndex) (message : Message) :
    IsTotalQueryBound (simulateQ (tabH g) (signWithHash (m := OracleComp LeanXmss.TwoHash)
      ⟨secretKey0, parameter, prfKey, root⟩ index message)) realSignCalls := by
  simp only [signWithHash, otsSignWithHash, randomizerBaseWithHash, simulateQ_bind, Tab.oracleHash,
    bind_assoc, pure_bind]
  refine tbind (queryCount_oracleHash _).total (b := (2 ^ 32 + 216) + 32 * nodeQueries 32)
    (fun base => ?_) (by simp only [realSignCalls]; omega)
  refine tbind (total_otsSignFrom g _ _ _ _ _ _ _) (b := 32 * nodeQueries 32) (fun result => ?_)
    (by simp only [LeanXmss.randomizerAttemptLimit]; omega)
  rcases result with _ | ⟨randomness, values⟩
  · simp only [simulateQ_pure]
    exact tpure _ _
  · simp only [simulateQ_bind, simulateQ_pure]
    exact tbind (total_treePath g _ _) (b := 0) (fun _ => tpure _ _) le_rfl

/-- Key generation over a table: the tree. -/
theorem total_root (parameter : PublicParameter) :
    IsTotalQueryBound (simulateQ (tabH g) (treeNodeWithHash (m := OracleComp LeanXmss.TwoHash)
      parameter secretKey0 LeanXmss.logLifetime 0)) keygenQueries := by
  rw [tab_root]
  exact (queryCount_treeNode _ _ _ le_rfl _).total

/-! ## Verification -/

section Verification

/- A tree node at the literal height `32` unfolds to `2^32` leaves under `whnf`. -/
attribute [local irreducible] LeanXmss.logLifetime

theorem total_treeFold (parameter : PublicParameter) (key : LeanXmss.LeafIndex)
    (path : Fin LeanXmss.logLifetime → HashSig.Digest) :
    ∀ (levels : Nat) (value : HashSig.Digest),
      IsTotalQueryBound (LeanXmss.Verification.treeFoldWithHash parameter key path levels value :
        RH HashSig.Digest) levels
  | 0, _ => tpure _ _
  | levels + 1, value => by
      rw [LeanXmss.Verification.treeFold_eq_succ]
      refine tbind (total_treeFold parameter key path levels value) (b := 1) (fun current => ?_) le_rfl
      dsimp only
      split <;> exact (queryCount_realHash _ _ _).total

theorem total_otsLeaf (parameter : PublicParameter) (root : Digest) (key : LeanXmss.LeafIndex)
    (message : HashSig.Message) (randomness : HashSig.Randomizer)
    (values : LeanXmss.ChainIndex → HashSig.Digest) :
    IsTotalQueryBound (LeanXmss.Verification.otsLeafWithHash parameter root key message randomness
      values : RH (Option HashSig.Digest)) (1 + (216 + 1)) := by
  unfold LeanXmss.Verification.otsLeafWithHash
  refine tbind (queryCount_messageDigest parameter root key message randomness).total
    (b := 216 + 1) (fun digest => ?_) le_rfl
  split
  · refine tbind (total_chains fun chain => total_realChainWalk _ _ _ _ _ ?_ _) (b := 1)
      (fun endpoints => ?_) le_rfl
    · have := (‹LeanXmss.Encoding› chain).isLt
      simp only [HashSig.chainLength, HashSig.winternitzBits, chainLength, winternitzBits] at this ⊢
      omega
    · exact tbind (queryCount_realHash _ _ _).total (b := 0) (fun _ => tpure _ _) le_rfl
  · exact tpure _ _

/-- Verification: the digest, the chains, the leaf and the path. -/
def realVerifyCalls : Nat := 1 + (216 + 1) + 32

theorem total_verifyWithHash (publicKey : LeanXmss.PublicKeyFields) (message : HashSig.Message)
    (signature : LeanXmss.SignatureFields) :
    IsTotalQueryBound (LeanXmss.Verification.verifyWithHash publicKey message signature : RH Bool)
      realVerifyCalls := by
  unfold LeanXmss.Verification.verifyWithHash
  refine tbind (total_otsLeaf _ _ _ _ _ _) (b := 32) (fun leaf => ?_) le_rfl
  split
  · refine tbind ((total_treeFold _ _ _ _ _).mono (show LeanXmss.logLifetime ≤ 32 by
      simp only [LeanXmss.logLifetime, le_refl])) (b := 0) (fun _ => tpure _ _) le_rfl
  · exact tpure _ _

end Verification

/-! ## The game -/

/-- The one-hash adversary's own hash calls: at most `q` on every path. -/
def OwnBound1 (main1 : Adversary1) (q : Nat) : Prop :=
  ∀ pk, IsQueryBoundP (main1 pk) (fun input => input matches .inl (.inr _)) q

/-- At most `s` signing requests on every path. -/
def RequestBound1 (main1 : Adversary1) (s : Nat) : Prop :=
  ∀ pk, IsQueryBoundP (main1 pk) (fun input => input matches .inr _) s

theorem realOwn_iff (t : (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpecFields).Domain) :
    (t matches .inl (.inr _)) = true ↔ OnWorld IsWorldHashQuery t := by
  rcases t with (_ | _) | _ <;> simp [OnWorld, IsWorldHashQuery]

theorem real_forward_bound (t : LeanXmss.OracleWorld.Domain) :
    IsQueryBoundP ((QueryImpl.ofLift LeanXmss.OracleWorld
        (WriterT (QueryLog LeanXmss.SigningOracleSpecFields)
          (OracleComp LeanXmss.OracleWorld))) t).run
      IsWorldHashQuery (if IsWorldHashQuery t then 1 else 0) := by
  change IsQueryBoundP ((fun a => (a, (∅ : QueryLog LeanXmss.SigningOracleSpecFields))) <$>
    (liftM (LeanXmss.OracleWorld.query t) : OracleComp LeanXmss.OracleWorld _)) IsWorldHashQuery _
  rw [isQueryBoundP_map_iff, ← bind_pure (liftM _), isQueryBoundP_query_bind_iff]
  refine ⟨?_, fun _ => isQueryBoundP_pure _ _ _⟩
  by_cases h : IsWorldHashQuery t <;> simp [h]

theorem signing1_bound (parameter : PublicParameter) (prfKey : List UInt8) (root : Digest)
    (request : LeanXmss.SigningRequest) :
    IsQueryBoundP (signing1 g ⟨secretKey0, parameter, prfKey, root⟩ request).run IsWorldHashQuery
      realSignCalls := by
  simp only [signing1, QueryImpl.withLogging_apply]
  simp [WriterT.run_bind, WriterT.run_liftM, WriterT.run_tell]
  exact isQueryBoundP_liftM_of_total _ _ (by rw [scheme_sign]; exact total_sign g _ _ _ _ _)

/-- The one-hash game's budget: key generation, the adversary's own calls, its requests' and
verification. -/
theorem seededBudget (main1 : Adversary1) (q s : Nat) (hown : OwnBound1 main1 q)
    (hsign : RequestBound1 main1 s) :
    SeededBudget main1 (keygenQueries + (q + s * realSignCalls) + realVerifyCalls) := by
  intro g' parameter prf
  apply hashQueryBound_of_isQueryBoundP
  rw [game1K_eq]
  unfold realRest1
  rw [show keygenQueries + (q + s * realSignCalls) + realVerifyCalls =
    keygenQueries + ((q + s * realSignCalls) + (realVerifyCalls + 0)) by omega]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_of_total _ _
    (queryCount_treeNode _ _ _ le_rfl _).total) fun root _ => ?_
  refine isQueryBoundP_bind (isQueryBoundP_simulateQ_writer_run IsWorldHashQuery _ realSignCalls
    real_forward_bound (fun request => signing1_bound g' _ _ _ request) _ q s
    ((isQueryBoundP_congr_pred realOwn_iff).mp (hown _))
    ((isQueryBoundP_congr_pred fun t => by rcases t with _ | _ <;> simp [OnSecond]).mp (hsign _)))
    fun result _ => ?_
  obtain ⟨forgery, log⟩ := result
  exact isQueryBoundP_bind (isQueryBoundP_liftM_of_total _ _ (total_verifyWithHash _ _ _))
    fun _ _ => isQueryBoundP_pure _ _ _

/-! ## The one-hash adversary's calls

`adv1` answers the adversary's SHAKE256 calls with its own coins and forwards the rest: each query
of the adversary costs `adv1` at most one Keccak-256 call, and none unless it is a hash call. -/

/-- An own hash call of the two-hash adversary. -/
abbrev OwnQuery2 (t : (Common.TwoHash.World HashSig.HashOutput LeanXmss.ShakeOutput +
    LeanXmss.SigningOracleSpecFields).Domain) : Prop := (t matches .inl (.inr _)) = true

/-- A signing request of the two-hash adversary. -/
abbrev Request2 (t : (Common.TwoHash.World HashSig.HashOutput LeanXmss.ShakeOutput +
    LeanXmss.SigningOracleSpecFields).Domain) : Prop := (t matches .inr _) = true

/-- No query satisfies `False`. -/
theorem isQueryBoundP_false {ι : Type} {spec : OracleSpec ι} {α : Type} (oa : OracleComp spec α)
    (n : Nat) : IsQueryBoundP oa (fun _ => False) n :=
  ((isQueryBoundP_congr_pred (fun _ => by simp)).mp ((isQueryBoundP_zero_iff oa (fun _ => True)).2
    (allQueriesSatisfy_of_forall (fun _ => trivial) _))).mono (Nat.zero_le _)

/-- A computation of coins and Keccak-256, lifted beside the signing oracle. -/
theorem liftLeft_bound {α : Type} (X : OracleComp LeanXmss.OracleWorld α)
    (pY : (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpecFields).Domain → Prop) [DecidablePred pY]
    (pX : LeanXmss.OracleWorld.Domain → Prop) [DecidablePred pX] (hp : ∀ u, pX u ↔ pY (.inl u))
    (n : Nat) (h : IsQueryBoundP X pX n) :
    IsQueryBoundP (liftLeft (spec₂ := LeanXmss.SigningOracleSpecFields) X) pY n := by
  unfold liftLeft
  exact IsQueryBoundP.liftComp_subSpec (q := pY) hp h

theorem intA_own (t : (Common.TwoHash.World HashSig.HashOutput LeanXmss.ShakeOutput +
    LeanXmss.SigningOracleSpecFields).Domain) (c : ShakeP.QueryCache) :
    IsQueryBoundP ((intA t).run c)
      (fun u : (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpecFields).Domain =>
        (u matches .inl (.inr _)) = true) (if OwnQuery2 t then 1 else 0) := by
  rcases t with (n | m | m) | request
  · refine liftLeft_bound _ _ (fun u => (u matches .inr _) = true)
      (fun u => by rcases u with _ | _ <;> simp) _ ?_
    simp [intS, isQueryBoundP_map_iff]
  · refine liftLeft_bound _ _ (fun u => (u matches .inr _) = true)
      (fun u => by rcases u with _ | _ <;> simp) _ ?_
    simp [intS, isQueryBoundP_map_iff]
  · refine liftLeft_bound _ _ (fun u => (u matches .inr _) = true)
      (fun u => by rcases u with _ | _ <;> simp) _ ?_
    simp only [intS, StateT.run_mk]
    exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False) (fun u => by simp)
      (isQueryBoundP_false _ _)
  · simp [intA, isQueryBoundP_map_iff]

theorem intA_request (t : (Common.TwoHash.World HashSig.HashOutput LeanXmss.ShakeOutput +
    LeanXmss.SigningOracleSpecFields).Domain) (c : ShakeP.QueryCache) :
    IsQueryBoundP ((intA t).run c)
      (fun u : (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpecFields).Domain =>
        (u matches .inr _) = true) (if Request2 t then 1 else 0) := by
  rcases t with (n | m | m) | request
  · refine liftLeft_bound _ _ (fun _ => False) (fun u => by simp) _ ?_
    exact isQueryBoundP_false _ _
  · refine liftLeft_bound _ _ (fun _ => False) (fun u => by simp) _ ?_
    exact isQueryBoundP_false _ _
  · refine liftLeft_bound _ _ (fun _ => False) (fun u => by simp) _ ?_
    exact isQueryBoundP_false _ _
  · simp [intA, isQueryBoundP_map_iff]

/-- The one-hash adversary makes at most the adversary's own hash calls. -/
theorem adv1_own (main : LeanXmss.PublicKeyFields → OracleComp (Common.TwoHash.World HashSig.HashOutput
    LeanXmss.ShakeOutput + LeanXmss.SigningOracleSpecFields) LeanXmss.ForgeryFields) (q : Nat)
    (hq : ∀ pk, IsQueryBoundP (main pk) OwnQuery2 q) : OwnBound1 (adv1 main) q := fun pk => by
  unfold adv1
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  exact (hq pk).simulateQ_run_StateT_of_step (fun t c => intA_own t c) _

/-- The one-hash adversary makes the adversary's signing requests. -/
theorem adv1_requests (main : LeanXmss.PublicKeyFields → OracleComp (Common.TwoHash.World HashSig.HashOutput
    LeanXmss.ShakeOutput + LeanXmss.SigningOracleSpecFields) LeanXmss.ForgeryFields) (s : Nat)
    (hs : ∀ pk, IsQueryBoundP (main pk) Request2 s) : RequestBound1 (adv1 main) s := fun pk => by
  unfold adv1
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  exact (hs pk).simulateQ_run_StateT_of_step (fun t c => intA_request t c) _

end XmssSecurity.Bridge
end
