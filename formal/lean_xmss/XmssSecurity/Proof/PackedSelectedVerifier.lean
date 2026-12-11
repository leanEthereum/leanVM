module

public import XmssSecurity.Proof.PackedSelectedCache
public import XmssSecurity.Proof.PackedVerifierRemainder
import all XmssSecurity.Proof.PackedSelectedCache
import all XmssSecurity.Proof.PackedCollisionWitness
import all XmssSecurity.Proof.PackedVerifierRemainder
import all XmssSecurity.Proof.PackedHistory
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedVerifierCost
import all XmssSecurity.Proof.PackedClient
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.PackedReplay

/-! # Charging the distinguished chain and authentication path after a digest is decoded -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open HashSig HashSig.OverPermutation LeanXmss Common Common.SufCma OracleComp OracleSpec
open LeanXmss.VerifierWitness LeanXmss.ProgrammedChains
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

abbrev hashLift : QueryImpl LeanXmss.HashSpec (OracleComp TranscriptCalls) :=
  fun t => liftM (TranscriptCalls.query (.inl (.inr t)))

/-- Interpreter for verifier hash calls, returning no observation on hidden contact. -/
noncomputable def stoppedHashes {α : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (depth : Depths) : OracleComp LeanXmss.HashSpec α → OracleComp World (Option α)
  | .pure v => pure (some v)
  | .queryBind x k => if contactAt p u depth x then pure none else
      hashAction p u ends high x >>= fun v => stoppedHashes p u ends high depth (k v)

private theorem stopped_query {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (depth : Depths) (t : HashInput) (k : HashOutput → OracleComp LeanXmss.HashSpec α) :
    stoppedHashes p u ends high depth ((liftM (LeanXmss.HashSpec.query t) : OracleComp LeanXmss.HashSpec _) >>= k) =
      (if contactAt p u depth t then pure none else hashAction p u ends high t >>= fun v => stoppedHashes p u ends high depth (k v)) := rfl

theorem until_hashes {α β : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (st : DisclosureState) (v : OracleComp LeanXmss.HashSpec α)
    (finish : α → DisclosureState → OracleComp World (Option β)) :
    installedUntilWith none p u ends high ctx true (simulateQ hashLift v) st finish =
      (stoppedHashes p u ends high st.depths v >>= fun out => match out with
        | none => pure none | some b => finish b st) := by
  induction v using OracleComp.inductionOn with
  | pure b => change _ = (pure (some b) >>= _); rw [pure_bind]; rfl
  | query_bind t k ih =>
    rw [simulateQ_query_bind,until_bind]
    change (if true && contactAt p u st.depths t then _ else _) = _
    rw [stopped_query]
    simp only [Bool.true_and]
    split
    · rw [pure_bind]
    · rw [bind_assoc]
      exact bind_congr ih

private theorem stopped_cost {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (depth : Depths) (i : ChainIndex) (v : OracleComp LeanXmss.HashSpec α)
    (n : Nat) (cost : QueryCostAtMost v (fun x => keptFee p i (.inr x)) n) :
    QueryCostAtMost (stoppedHashes p u ends high depth v) (keptFee p i) n := by
  induction v using OracleComp.inductionOn generalizing n with
  | pure b => exact isWeightBound_pure ..
  | query_bind t k ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp cost
    rw [stopped_query]
    split
    · exact isWeightBound_pure ..
    · rw [← Nat.add_sub_of_le room]
      apply QueryCostAtMost.bind
      · by_cases existsHonest : ∃ a : Position, chainInput p a.1 a.2.1 a.2.2 (u a) = t
        · obtain ⟨a,rfl⟩ := existsHonest
          rw [hashAction,installed_hit,simulateQ_pure]
          exact isWeightBound_pure ..
        · rw [hashAction,installed_miss _ _ _ _ _ (not_exists.mp existsHonest)]
          exact isWeightBound_query (spec := World) (keptFee p i) (.inr t)
      · exact fun v => ih v _ (tail v)

attribute [local irreducible] Verification.chainWalkWithHash Verification.treeFoldWithHash Verification.afterDigest stoppedHashes

/-- At most three priced chain queries, one leaf hash and 32 parent hashes occur
after decoding. All other chains still run against the same oracle. -/
theorem selected_hash_cost (pk : PublicKeyFields) (s : SignatureFields) (word : HashOutput) (i : ChainIndex) :
    QueryCostAtMost (Verification.afterDigest pk s word) (fun x => keptFee pk.parameter i (.inr x)) 36 := by
  classical
  let wt (x : HashInput) := keptFee pk.parameter i (.inr x)
  have one x : wt x ≤ 1 := by change (if Kept pk.parameter i x then 1 else 0) ≤ 1; split <;> decide
  have tweak (d : LeanXmss.HashDomain) xs n (lim : wt (HashSig.hasherInput pk.parameter (LeanXmss.hashDomainAddress d) xs) ≤ n) :
      QueryCostAtMost (spec := LeanXmss.HashSpec) (Verification.tweakableHashWithHash pk.parameter d xs) wt n :=
    ((isWeightBound_query (spec := LeanXmss.HashSpec) wt _).bind (b := 0) fun _ => isWeightBound_pure _ _ 0).mono lim
  have walk j start n v : QueryCostAtMost (spec := LeanXmss.HashSpec)
      (Verification.chainWalkWithHash pk.parameter s.leafIndex j start n v) wt (n * (if j = i then 1 else 0)) := by
    induction n with
    | zero => unfold Verification.chainWalkWithHash; trivial
    | succ n ih =>
      unfold Verification.chainWalkWithHash at ih ⊢
      rw [walkChain,Nat.succ_mul]
      apply ih.bind
      intro z
      split
      · rename_i short
        apply tweak
        change (if Kept pk.parameter _ (chainInput pk.parameter s.leafIndex j ⟨_,short⟩ z) then (1 : Nat) else 0) ≤ (if j = i then (1 : Nat) else 0)
        rw [propext (kept_site (i := i) (chain_atSite pk.parameter s.leafIndex j ⟨_,short⟩ z))]
        by_cases same : j = i <;> simp [selectedSite,same]
      · exact isWeightBound_pure ..
  have path h v : QueryCostAtMost (spec := LeanXmss.HashSpec)
      (Verification.treeFoldWithHash pk.parameter s.leafIndex s.authenticationPath h v) wt h := by
    induction h with
    | zero => unfold Verification.treeFoldWithHash; trivial
    | succ h ih =>
      unfold Verification.treeFoldWithHash at ih ⊢
      rw [foldPath]
      apply ih.bind
      intro _
      split <;> exact tweak _ _ _ (one _)
  unfold Verification.afterDigest
  cases hw : LeanXmss.Codeword.decode (HashSig.truncateHash word) with
  | none => exact isWeightBound_pure ..
  | some d =>
    apply QueryCostAtMost.bind (a := 3) (b := 33)
    · apply (Verification.sequenceCost wt _ (fun j => (3-(d j).val) * (if j = i then 1 else 0)) (fun j => walk j _ _ _)).mono
      simp
    · intro vals
      apply QueryCostAtMost.bind (a := 1) (b := 32)
      · unfold Verification.leafHashWithHash
        exact tweak _ _ _ (one _)
      · intro leaf
        exact (path logLifetime leaf).bind (b := 0) fun _ => isWeightBound_pure ..

/-- Stopping verification on hidden contact preserves the selected-chain bound. -/
theorem selected_remainder_cost (pk : PublicKeyFields) (s : SignatureFields) (word : HashOutput)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (depth : Depths) (i : ChainIndex) :
    QueryCostAtMost (stoppedHashes pk.parameter u ends high depth (Verification.afterDigest pk s word)) (keptFee pk.parameter i) 36 := by
  exact stopped_cost pk.parameter u ends high depth i _ 36 (selected_hash_cost pk s word i)

end XmssSecurity.Bridge.PackedAccounting
end
