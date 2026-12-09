module

public import XmssSecurity.Proof.TranscriptRisk
public import XmssSecurity.Proof.SigningSelectionBound
import all XmssSecurity.Proof.TableSelection
import all XmssSecurity.Proof.UniformDerivations
import all XmssSecurity.Proof.FirstRequest
import all XmssSecurity.Proof.LeafHeaderCost
import all XmssSecurity.Proof.CleanReplay
import all XmssSecurity.Proof.ProgrammedChains
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.TranscriptRisk
import all XmssSecurity.Proof.SignerCache

/-!
# Message-header queries before signing on the installed transcript

For a fixed leaf, stop the physical execution at its first request or its
first concealed-chain contact. Other signatures run on the shared cache.
Only direct queries can occupy a new input under the designated leaf's
message header before this stopping time.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation OracleSpec OracleComp Common Common.SufCma
open DerivationTable Verification VerifierWitness RandomizerSelection
open scoped ENNReal BigOperators

private theorem tree_free (p : PublicParameter) (ends : Ends) (k : LeafIndex) (n j : Nat) :
    QueryCostAtMost (endpointTree p ends n j) (fun x ↦ headerCost (leafHeader p k) (.inr x)) 0 := by
  induction n generalizing j with
  | zero =>
    unfold endpointTree
    rw [buildTreeWith]
    exact hash_zero _ _ _ _ (by simp)
  | succ n ih =>
    unfold endpointTree at ih ⊢
    rw [buildTreeWith]
    exact (ih _).bind fun _ ↦ (ih _).bind fun _ ↦ hash_zero _ _ _ _ (by simp)

/-- An honest request at another leaf consumes no queries under this leaf's
message header, including authentication path reconstruction and failed searches. -/
theorem other_sign_free (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) (depth : Depths) (k : LeafIndex)
    (other : r.leafIndex ≠ k) :
    QueryCostAtMost (simulateQ (atTable u) (disclosureSign p ends bases r depth)) (headerCost (leafHeader p k)) 0 := by
  rw [sign_result_run]
  apply QueryCostAtMost.bind (b := 0) _ (fun _ ↦ isWeightBound_pure _ _ 0)
  change QueryCostAtMost (liftM (signingData p ends bases r) : OracleComp World _) _ 0
  apply lift_header
  unfold signingData
  apply (search_zero _ _ _ other ..).bind (b := 0)
  rintro (_ | ⟨rho,d⟩)
  · trivial
  · exact (sequence_zero _ _ _ fun _ ↦ tree_free ..).bind fun _ ↦ isWeightBound_pure _ _ 0

/-- The message chosen by the first request to the designated leaf, if one
occurs before the first concealed-chain contact or the submission. -/
noncomputable def beforeRequest {α : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (k : LeafIndex) : OracleComp TranscriptCalls α → Depths → OracleComp World (Option Message)
  | .pure _, _ => pure none
  | .queryBind (.inl (.inl n)) f, d =>
    .queryBind (.inl n) fun v ↦ beforeRequest p u ends high bases k (f v) d
  | .queryBind (.inl (.inr x)) f, d => if contactAt p u d x then pure none else do
    let w ← hashAction p u ends high x
    beforeRequest p u ends high bases k (f w) d
  | .queryBind (.inr r) f, d => if r.leafIndex = k then pure (some r.message) else do
    let z ← simulateQ (atTable u) (disclosureSign p ends bases r d)
    beforeRequest p u ends high bases k (f z.1) z.2

private theorem before_cost {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (k : LeafIndex)
    (x : OracleComp TranscriptCalls α) (q : Nat) (bd : QueryCostAtMost x advHashCalls q) (d : Depths) :
    QueryCostAtMost (beforeRequest p u ends high bases k x d) (headerCost (leafHeader p k)) q := by
  induction x using OracleComp.inductionOn generalizing d q with
  | pure v => exact isWeightBound_pure _ _ _
  | query_bind t f ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp bd
    change QueryCostAtMost (beforeRequest p u ends high bases k (.queryBind t f) d) _ _
    rcases t with (n | y) | r
    · rw [beforeRequest]
      change QueryCostAtMost (liftM (World.query (.inl n)) >>= fun v ↦ beforeRequest p u ends high bases k (f v) d) _ _
      rw [isWeightBound_query_bind_iff]
      exact ⟨Nat.zero_le _,fun v ↦ ih v q (tail v) d⟩
    · rw [beforeRequest]
      split
      · exact isWeightBound_pure _ _ _
      · have one : QueryCostAtMost (hashAction p u ends high y) (headerCost (leafHeader p k)) 1 := by
          by_cases h : ∃ i : Position, chainInput p i.1 i.2.1 i.2.2 (u i) = y
          · obtain ⟨i,rfl⟩ := h
            rw [hashAction,installed_hit,simulateQ_pure]
            exact isWeightBound_pure _ _ _
          · rw [show hashAction p u ends high y = hq (hs := HashSpec) y by
                  dsimp only [hashAction]; rw [installed_miss _ _ _ _ _ (not_exists.mp h)]; rfl]
            apply (isWeightBound_query (spec := World) _ (.inr y)).mono
            change (if _ then 1 else 0) ≤ 1
            split <;> decide
        exact (one.bind fun v ↦ ih v (q-1) (tail v) d).mono (by change 1 ≤ q at room; omega)
    · rw [beforeRequest]
      split
      · exact isWeightBound_pure _ _ _
      · rename_i other
        simpa only [Nat.zero_add] using (other_sign_free p u ends bases r d k other).bind fun z ↦ ih z.1 q (tail z.1) z.2

/-- The stopped prefix begins at the initial empty cache and includes the
full key-generation cost in its oracle program. -/
noncomputable def firstOnTranscript (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (k : LeafIndex) (a : HashAdversary) :
    OracleComp World (Option Message) := do
  let root ← simulateQ backing (endpointTree p ends logLifetime 0)
  beforeRequest p u ends high bases k (a (PublicKeyFields.toPublicKey ⟨root,p⟩)) initialDepths

attribute [local irreducible] endpointTree beforeRequest

theorem firstOnTranscript_cost (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (k : LeafIndex) (a : HashAdversary)
    (q : Nat) (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    QueryCostAtMost (firstOnTranscript p u ends high bases k a) (headerCost (leafHeader p k)) q := by
  unfold firstOnTranscript
  rw [← Nat.zero_add q]
  have zero : QueryCostAtMost (simulateQ backing (endpointTree p ends logLifetime 0)) (headerCost (leafHeader p k)) 0 :=
    lift_header (leafHeader p k) (endpointTree p ends logLifetime 0) 0 (tree_free p ends k logLifetime 0)
  apply zero.bind
  intro root
  exact before_cost _ _ _ _ _ _ _ _ (direct _) _

private theorem sign_eq_at_base (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (left right : LeafIndex → Message → Randomizer) (r : SigningRequest) (d : Depths)
    (same : left r.leafIndex r.message = right r.leafIndex r.message) :
    simulateQ (atTable u) (disclosureSign p ends left r d) =
      simulateQ (atTable u) (disclosureSign p ends right r d) := by
  rw [sign_result_run,sign_result_run]
  simp only [signingData,same]

private theorem before_eq {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (left right : LeafIndex → Message → Randomizer) (k : LeafIndex)
    (other : ∀ j, j ≠ k → ∀ m, left j m = right j m) (x : OracleComp TranscriptCalls α) (d : Depths) :
    beforeRequest p u ends high left k x d = beforeRequest p u ends high right k x d := by
  induction x using OracleComp.inductionOn generalizing d with
  | pure v =>
    change beforeRequest _ _ _ _ _ _ (.pure v) _ = beforeRequest _ _ _ _ _ _ (.pure v) _
    rw [beforeRequest,beforeRequest]
  | query_bind t f ih =>
    change beforeRequest _ _ _ _ _ _ (.queryBind t f) _ = beforeRequest _ _ _ _ _ _ (.queryBind t f) _
    rcases t with (n | y) | r
    · rw [beforeRequest,beforeRequest]
      exact congrArg (OracleComp.queryBind (.inl n)) (funext fun v ↦ ih v d)
    · rw [beforeRequest,beforeRequest]
      split
      · rfl
      · exact bind_congr fun v ↦ ih v d
    · rw [beforeRequest,beforeRequest]
      split
      · rfl
      · rename_i different
        rw [sign_eq_at_base p u ends left right r d (other _ different _)]
        exact bind_congr fun z ↦ ih z.1 z.2

/-- The entire stopped program is insensitive to every randomizer at the
designated leaf, including the one selected by an adaptive choice of message. -/
theorem firstOnTranscript_eq (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (left right : LeafIndex → Message → Randomizer) (k : LeafIndex)
    (other : ∀ j, j ≠ k → ∀ m, left j m = right j m) (a : HashAdversary) :
    firstOnTranscript p u ends high left k a = firstOnTranscript p u ends high right k a := by
  unfold firstOnTranscript
  exact bind_congr fun _ ↦ before_eq _ _ _ _ _ _ _ other _ _

abbrev BaseTable := LeafIndex × Message → Randomizer

private theorem redraw {I : Type} [Fintype I] [DecidableEq I] (i : I) (score : (I → Digest) → Digest → ℝ)
    (outside : ∀ t t', (∀ j, j ≠ i → t j = t' j) → ∀ b, score t b = score t' b) :
    (𝔼 t, score t (t i)) = 𝔼 t, 𝔼 b, score t b := by
  classical
  let E := Equiv.funSplitAt i Digest
  let part (t : I → Digest) (j : {j // j ≠ i}) := t j.val
  let restore (s : {j // j ≠ i} → Digest) (j : I) := if h : j ≠ i then s ⟨j,h⟩ else 0
  have erase (t : I → Digest) (b : Digest) : score t b = score (restore (part t)) b :=
    outside _ _ (fun j h ↦ by simp [restore,part,h]) b
  let F (s : {j // j ≠ i} → Digest) := score (restore s)
  calc
    _ = 𝔼 z : Digest × ({j // j ≠ i} → Digest), F z.2 z.1 :=
      Fintype.expect_equiv E _ _ fun t ↦ erase t (t i)
    _ = 𝔼 s : {j // j ≠ i} → Digest, 𝔼 b, F s b := by rw [DerivationTable.expect_prod,Finset.expect_comm]
    _ = 𝔼 z : Digest × ({j // j ≠ i} → Digest), 𝔼 b, F z.2 b := by
      rw [DerivationTable.expect_prod]
      simp only [Fintype.expect_const]
    _ = _ := (Fintype.expect_equiv E _ _ fun t ↦ Finset.expect_congr rfl (fun b _ ↦ erase t b)).symm

noncomputable abbrev selectionHistory (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (t : BaseTable) (k : LeafIndex) (a : HashAdversary) :=
  backed (firstOnTranscript p u ends high (fun j m ↦ t (j,m)) k a) ∅

private noncomputable def selectedAt (p : PublicParameter) (k : LeafIndex) (z : Option Message × HashSpec.QueryCache)
    (base : Message → Randomizer) : ℝ≥0∞ :=
  match z.1 with
  | none => 0
  | some m => selectedMatchProbability p k m (base m) z.2

/-- At a reached first request, the actual starting randomizer averages
exactly as a fresh base with the whole prefix cache fixed. -/
theorem transcript_redraw (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (a : HashAdversary) (m : Message) (c : HashSpec.QueryCache) :
    let point := fun t : BaseTable ↦ Pr{let z ← selectionHistory p u ends high t k a}[z = (some m,c)]
    let sel := fun b ↦ selectedMatchProbability p k m b c
    (𝔼 t : BaseTable, (point t * sel (t (k,m))).toReal) = 𝔼 t : BaseTable, 𝔼 b : Randomizer, (point t * sel b).toReal := by
  intro point sel
  apply redraw (k,m) (fun t b ↦ (point t * sel b).toReal)
  intro t t' outside b
  have eq := firstOnTranscript_eq p u ends high (fun j n ↦ t (j,n)) (fun j n ↦ t' (j,n)) k
    (fun j hj n ↦ outside (j,n) (fun h ↦ hj (congrArg Prod.fst h))) a
  simp only [point,selectionHistory,eq]

private noncomputable abbrev prefixPoint (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (a : HashAdversary) (t : BaseTable)
    (z : Option Message × HashSpec.QueryCache) := Pr{let w ← selectionHistory p u ends high t k a}[w = z]

private theorem redraw_point (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (a : HashAdversary) (z : Option Message × HashSpec.QueryCache) :
    uniformMean (fun t : BaseTable ↦ prefixPoint p u ends high k a t z * selectedAt p k z (fun m ↦ t (k,m))) =
    uniformMean (fun t : BaseTable ↦ uniformMean (fun b : Digest ↦ prefixPoint p u ends high k a t z * selectedAt p k z (fun _ ↦ b))) := by
  rcases z with ⟨_ | m,c⟩
  · simp [selectedAt,uniformMean]
  · let score (t : BaseTable) (b : Digest) := prefixPoint p u ends high k a t (some m,c) * selectedMatchProbability p k m b c
    have fin (t b) : score t b ≠ ⊤ := ENNReal.mul_ne_top ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
      ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
    change uniformMean (fun t ↦ score t (t (k,m))) = uniformMean (fun t ↦ uniformMean (score t))
    simp_rw [uniformMean_real (score _) (fin _)]
    rw [uniformMean_real _ (fun t ↦ fin t _),uniformMean_real _ (fun _ ↦ ENNReal.ofReal_ne_top)]
    apply congrArg ENNReal.ofReal
    have nn (t : BaseTable) : 0 ≤ 𝔼 b, (score t b).toReal := Finset.expect_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    simp only [ENNReal.toReal_ofReal,nn]
    exact transcript_redraw p u ends high k a m c

/-- Joint mass of reaching the leaf's first request before chain contact and
selecting a partner, using the real cache and the actual secret randomizer. -/
noncomputable def prefixSelection (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (a : HashAdversary) : ℝ≥0∞ :=
  uniformMean fun t : BaseTable ↦ ∑' z, prefixPoint p u ends high k a t z * selectedAt p k z (fun m ↦ t (k,m))

/-- Expected distinct addresses occupied under the designated message header
when the first request, termination or concealed-chain contact is reached. -/
noncomputable def prefixOccupancy (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (a : HashAdversary) : ℝ≥0∞ :=
  uniformMean fun t : BaseTable ↦ ∑' z, prefixPoint p u ends high k a t z *
    ((occupiedAddresses (leafHeader p k) z.2).ncard : ℝ≥0∞)

/-- Actual first-request selection on the stopped transcript costs at most
two digest units per expected occupied address under this leaf's header. -/
theorem prefixSelection_le (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (a : HashAdversary) (q : Nat) (small : q ≤ 2^143)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    prefixSelection p u ends high k a ≤ 2 * prefixOccupancy p u ends high k a / 2^144 := by
  let point := prefixPoint p u ends high k a
  let weight (t : BaseTable) (z : Option Message × HashSpec.QueryCache) :=
    uniformMean fun b : Digest ↦ point t z * selectedAt p k z (fun _ ↦ b)
  have swap : prefixSelection p u ends high k a = uniformMean (fun t : BaseTable ↦ ∑' z, weight t z) := by
    unfold prefixSelection
    rw [uniformMean_tsum,uniformMean_tsum]
    exact tsum_congr fun z ↦ redraw_point p u ends high k a z
  let occ (z : Option Message × HashSpec.QueryCache) : ℝ≥0∞ := (occupiedAddresses (leafHeader p k) z.2).ncard
  have bound (t : BaseTable) : (∑' z, weight t z) ≤ 2 * (∑' z, point t z * occ z) / 2^144 := by
    let choose : Option Message → Message := fun v ↦ v.getD ⟨Vector.replicate 32 0⟩
    have row := chosen_match_sum_le p k choose (firstOnTranscript p u ends high (fun j m ↦ t (j,m)) k a)
      q small (firstOnTranscript_cost _ _ _ _ _ _ _ _ direct)
    dsimp only at row
    rw [div_eq_mul_inv]
    calc
      _ ≤ ∑' z, (point t z * ∑ b, selectedMatchProbability p k (choose z.1) b z.2) * (2^144 : ℝ≥0∞)⁻¹ := by
        apply tsum_le_tsum
        rintro ⟨_ | m,c⟩
        · simp [weight,selectedAt,uniformMean]
        · simp only [weight,selectedAt,uniformMean,← Finset.mul_sum,Fintype.card_bitVec,Nat.cast_pow,Nat.cast_ofNat,
            div_eq_mul_inv,choose,Option.getD_some,le_refl]
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left row ((2^144 : ℝ≥0∞)⁻¹)
  rw [swap]
  refine (ENNReal.div_le_div (Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ bound t)) le_rfl).trans_eq ?_
  unfold prefixOccupancy uniformMean
  have scale {I : Type} [Fintype I] (v : I → ℝ≥0∞) (a b n : ℝ≥0∞) :
      (∑ i, a * v i / b) / n = a * ((∑ i, v i)/n)/b := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul,← Finset.mul_sum]
    ac_rfl
  exact scale _ _ _ _

end LeanXmss.ProgrammedChains
end
