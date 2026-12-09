module

public import XmssSecurity.Proof.UniformDerivations
public import XmssSecurity.Proof.ChosenMessage
import XmssSecurity.Proof.LeafHeaderCost

/-!
# Signing history before a leaf's first request

The caller receives the scheme's public key and answers to its earlier requests. Halting at
the first request to the designated leaf determines its message without using any randomizer
base stored at that leaf.
-/

public section
namespace LeanXmss.DerivationTable

open OracleComp OracleSpec Common.SufCma
open HashSig (Message)
open scoped BigOperators ENNReal

private abbrev UntilRequest := ExceptT Message (OracleComp World)

private def respond (v : Values) (k : LeafIndex) :
    QueryImpl (SigningRequest →ₒ Option Signature) UntilRequest := fun r ↦
  if r.leafIndex = k then throw r.message else
    liftM (liftM ((hashScheme v).sign () r) : OracleComp World (Option Signature))

/-- The hash program generating the public key and running the adversary up to its first
signing request at the specified leaf, or until it submits a forgery. -/
def firstRequest (v : Values) (k : LeafIndex) (a : HashAdversary) :
    OracleComp World (Except Message Forgery) := do
  let (pk, _) ← liftM ((hashScheme v).keygen ())
  (simulateQ (QueryImpl.ofLift World UntilRequest + respond v k) (a pk)).run

open RandomizerSelection Common in
private theorem lift_header {α : Type} (h : HashSig.HashInput) (x : OracleComp HashSpec α) (q : Nat)
    (budget : QueryCostAtMost x (fun t ↦ headerCost h (.inr t)) q) :
    QueryCostAtMost (liftM x : OracleComp World α) (headerCost h) q := by
  induction x using OracleComp.inductionOn generalizing q with
  | pure a => rw [liftM_pure]; trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at budget
    rw [liftM_bind]
    change QueryCostAtMost (liftM (World.query (.inr t)) >>= _) _ _
    rw [isWeightBound_query_bind_iff]
    exact ⟨budget.1,fun u ↦ ih u _ (budget.2 u)⟩

private theorem run_lift_bind {α β : Type} (x : OracleComp World α) (f : α → UntilRequest β) :
    ((liftM x : UntilRequest α) >>= f).run = x >>= fun u ↦ (f u).run := by
  simp [ExceptT.run_bind]

open RandomizerSelection Common in
private theorem history_cost {α : Type} (v : Values) (k : LeafIndex)
    (x : OracleComp (World + (SigningRequest →ₒ Option Signature)) α) (q : Nat)
    (budget : QueryCostAtMost x advHashCalls q) :
    QueryCostAtMost ((simulateQ (QueryImpl.ofLift World UntilRequest + respond v k) x).run)
      (headerCost (leafHeader v.parameter k)) q := by
  let h := leafHeader v.parameter k
  induction x using OracleComp.inductionOn generalizing q with
  | pure a => rw [simulateQ_pure]; trivial
  | query_bind t cont ih =>
    rw [isWeightBound_query_bind_iff] at budget
    rw [simulateQ_bind, simulateQ_spec_query]
    cases t with
    | inl t =>
      rw [QueryImpl.add_apply_inl]
      change QueryCostAtMost (((liftM (liftM (World.query t) : OracleComp World _) : UntilRequest _) >>= _).run) _ _
      rw [run_lift_bind]
      rw [isWeightBound_query_bind_iff]
      have wt : headerCost h t ≤ advHashCalls (Req := SigningRequest) (.inl t) := by
        cases t with
        | inl n => exact le_rfl
        | inr a => simp only [headerCost, advHashCalls]; split <;> decide
      exact ⟨wt.trans budget.1,fun u ↦ (ih u _ (budget.2 u)).mono (Nat.sub_le_sub_left wt _)⟩
    | inr r =>
      by_cases same : r.leafIndex = k
      · simp only [QueryImpl.add_apply_inr, respond, same, ↓reduceIte]
        trivial
      · simp only [QueryImpl.add_apply_inr, respond, same, ↓reduceIte]
        rw [run_lift_bind]
        have zero := lift_header h _ 0 (sign_header_cost v k r same)
        rw [← Nat.zero_add q]
        apply zero.bind
        exact fun u ↦ ih u q (budget.2 u)

/-- Before the first request at the designated leaf, every hash call with its message
header is directly paid for by the adversary. -/
theorem firstRequest_cost (v : Values) (k : LeafIndex) (a : HashAdversary) (q : Nat)
    (hd : ∀ pk, Common.QueryCostAtMost (a pk) advHashCalls q) :
    Common.QueryCostAtMost (firstRequest v k a) (RandomizerSelection.headerCost
      (RandomizerSelection.leafHeader v.parameter k)) q := by
  unfold firstRequest
  rw [← Nat.zero_add q]
  apply (lift_header _ _ 0 (keygen_header_cost v k)).bind
  rintro ⟨pk,⟨⟩⟩
  exact history_cost v k (a pk) q (hd _)

/-- Expected number of accepted addresses under this leaf's message header when the
adversary first asks it to sign or stops. This includes the entire key-generation history. -/
theorem firstRequest_accepted_le (v : Values) (k : LeafIndex) (a : HashAdversary) (q : Nat)
    (hd : ∀ pk, Common.QueryCostAtMost (a pk) advHashCalls q) :
    (∑' z, Pr{let u ← (simulateQ HashSpec.romImpl (firstRequest v k a)).run ∅}[u = z] *
      ((RandomizerSelection.acceptedAddresses (RandomizerSelection.leafHeader v.parameter k) z.2).ncard : ℝ≥0∞)) ≤
      Pr{let w ← $ᵗ HashSig.HashOutput}[w ∈ RandomizerSelection.accepted] * q := by
  let h := RandomizerSelection.leafHeader v.parameter k
  have empty : RandomizerSelection.acceptedAddresses h ∅ = ∅ := by ext x; simp [RandomizerSelection.acceptedAddresses]
  simpa only [empty, Set.ncard_empty, Nat.cast_zero, zero_add] using
    RandomizerSelection.expected_accepted_le h _ q (firstRequest_cost v k a q hd) ∅ (empty ▸ Set.finite_empty)

/-- Changing the randomizer bases at an entire leaf preserves the whole program up to the
first request there, including the hash queries made by key generation and other signatures. -/
theorem firstRequest_eq {v v' : Values} (k : LeafIndex) (a : HashAdversary)
    (p : v.parameter = v'.parameter) (chains : v.chain = v'.chain)
    (other : ∀ j, j ≠ k → ∀ m, v.randomizer j m = v'.randomizer j m) :
    firstRequest v k a = firstRequest v' k a := by
  have same : respond v k = respond v' k := by
    funext r
    by_cases h : r.leafIndex = k
    · simp [respond, h]
    · simp only [respond, h, ↓reduceIte, hashScheme_sign_eq r p chains (other _ h _)]
  simp only [firstRequest, same, hashScheme_keygen_eq p chains]

/-- Read the independent chain starts and leaf/message randomizers from their private rows. -/
@[expose] def tableValues (p : PublicParameter) (t : PrivateAddress → Digest) : Values :=
  ⟨p, fun j i ↦ t (.inl (j,i)), fun j m ↦ t (.inr (j,m))⟩

/-- Averaging the randomizer used by a message selected from the entire first-request
program is equivalent to sampling a fresh uniform base. The observable may depend on that
program, so the identity also applies after fixing its hash oracle and private coins. -/
theorem mean_firstRequest_randomizer (p : PublicParameter) (k : LeafIndex) (a : HashAdversary)
    (read : OracleComp World (Except Message Forgery) → Message)
    (score : OracleComp World (Except Message Forgery) → Message → Digest → ℝ) :
    (𝔼 t : PrivateAddress → Digest,
      let history := firstRequest (tableValues p t) k a
      score history (read history) (t (randomizerAddress k (read history)))) =
      𝔼 t : PrivateAddress → Digest,
        let history := firstRequest (tableValues p t) k a
        𝔼 base : Digest, score history (read history) base := by
  classical
  let C := {i // i ∉ Set.range (randomizerAddress k)}
  let run (rest : C → Digest) := firstRequest (tableValues p
    (fun i ↦ if h : i ∈ Set.range (randomizerAddress k) then 0 else rest ⟨i,h⟩)) k a
  have outside (t : PrivateAddress → Digest) :
      firstRequest (tableValues p t) k a = run (fun i ↦ t i.val) := by
    dsimp only [run]
    refine firstRequest_eq k a ?_ ?_ ?_
    · rfl
    · funext j i
      simp [tableValues, Set.mem_range, randomizerAddress]
    · intro j hj m
      simp [tableValues, Set.mem_range, randomizerAddress, Ne.symm hj]
  simp_rw [outside]
  let choose := fun rest ↦ read (run rest)
  have left := mean_chosen_randomizer k choose (fun rest ↦ score (run rest))
  have right := mean_chosen_randomizer k choose (fun rest m _ ↦ 𝔼 b : Digest, score (run rest) m b)
  simp only [Fintype.expect_const] at right
  exact left.trans right.symm

/-- Joint mass of reaching the first request with a particular message and cache, then
selecting a partnered digest in its signing search. The cache includes every hash used to
reach the request. Averaging over the uniform private table permits a fresh independent
starting randomizer in the search, with the same joint mass. -/
theorem mean_firstRequest_match (p : PublicParameter) (k : LeafIndex) (a : HashAdversary)
    (m : Message) (cache : QueryCache HashSpec) :
    let reach := fun history : OracleComp World (Except Message Forgery) ↦
      Pr{let z ← (simulateQ (unifFwdImpl HashSpec +
        (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))) history).run ∅}[
          z = (.error m, cache)]
    (𝔼 t : PrivateAddress → Digest,
      (reach (firstRequest (tableValues p t) k a) *
        RandomizerSelection.selectedMatchProbability p k m (t (randomizerAddress k m)) cache).toReal) =
      𝔼 t : PrivateAddress → Digest, 𝔼 base : Digest,
        (reach (firstRequest (tableValues p t) k a) *
          RandomizerSelection.selectedMatchProbability p k m base cache).toReal := by
  intro reach
  exact mean_firstRequest_randomizer p k a (fun _ ↦ m)
    (fun history msg base ↦ (reach history * RandomizerSelection.selectedMatchProbability p k msg base cache).toReal)

end LeanXmss.DerivationTable
end
