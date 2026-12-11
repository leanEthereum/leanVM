module

public import XmssSecurity.Proof.PackedClient
public import XmssSecurity.Proof.ChainComparison
import all XmssSecurity.Proof.PackedClient
import all XmssSecurity.Proof.PackedOpeningGame
import all XmssSecurity.Proof.ChainComparison
import all XmssSecurity.Proof.DisclosureGame
public import XmssSecurity.Proof.Bridge.Budget
import XmssSecurity.Proof.PackedVerifierCost

/-!
# Cost of contacting an undisclosed chain in the packed ROM

The public tree and its hash cache are fixed independently of the hidden chain coordinates.
Each direct query can test at most one coordinate. The final verifier can test at most 69.
-/

public section
namespace XmssSecurity.Bridge
open HashSig.OverPermutation Seeded OracleComp OracleSpec Common LeanXmss.ProgrammedChains
open LeanXmss.VerifierWitness
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private def fee {S : Type} : (Nat ⊕ HashInput) ⊕ S → Nat
  | .inl (.inr _) => 1
  | _ => 0

private theorem direct_cost (a : Adversary1) (p : PublicKey) (q : Nat) (bound : OwnBound1 a q) :
    QueryCostAtMost ((toModelAdversary a).main p) fee q := by
  have h : QueryCostAtMost (a (toRealPk p)) fee q := by
    apply (isQueryBound_congr (fun t b => ?_) (fun t b => ?_)).mp (bound (toRealPk p))
    · rcases t with (_|_)|_ <;> simp [fee]; omega
    · rcases t with (_|_)|_ <;> simp [fee]
  unfold toModelAdversary
  apply isWeightBound_map
  apply isWeightBound_simulateQ adversaryImpl fee _ _ h
  rintro ((n|x)|req)
  · exact isWeightBound_query fee (.inl (.inl n))
  · exact isWeightBound_query fee (.inl (.inr x))
  · exact isWeightBound_map _ (isWeightBound_query fee (.inr (toModelReq req)))

private theorem world_cost (weight : (OracleWorld + SigningSpec).Domain → Nat) {α : Type} (x : OracleComp HashSpec α) (q : Nat)
    (hx : QueryCostAtMost x (fun t => weight (.inl (.inr t))) q) :
    QueryCostAtMost (simulateQ forwardQuery (liftM x : OracleComp OracleWorld α)) weight q := by
  induction x using OracleComp.inductionOn generalizing q with
  | pure v => simp only [liftM_pure,simulateQ_pure]; trivial
  | query_bind t k ih =>
    obtain ⟨h,tail⟩ := (isWeightBound_query_bind_iff ..).mp hx
    rw [liftM_bind,simulateQ_bind]
    have step : simulateQ forwardQuery (liftM (liftM (HashSpec.query t) : OracleComp HashSpec _)) =
        liftM ((OracleWorld + SigningSpec).query (.inl (.inr t))) := by
      change simulateQ forwardQuery (liftM (OracleWorld.query (.inr t))) = _
      exact simulateQ_spec_query ..
    rw [step,isWeightBound_query_bind_iff]
    exact ⟨h,fun v => ih v _ (tail v)⟩

/-- One direct-query budget includes repeat hash inputs and private coins. Honest
signing is free, and the verifier's decoded digits leave exactly 69 possible chain probes. -/
theorem checkedClient_cost (a : Adversary1) (pk : PublicKey) (q : Nat) (bound : OwnBound1 a q) :
    QueryCostAtMost (checkedClient (toModelAdversary a) pk) (chainCalls pk.parameter) (q+69) := by
  unfold checkedClient
  have direct := (direct_cost a pk q bound).mono_weight (w := chainCalls pk.parameter) (by
    rintro ((n|t)|req)
    · exact le_rfl
    · exact chainFee_le ..
    · exact le_rfl)
  apply direct.bind
  intro f
  apply QueryCostAtMost.bind (a := 69) (b := 0)
  · apply world_cost
    rw [← verify_eq]
    exact LeanXmss.Verification.verify_chain_cost (toRealPk pk) f.message (toRealSig f.leafIndex f.signature)
  · exact fun _ => isWeightBound_pure _ _ 0

/-- Probability of winning after stopping the packed client on its first concealed-chain
contact, for fixed setup. -/
noncomputable def maskedRunAt (a : Adversary1) (pk : PublicKey) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) (c : QueryCache HashSpec)
    (u : Position → Digest) : ProbComp Bool :=
  let ctx := signingContext pk.parameter pk.root ends rnd c
  (simulateQ romImpl (stopOnMatch false u
    (disclosureRun pk.parameter ends high ctx (checkedClient (toModelAdversary a) pk))
    (fun z => pure (transcriptWin z.1 z.2.log)))).run' c

/-- The packed signer's conditional continuation pays for at most one concealed-chain
hit per direct query or verifier chain step. The initial cache may contain arbitrary
setup queries independent of the hidden table. -/
theorem afterSetup_le_masked (a : Adversary1) (pk : PublicKey) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) (c : QueryCache HashSpec)
    (q : Nat) (bound : OwnBound1 a q) :
    Pr{let w ← ($ᵗ (Position → Digest)) >>= fun u => (simulateQ romImpl (simulateQ (installedWorld pk.parameter u ends high)
         (gameRest (tableScheme rnd) (toModelAdversary a) pk
           (openingKey pk.parameter pk.root u ends (Concrete.replayHash c))))).run' c}[w = true] ≤
      Pr{let w ← ($ᵗ (Position → Digest)) >>= fun u => maskedRunAt a pk ends high rnd c u}[w = true] +
        ((q+69 : Nat) : ℝ≥0∞)/2^144 := by
  let ctx := signingContext pk.parameter pk.root ends rnd c
  let x := checkedClient (toModelAdversary a) pk
  let contact u := (simulateQ romImpl (installedFirstContact pk.parameter u ends high ctx x)).run' c
  refine (prEvent_bind_le_add_of_forall_le ($ᵗ (Position → Digest)) _ _ contact
    (· = true) (· = true) (· = true) (fun u => ?_)).trans (add_le_add le_rfl ?_)
  · rw [show pk = (⟨pk.root,pk.parameter⟩ : PublicKey) from rfl, installed_checkedClient]
    exact installed_win_le_clean_add_contact pk.parameter u ends high ctx x c transcriptWin
  · have uniform : ($ᵗ (Position → Digest) : ProbComp _) =ᵈ
          ($ᵗ (Position → HashSig.Digest) : ProbComp _) := by
      exact EvalDistEq.of_forall_prEvent_eq fun e => SampleableType.prEvent_uniformSample_inst_irrel _ _ e
    rw [(uniform.bind_left contact).prEvent_eq]
    have raw := pr_installedFirstContact_le pk.parameter ends high ctx x c (q+69) (checkedClient_cost a pk q bound)
    simp only [← bind_pure_comp, show LeanXmss.HashSpec.romImpl = romImpl from rfl] at raw
    simpa only [← bind_pure_comp,bind_assoc,contact] using! raw

private structure PublicSetup where
  pk : PublicKey
  ends : Ends
  high : Position → BitVec 112
  rnd : RandomizerOutputs
  cache : QueryCache HashSpec

private noncomputable def setup : ProbComp PublicSetup := do
  let p ← Concrete.samplePublicParameter
  let rnd ← sampleRandomizerOutputs
  let r ← $ᵗ (Chain → ChainRest)
  let (root,c) ← (simulateQ randomOracle (endpointNode p (chainEndpoints r) treeHeight Concrete.rootNode)).run ∅
  return ⟨⟨root,p⟩,chainEndpoints r,chainHigh r,rnd,c⟩

private noncomputable def realAt (a : Adversary1) (z : PublicSetup) (u : Position → Digest) :=
  (simulateQ romImpl (simulateQ (installedWorld z.pk.parameter u z.ends z.high)
    (gameRest (tableScheme z.rnd) (toModelAdversary a) z.pk
      (openingKey z.pk.parameter z.pk.root u z.ends (Concrete.replayHash z.cache))))).run' z.cache

private theorem setup_first (a : Adversary1) :
    cleanGame a =ᵈ (setup >>= fun z => ($ᵗ (Position → Digest)) >>= realAt a z) := by
  apply (cleanGame_openings a).trans
  unfold setup
  simp only [bind_assoc,pure_bind]
  apply EvalDistEq.bind_right; intro p
  apply EvalDistEq.bind_right; intro rnd
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right; intro r
  unfold openingRun
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  rintro ⟨root,c⟩
  exact EvalDistEq.rfl

/-- Complete packed ROM experiment, stopped with a loss on the first physical probe
matching a predecessor below its disclosed depth. Setup and signing use the same cache. -/
noncomputable def maskedGame (a : Adversary1) : ProbComp Bool :=
  setup >>= fun z => ($ᵗ (Position → Digest)) >>=
    maskedRunAt a z.pk z.ends z.high z.rnd z.cache

/-- The packed ROM forgery experiment pays at most `(q+69)/2^144` for a guess of an
undisclosed chain predecessor, averaged over the actual public key and setup cache. -/
theorem cleanGame_le_maskedGame (a : Adversary1) (q : Nat) (bound : OwnBound1 a q) :
    Pr{let w ← cleanGame a}[w = true] ≤ Pr{let w ← maskedGame a}[w = true] +
      ((q+69 : Nat) : ℝ≥0∞)/2^144 := by
  rw [(setup_first a).prEvent_eq, maskedGame]
  let err := ((q+69 : Nat) : ℝ≥0∞)/2^144
  let real z := ($ᵗ (Position → Digest)) >>= realAt a z
  let masked (z : PublicSetup) := ($ᵗ (Position → Digest)) >>=
    maskedRunAt a z.pk z.ends z.high z.rnd z.cache
  have step (z : PublicSetup) : Pr{let w ← real z}[w = true] ≤ Pr{let w ← masked z}[w = true] + err :=
    afterSetup_le_masked a z.pk z.ends z.high z.rnd z.cache q bound
  change Pr{let w ← setup >>= real}[w = true] ≤ Pr{let w ← setup >>= masked}[w = true] + err
  simp only [OracleComp.prEvent_bind_eq_tsum]
  calc ∑' z, Pr{let t ← setup}[t = z] * Pr{let w ← real z}[w = true]
      ≤ ∑' z, Pr{let t ← setup}[t = z] * (Pr{let w ← masked z}[w = true] + err) :=
        tsum_le_tsum fun z => mul_le_mul_right (step z) _
    _ ≤ _ := by
      simp only [mul_add,tsum_add,ENNReal.tsum_mul_right]
      exact add_le_add le_rfl (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one setup))

end XmssSecurity.Bridge
end
