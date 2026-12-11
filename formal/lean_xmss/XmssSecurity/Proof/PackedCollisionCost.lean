module

public import XmssSecurity.Proof.PackedSetupCache
public import XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedStructural
import all XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedClient
import all XmssSecurity.Proof.PackedVerifierCost
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.ConsistentQueryBound
import all XmssSecurity.Proof.ForgeryCases

/-!
# Structural-collision costs of the packed signing transcript

The structural fee excludes every message digest. Signing can issue billions of
randomizer trials, all of which have this excluded format. The verifier can issue
69 chain hashes, one leaf hash and 32 internal-node hashes.
-/

public section
namespace XmssSecurity.Bridge
open HashSig.OverPermutation Seeded OracleComp OracleSpec Common LeanXmss.ProgrammedChains
open LeanXmss.VerifierWitness
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private noncomputable abbrev charges (p : PublicParameter) (honest : StructuralSite → HashInput) :
    (OracleWorld + SigningSpec).Domain → Nat
  | .inl t => collisionFee p honest t
  | .inr _ => 0

private theorem fee_le_one (p : PublicParameter) (honest : StructuralSite → HashInput) (x : HashInput) :
    collisionFee p honest (.inr x) ≤ 1 := by
  classical
  change (if ∃ site, AtSite p site x ∧ x ≠ honest site then 1 else 0) ≤ 1
  split <;> decide

private theorem fee_message (p : PublicParameter) (honest : StructuralSite → HashInput) (r p' root : Digest)
    (m : Message) (k : LeafIndex) :
    collisionFee p honest (.inr (Concrete.encodingHashInput p' root k m r)) = 0 := by
  classical
  rw [← message_input]
  apply ite_eq_right
  rintro ⟨s,addr,_⟩
  exact atSite_ne_digest addr r p' root m k rfl

private theorem selection_free (p root : PublicParameter) (honest : StructuralSite → HashInput)
    (k : LeafIndex) (m : Message) (base : Randomness) (n t : Nat) :
    QueryCostAtMost (packedSelection p root k m base n t) (fun x => collisionFee p honest (.inr x)) 0 := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    unfold packedSelection
    apply QueryCostAtMost.bind (a := 0) (b := 0)
    · unfold Concrete.encodingHash Concrete.oracleHash
      apply QueryCostAtMost.bind (a := 0) (b := 0)
      · exact (isWeightBound_query (spec := HashSpec) _ _).mono (fee_message p honest _ p root m k).le
      · exact fun _ => isWeightBound_pure _ _ 0
    · intro w
      split
      · trivial
      · exact ih _

private theorem lift_cost {α : Type} (p : PublicParameter) (honest : StructuralSite → HashInput)
    (x : OracleComp HashSpec α) (q : Nat)
    (hx : QueryCostAtMost x (fun x => collisionFee p honest (.inr x)) q) :
    QueryCostAtMost (simulateQ backing x) (collisionFee p honest) q :=
  isWeightBound_simulateQ backing _ (collisionFee p honest)
    (fun x => isWeightBound_query (spec := OracleWorld) _ (.inr x)) hx

private theorem signing_free (p : PublicParameter) (honest : StructuralSite → HashInput)
    (u : Position → Digest) (ends : Ends) (ctx : SigningContext) (req : SignRequest) (st : DisclosureState) :
    QueryCostAtMost (simulateQ (atTable u) (disclosureSign p ctx.root ends req.leafIndex req.message
      (ctx.bases req.leafIndex req.message) signingAttemptLimit 0 (ctx.path req.leafIndex) st.depths))
      (collisionFee p honest) 0 := by
  apply (isQueryBound_map_iff _ Prod.fst _ _ _).mp
  rw [disclosureSign_reply]
  apply lift_cost
  exact isWeightBound_map _ (selection_free ..)

private theorem installed_fee (p : PublicParameter) (honest : StructuralSite → HashInput)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (x : HashInput) :
    QueryCostAtMost (simulateQ backing (installed p u ends high x))
      (collisionFee p honest) (collisionFee p honest (.inr x)) := by
  by_cases key : ∃ j : Position, chainInput p j.1 j.2.1 j.2.2 (u j) = x
  · obtain ⟨j,rfl⟩ := key
    rw [installed_hit,simulateQ_pure]
    exact isWeightBound_pure ..
  · rw [installed_miss _ _ _ _ _ (not_exists.mp key)]
    exact isWeightBound_query _ _

private theorem until_cost {α : Type} (p : PublicParameter) (honest : StructuralSite → HashInput)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (client : OracleComp (OracleWorld + SigningSpec) α) (st : DisclosureState) (q : Nat)
    (result : α → DisclosureState → Bool) (bound : QueryCostAtMost client (charges p honest) q) :
    QueryCostAtMost (installedUntilWith false p u ends high ctx true client st
      (fun a s => pure (result a s))) (collisionFee p honest) q := by
  induction client using OracleComp.inductionOn generalizing q st with
  | pure => exact isWeightBound_pure ..
  | query_bind t k ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp bound
    rw [← Nat.sub_add_cancel room, Nat.add_comm]
    rcases t with (n | x) | req
    · exact (isWeightBound_query (spec := OracleWorld) (collisionFee p honest) (.inl n)).bind fun v => ih v st _ (tail v)
    · change QueryCostAtMost (if _ then _ else _) _ _
      split
      · exact isWeightBound_pure ..
      · exact (installed_fee p honest u ends high x).bind fun v => ih v st _ (tail v)
    · exact (signing_free p honest u ends ctx req st).bind fun z => ih z.1 _ _ (tail z.1)

private theorem first_free {α : Type} (weight : HashInput → Nat) (unit : ∀ x, weight x ≤ 1)
    (t : HashInput) (k : HashOutput → OracleComp HashSpec α) (n : Nat) (free : weight t = 0)
    (whole : IsTotalQueryBound (liftM (HashSpec.query t) >>= k) (n+1)) :
    QueryCostAtMost (liftM (HashSpec.query t) >>= k) weight n := by
  obtain ⟨_,tail⟩ := (isQueryBound_query_bind_iff ..).mp whole
  rw [isWeightBound_query_bind_iff,free,Nat.sub_zero]
  refine ⟨Nat.zero_le _,fun v => ?_⟩
  have one : QueryCostAtMost (k v) (fun _ => 1) n := by
    apply (isQueryBound_congr (fun _ b => show 0 < b ↔ 1 ≤ b from by omega)
      (fun _ _ => rfl)).mp
    exact tail v
  exact one.mono_weight unit


private theorem verifier_fee (pk : PublicKey) (honest : StructuralSite → HashInput) (f : Forgery) :
    QueryCostAtMost (Concrete.verify (m := OracleComp HashSpec) pk f.leafIndex f.message f.signature)
      (fun x => collisionFee pk.parameter honest (.inr x)) 102 := by
  have whole : IsTotalQueryBound (Concrete.verify pk f.leafIndex f.message f.signature : OracleComp HashSpec Bool) (102+1) :=
    total_verify ..
  simp only [Concrete.verify,Concrete.encodingHash,Concrete.oracleHash,bind_assoc,pure_bind] at whole ⊢
  exact first_free _ (fee_le_one pk.parameter honest) _ _ 102
    (fee_message pk.parameter honest _ _ _ _ _) whole

private theorem client_fee (a : Adversary1) (pk : PublicKey) (honest : StructuralSite → HashInput)
    (q : Nat) (bound : OwnBound1 a q) :
    QueryCostAtMost (checkedClient (toModelAdversary a) pk) (charges pk.parameter honest) (q+102) := by
  have own := (direct_cost a pk q bound).mono_weight (w := charges pk.parameter honest) (by
    rintro ((n|t)|req)
    · exact le_rfl
    · exact fee_le_one ..
    · exact le_rfl)
  unfold checkedClient
  apply own.bind
  intro f
  apply QueryCostAtMost.bind (a := 102) (b := 0)
  · exact world_cost _ _ 102 (verifier_fee pk honest f)
  · exact fun _ => isWeightBound_pure _ _ 0

/-- On every supported packed setup, the actual stopped client creates a noncanonical
structural cache entry matching its site's target with probability at most
`(q+102)/2^144`. The target family may depend on the setup and hidden chain values. -/
theorem packed_structural_cache_le (a : Adversary1) (q : Nat) (bound : OwnBound1 a q)
    (p root : Digest) (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112)
    (rnd : RandomizerOutputs) (c : QueryCache HashSpec)
    (run : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (target : StructuralSite → Digest) :
    let pk : PublicKey := ⟨root,p⟩
    let ctx := signingContext p root ends rnd c
    let x := checkedClient (toModelAdversary a) pk
    let stopped := stopOnMatch false u (disclosureRun p ends high ctx x)
      (fun z => pure (transcriptWin z.1 z.2.log))
    Pr{let z ← (simulateQ romImpl stopped).run c}[
      CacheHit p (canonicalInput (Concrete.replayHash c) p u ends) target z.2] ≤
        ((q+102 : Nat) : ℝ≥0∞)/2^144 := by
  intro pk ctx x stopped
  let honest := canonicalInput (Concrete.replayHash c) p u ends
  apply pr_structural_cache_hit_le p honest target stopped c (q+102)
    (packed_setup_clean p u ends root c run target)
  unfold stopped disclosureRun
  rw [stop_run (onHit := false) p u ends high ctx x _ (fun a s => pure (transcriptWin a s.log))]
  exact until_cost p honest u ends high ctx x _ _ (fun v st => transcriptWin v st.log)
    (client_fee a pk honest q bound)

end XmssSecurity.Bridge
end
