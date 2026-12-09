module

public import XmssSecurity.Proof.SignedCache
public import XmssSecurity.Proof.SignerCache
public import XmssSecurity.Proof.ChosenMessage
import all XmssSecurity.Proof.FirstRequestSum
import all XmssSecurity.Proof.SignedCache
import all XmssSecurity.Proof.SignedPartners
import all XmssSecurity.Proof.RomWitness
import all XmssSecurity.Proof.CleanReplay
import all XmssSecurity.Proof.ProgrammedChains
import all XmssSecurity.Proof.ChosenMessage

/-!
# The signer's selected input in the backing cache

After full key generation, authentication nodes come from the setup cache.
A signing request has exactly the same final cache as its randomizer search,
including when all trials fail. The selected digest's partner can therefore
be measured directly at the boundary where the signer returns its response.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation OracleSpec OracleComp Common Common.SufCma
open Verification VerifierWitness DerivationTable RandomizerSelection randomOracle.Partners
open scoped ENNReal

private noncomputable abbrev trials (p : PublicParameter) (r : SigningRequest) (base : Randomizer) :=
  KeyGenerationAndSigning.searchRandomizers (fun t ↦
    Codeword.decode <$> (messageDigestWithHash p r.leafIndex r.message t : OracleComp HashSpec Digest))
    base randomizerAttemptLimit 0

private theorem data_cache (p : PublicParameter) (ends : Ends) (bases : LeafIndex → Message → Randomizer)
    (r : SigningRequest) (root : Digest) (setup c : HashSpec.QueryCache)
    (hk : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅)) (sub : setup ≤ c) :
    let path := fun i : Fin logLifetime ↦ simulateQ (completed setup)
      (endpointTree p ends i.val ((r.leafIndex.val / 2^i.val) ^^^ 1))
    (simulateQ HashSpec.romImpl (liftM (signingData p ends bases r) : OracleComp World _)).run c =
      (fun z ↦ (z.1.map (fun (rho,d) ↦ (rho,d,path)),z.2)) <$>
        (simulateQ HashSpec.romImpl (liftM (trials p r (bases r.leafIndex r.message)) : OracleComp World _)).run c := by
  intro path
  rw [signingData,liftM_bind,simulateQ_bind,StateT.run_bind,← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  rintro ⟨result,after⟩ hz
  have inc := le_of_mem_support_run _ _ hz
  cases result with
  | none => rw [liftM_pure,simulateQ_pure,StateT.run_pure]; rfl
  | some pair =>
    rw [liftM_bind,simulateQ_bind,StateT.run_bind,rerun_auth_path p ends root setup after hk (sub.trans inc),pure_bind,
      liftM_pure,simulateQ_pure,StateT.run_pure]
    rfl

private theorem signed_result (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) (depth : Depths) (root : Digest)
    (setup c : HashSpec.QueryCache) (hk : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅)) (sub : setup ≤ c) :
    let path := fun i : Fin logLifetime ↦ simulateQ (completed setup)
      (endpointTree p ends i.val ((r.leafIndex.val / 2^i.val) ^^^ 1))
    (simulateQ HashSpec.romImpl (simulateQ (atTable u) (disclosureSign p ends bases r depth))).run c =
      (fun z ↦ (signResult (z.1.map fun (rho,d) ↦ (rho,d,path)) u ends r depth,z.2)) <$>
        (simulateQ HashSpec.romImpl (liftM (trials p r (bases r.leafIndex r.message)) : OracleComp World _)).run c := by
  intro path
  rw [sign_result_run,bind_pure_comp,simulateQ_map,StateT.run_map]
  change _ <$> (simulateQ HashSpec.romImpl (liftM (signingData p ends bases r) : OracleComp World _)).run c = _
  rw [data_cache p ends bases r root setup c hk sub,Functor.map_map]

/-- With the actual setup cache and an arbitrary later history, the probability
of returning a signature whose selected digest is already partnered equals
the selected-match probability at the beginning of its randomizer search. -/
theorem signing_partner_eq (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) (depth : Depths) (root : Digest)
    (setup c : HashSpec.QueryCache) (hk : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅)) (sub : setup ≤ c) :
    Pr{let z ← (simulateQ HashSpec.romImpl (simulateQ (atTable u) (disclosureSign p ends bases r depth))).run c}[
      ∃ sig, z.1.1 = some sig ∧ Partner header label z.2 (input p r.leafIndex r.message sig.fields.randomizer)] =
      selectedMatchProbability p r.leafIndex r.message (bases r.leafIndex r.message) c := by
  rw [signed_result p u ends bases r depth root setup c hk sub,prEvent_map]
  unfold selectedMatchProbability
  rw [show simulateQ HashSpec.romImpl (liftM (trials p r (bases r.leafIndex r.message)) : OracleComp World _) = _ from
    QueryImpl.simulateQ_liftComp_right_eq_of_apply HashSpec.romImpl randomOracle (fun _ ↦ rfl) _]
  apply congrArg prEvent
  apply congrArg (· <$> _)
  funext z
  rcases z with ⟨_ | ⟨rho,d⟩,after⟩ <;> simp [signResult,SignatureFields.toSignature_fields]

private theorem valid_of_decode {x : Digest} {v : Encoding} (h : Codeword.decode x = some v) : Codeword.Valid x := by
  by_contra missing
  simp [Codeword.decode,missing] at h

/-- A successful response adds its actual selected, accepted message input
to the cache. This also covers selecting a reply already present at entry. -/
theorem signing_registers (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) (depth : Depths)
    (c d : HashSpec.QueryCache) (s : Signature) (newDepth : Depths)
    (run : ((some s,newDepth),d) ∈ support ((simulateQ HashSpec.romImpl
      (simulateQ (atTable u) (disclosureSign p ends bases r depth))).run c)) :
    ∃ w, d (input p r.leafIndex r.message s.fields.randomizer) = some w ∧ Codeword.Valid (w.extractLsb' 0 144) := by
  rw [sign_result_run,bind_pure_comp,simulateQ_map,StateT.run_map,support_map] at run
  obtain ⟨⟨data,after⟩,hd,eq⟩ := run
  obtain _ | ⟨rho,digits,path⟩ := data
  · cases eq
  · have cache : after = d := congrArg Prod.snd eq
    subst d
    have sig : (SignatureFields.toSignature ⟨r.leafIndex,rho,fun i ↦ opening u ends r.leafIndex i (digits i),path⟩) = s :=
      Option.some.inj (congrArg (fun z ↦ z.1.1) eq)
    rw [← sig]
    have replay := replay_at (signingData p ends bases r) c after hd le_rfl
    have dec := selected_digits (completed after) p ends bases r rho digits path replay
    rw [SignatureFields.toSignature_fields]
    let key := input p r.leafIndex r.message rho
    have good : Codeword.Valid ((completed after key).extractLsb' 0 144) := valid_of_decode dec
    exact ⟨_,DerivationTable.stored_of_valid after key good,good⟩

/-- A request at a previously unused leaf preserves absence of structural hits
and matches to every older signed digest. The signer can still select a
partner for the new response. -/
theorem signing_preserves_recorded (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) (depth : Depths) (root : Digest)
    (setup c : HashSpec.QueryCache) (hk : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅)) (sub : setup ≤ c)
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (signed : SigningRequest → Signature → Digest) (log : SigningLog) (unique : SigningTranscript.NoLeafIndexReused log)
    (fresh : ∀ r' s, (r',some s) ∈ log → r.leafIndex ≠ r'.leafIndex)
    (clean : ¬ RecordedHit p honest target signed log c) :
    Pr{let z ← (simulateQ HashSpec.romImpl (simulateQ (atTable u) (disclosureSign p ends bases r depth))).run c}[
      RecordedHit p honest target signed log z.2] = 0 := by
  rw [signed_result p u ends bases r depth root setup c hk sub,prEvent_map]
  let search := trials p r (bases r.leafIndex r.message)
  have zero : QueryCostAtMost search (fun x ↦ recordedFee p honest log (.inr x)) 0 := by
    apply search_cost_zero
    intro b
    apply ite_eq_right
    rintro (⟨s,atSite,_⟩ | ⟨r',sig,mem,head,_⟩)
    · exact atSite_ne_message_header atSite _ (header_input p r.leafIndex r.message b)
    · exact fresh r' sig mem (DerivationTable.header_unique p ((header_input p r.leafIndex r.message b).symm.trans head))
  have budget : QueryCostAtMost (liftM search : OracleComp World _) (recordedFee p honest log) 0 :=
    isWeightBound_simulateQ (fun t ↦ hq t) _ _ (fun t ↦ isWeightBound_query (spec := World) _ (.inr t)) zero
  have bound := pr_recorded_hit_le p honest target signed log unique _ 0 budget c clean
  exact le_antisymm (by simpa only [Nat.cast_zero,ENNReal.zero_div] using bound) bot_le

/-- Every supported signing transition preserves registration of the growing log. -/
theorem signing_registers_append (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) (depth : Depths)
    (log : SigningLog) (c : HashSpec.QueryCache) (reg : Registered p log c)
    (z : (Option Signature × Depths) × HashSpec.QueryCache)
    (run : z ∈ support ((simulateQ HashSpec.romImpl
      (simulateQ (atTable u) (disclosureSign p ends bases r depth))).run c)) :
    Registered p (log ++ [(r,z.1.1)]) z.2 := by
  intro req sig mem
  rcases List.mem_append.mp mem with old | new
  · exact registered_mono reg (le_of_mem_support_run _ _ run) req sig old
  · have eq := List.mem_singleton.mp new
    have reqEq : req = r := congrArg Prod.fst eq
    subst req
    rcases z with ⟨⟨reply,next⟩,after⟩
    have sigEq : some sig = reply := congrArg Prod.snd eq
    subst reply
    exact signing_registers p u ends bases r depth c after sig next run

/-- At a fresh signing leaf, the only new collision or signed partner comes
from the selected digest itself. Both the previous history and its backing
cache can depend on all earlier responses. -/
theorem signing_event_le_selection (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) (depth : Depths) (root : Digest)
    (setup c : HashSpec.QueryCache) (hk : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅)) (sub : setup ≤ c)
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (log : SigningLog) (unique : SigningTranscript.NoLeafIndexReused log) (reg : Registered p log c)
    (fresh : ∀ r' s, (r',some s) ∈ log → r.leafIndex ≠ r'.leafIndex)
    (clean : ¬ (CacheHit p honest target c ∨ SignedPartner p log c)) :
    Pr{let z ← (simulateQ HashSpec.romImpl (simulateQ (atTable u) (disclosureSign p ends bases r depth))).run c}[
      CacheHit p honest target z.2 ∨ SignedPartner p (log ++ [(r,z.1.1)]) z.2] ≤
      selectedMatchProbability p r.leafIndex r.message (bases r.leafIndex r.message) c := by
  rw [← signing_partner_eq p u ends bases r depth root setup c hk sub]
  have oldClean := fun h ↦ clean ((recorded_iff p honest target log unique c c reg le_rfl).mp h)
  have zero := signing_preserves_recorded p u ends bases r depth root setup c hk sub honest target
    (registeredDigest p c) log unique fresh oldClean
  apply prEvent_mono_of_support
  intro z hz event
  have missing : ¬ RecordedHit p honest target (registeredDigest p c) log z.2 := by
    intro hit
    have pos := (prEvent_pos_iff _ (fun y ↦ RecordedHit p honest target (registeredDigest p c) log y.2)).mpr ⟨z,hz,hit⟩
    exact (ne_of_gt pos) zero
  have old := fun h ↦ missing ((recorded_iff p honest target log unique c z.2 reg
    (le_of_mem_support_run _ _ hz)).mpr h)
  rcases event with struct | ⟨_,req,s,mem,partner⟩
  · exact (old (Or.inl struct)).elim
  rcases List.mem_append.mp mem with before | here
  · exact (old (Or.inr ⟨unique,req,s,before,partner⟩)).elim
  obtain eq := List.mem_singleton.mp here
  have reqEq : req = r := congrArg Prod.fst eq
  subst req
  exact ⟨s,(congrArg Prod.snd eq).symm,partner⟩

end LeanXmss.ProgrammedChains
end
