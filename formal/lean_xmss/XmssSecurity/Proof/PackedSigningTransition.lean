module

public import XmssSecurity.Proof.PackedRecordedHit
import all XmssSecurity.Proof.PackedHistory
import all XmssSecurity.Proof.PackedRecordedHit
import all XmssSecurity.Proof.PackedSignedPartner
import all XmssSecurity.Proof.PackedChosenMessage
import all XmssSecurity.Proof.PackedFirstCredit
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.ConsistentQueryBound
import all Common.WithHash

/-! # Changes to the registered cache when the packed signer replies -/

public section
namespace XmssSecurity.Bridge
open Common Common.SufCma OracleComp OracleSpec LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
open PackedSelection randomOracle.Partners
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable abbrev signerStep (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (r : SignRequest) (depth : Depths) :=
  simulateQ (atTable u) (disclosureSign p ctx.root ends r.leafIndex r.message (ctx.bases r.leafIndex r.message)
    signingAttemptLimit 0 (ctx.path r.leafIndex) depth)

private def reply (u : Position → Digest) (ends : Ends) (ctx : SigningContext) (r : SignRequest) (depth : Depths) :
    Option (Randomness × Encoding) → Option Signature × Depths
  | none => (none,depth)
  | some (rho,d) => (some ⟨rho,fun i => opening u ends r.leafIndex i (d i),ctx.path r.leafIndex⟩,
      disclose depth r.leafIndex d)

private theorem sign_map (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (r : SignRequest) (depth : Depths) :
    signerStep p u ends ctx r depth = reply u ends ctx r depth <$>
      simulateQ backing (packedSelection p ctx.root r.leafIndex r.message (ctx.bases r.leafIndex r.message) signingAttemptLimit 0) := by
  rw [signerStep,sign_action,← bind_pure_comp]
  apply bind_congr
  rintro (_|⟨rho,d⟩) <;> rfl

private theorem replay_backing {α : Type} (x : OracleComp HashSpec α) :
    simulateQ HashSpec.romImpl (simulateQ backing x) = simulateQ randomOracle x := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun j => simulateQ j x)
  funext t
  exact simulateQ_spec_query HashSpec.romImpl (.inr t)

/-- A newly selected digest has a partner with exactly the probability assigned to
the actual randomizer search started in this cache, including an exhausted search. -/
theorem signing_partner_eq (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (r : SignRequest) (depth : Depths) (c : HashSpec.QueryCache) :
    Pr{let z ← (simulateQ HashSpec.romImpl (signerStep p u ends ctx r depth)).run c}[
      ∃ s, z.1.1 = some s ∧ Partner header label z.2 (Concrete.encodingHashInput p ctx.root r.leafIndex r.message s.randomness)] =
      selectedMatchProbability p ctx.root r.leafIndex r.message (ctx.bases r.leafIndex r.message) c := by
  rw [sign_map,simulateQ_map,StateT.run_map,prEvent_map,replay_backing]
  unfold selectedMatchProbability
  apply congrArg prEvent
  apply congrArg (· <$> _)
  funext z
  rcases z with ⟨_ | ⟨rho,d⟩,after⟩ <;> simp [reply]

/-- A successful signing transition records its selected hash reply, including when
that trial was already queried by the adversary. -/
theorem signing_registers_append (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (r : SignRequest) (depth : Depths) (log : PackedLog)
    (c : HashSpec.QueryCache) (reg : Registered p ctx.root log c)
    (z : (Option Signature × Depths) × HashSpec.QueryCache)
    (hz : z ∈ support ((simulateQ HashSpec.romImpl (signerStep p u ends ctx r depth)).run c)) :
    Registered p ctx.root (log ++ [⟨r,z.1.1⟩]) z.2 := by
  intro req sig mem
  rcases List.mem_append.mp mem with old | new
  · exact registered_mono reg (le_of_mem_support_run _ _ hz) req sig old
  · rcases z with ⟨⟨ans,next⟩,last⟩
    obtain ⟨⟩ := List.mem_singleton.mp new
    let back := Concrete.replayHash last
    have follows := follows_cache back _ _ hz (fun t w hw => by change last t = some w at hw; simp [back,Concrete.replayHash,hw])
    rw [signerStep,sign_action,follows_bind] at follows
    obtain ⟨sel,steps,out⟩ := follows
    obtain _ | ⟨rho,digits⟩ := sel
    · cases out
    · change (some _,_) = (some sig,next) at out
      have sigEq := Option.some.inj (congrArg Prod.fst out)
      have dec := chosen_decodes _ _ _ _ _ _ _ _ _ _ (follows_hash _ _ _ steps)
      have ok : LeanXmss.Codeword.Valid (output back (messageInput p ctx.root r.leafIndex r.message rho)) := by
        by_contra bad
        simp [LeanXmss.Codeword.decode,bad] at dec
      subst sig
      rw [messageInput, message_input] at ok
      exact ⟨_,valid_entry last _ ok,ok⟩

private theorem fresh_sign_free (p : PublicParameter) (honest : StructuralSite → HashInput)
    (u : Position → Digest) (ends : Ends) (ctx : SigningContext) (r : SignRequest) (depth : Depths)
    (log : PackedLog) (fresh : ∀ r' s, (⟨r',some s⟩ : (t : SignRequest) × SigningSpec.Range t) ∈ log → r.leafIndex ≠ r'.leafIndex) :
    QueryCostAtMost (signerStep p u ends ctx r depth) (recordedFee p ctx.root honest log) 0 := by
  rw [sign_map]
  apply isWeightBound_map
  apply isWeightBound_simulateQ backing (fun x => recordedFee p ctx.root honest log (.inr x)) _ (fun x =>
    isWeightBound_query (spec := OracleWorld) _ (.inr x))
  generalize ctx.bases r.leafIndex r.message = base
  generalize signingAttemptLimit = n
  suffices allOffsets : ∀ t, QueryCostAtMost (packedSelection p ctx.root r.leafIndex r.message base n t)
      (fun x => recordedFee p ctx.root honest log (.inr x)) 0 from allOffsets 0
  intro t
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    unfold packedSelection
    apply QueryCostAtMost.bind (a := 0) (b := 0)
    · unfold Concrete.encodingHash Concrete.oracleHash
      apply QueryCostAtMost.bind (a := 0) (b := 0)
      · apply (isWeightBound_query (spec := HashSpec) _ _).mono
        apply Nat.le_zero.mpr
        apply ite_eq_right
        rintro (⟨s,loc,_⟩ | ⟨prior,sig,mem,head,_⟩)
        · apply atSite_ne_digest loc _ p ctx.root r.message r.leafIndex
          exact (message_input ..).symm
        · have index := Option.some.inj ((header_input ..).symm.trans head)
          exact fresh prior sig mem (congrArg (fun a : Slice => a.2.2) index)
      · exact fun _ => isWeightBound_pure _ _ 0
    · intro w
      split
      · trivial
      · exact ih _

/-- Only the newly returned signature can create a signed partner during a fresh
request. The signer may issue its full allowance of randomizer trials. -/
theorem signing_event_le_selection (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (r : SignRequest) (depth : Depths) (c : HashSpec.QueryCache)
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (log : PackedLog) (unique : SigningTranscript.Valid log) (reg : Registered p ctx.root log c)
    (fresh : ∀ prior s, (⟨prior,some s⟩ : (t : SignRequest) × SigningSpec.Range t) ∈ log → r.leafIndex ≠ prior.leafIndex)
    (clean : ¬ (CacheHit p honest target c ∨ PackedSignedPartner p ctx.root log c)) :
    Pr{let z ← (simulateQ HashSpec.romImpl (signerStep p u ends ctx r depth)).run c}[
      CacheHit p honest target z.2 ∨ PackedSignedPartner p ctx.root (log ++ [⟨r,z.1.1⟩]) z.2] ≤
      selectedMatchProbability p ctx.root r.leafIndex r.message (ctx.bases r.leafIndex r.message) c := by
  rw [← signing_partner_eq p u ends ctx r depth c]
  have oldClean := fun h ↦ clean ((recorded_iff p ctx.root honest target log unique c c reg le_rfl).mp h)
  have zero := pr_recorded_hit_le p ctx.root honest target (registeredDigest p ctx.root c) log unique _ 0
    (fresh_sign_free p honest u ends ctx r depth log fresh) c oldClean
  simp only [Nat.cast_zero,ENNReal.zero_div,nonpos_iff_eq_zero] at zero
  apply prEvent_mono_of_support
  intro z hz event
  have missing : ¬ RecordedHit p ctx.root honest target (registeredDigest p ctx.root c) log z.2 := by
    intro hit
    have pos := (prEvent_pos_iff _ (fun y ↦ RecordedHit p ctx.root honest target (registeredDigest p ctx.root c) log y.2)).mpr ⟨z,hz,hit⟩
    exact (ne_of_gt pos) zero
  have old := fun h ↦ missing ((recorded_iff p ctx.root honest target log unique c z.2 reg (le_of_mem_support_run _ _ hz)).mpr h)
  rcases event with struct | ⟨req,s,mem,partner⟩
  · exact (old (Or.inl struct)).elim
  rcases List.mem_append.mp mem with before | here
  · exact (old (Or.inr ⟨req,s,before,partner⟩)).elim
  have eq := List.mem_singleton.mp here
  have same : req = r := congrArg Sigma.fst eq
  subst req
  exact ⟨s,(congrArg (fun e : (t : SignRequest) × SigningSpec.Range t => (e.2 : Option Signature)) eq).symm,partner⟩

end XmssSecurity.Bridge
end
