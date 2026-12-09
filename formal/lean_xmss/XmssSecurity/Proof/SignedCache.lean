module

public import XmssSecurity.Proof.SignedPartners
import all XmssSecurity.Proof.SignedPartners
import all XmssSecurity.Proof.TranscriptTarget
import all XmssSecurity.Proof.StructuralCollision
import Common.RomComm

/-!
# A shared charge for structural collisions and later signed-digest matches

A successful signing response designates its selected digest at its leaf.
For a fixed signing history with distinct leaves, the structural and message
domains give at most one target for each fresh input. This remains true for
adaptive continuations, including a verifier using the same cache.
-/

public section
namespace LeanXmss.VerifierWitness
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common Common.SufCma
open DerivationTable ProgrammedChains RandomizerSelection randomOracle.Partners
open scoped ENNReal

/-- A different structural input hit the designated honest value, or a
different message input hit a previously selected digest at its leaf. -/
def RecordedHit (p : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (signed : SigningRequest → Signature → Digest)
    (log : SigningLog) (c : HashSpec.QueryCache) : Prop :=
  CacheHit p honest target c ∨ ∃ x w req sig, c x = some w ∧ (req,some sig) ∈ log ∧
    header x = leafHeader p req.leafIndex ∧ x ≠ input p req.leafIndex req.message sig.fields.randomizer ∧
    w.extractLsb' 0 144 = signed req sig

/-- Charge only noncanonical structural inputs and other inputs addressed to
a previously signed leaf. -/
noncomputable def recordedFee (p : PublicParameter) (honest : StructuralSite → HashInput) (log : SigningLog) :
    World.Domain → Nat
  | .inl _ => 0
  | .inr x => by classical exact if (∃ s, AtSite p s x ∧ x ≠ honest s) ∨
      (∃ req sig, (req,some sig) ∈ log ∧ header x = leafHeader p req.leafIndex ∧
        x ≠ input p req.leafIndex req.message sig.fields.randomizer) then 1 else 0

private theorem fresh_recorded {p : PublicParameter} {honest : StructuralSite → HashInput}
    {target : StructuralSite → Digest} {signed : SigningRequest → Signature → Digest} {log : SigningLog}
    {c : HashSpec.QueryCache} (clean : ¬ RecordedHit p honest target signed log c)
    (x : HashInput) (w : HashOutput) (new : RecordedHit p honest target signed log (c.cacheQuery x w)) :
    recordedFee p honest log (.inr x) = 1 ∧ TranscriptTarget p target signed log x (w.extractLsb' 0 144) := by
  classical
  rcases new with structural | ⟨b,v,r,s,hit,mem,head,diff,val⟩
  · obtain ⟨site,atSite,ne,eq⟩ := cache_update (fun h ↦ clean (Or.inl h)) structural
    exact ⟨ite_eq_left (Or.inl ⟨site,atSite,ne⟩),Or.inl ⟨site,atSite,eq⟩⟩
  · by_cases same : b = x
    · subst b
      rw [QueryCache.cacheQuery_self,Option.some_inj] at hit
      subst v
      exact ⟨ite_eq_left (Or.inr ⟨r,s,mem,head,diff⟩),Or.inr ⟨r,s,mem,head,diff,val⟩⟩
    · exact (clean (.inr ⟨b,v,r,s,by simpa only [QueryCache.cacheQuery_of_ne _ _ same] using hit,
          mem,head,diff,val⟩)).elim

/-- A single shared fresh reply pays once across the structural and
post-signature cases. An ordinary repeat query pays zero probability. -/
theorem recorded_step_le (p : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (signed : SigningRequest → Signature → Digest) (log : SigningLog)
    (unique : SigningTranscript.NoLeafIndexReused log) (c : HashSpec.QueryCache)
    (clean : ¬ RecordedHit p honest target signed log c) (t : World.Domain) :
    Pr{let z ← (HashSpec.romImpl t).run c}[RecordedHit p honest target signed log z.2] ≤
      (recordedFee p honest log t : ℝ≥0∞)/2^144 := by
  classical
  rcases t with n | x
  · change Pr{let z ← (fun w ↦ (w,c)) <$> (liftM (unifSpec.query n) : ProbComp _)}[_] ≤ _
    simp [clean]
  · rw [romImpl_inr_run]
    cases hx : c x with
    | some v => rw [roStep_of_some hx]; simp [clean]
    | none =>
      rw [roStep_of_none hx,bind_pure_comp,prEvent_map]
      by_cases fee : recordedFee p honest log (.inr x) = 1
      · rw [fee,Nat.cast_one]
        refine (prEvent_mono _ _ _ ?_).trans (fresh_transcript_rate p x target signed log unique)
        intro w hit
        exact (fresh_recorded clean x w hit).2
      · have miss (w : HashOutput) : ¬ RecordedHit p honest target signed log (c.cacheQuery x w) :=
          fun hit ↦ fee (fresh_recorded clean x w hit).1
        simp [miss]

/-- With a fixed log, any adaptive continuation paying `n` fees has at most
`n/2^144` probability of creating either kind of cache entry. -/
theorem pr_recorded_hit_le {α : Type} (p : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (signed : SigningRequest → Signature → Digest)
    (log : SigningLog) (unique : SigningTranscript.NoLeafIndexReused log) (caller : OracleComp World α)
    (n : Nat) (budget : QueryCostAtMost caller (recordedFee p honest log) n) (c : HashSpec.QueryCache)
    (clean : ¬ RecordedHit p honest target signed log c) :
    Pr{let z ← (simulateQ HashSpec.romImpl caller).run c}[RecordedHit p honest target signed log z.2] ≤
      (n : ℝ≥0∞)/2^144 := by
  induction caller using OracleComp.inductionOn generalizing n c with
  | pure v => simp [clean]
  | query_bind t k ih =>
    obtain ⟨enough,tail⟩ := (isWeightBound_query_bind_iff ..).mp budget
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    refine (prEvent_bind_le_prEvent_add _ _ (fun z ↦ RecordedHit p honest target signed log z.2) _
      (ε := ((n-recordedFee p honest log t : Nat) : ℝ≥0∞)/2^144)
      (fun z hz ↦ ih z.1 _ (tail z.1) z.2 hz)).trans ?_
    refine (add_le_add (recorded_step_le p honest target signed log unique c clean t) le_rfl).trans_eq ?_
    rw [← ENNReal.add_div,← Nat.cast_add,Nat.add_sub_of_le enough]

/-- A partner of a signed input gives a recorded digest hit when its signature
uses the digest registered in the current cache. -/
theorem recorded_of_signedPartner (p : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (log : SigningLog) (c : HashSpec.QueryCache)
    (h : SignedPartner p log c) :
    RecordedHit p honest target (fun r s ↦ (completed c (input p r.leafIndex r.message s.fields.randomizer)).extractLsb' 0 144) log c := by
  obtain ⟨_,r,s,mem,w,hw,d,hd,b,ne,head,v,hv,vd⟩ := h
  apply Or.inr
  refine ⟨b,v,r,s,hv,mem,head.trans (header_input ..),ne,?_⟩
  dsimp only
  rw [show completed c (input p r.leafIndex r.message s.fields.randomizer) = w by
    change (c _).getD 0 = w; rw [hw]; rfl]
  exact (label_spec vd).2.trans (label_spec hd).2.symm

/-- Each successful response in the signing log has an accepted message-hash
reply stored at its selected input in this cache. -/
def Registered (p : PublicParameter) (log : SigningLog) (c : HashSpec.QueryCache) : Prop :=
  ∀ r s, (r,some s) ∈ log → ∃ w, c (input p r.leafIndex r.message s.fields.randomizer) = some w ∧
    Codeword.Valid (w.extractLsb' 0 144)

/-- The digest of an already registered request, read from the prefix cache. -/
def registeredDigest (p : PublicParameter) (c : HashSpec.QueryCache) (r : SigningRequest) (s : Signature) : Digest :=
  (completed c (input p r.leafIndex r.message s.fields.randomizer)).extractLsb' 0 144

theorem registered_mono {p : PublicParameter} {log : SigningLog} {c d : HashSpec.QueryCache}
    (reg : Registered p log c) (le : c ≤ d) : Registered p log d := by
  intro r s mem
  obtain ⟨w,hit,valid⟩ := reg r s mem
  exact ⟨w,le hit,valid⟩

/-- In every extension of a registered prefix, the frozen-target event is
equivalent to a structural collision or a genuine partner of an older signature. -/
theorem recorded_iff (p : PublicParameter) (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (log : SigningLog) (unique : SigningTranscript.NoLeafIndexReused log) (c d : HashSpec.QueryCache)
    (reg : Registered p log c) (inc : c ≤ d) :
    RecordedHit p honest target (registeredDigest p c) log d ↔ CacheHit p honest target d ∨ SignedPartner p log d := by
  constructor
  · rintro (struct | ⟨x,w,r,s,hit,mem,head,diff,eq⟩)
    · exact Or.inl struct
    · obtain ⟨v,hv,valid⟩ := reg r s mem
      change w.extractLsb' 0 144 = ((c _).getD 0).extractLsb' 0 144 at eq
      rw [hv] at eq
      change w.extractLsb' 0 144 = v.extractLsb' 0 144 at eq
      have vw : Codeword.Valid (w.extractLsb' 0 144) := eq ▸ valid
      exact Or.inr ⟨unique,r,s,mem,v,inc hv,_,ite_eq_left valid,x,diff,head.trans (header_input ..).symm,
        w,hit,(ite_eq_left vw).trans (congrArg some eq)⟩
  · rintro (struct | ⟨_,r,s,mem,v,hv,b,dec,x,diff,head,w,hw,code⟩)
    · exact Or.inl struct
    · obtain ⟨v',before,_⟩ := reg r s mem
      obtain rfl := Option.some.inj (hv.symm.trans (inc before))
      refine Or.inr ⟨x,w,r,s,hw,mem,head.trans (header_input ..),diff,?_⟩
      change w.extractLsb' 0 144 = ((c _).getD 0).extractLsb' 0 144
      rw [before]
      exact (label_spec code).2.trans (label_spec dec).2.symm

end LeanXmss.VerifierWitness
end
