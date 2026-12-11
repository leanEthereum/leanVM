module

public import XmssSecurity.Proof.PackedSignedPartner
import all XmssSecurity.Proof.PackedSignedPartner
public import XmssSecurity.Proof.PackedStructural
import all XmssSecurity.Proof.PackedStructural
import all XmssSecurity.Proof.PackedFirstCredit
import all XmssSecurity.Proof.PackedDigest
import all XmssSecurity.Proof.PackedAdaptiveDigest
import all XmssSecurity.Proof.ConsistentQueryBound
import Mathlib.Data.List.Nodup

/-! # One fresh answer at an addressed structural or previously signed message input -/

public section
namespace XmssSecurity.Bridge
open LeanXmss.VerifierWitness OracleSpec OracleComp PackedSelection Common Common.SufCma randomOracle.Partners
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The target of a fresh reply: the reference value at a structural address,
or the selected digest of a previous successful signing request at this header.
The two functions can depend on all answers observed before this fresh draw. -/
def TranscriptTarget (p root : PublicParameter) (target : StructuralSite → Digest)
    (signed : SignRequest → Signature → Digest) (log : PackedLog)
    (x : HashInput) (d : Digest) : Prop :=
  (∃ site, AtSite p site x ∧ d = target site) ∨
  ∃ req sig, ⟨req,some sig⟩ ∈ log ∧ header x = leafHeader p root req.leafIndex ∧
    x ≠ Concrete.encodingHashInput p root req.leafIndex req.message sig.randomness ∧ d = signed req sig

/-- At a prefix with no reused leaf, the digest a fresh answer would have to
match is unique even when the query's domain is chosen adaptively. -/
theorem transcriptTarget_unique {p root : PublicParameter} {target : StructuralSite → Digest}
    {signed : SignRequest → Signature → Digest} {log : PackedLog} {x : HashInput} {a b : Digest}
    (unique : SigningTranscript.Valid log)
    (left : TranscriptTarget p root target signed log x a)
    (right : TranscriptTarget p root target signed log x b) : a = b := by
  rcases left with ⟨i,hi,rfl⟩ | ⟨r,s,mem,addr,_,rfl⟩ <;>
    rcases right with ⟨j,hj,rfl⟩ | ⟨r',s',mem',addr',_,rfl⟩
  · exact congrArg target (structuralSite_unique hi hj)
  · rw [header_none_of_site hi] at addr'
    contradiction
  · rw [header_none_of_site hj] at addr
    contradiction
  · have index : r.leafIndex = r'.leafIndex := congrArg (fun a : Slice => a.2.2) (Option.some.inj (addr.symm.trans addr'))
    have entry := List.inj_on_of_nodup_map (f := fun z : (t : SignRequest) × SigningSpec.Range t => z.1.leafIndex)
      unique mem mem' index
    cases entry
    rfl

open scoped ENNReal in
/-- A fresh full hash reply pays once across the structural and post-signing
message cases, conditional on the entire signing history. -/
theorem fresh_transcript_rate (p root : PublicParameter) (x : HashInput) (target : StructuralSite → Digest)
    (signed : SignRequest → Signature → Digest) (log : PackedLog)
    (unique : SigningTranscript.Valid log) :
    Pr{let w ← $ᵗ HashOutput}[TranscriptTarget p root target signed log x (w.extractLsb' 0 144)] ≤ 1/2^144 := by
  classical
  by_cases has : ∃ d, TranscriptTarget p root target signed log x d
  · obtain ⟨d,hd⟩ := has
    exact (prEvent_mono _ _ (fun w : HashOutput ↦ w.extractLsb' 0 144 = d)
      (fun _ hit ↦ transcriptTarget_unique unique hit hd)).trans_eq (truncated_rate d)
  · have empty (w : HashOutput) : ¬ TranscriptTarget p root target signed log x (w.extractLsb' 0 144) :=
      fun hit ↦ has ⟨_,hit⟩
    simp [empty]

/-- A different structural input hit the designated honest value, or a
different message input hit a previously selected digest at its leaf. -/
def RecordedHit (p root : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (signed : SignRequest → Signature → Digest)
    (log : PackedLog) (c : HashSpec.QueryCache) : Prop :=
  CacheHit p honest target c ∨ ∃ x w req sig, c x = some w ∧ ⟨req,some sig⟩ ∈ log ∧
    header x = leafHeader p root req.leafIndex ∧ x ≠ Concrete.encodingHashInput p root req.leafIndex req.message sig.randomness ∧
    w.extractLsb' 0 144 = signed req sig

/-- Charge only noncanonical structural inputs and other inputs addressed to
a previously signed leaf. -/
noncomputable def recordedFee (p root : PublicParameter) (honest : StructuralSite → HashInput) (log : PackedLog) :
    World.Domain → Nat
  | .inl _ => 0
  | .inr x => by classical exact if (∃ s, AtSite p s x ∧ x ≠ honest s) ∨
      (∃ req sig, ⟨req,some sig⟩ ∈ log ∧ header x = leafHeader p root req.leafIndex ∧
        x ≠ Concrete.encodingHashInput p root req.leafIndex req.message sig.randomness) then 1 else 0

private theorem fresh_recorded {p root : PublicParameter} {honest : StructuralSite → HashInput}
    {target : StructuralSite → Digest} {signed : SignRequest → Signature → Digest} {log : PackedLog}
    {c : HashSpec.QueryCache} (clean : ¬ RecordedHit p root honest target signed log c)
    (x : HashInput) (w : HashOutput) (new : RecordedHit p root honest target signed log (c.cacheQuery x w)) :
    recordedFee p root honest log (.inr x) = 1 ∧ TranscriptTarget p root target signed log x (w.extractLsb' 0 144) := by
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
theorem recorded_step_le (p root : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (signed : SignRequest → Signature → Digest) (log : PackedLog)
    (unique : SigningTranscript.Valid log) (c : HashSpec.QueryCache)
    (clean : ¬ RecordedHit p root honest target signed log c) (t : World.Domain) :
    Pr{let z ← (HashSpec.romImpl t).run c}[RecordedHit p root honest target signed log z.2] ≤
      (recordedFee p root honest log t : ℝ≥0∞)/2^144 := by
  classical
  rcases t with n | x
  · change Pr{let z ← (fun w ↦ (w,c)) <$> (liftM (unifSpec.query n) : ProbComp _)}[_] ≤ _
    simp [clean]
  · rw [romImpl_inr_run]
    cases hx : c x with
    | some v => rw [roStep_of_some hx]; simp [clean]
    | none =>
      rw [roStep_of_none hx,bind_pure_comp,prEvent_map]
      by_cases fee : recordedFee p root honest log (.inr x) = 1
      · rw [fee,Nat.cast_one]
        refine (prEvent_mono _ _ _ ?_).trans (fresh_transcript_rate p root x target signed log unique)
        intro w hit
        exact (fresh_recorded clean x w hit).2
      · have miss (w : HashOutput) : ¬ RecordedHit p root honest target signed log (c.cacheQuery x w) :=
          fun hit ↦ fee (fresh_recorded clean x w hit).1
        simp [miss]

/-- With a fixed log, any adaptive continuation paying `n` fees has at most
`n/2^144` probability of creating either kind of cache entry. -/
theorem pr_recorded_hit_le {α : Type} (p root : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (signed : SignRequest → Signature → Digest)
    (log : PackedLog) (unique : SigningTranscript.Valid log) (caller : OracleComp World α)
    (n : Nat) (budget : QueryCostAtMost caller (recordedFee p root honest log) n) (c : HashSpec.QueryCache)
    (clean : ¬ RecordedHit p root honest target signed log c) :
    Pr{let z ← (simulateQ HashSpec.romImpl caller).run c}[RecordedHit p root honest target signed log z.2] ≤
      (n : ℝ≥0∞)/2^144 := by
  induction caller using OracleComp.inductionOn generalizing n c with
  | pure v => simp [clean]
  | query_bind t k ih =>
    obtain ⟨enough,tail⟩ := (isWeightBound_query_bind_iff ..).mp budget
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    refine (prEvent_bind_le_prEvent_add _ _ (fun z ↦ RecordedHit p root honest target signed log z.2) _
      (ε := ((n-recordedFee p root honest log t : Nat) : ℝ≥0∞)/2^144)
      (fun z hz ↦ ih z.1 _ (tail z.1) z.2 hz)).trans ?_
    refine (add_le_add (recorded_step_le p root honest target signed log unique c clean t) le_rfl).trans_eq ?_
    rw [← ENNReal.add_div,← Nat.cast_add,Nat.add_sub_of_le enough]

/-- A partner of a signed input gives a recorded digest hit when its signature
uses the digest registered in the current cache. -/
theorem recorded_of_signedPartner (p root : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (log : PackedLog) (c : HashSpec.QueryCache)
    (h : PackedSignedPartner p root log c) :
    RecordedHit p root honest target (fun r s ↦ (Concrete.replayHash c (Concrete.encodingHashInput p root r.leafIndex r.message s.randomness)).extractLsb' 0 144) log c := by
  obtain ⟨r,s,mem,w,hw,d,hd,b,ne,head,v,hv,vd⟩ := h
  apply Or.inr
  refine ⟨b,v,r,s,hv,mem,head.trans (header_input ..),ne,?_⟩
  dsimp only
  rw [show Concrete.replayHash c (Concrete.encodingHashInput p root r.leafIndex r.message s.randomness) = w by
    change (c _).getD 0 = w; rw [hw]; rfl]
  exact (label_spec vd).2.trans (label_spec hd).2.symm

/-- Each successful response in the signing log has an accepted message-hash
reply stored at its selected input in this cache. -/
def Registered (p root : PublicParameter) (log : PackedLog) (c : HashSpec.QueryCache) : Prop :=
  ∀ r s, ⟨r,some s⟩ ∈ log → ∃ w, c (Concrete.encodingHashInput p root r.leafIndex r.message s.randomness) = some w ∧
    LeanXmss.Codeword.Valid (w.extractLsb' 0 144)

/-- The digest of an already registered request, read from the prefix cache. -/
def registeredDigest (p root : PublicParameter) (c : HashSpec.QueryCache) (r : SignRequest) (s : Signature) : Digest :=
  (Concrete.replayHash c (Concrete.encodingHashInput p root r.leafIndex r.message s.randomness)).extractLsb' 0 144

theorem registered_mono {p root : PublicParameter} {log : PackedLog} {c d : HashSpec.QueryCache}
    (reg : Registered p root log c) (le : c ≤ d) : Registered p root log d := by
  intro r s mem
  obtain ⟨w,hit,valid⟩ := reg r s mem
  exact ⟨w,le hit,valid⟩

/-- In every extension of a registered prefix, the frozen-target event is
equivalent to a structural collision or a genuine partner of an older signature. -/
theorem recorded_iff (p root : PublicParameter) (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (log : PackedLog) (_unique : SigningTranscript.Valid log) (c d : HashSpec.QueryCache)
    (reg : Registered p root log c) (inc : c ≤ d) :
    RecordedHit p root honest target (registeredDigest p root c) log d ↔ CacheHit p honest target d ∨ PackedSignedPartner p root log d := by
  constructor
  · rintro (struct | ⟨x,w,r,s,hit,mem,head,diff,eq⟩)
    · exact Or.inl struct
    · obtain ⟨v,hv,valid⟩ := reg r s mem
      change w.extractLsb' 0 144 = ((c _).getD 0).extractLsb' 0 144 at eq
      rw [hv] at eq
      change w.extractLsb' 0 144 = v.extractLsb' 0 144 at eq
      have vw : LeanXmss.Codeword.Valid (w.extractLsb' 0 144) := eq ▸ valid
      exact Or.inr ⟨r,s,mem,v,inc hv,_,ite_eq_left valid,x,diff,head.trans (header_input ..).symm,
        w,hit,(ite_eq_left vw).trans (congrArg some eq)⟩
  · rintro (struct | ⟨r,s,mem,v,hv,b,dec,x,diff,head,w,hw,code⟩)
    · exact Or.inl struct
    · obtain ⟨v',before,_⟩ := reg r s mem
      obtain rfl := Option.some.inj (hv.symm.trans (inc before))
      refine Or.inr ⟨x,w,r,s,hw,mem,head.trans (header_input ..),diff,?_⟩
      change w.extractLsb' 0 144 = ((c _).getD 0).extractLsb' 0 144
      rw [before]
      exact (label_spec code).2.trans (label_spec dec).2.symm

end XmssSecurity.Bridge
end
