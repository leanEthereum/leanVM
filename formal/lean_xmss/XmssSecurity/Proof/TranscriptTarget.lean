module

public import XmssSecurity.Proof.StructuralCollision
import all XmssSecurity.Proof.AdaptiveDigest
import all XmssSecurity.Proof.LeafHeaderCost
import Mathlib.Data.List.Nodup

/-!
# Collision targets on a signing transcript

At any prefix with distinct signing leaves, a fresh hash reply can hit at most
one designated value. Its header determines a structural address or a signing
leaf, and at that leaf only a successful request supplies a digest.
-/

public section
namespace LeanXmss.VerifierWitness
open HashSig DerivationTable OracleComp OracleSpec Common RandomizerSelection

/-- The target of a fresh reply: the reference value at a structural address,
or the selected digest of a previous successful signing request at this header.
The two functions can depend on all answers observed before this fresh draw. -/
def TranscriptTarget (p : PublicParameter) (target : StructuralSite → Digest)
    (signed : SigningRequest → Signature → Digest) (log : SigningLog)
    (x : HashInput) (d : Digest) : Prop :=
  (∃ site, AtSite p site x ∧ d = target site) ∨
  ∃ req sig, (req,some sig) ∈ log ∧ header x = leafHeader p req.leafIndex ∧
    x ≠ messageInput p req.leafIndex req.message sig.fields.randomizer ∧ d = signed req sig

/-- At a prefix with no reused leaf, the digest a fresh answer would have to
match is unique even when the query's domain is chosen adaptively. -/
theorem transcriptTarget_unique {p : PublicParameter} {target : StructuralSite → Digest}
    {signed : SigningRequest → Signature → Digest} {log : SigningLog} {x : HashInput} {a b : Digest}
    (unique : SigningTranscript.NoLeafIndexReused log)
    (left : TranscriptTarget p target signed log x a)
    (right : TranscriptTarget p target signed log x b) : a = b := by
  rcases left with ⟨i,hi,rfl⟩ | ⟨r,s,mem,addr,_,rfl⟩ <;>
    rcases right with ⟨j,hj,rfl⟩ | ⟨r',s',mem',addr',_,rfl⟩
  · exact congrArg target (structuralSite_unique hi hj)
  · exact (atSite_ne_message_header hi _ addr').elim
  · exact (atSite_ne_message_header hj _ addr).elim
  · have same := (header_thInput p (hashDomainFields (.message r.leafIndex)) []).trans (addr.symm.trans addr')
    have index := HashDomain.message.inj (domain_of_header p r'.leafIndex _ _ same)
    have entry := List.inj_on_of_nodup_map (f := fun z : SigningRequest × Option Signature ↦ z.1.leafIndex)
      unique mem mem' index
    cases entry
    rfl

open scoped ENNReal in
/-- A fresh full hash reply pays once across the structural and post-signing
message cases, conditional on the entire signing history. -/
theorem fresh_transcript_rate (p : PublicParameter) (x : HashInput) (target : StructuralSite → Digest)
    (signed : SigningRequest → Signature → Digest) (log : SigningLog)
    (unique : SigningTranscript.NoLeafIndexReused log) :
    Pr{let w ← $ᵗ HashOutput}[TranscriptTarget p target signed log x (w.extractLsb' 0 144)] ≤ 1/2^144 := by
  classical
  by_cases has : ∃ d, TranscriptTarget p target signed log x d
  · obtain ⟨d,hd⟩ := has
    exact (prEvent_mono _ _ (fun w : HashOutput ↦ w.extractLsb' 0 144 = d)
      (fun _ hit ↦ transcriptTarget_unique unique hit hd)).trans_eq (truncated_rate d)
  · have empty (w : HashOutput) : ¬ TranscriptTarget p target signed log x (w.extractLsb' 0 144) :=
      fun hit ↦ has ⟨_,hit⟩
    simp [empty]

end LeanXmss.VerifierWitness
end
