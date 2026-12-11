module

public import XmssSecurity.Proof.PackedObservedForgery
public import XmssSecurity.Proof.PackedChosenMessage
import all XmssSecurity.Proof.PackedHistory
import all XmssSecurity.Proof.PackedObservedForgery
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.PackedDigest
import all XmssSecurity.Proof.VerifierWitness
import all XmssSecurity.Proof.ConsistentQueryBound

/-!
# Cache entries for matching digests at a signed leaf

Zero is outside the target-sum code, so a valid digest in the completed oracle
must come from an actual entry. The public root and leaf index select the same
header for the two different inputs.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec Common randomOracle.Partners PackedSelection LeanXmss.VerifierWitness LeanXmss.ProgrammedChains
set_option backward.isDefEq.respectTransparency false

/-- A successfully signed input with another accepted entry carrying the same digest
under the same packed header in the shared cache. -/
def PackedSignedPartner (p root : Digest) (log : PackedLog) (c : HashSpec.QueryCache) : Prop :=
  ∃ r s, (⟨r,some s⟩ : (t : SignRequest) × SigningSpec.Range t) ∈ log ∧
    Partner header label c (Concrete.encodingHashInput p root r.leafIndex r.message s.randomness)

private theorem valid_entry (c : HashSpec.QueryCache) (x : HashInput)
    (ok : LeanXmss.Codeword.Valid ((Concrete.replayHash c x).extractLsb' 0 144)) :
    c x = some (Concrete.replayHash c x) := by
  cases found : c x with
  | some w => simp [Concrete.replayHash,found]
  | none =>
    have zero : Concrete.replayHash c x = 0 := by change (c x).getD 0 = _; rw [found]; rfl
    rw [zero] at ok
    exact ((show ¬ LeanXmss.Codeword.Valid 0 by decide) ok).elim

/-- A same-leaf message witness yields a signed partner in the physical cache, including
when the two hash calls were made in opposite orders. -/
theorem packedWitness_cases (p root : Digest) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (c : HashSpec.QueryCache) (path : LeafIndex → MerkleLevel → Digest)
    (f : Forgery) (log : PackedLog) :
    let h := (Concrete.replayHash c).compose (installed p u ends high)
    let k := f.leafIndex
    let sig := toRealSig k f.signature
    PackedWitness h p root u path f log →
      (∃ d : Encoding, LeanXmss.Codeword.decode (output h (messageInput p root k f.message sig.randomizer)) = some d ∧
        StructuralHit h p sig d (fun i => u (k,i,⟨0,by decide⟩)) (path k)) ∨ PackedSignedPartner p root log c := by
  intro h k sig
  rintro ⟨d,dec,tree | ⟨r,s,member,leaf,ne,same⟩⟩
  · exact Or.inl ⟨d,dec,tree⟩
  · right
    let x := messageInput p root k f.message sig.randomizer
    let y := messageInput p root k r.message s.randomness
    change LeanXmss.Codeword.decode (output h x) = some d at dec
    change output h x = output h y at same
    have valid : LeanXmss.Codeword.Valid (output h x) := by
      by_contra bad
      simp [LeanXmss.Codeword.decode,bad] at dec
    have hx := installed_message_output (Concrete.replayHash c) p root u ends high k f.message sig.randomizer
    have hy := installed_message_output (Concrete.replayHash c) p root u ends high k r.message s.randomness
    change output h x = (Concrete.replayHash c x).extractLsb' 0 144 at hx
    change output h y = (Concrete.replayHash c y).extractLsb' 0 144 at hy
    have vx := hx ▸ valid
    have vy := (same.trans hy) ▸ valid
    refine ⟨r,s,member,?_⟩
    rw [leaf, ← message_input]
    refine ⟨Concrete.replayHash c y,valid_entry c y vy,(Concrete.replayHash c y).extractLsb' 0 144,?_,x,ne,?_,Concrete.replayHash c x,valid_entry c x vx,?_⟩
    · exact ite_eq_left vy
    · simp only [x, message_input]
      exact (header_input p root k f.message sig.randomizer).trans (header_input p root k r.message s.randomness).symm
    · exact (ite_eq_left vx).trans (congrArg some (hx.symm.trans (same.trans hy)))

end XmssSecurity.Bridge
end
