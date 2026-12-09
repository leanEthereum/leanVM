module

public import XmssSecurity.Proof.StructuralBound
public import XmssSecurity.Proof.TranscriptTarget
import all Common.WithHash
import all XmssSecurity.Proof.StructuralBound
import all XmssSecurity.Proof.CleanReplay
import all XmssSecurity.Proof.RomWitness
import all XmssSecurity.Proof.CachedDigest
import all XmssSecurity.Proof.CleanWitness
import all XmssSecurity.Proof.VerifierWitness
import all Statement.LeanXmss

/-!
# Selected message digests and the remaining witness probability

A match at a signed leaf gives two distinct, actually present cache entries
with the same accepted label. The key is the message header and the first
entry is the randomizer selected in a recorded successful signature.
-/

public section
namespace LeanXmss.DerivationTable
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common Common.SufCma
open ProgrammedChains VerifierWitness RandomizerSelection randomOracle.Partners
open scoped ENNReal BigOperators

/-- A signed input with a distinct matching accepted digest in the backing cache.
Failed requests are included when checking uniqueness of signing leaves. -/
def SignedPartner (p : PublicParameter) (log : SigningLog) (c : HashSpec.QueryCache) : Prop :=
  SigningTranscript.NoLeafIndexReused log ∧ ∃ req s, (req,some s) ∈ log ∧
    Partner header label c (input p req.leafIndex req.message s.fields.randomizer)

private theorem msg_output (c : HashSpec.QueryCache) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (k : LeafIndex) (m : Message) (r : Randomizer) :
    let x := messageInput p k m r
    output ((completed c).compose (installed p u ends high)) x = (completed c x).extractLsb' 0 144 := by
  intro x
  change (simulateQ (completed c) (installed p u ends high x)).extractLsb' 0 144 = _
  rw [installed_miss p u ends high x (fun a ↦ chainInput_ne_other_domain p a.1 a.2.1 a.2.2 (u a)
    (.message k) _ (by decide : (12 : BitVec 5) ≠ 1))]
  exact congrArg (fun w : HashOutput ↦ w.extractLsb' 0 144) (simulateQ_HasQuery_query (completed c) x)

private theorem stored_of_valid (c : HashSpec.QueryCache) (x : HashInput)
    (valid : Codeword.Valid ((completed c x).extractLsb' 0 144)) : c x = some (completed c x) := by
  cases found : c x with
  | some w => simp [completed,found]
  | none =>
    have zero : completed c x = 0 := by change (c x).getD 0 = _; rw [found]; rfl
    rw [zero] at valid
    exact (show ¬ Codeword.Valid 0 by decide) valid |>.elim

/-- With no repeated signing leaf, every contact-free witness is structural or
gives a signed partner in the actual cache, including both full hash words. -/
theorem cleanWitness_cases (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (c : HashSpec.QueryCache) (log : SigningLog) (f : Forgery) (unique : SigningTranscript.NoLeafIndexReused log) :
    let h := (completed c).compose (installed p u ends high)
    let v := derivations p u bases
    CleanWitness h v log f → StructuralEvent h v f ∨ SignedPartner p log c := by
  intro h v witness
  obtain ⟨d,dec,hit | msg⟩ := witness
  · exact Or.inl ⟨d,dec,hit⟩
  · right
    obtain ⟨req,s,member,leaf,ne,same⟩ := msg
    let k := f.signature.fields.leafIndex
    let x := messageInput p k f.message f.signature.fields.randomizer
    let y := messageInput p k req.message s.fields.randomizer
    change Codeword.decode (output h x) = some d at dec
    change output h x = output h y at same
    have valid : Codeword.Valid (output h x) := by
      by_contra missing
      simp [Codeword.decode,missing] at dec
    have hx := msg_output c p u ends high k f.message f.signature.fields.randomizer
    have hy := msg_output c p u ends high k req.message s.fields.randomizer
    change output h x = _ at hx
    change output h y = _ at hy
    have vx := hx ▸ valid
    have vy : Codeword.Valid ((completed c y).extractLsb' 0 144) := (same.trans hy) ▸ valid
    refine ⟨unique,req,s,member,?_⟩
    rw [leaf]
    refine ⟨completed c y,stored_of_valid c y vy,(completed c y).extractLsb' 0 144,?_,x,ne,?_,
      completed c x,stored_of_valid c x vx,?_⟩
    · exact ite_eq_left vy
    · exact (header_input p k f.message f.signature.fields.randomizer).trans (header_input p k req.message s.fields.randomizer).symm
    · exact (ite_eq_left vx).trans (congrArg some (hx.symm.trans (same.trans hy)))

private abbrev observation := Option ((Forgery × Bool) × DisclosureState)
private def partnered (p : PublicParameter) (z : observation × HashSpec.QueryCache) : Prop :=
  ∃ f ok st, z.1 = some ((f,ok),st) ∧ SignedPartner p (st.log.map Rpm.SufCma.logEntry) z.2

/-- Probability of a signed partner on a surviving nonreused transcript, with
the hidden predecessors averaged independently of the other table coordinates. -/
noncomputable def signedPartnerPr (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) : ℝ≥0∞ :=
  Pr{let t ← ($ᵗ (Position → Digest)) >>= fun u ↦
    (u,·) <$> (simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅}[partnered p t.2]

/-- Average signed-partner probability over every independent table coordinate. -/
noncomputable def averageSignedPartner (a : HashAdversary) : ℝ :=
  𝔼 p : Digest, 𝔼 base : LeafIndex × Message → Digest, 𝔼 r : Chain → ChainRest,
    (signedPartnerPr p (chainEndpoints r) (chainHigh r) (fun k m ↦ base (k,m)) a).toReal

private theorem cleanWitnessPr_le_signed (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) (q : Nat)
    (budget : ∀ pk, QueryCostAtMost (a pk) (directFee pk.fields.parameter 0 1) q) :
    cleanWitnessPr p ends high bases a ≤ signedPartnerPr p ends high bases a + ((q+102 : Nat) : ℝ≥0∞)/2^144 := by
  let act := fun u ↦ (simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅
  let draw := ($ᵗ (Position → Digest)) >>= fun u ↦ (u,·) <$> act u
  let structural := fun t : (Position → Digest) × observation × HashSpec.QueryCache ↦
    ∃ f ok st, t.2.1 = some ((f,ok),st) ∧ StructuralEvent ((completed t.2.2).compose (installed p t.1 ends high))
      (derivations p t.1 bases) f
  let msg := fun t : (Position → Digest) × observation × HashSpec.QueryCache ↦ partnered p t.2
  have split : cleanWitnessPr p ends high bases a ≤ Pr{let t ← draw}[msg t ∨ structural t] := by
    apply prEvent_mono
    rintro ⟨u,obs,c⟩ w
    rcases obs with _ | ⟨⟨f,ok⟩,st⟩
    · contradiction
    · obtain ⟨uniq,hit⟩ := w
      rcases cleanWitness_cases p u ends high bases c _ f uniq hit with tree | pair
      · exact Or.inr ⟨f,ok,st,rfl,tree⟩
      · exact Or.inl ⟨f,ok,st,rfl,pair⟩
  refine split.trans ((prEvent_or_le draw msg structural).trans (add_le_add ?_ ?_))
  · exact le_rfl
  · apply prEvent_bind_le_of_forall_le
    intro u
    rw [prEvent_map]
    exact pr_observed_structural_le_weighted p u ends high bases a q budget

/-- After fixing the non-message budget, the only remaining numerical witness
is a partner of a selected signing input. -/
theorem averageCleanWitness_le_signed (a : HashAdversary) (q : Nat)
    (budget : ∀ pk, QueryCostAtMost (a pk) (directFee pk.fields.parameter 0 1) q) :
    averageCleanWitness a ≤ averageSignedPartner a + (q+102 : ℝ)/2^144 := by
  classical
  unfold averageCleanWitness averageSignedPartner
  let c : ℝ := (q+102 : ℝ)/2^144
  have addc {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
      (𝔼 i, f i) + c = 𝔼 i, (f i + c) := by rw [Finset.expect_add_distrib,Fintype.expect_const]
  rw [addc]
  apply Finset.expect_le_expect
  intro p _
  rw [addc]
  apply Finset.expect_le_expect
  intro b _
  rw [addc]
  apply Finset.expect_le_expect
  intro r _
  have h := cleanWitnessPr_le_signed p (chainEndpoints r) (chainHigh r) (fun k m ↦ b (k,m)) a q budget
  have finite : signedPartnerPr p (chainEndpoints r) (chainHigh r) (fun k m ↦ b (k,m)) a ≠ ∞ :=
    ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
  have units : ((q+102 : Nat) : ℝ≥0∞)/2^144 ≠ ∞ :=
    ENNReal.div_ne_top (by simp) (by norm_num)
  have realBound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite,units⟩) h
  rw [ENNReal.toReal_add finite units] at realBound
  have cast (n : Nat) : ((n : ℝ≥0∞)/2^144).toReal = (n : ℝ)/2^144 := by simp
  rw [cast] at realBound
  simpa only [c,Nat.cast_add,Nat.cast_ofNat] using realBound

end LeanXmss.DerivationTable
end
