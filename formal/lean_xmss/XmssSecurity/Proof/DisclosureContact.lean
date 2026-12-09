module

public import XmssSecurity.Proof.DisclosureGame

/-!
# Hidden contact in the masked ROM game

At a cell read one can sample the continuations for every possible reply independently.
Only the continuation selected by the actual hidden table is executed. Along that path
ordinary hash calls thread one cache, including calls made during signing.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec
open Common Common.SufCma DerivationTable
open scoped ENNReal

private theorem select_cont {A B : Type} {n : Nat} (f : Fin n → ProbComp A)
    (j : Fin n) (g : A → ProbComp B) :
    (sequenceFin f >>= fun t ↦ g (t j)) =ᵈ (f j >>= g) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      rw [sequenceFin_succ]
      simp only [bind_assoc, pure_bind, Fin.cases_zero]
      exact EvalDistEq.bind_right _ fun _ ↦ EvalDistEq.bind_const ..
    | succ j =>
      rw [sequenceFin_succ]
      simp only [bind_assoc, pure_bind, Fin.cases_succ]
      exact (EvalDistEq.bind_const ..).trans (ih _ j)

private theorem select_mem {A : Type} {n : Nat} (f : Fin n → ProbComp A) (j : Fin n)
    {s : Fin n → A} (hs : s ∈ support (sequenceFin f)) : s j ∈ support (f j) := by
  have h := select_cont f j (pure : A → ProbComp A)
  simp only [bind_pure_comp, bind_pure] at h
  rw [← support_eq_of_evalDistEq h]
  rw [support_map]
  exact ⟨s,hs,rfl⟩

/-- Sample the caller's backing randomness independently of the hidden table.
The continuation at each possible read reply starts with the current ROM cache. -/
noncomputable def sampleCaller {α : Type} :
    OracleComp DisclosureSpec α → HashSpec.QueryCache → ProbComp (OracleComp (CellAccess Position) α)
  | .pure x, _ => pure (.pure x)
  | .queryBind (.inl t) k, c => do
    let (v,c') ← (HashSpec.romImpl t).run c
    sampleCaller (k v) c'
  | .queryBind (.inr (.inl j)) k,c => do
    let branches ← sequenceFin fun v : Fin (2^144) ↦ sampleCaller (k (BitVec.ofFin v)) c
    return .queryBind (.inl j) fun v ↦ branches v.toFin
  | .queryBind (.inr (.inr j)) k,c => do
    let next ← sampleCaller (k ()) c
    return .queryBind (.inr j) fun _ ↦ next

private theorem sampled_cost {α : Type} (x : OracleComp DisclosureSpec α)
    (c : HashSpec.QueryCache) (Q : Nat) (cost : QueryCostAtMost x disclosureCost Q)
    (a : OracleComp (CellAccess Position) α) (ha : a ∈ support (sampleCaller x c)) : QueryCostAtMost a probeCost Q := by
  induction x using OracleComp.inductionOn generalizing c Q a with
  | pure b =>
    change a ∈ support (pure (.pure b) : ProbComp _) at ha
    simp_all [isWeightBound_pure]
  | query_bind t k ih =>
    obtain ⟨fee,tail⟩ := (isWeightBound_query_bind_iff ..).mp cost
    rcases t with t | (j | j)
    · change a ∈ support ((HashSpec.romImpl t).run c >>= fun z ↦ sampleCaller (k z.1) z.2) at ha
      rw [mem_support_bind_iff] at ha
      obtain ⟨⟨v,c'⟩,_,hv⟩ := ha
      exact ih v c' Q (tail v) a hv
    · change a ∈ support (sequenceFin _ >>= fun branches ↦ pure (.queryBind (.inl j) (fun v ↦ branches v.toFin))) at ha
      rw [mem_support_bind_iff] at ha
      obtain ⟨branches,hb,he⟩ := ha
      simp only [support_pure,Set.mem_singleton_iff] at he
      subst a
      apply (isWeightBound_query_bind_iff (spec := CellAccess Position) probeCost (.inl j) (fun v ↦ branches v.toFin) Q).2
      refine ⟨Nat.zero_le _,fun v ↦ ?_⟩
      exact ih v c Q (tail v) _ (select_mem _ v.toFin hb)
    · change a ∈ support (sampleCaller (k ()) c >>= fun next ↦ pure (.queryBind (.inr j) (fun _ ↦ next))) at ha
      rw [mem_support_bind_iff] at ha
      obtain ⟨next,hn,he⟩ := ha
      simp only [support_pure,Set.mem_singleton_iff] at he
      subst a
      exact (isWeightBound_query_bind_iff (spec := CellAccess Position) probeCost (.inr j) (fun _ ↦ next) Q).2 ⟨fee,fun _ ↦ ih () c _ (tail ()) _ hn⟩

/-- Chronological transcript under the ordinary lazy ROM and a fixed hidden table. -/
noncomputable def maskedCommands {α : Type} (u : Position → Digest) :
    OracleComp DisclosureSpec α → HashSpec.QueryCache → ProbComp (List (Position ⊕ (Position × Digest)))
  | .pure _,_ => pure []
  | .queryBind (.inl t) k,c => (HashSpec.romImpl t).run c >>= fun z ↦ maskedCommands u (k z.1) z.2
  | .queryBind (.inr (.inl j)) k,c => (.inl j :: ·) <$> maskedCommands u (k (u j)) c
  | .queryBind (.inr (.inr j)) k,c => (.inr j :: ·) <$> maskedCommands u (k ()) c

/-- Sampling the caller first preserves the law of the complete cell transcript for
every fixed hidden table, including repeated accesses to the shared hash cache. -/
theorem sampled_commands {α : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (c : HashSpec.QueryCache) :
    (cellCommands u <$> sampleCaller x c) =ᵈ maskedCommands u x c := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure b =>
    change (cellCommands u <$> pure (.pure b)) =ᵈ pure []
    rw [map_pure]
    exact EvalDistEq.refl _
  | query_bind t k ih =>
    rcases t with t | (j | j)
    · change (cellCommands u <$> ((HashSpec.romImpl t).run c >>= _)) =ᵈ ((HashSpec.romImpl t).run c >>= _)
      rw [map_bind]
      exact EvalDistEq.bind_right _ fun z ↦ ih z.1 z.2
    · let f (v : Fin (2^144)) := sampleCaller (k (BitVec.ofFin v)) c
      change (cellCommands u <$> (sequenceFin f >>= _)) =ᵈ ((.inl j :: ·) <$> maskedCommands u (k (u j)) c)
      rw [map_bind]
      simp only [map_pure]
      change (sequenceFin f >>= fun t ↦ pure (.inl j :: cellCommands u (t (u j).toFin))) =ᵈ _
      refine (select_cont f (u j).toFin (fun t ↦ (pure (.inl j :: cellCommands u t) : ProbComp (List (Position ⊕ (Position × Digest)))))).trans ?_
      rw [bind_pure_comp]
      simpa only [Functor.map_map, Function.comp_def] using (ih (u j) c).map (.inl j :: ·)
    · change (cellCommands u <$> (sampleCaller (k ()) c >>= _)) =ᵈ ((.inr j :: ·) <$> maskedCommands u (k ()) c)
      rw [map_bind]
      simp only [map_pure]
      change (sampleCaller (k ()) c >>= fun t ↦ pure (.inr j :: cellCommands u t)) =ᵈ _
      rw [bind_pure_comp]
      simpa only [Functor.map_map, Function.comp_def] using (ih () c).map (.inr j :: ·)

/-- The blind-probe charge on an actual masked transcript. Hash replies, signer
disclosures and private coins all participate in the expectation. -/
noncomputable def expectedProbeLoss {α : Type} (x : OracleComp DisclosureSpec α)
    (c : HashSpec.QueryCache) : ℝ≥0∞ :=
  let traces := ($ᵗ (Position → Digest)) >>= fun u ↦ maskedCommands u x c
  (∑' qs, Pr{let z ← traces}[z = qs] * (blindProbeCount qs : ℝ≥0∞)) / 2^144

/-- Averaging the pre-disclosure probes on their actual paths bounds hidden
contact without spending a full chain unit on each non-chain query. -/
theorem pr_contact_le_expectedProbeLoss {α : Type} (x : OracleComp DisclosureSpec α)
    (c : HashSpec.QueryCache) :
    Pr{let u ← $ᵗ (Position → Digest); let qs ← maskedCommands u x c}[
      ∃ i, u i ∈ guessesBefore i qs] ≤ expectedProbeLoss x c := by
  let tables := $ᵗ (Position → Digest)
  let callers := sampleCaller x c
  let traces := callers >>= fun a ↦ (fun u ↦ cellCommands u a) <$> tables
  have event := prEvent_bind_congr_of_forall tables (fun u ↦ maskedCommands u x c)
    (fun _ ↦ callers) (fun u qs ↦ ∃ i, u i ∈ guessesBefore i qs)
    (fun u a ↦ HiddenContact a u) (fun u ↦ by
      rw [← (sampled_commands u x c).prEvent_eq (fun qs ↦ ∃ i, u i ∈ guessesBefore i qs)]
      simp only [prEvent_map, ← hiddenContact_iff_commands, callers])
  have mass (qs) : Pr{let z ← tables >>= fun u ↦ maskedCommands u x c}[z = qs] =
      Pr{let z ← traces}[z = qs] := by
    simpa only [traces,map_bind,Functor.map_map,Function.comp_def] using (prEvent_bind_congr_of_forall tables (fun u ↦ maskedCommands u x c) (fun _ ↦ callers)
      (fun _ z ↦ z = qs) (fun u a ↦ cellCommands u a = qs)
      (fun u ↦ by simpa only [prEvent_map] using ((sampled_commands u x c).prEvent_eq (· = qs)).symm)).trans
      (prEvent_bind_map_swap tables callers _)
  change _ ≤ (∑' qs, Pr{let z ← tables >>= fun u ↦ maskedCommands u x c}[z = qs] * _) / _
  simp_rw [mass]
  rw [event,prEvent_bind_map_swap]
  change prEvent (callers >>= _) ≤ _
  rw [prEvent_bind_eq_tsum_prEvent,tsum_prEvent_bind_mul]
  simp only [tsum_prEvent_map_mul,div_eq_mul_inv,← ENNReal.tsum_mul_right,mul_assoc]
  apply tsum_le_tsum
  intro a
  apply mul_le_mul_right
  simpa only [tables,div_eq_mul_inv,← ENNReal.tsum_mul_right,mul_assoc] using pr_hidden_contact_le_expected a

/-- The probability of guessing a cell before its first read in the sequential
masked game, with arbitrary endpoint, tail and randomizer data fixed independently
of the hidden table. The event includes the final verifier's physical accesses. -/
theorem pr_disclosureGame_contact_le (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) (q : Nat)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    Pr{let u ← $ᵗ (Position → Digest); let cmds ← maskedCommands u (disclosureGame p ends high bases a) ∅}[
      ∃ i, u i ∈ guessesBefore i cmds] ≤ ((q+69 : Nat) : ℝ≥0∞) / 2^144 := by
  let x := disclosureGame p ends high bases a
  let callers := sampleCaller x ∅
  have eq := prEvent_bind_congr_of_forall ($ᵗ (Position → Digest)) (fun u ↦ maskedCommands u x ∅)
    (fun _ ↦ callers) (fun u cmds ↦ ∃ i, u i ∈ guessesBefore i cmds)
    (fun u a ↦ HiddenContact a u) (fun u ↦ by
      rw [← (sampled_commands u x ∅).prEvent_eq (fun cmds ↦ ∃ i, u i ∈ guessesBefore i cmds)]
      simp only [prEvent_map, ← hiddenContact_iff_commands, callers])
  refine eq.le.trans ?_
  rw [prEvent_bind_map_swap]
  have h := pr_hidden_contact_le_of_sampled_caller callers (q+69)
    (sampled_cost x ∅ _ (disclosureGame_cost p ends high bases a q direct))
  simpa only [map_bind, Functor.map_map, Function.comp_def] using h

end LeanXmss.ProgrammedChains
end
