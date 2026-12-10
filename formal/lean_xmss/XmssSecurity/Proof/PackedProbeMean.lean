module

public import XmssSecurity.Proof.PackedQueryPrice
import all XmssSecurity.Proof.PackedQueryPrice
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedAllocation
import all XmssSecurity.Proof.PackedOccupancy
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.DisclosureContact
import all XmssSecurity.Proof.HiddenProbes
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.VisibleChains
import all XmssSecurity.Proof.PackedReplay

/-! # Expected hidden-chain probes in the packed signing transcript -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleSpec OracleComp Common Common.SufCma LeanXmss.ProgrammedChains LeanXmss.VerifierWitness PackedSelection
open scoped ENNReal BigOperators
set_option backward.isDefEq.respectTransparency false

noncomputable def probeEval {α : Type} (u : Position → Digest) :
    OracleComp DisclosureSpec α → HashSpec.QueryCache → (α → HashSpec.QueryCache → ℝ≥0∞) → ℝ≥0∞
  | .pure v,c,pay => pay v c
  | .queryBind (.inl t) k,c,pay => mean ((HashSpec.romImpl t).run c) (fun z ↦ probeEval u (k z.1) z.2 pay)
  | .queryBind (.inr (.inl i)) k,c,pay => probeEval u (k (u i)) c pay
  | .queryBind (.inr (.inr _)) k,c,pay => 1/2^144 + probeEval u (k ()) c pay

private theorem probe_bind {α β : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (tail : α → OracleComp DisclosureSpec β) (c : HashSpec.QueryCache) (pay : β → HashSpec.QueryCache → ℝ≥0∞) :
    probeEval u (x >>= tail) c pay = probeEval u x c (fun v d ↦ probeEval u (tail v) d pay) := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure => rfl
  | query_bind t k ih =>
    rcases t with w | (i | j)
    · exact congrArg (mean _) (funext fun z ↦ ih z.1 z.2)
    · exact ih (u i) c
    · exact congrArg (_ + ·) (ih () c)

private theorem probe_step_bound {α : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (n : Nat) (cap : QueryCostAtMost x disclosureCost n) (c : HashSpec.QueryCache)
    (pay : α → HashSpec.QueryCache → ℝ≥0∞) :
    probeEval u x c pay ≤ (n:ℝ≥0∞)/2^144 +
      mean (backed (simulateQ (atTable u) x) c) (fun z ↦ pay z.1 z.2) := by
  induction x using OracleComp.inductionOn generalizing n c with
  | pure v =>
    simp only [simulateQ_pure,backed,StateT.run_pure,mean,tsum_prEvent_pure_mul]
    exact le_add_self
  | query_bind t k ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp cap
    rw [simulateQ_query_bind,mean_bind]
    change probeEval u (.queryBind t k) c pay ≤ (n:ℝ≥0∞)/2^144 +
      mean (backed (atTable u t) c) (fun z ↦ mean (backed (simulateQ (atTable u) (k z.1)) z.2) (fun v ↦ pay v.1 v.2))
    rcases t with w | (i | j)
    · rw [probeEval]
      change _ ≤ _ + mean (backed (liftM (OracleWorld.query w)) c) _
      simp only [backed,simulateQ_spec_query]
      rw [← mean_const_add]
      apply mean_le
      intro z
      exact ih z.1 n (tail z.1) z.2
    · rw [probeEval]
      simpa only [atTable,backed,simulateQ_pure,StateT.run_pure,mean,tsum_prEvent_pure_mul] using
        ih (u i) n (tail (u i)) c
    · change 1/2^144 + probeEval u (k ()) c pay ≤ _
      have h : 1 ≤ n := room
      have recur := ih () (n-1) (tail ()) c
      have total : (1:ℝ≥0∞)/2^144 + ((n-1 : Nat):ℝ≥0∞)/2^144 = (n:ℝ≥0∞)/2^144 := by
        rw [← ENNReal.add_div,← Nat.cast_one (R := ℝ≥0∞),← Nat.cast_add, Nat.add_sub_of_le h]
      have add := add_le_add (le_refl ((1:ℝ≥0∞)/2^144)) recur
      rw [← add_assoc,total] at add
      simpa only [atTable,backed,simulateQ_pure,StateT.run_pure,mean,tsum_prEvent_pure_mul] using add

private def probeNumber : List (Position ⊕ (Position × Digest)) → Nat
  | [] => 0
  | .inl _ :: xs => probeNumber xs
  | .inr _ :: xs => 1 + probeNumber xs

private theorem blind_le_number (xs : List (Position ⊕ (Position × Digest))) :
    blindProbeCount xs ≤ probeNumber xs := by
  classical
  induction xs with
  | nil => simp [blindProbeCount,guessesBefore,probeNumber]
  | cons b xs ih =>
    rcases b with j | ⟨j,v⟩
    · refine (Finset.sum_le_sum (s := Finset.univ) (f := fun i ↦ (guessesBefore i (.inl j :: xs)).length)
        (g := fun i ↦ (guessesBefore i xs).length) ?_).trans ih
      intro i _
      by_cases h : j = i <;> simp [guessesBefore,h]
    · change ∑ i, (guessesBefore i (.inr (j,v) :: xs)).length ≤ 1 + probeNumber xs
      have eq (i : Position) : (guessesBefore i (.inr (j,v) :: xs)).length =
          (if j=i then 1 else 0) + (guessesBefore i xs).length := by
        by_cases h : j=i <;> simp [guessesBefore,h,Nat.add_comm]
      simp only [eq,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      exact Nat.add_le_add_left ih 1

private theorem trace_number {α : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (c : HashSpec.QueryCache) :
    mean (maskedCommands u x c) (fun xs ↦ (probeNumber xs : ℝ≥0∞)/2^144) =
      probeEval u x c (fun _ _ ↦ 0) := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure v =>
    change mean (pure []) _ = 0
    rw [mean,tsum_prEvent_pure_mul]
    simp only [probeNumber,Nat.cast_zero,ENNReal.zero_div]
  | query_bind t k ih =>
    rcases t with w | (i | j)
    · change mean (((HashSpec.romImpl w).run c) >>= _) _ = mean _ _
      rw [mean,tsum_prEvent_bind_mul]
      exact tsum_congr fun z ↦ congrArg (_ * ·) (ih z.1 z.2)
    · change mean ((Sum.inl i :: ·) <$> _) _ = _
      rw [mean,tsum_prEvent_map_mul]
      exact ih (u i) c
    · change mean ((Sum.inr j :: ·) <$> _) _ = _
      rw [mean,tsum_prEvent_map_mul]
      change mean (maskedCommands u (k ()) c) (fun xs ↦ ((1+probeNumber xs : Nat):ℝ≥0∞)/2^144) = _
      simp only [Nat.cast_add,Nat.cast_one,ENNReal.add_div,mean_const_add,ih]
      rfl

private theorem expected_le_probe {α : Type} (x : OracleComp DisclosureSpec α) (c : HashSpec.QueryCache) :
    expectedProbeLoss x c ≤ mean ($ᵗ (Position → Digest)) (fun u ↦ probeEval u x c (fun _ _ ↦ 0)) := by
  unfold expectedProbeLoss
  dsimp only
  rw [div_eq_mul_inv,← ENNReal.tsum_mul_right]
  simp only [mul_assoc]
  rw [tsum_prEvent_bind_mul]
  apply tsum_le_tsum
  intro u
  apply mul_le_mul_right
  simp only [← div_eq_mul_inv]
  exact (mean_le (x := maskedCommands u x c) fun xs ↦ ENNReal.div_le_div
    (Nat.cast_le.mpr (blind_le_number xs)) le_rfl).trans_eq (trace_number u x c)

private theorem run_cells {α : Type} (u : Position → Digest) (x : OracleComp (CellAccess Position) α) :
    simulateQ (atTable u) (simulateQ forwardCell x) =
      pure (evalWithAnswerFn (fun t ↦ match t with | .inl i => u i | .inr _ => ()) x) := by
  induction x using OracleComp.inductionOn with
  | pure => rfl
  | query_bind t k ih =>
    rcases t with i | j
    · exact ih (u i)
    · exact ih ()

private theorem mask_safe (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (d : Depths) (x : HashInput) (safe : contactAt p u d x = false) :
    simulateQ (atTable u) (maskedHash p ends high d x) = hashAction p u ends high x := by
  unfold maskedHash
  rw [simulateQ_bind,run_cells,pure_bind,ordinary_atTable]
  apply congrArg (simulateQ _)
  refine (physicalProbe_reply p u ends high d x).trans (Eq.symm ?_)
  apply installed_eq_visible
  intro i hid ei
  simp [contactAt,ei,hid] at safe

noncomputable abbrev remaining {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp TranscriptCalls α) (st : DisclosureState) (c : HashSpec.QueryCache) :=
  probeEval u ((simulateQ (disclosureOracle p ends high ctx) x).run st) c (fun _ _ ↦ 0)

private theorem mean_le_const {β : Type} (step : ProbComp β) (f : β → ℝ≥0∞) (v : ℝ≥0∞)
    (cap : ∀ z, f z ≤ v) : mean step f ≤ v := by
  exact (mean_le (x := step) cap).trans_eq (by rw [mean,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul])

private theorem mean_pair {β : Type} (step : ProbComp β) (f g : β → ℝ≥0∞) (v : ℝ≥0∞)
    (le : ∀ z, f z + g z ≤ v) : mean step f + mean step g ≤ v := by
  rw [← show mean step (fun z ↦ f z+g z) = mean step f + mean step g by simp only [mean,mul_add,tsum_add]]
  exact mean_le_const _ _ _ le

end XmssSecurity.Bridge.PackedAccounting
end
