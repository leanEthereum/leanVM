module

public import XmssSecurity.Proof.TranscriptBound
import all XmssSecurity.Proof.TranscriptRisk
import all XmssSecurity.Proof.TranscriptOccupancy
import all XmssSecurity.Proof.TranscriptAllocation
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.DisclosureContact
import all XmssSecurity.Proof.HiddenProbes
import all XmssSecurity.Proof.HashVerifierCost
import all XmssSecurity.Proof.VerifiedQueries
import all XmssSecurity.SigningRequests
import XmssSecurity.Proof.KeygenWork
import all XmssSecurity.Proof.TableHashGame
import all XmssSecurity.Proof.TranscriptBound
import all XmssSecurity.Proof.TableSelection
import all XmssSecurity.Proof.CleanReplay
import all XmssSecurity.Proof.ChainComparison
import all XmssSecurity.Proof.VisibleChains
import all XmssSecurity.Proof.FirstChainContact

/-!
# Expected probe cost on the shared signing transcript

Blind guesses and cache charges are measured against the same adaptive caller.
A query can spend its two digest units only at its own physical address.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation OracleSpec OracleComp Common Common.SufCma
open DerivationTable VerifierWitness Verification
open scoped ENNReal BigOperators

private noncomputable def probeEval {α : Type} (u : Position → Digest) :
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
      change _ ≤ _ + mean (backed (liftM (World.query w)) c) _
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

private noncomputable abbrev remaining {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (x : OracleComp TranscriptCalls α) (st : DisclosureState) (c : HashSpec.QueryCache) :=
  probeEval u ((simulateQ (disclosureOracle p ends high bases) x).run st) c (fun _ _ ↦ 0)

private theorem mean_pair {β : Type} (step : ProbComp β) (f g : β → ℝ≥0∞) (v : ℝ≥0∞)
    (le : ∀ z, f z + g z ≤ v) : mean step f + mean step g ≤ v := by
  rw [← show mean step (fun z ↦ f z+g z) = mean step f + mean step g by simp only [mean,mul_add,tsum_add]]
  exact mean_le_const _ _ _ le

private noncomputable def jointFee (p : PublicParameter) (x : HashInput) :=
  min 2 (Verification.verifierFee p 2 1 x + chainFee p x)

private noncomputable def jointCalls (p : PublicParameter) : TranscriptCalls.Domain → Nat
  | .inl (.inr x) => jointFee p x
  | _ => 0

private theorem joint_charge (p : PublicParameter) (honest : StructuralSite → HashInput)
    (log : SigningLog) (y : HashInput) :
    rawPrice p honest log y + chainFee p y ≤ jointFee p y :=
  le_min (raw_hidden_le ..) (Nat.add_le_add_right (raw_le_verifierFee ..) _)

private theorem probe_map {α β : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (f : α → β) (c : HashSpec.QueryCache) (pay : β → HashSpec.QueryCache → ℝ≥0∞) :
    probeEval u (f <$> x) c pay = probeEval u x c (fun v d ↦ pay (f v) d) := by
  rw [← bind_pure_comp,probe_bind]
  rfl

private theorem debit {a b n : Nat} (h : a+b ≤ n) :
    (a:ℝ≥0∞)/2^144 + (b:ℝ≥0∞)/2^144 ≤ (n:ℝ≥0∞)/2^144 := by
  rw [← ENNReal.add_div,← Nat.cast_add]
  exact ENNReal.div_le_div (Nat.cast_le.mpr h) le_rfl

attribute [local irreducible] disclosureSign installed rawPrice

private theorem joint_spent {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (honest : StructuralSite → HashInput)
    (x : OracleComp TranscriptCalls α) (n : Nat) (bound : QueryCostAtMost x (jointCalls p) n)
    (st : DisclosureState) (c : HashSpec.QueryCache) :
    directSpent p u ends high bases (fun log y ↦ (rawPrice p honest log y : ℝ≥0∞)/2^144) x st c +
      remaining p u ends high bases x st c ≤ (n:ℝ≥0∞)/2^144 := by
  induction x using OracleComp.inductionOn generalizing n st c with
  | pure a =>
    change (0:ℝ≥0∞)+0 ≤ _
    simp
  | query_bind t k ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp bound
    change directSpent _ _ _ _ _ _ (.queryBind t k) st c + remaining p u ends high bases (liftM (TranscriptCalls.query t) >>= k) st c ≤ _
    unfold remaining
    rw [simulateQ_query_bind,StateT.run_bind,probe_bind]
    rcases t with (coin | y) | r
    · rw [directSpent]
      change _ + probeEval u ((fun v ↦ (v,st)) <$> (liftM (DisclosureSpec.query (.inl (.inl coin))))) c _ ≤ _
      erw [probe_map]
      exact mean_pair _ _ _ _ (fun z ↦ ih z.1 n (tail z.1) st z.2)
    · rw [directSpent]
      change _ + probeEval u ((fun v ↦ (v,st)) <$> maskedHash p ends high st.depths y) c _ ≤ _
      erw [probe_map]
      let action := maskedHash p ends high st.depths y
      have step : QueryCostAtMost action disclosureCost (chainFee p y) := by
        cases dec : decodeProbe p y with
        | some pair => simpa [chainFee,dec,action] using maskedHash_cost p ends high st.depths y
        | none =>
          unfold action maskedHash physicalProbe
          simp only [dec,simulateQ_pure,pure_bind]
          simpa only [chainFee,dec,Option.isSome_none,Bool.false_eq_true,ite_false] using
            backingHash_zero (oracleHashWithHash y)
      let price := rawPrice p honest (entries st) y
      let left := n-jointFee p y
      have cap : price + chainFee p y + left ≤ n := by
        have all := joint_charge p honest (entries st) y
        change jointFee p y ≤ n at room
        dsimp [price,left]; omega
      have budgets (v : HashOutput) := ih v left (tail v) st
      let next := fun v d ↦ remaining p u ends high bases (k v) st d
      apply (add_le_add le_rfl (probe_step_bound u action _ step c next)).trans
      split
      · rw [zero_add]
        have cheap (z : HashOutput × HashSpec.QueryCache) : next z.1 z.2 ≤ (left:ℝ≥0∞)/2^144 :=
          le_add_self.trans (budgets z.1 z.2)
        exact (add_le_add le_rfl (mean_le_const _ _ _ cheap)).trans (debit (by omega))
      · rename_i safe
        rw [show simulateQ (atTable u) action = hashAction p u ends high y from mask_safe _ _ _ _ _ _ (Bool.eq_false_iff.mpr safe)]
        rw [add_add_add_comm]
        apply (add_le_add le_rfl (mean_pair (backed (hashAction p u ends high y) c) _ _ _ (fun z ↦ budgets z.1 z.2))).trans
        rw [← ENNReal.add_div,← Nat.cast_add]
        exact debit cap
    · rw [directSpent]
      change _ + probeEval u ((fun z : Option Signature × Depths ↦ (z.1,DisclosureState.mk z.2 (st.log ++ [⟨r,z.1⟩]))) <$> disclosureSign p ends bases r st.depths) c _ ≤ _
      erw [probe_map]
      apply (add_le_add le_rfl (probe_step_bound u _ 0 (disclosureSign_zero ..) c _)).trans
      rw [Nat.cast_zero,ENNReal.zero_div,zero_add]
      exact mean_pair _ _ _ _ (fun z ↦ ih z.1.1 n (tail z.1.1) _ z.2)


private theorem joint_verified (a : HashAdversary) (pk : PublicKey) (q : Nat)
    (direct : QueryCostAtMost (a pk) advHashCalls q) :
    QueryCostAtMost (submitAndVerify a pk) (jointCalls pk.fields.parameter) (2*q+173) := by
  let p := pk.fields.parameter
  have twice {α : Type} (x : OracleComp TranscriptCalls α) (m : Nat) (h : QueryCostAtMost x advHashCalls m) :
      QueryCostAtMost x (jointCalls p) (2*m) := by
    induction x using OracleComp.inductionOn generalizing m with
    | pure => exact isWeightBound_pure ..
    | query_bind t k ih =>
      obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp h
      have maxFee : jointCalls p t ≤ 2 * advHashCalls (Req := SigningRequest) t := by
        rcases t with (coin | x) | r
        · exact le_rfl
        · exact min_le_left ..
        · exact le_rfl
      apply (isWeightBound_query_bind_iff ..).mpr
      exact ⟨by omega,fun z ↦ (ih z _ (tail z)).mono (by omega)⟩
  apply (twice _ _ direct).bind
  intro f
  rw [bind_pure_comp]
  apply isWeightBound_map
  apply isWeightBound_simulateQ forwardHash (jointFee p)
  · exact fun t ↦ isWeightBound_query (jointCalls p) (.inl (.inr t))
  · apply verifyWithHash_prices _ 2 2 1 1
    intro d xs
    apply (min_le_right ..).trans
    rw [fee_at_domain]
    have h := chainFee_domain p d xs
    dsimp only [p] at *
    cases d <;> simp only [domainFee,domainPrice] at * <;> omega

private noncomputable abbrev fixedProbe (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :=
  probeEval u (disclosureGame p ends high bases a) ∅ (fun _ _ ↦ 0)

private theorem probe_setup (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    fixedProbe p u ends high bases a ≤ mean (setupDraw p ends) fun z ↦ remaining p u ends high bases
      (submitAndVerify a (PublicKeyFields.toPublicKey ⟨z.1,p⟩)) ⟨initialDepths,[]⟩ z.2 := by
  unfold fixedProbe disclosureGame
  rw [probe_bind]
  apply (probe_step_bound u _ 0 (backingHash_zero _) ∅ _).trans
  rw [Nat.cast_zero,ENNReal.zero_div,zero_add,ordinary_atTable]
  apply mean_le
  rintro ⟨root,c⟩
  rw [probe_bind]
  exact le_rfl

private theorem setup_joint (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (b : LeafIndex → Message → Randomizer) (a : HashAdversary)
    (q : Nat) (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    (setupDirect p u ends high b a + (2/2^144) * ∑ k, setupSpent p u ends high b a (beforePrice p k)) +
      fixedProbe p u ends high b a ≤ ((2*q+173 : Nat):ℝ≥0∞)/2^144 := by
  apply (add_le_add le_rfl (probe_setup ..)).trans
  unfold setupDirect setupSpent
  rw [← combine_mean]
  apply mean_pair
  rintro ⟨root,c⟩
  let pk := PublicKeyFields.toPublicKey ⟨root,p⟩
  let h := honestInput ((completed c).compose (installed p u ends high)) (derivations p u b)
  rw [← direct_combine p u ends high b h (submitAndVerify a pk) ⟨initialDepths,[]⟩ c]
  apply joint_spent
  have same : pk.fields.parameter = p := congrArg PublicKeyFields.parameter (PublicKeyFields.toPublicKey_fields _)
  exact same ▸ joint_verified a pk q (direct pk)

private theorem uniform_add {I : Type} [Fintype I] (f g : I → ℝ≥0∞) :
    uniformMean (fun t ↦ f t + g t) = uniformMean f + uniformMean g := by
  unfold uniformMean
  rw [Finset.sum_add_distrib,ENNReal.add_div]

private theorem setup_shared (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (a : HashAdversary) (q : Nat) (small : q+103 ≤ 2^143)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    uniformMean (fun t : BaseTable ↦ let b := fun j m ↦ t (j,m)
      setupRisk p u ends high b a + fixedProbe p u ends high b a) ≤ ((2*q+173 : Nat):ℝ≥0∞)/2^144 := by
  dsimp only
  rw [uniform_add]
  apply (add_le_add (setupRisk_le_spending p u ends high a q small direct) le_rfl).trans
  rw [← uniform_add]
  exact uniformMean_le _ _ fun _ ↦ setup_joint p u ends high _ a q direct


private theorem base_joint (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (a : HashAdversary) (q : Nat) (small : q+103 ≤ 2^143) (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    (𝔼 t : BaseTable, let b := fun j m ↦ t (j,m)
      (cleanWitnessPr p ends high b a).toReal +
      (min 1 (expectedProbeLoss (disclosureGame p ends high b a) ∅)).toReal) ≤ ((2*q+173 : Nat):ℝ)/2^144 := by
  let cost (t : BaseTable) := let b := fun j m ↦ t (j,m)
    cleanWitnessPr p ends high b a + min 1 (expectedProbeLoss (disclosureGame p ends high b a) ∅)
  let draw := $ᵗ (Position → Digest)
  let g (t : BaseTable) (u : Position → Digest) := let b := fun j m ↦ t (j,m)
    setupRisk p u ends high b a + fixedProbe p u ends high b a
  have each (t : BaseTable) : cost t ≤ mean draw (g t) := by
    let b := fun j m ↦ t (j,m)
    have h := add_le_add (cleanWitnessPr_le_jointRisk p ends high b a)
      ((min_le_right 1 _).trans (expected_le_probe (disclosureGame p ends high b a) ∅))
    apply h.trans_eq
    change mean draw (fun u ↦ setupRisk p u ends high b a) + mean draw (fun u ↦ fixedProbe p u ends high b a) = _
    simp only [g,mean,mul_add,tsum_add,b]
  have budget : uniformMean cost ≤ ((2*q+173 : Nat):ℝ≥0∞)/2^144 := by
    apply (uniform_mono each).trans
    rw [exchange]
    exact mean_le_const _ _ _ fun u ↦ setup_shared p u ends high a q small direct
  have finite₁ (b : LeafIndex → Message → Randomizer) : cleanWitnessPr p ends high b a ≠ ⊤ :=
    ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
  have finite₂ (v : ℝ≥0∞) : min 1 v ≠ ⊤ := ((min_le_left ..).trans_lt ENNReal.one_lt_top).ne
  rw [uniformMean_real cost (fun t ↦ ENNReal.add_ne_top.mpr ⟨finite₁ _,finite₂ _⟩)] at budget
  have pos : 0 ≤ 𝔼 t, (cost t).toReal := Finset.expect_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have realBudget := ENNReal.toReal_mono (by finiteness) budget
  rw [ENNReal.toReal_ofReal pos] at realBudget
  simpa only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_ofNat,cost,ENNReal.toReal_add (finite₁ _) (finite₂ _)] using realBudget

/-- On the same adaptive transcript, all signed-digest, structural and concealed-chain charges
together cost at most two digest units per direct hash and 173 units for verification. -/
theorem rom_estimate_joint (q : Nat) (small : q+103 ≤ 2^143) :
    RomEstimate q ((2*(q:ℝ)+173)/2^144) := by
  intro a hd _
  apply (averageRomWin_le_masked_expected a).trans
  apply (add_le_add (averageMaskedCleanWin_le_cleanWitness a) le_rfl).trans
  unfold averageCleanWitness averageProbeLoss
  simp_rw [← Finset.expect_add_distrib]
  apply expect_le_const
  intro p
  rw [Finset.expect_comm]
  apply expect_le_const
  intro r
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using base_joint p (chainEndpoints r) (chainHigh r) a q small hd

/-- The actual byte-level permutation game with unlimited signing requests. The
two seed hybrids contribute the separate direct-query term. -/
theorem forgery_probability_le_joint_precise (q : Nat) (a : MasterSeed.Adversary)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      (2*(q:Rat)+173)/2^144 + 1/2^181 + q/2^254 := by
  by_cases small : q+103 ≤ 2^143
  · obtain ⟨b, hd, hr, win⟩ := RequestLimit.exists_capped a q direct
    let v : Rat := (2*(q : Rat)+173)/2^144
    have transferred := forgery_probability_le_rom_estimate_precise b q v hd hr (by omega) (by
      dsimp [v]
      push_cast
      exact rom_estimate_joint q small (hashAdversary b)
        (fun pk ↦ (hashAdversary_cost b q lifetime hd hr pk).1)
        (fun pk ↦ (hashAdversary_cost b q lifetime hd hr pk).2))
    exact win.trans transferred
  · apply (Rpm.PermutationProgramming.prob_le_one _ _).trans
    have hi : (2:Rat)^143 ≤ (q : Rat)+103 := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge small)
    norm_num at hi ⊢
    linarith only [hi]

/-- In integer digest units the fixed charge is at most 175. -/
theorem forgery_probability_le_joint (q : Nat) (a : MasterSeed.Adversary)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      (2*(q:Rat)+175)/2^144 + q/2^254 := by
  apply (forgery_probability_le_joint_precise q a direct).trans
  ring_nf
  norm_num

/-- Integer-slack form of the direct-query bound with unrestricted signing. -/
theorem forgery_probability_le_143 (q : Nat) (a : MasterSeed.Adversary)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      ((q:Rat)+87)/2^143 + q/2^254 := by
  exact (forgery_probability_le_joint_precise q a direct).trans (by ring_nf; norm_num)


private theorem averageRomWin_le_one (a : HashAdversary) : averageRomWin a ≤ 1 := by
  unfold averageRomWin
  rw [← Fintype.expect_eq_sum_div_card]
  apply expect_le_const
  intro d
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (prEvent_le_one _)).trans_eq ENNReal.toReal_one

/-- Every adaptive table-independent adversary satisfies the linear ROM estimate,
including budgets at which the stated bound is at least one. -/
theorem romBound_143 (q : Nat) : RomBound q 103 := by
  intro a hd hr
  by_cases small : q+103 ≤ 2^143
  · exact (rom_estimate_joint q small a hd hr).trans (by push_cast; ring_nf; norm_num)
  · apply (averageRomWin_le_one a).trans
    apply (one_le_div (by positivity)).mpr
    exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge small))

/-- Charging key generation along with direct permutation queries gives one
unit of size `2^-143` per budgeted call, even with unrestricted signing. -/
theorem forgery_probability_le_143_with_keygen (q setup : Nat) (a : MasterSeed.Adversary)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (generated : ∀ sk, (KeyGenerationAndSigning.keygen Rpm.queryPermutation sk).QueryCostAtMost
      Rpm.permutationCallCost setup) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      ((q:Rat)+setup)/2^143 := by
  by_cases small : q < 2^143
  · have h := forgery_probability_le_143 q a direct
    have lo : (8589934591:Rat) ≤ setup := by
      let sk : SecretKey := ⟨Vector.replicate 32 0⟩
      exact_mod_cast (show 8589934591 ≤ setup from KeyGenerationAndSigning.keygen_permutation_budget_ge sk setup (generated sk))
    have hi : (q:Rat) ≤ 2^143 := by exact_mod_cast small.le
    apply h.trans
    norm_num1 at hi ⊢
    linarith only [lo,hi]
  · apply (Rpm.PermutationProgramming.prob_le_one _ _).trans
    apply (one_le_div (by positivity)).mpr
    have hi : (2:Rat)^143 ≤ q := by exact_mod_cast Nat.le_of_not_gt small
    linarith only [hi,Nat.cast_nonneg (α := Rat) setup]

/-- With only direct calls counted, the additive verification work gives
136 bits in the per-query convention for budgets of at least one. -/
theorem forgery_probability_le_direct_136 (q : Nat) (positive : 1 ≤ q) (a : MasterSeed.Adversary)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      (q:Rat)/2^136 := by
  apply (forgery_probability_le_joint q a direct).trans
  have lo : (1:Rat) ≤ q := by exact_mod_cast positive
  norm_num
  linarith only [lo]


end LeanXmss.ProgrammedChains
end
