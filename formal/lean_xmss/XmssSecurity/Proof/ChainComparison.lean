module

public import XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.InstalledChainGame
import all XmssSecurity.Proof.PresampledChains
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.SigningDisclosure

/-!
# Comparing forgery outcomes across the first hidden chain read

The installed and masked games use the same key, signing log and verifier. Their
success probabilities differ by at most the probability of a hidden chain contact.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec
open Common Common.SufCma DerivationTable
open scoped ENNReal BigOperators

private abbrev Log := QueryLog (SigningRequest →ₒ Option Signature)

private theorem installed_erase {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (x : OracleComp (World + (SigningRequest →ₒ Option Signature)) α) (st : DisclosureState)
    (f : α → Log → OracleComp World Bool) :
    installedUntil p u ends high bases false x st (fun v s ↦ f v s.log) =
      ((simulateQ (openingOracle p u ends high bases) x).run >>= fun (v,log) ↦ f v (st.log ++ log)) := by
  induction x using OracleComp.inductionOn generalizing st with
  | pure v =>
    change f v st.log = f v (st.log ++ [])
    rw [List.append_nil]
  | query_bind t k ih =>
    let impl := openingOracle p u ends high bases
    have step : (simulateQ impl (liftM ((World + (SigningRequest →ₒ Option Signature)).query t) >>= k)).run =
        (impl t).run >>= fun z ↦ Prod.map id (z.2 ++ ·) <$> (simulateQ impl (k z.1)).run := by
      rw [simulateQ_query_bind,WriterT.run_bind']
      rfl
    rw [step,bind_assoc]
    simp only [bind_map_left,Prod.map,id]
    rcases t with (n | x) | req
    · exact congrArg (OracleComp.queryBind (.inl n)) (funext fun v ↦ ih v st)
    · let act := simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) (installed p u ends high x)
      have stepHash : (impl (.inl (.inr x))).run = (fun v ↦ (v,([] : Log))) <$> act := rfl
      rw [stepHash,bind_map_left]
      exact bind_congr fun v ↦ ih v st
    · let act := simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) (signFromOpenings p u ends bases req)
      have stepSign : (impl (.inr req)).run = (act >>= fun v ↦ pure (v,([⟨req,v⟩] : Log))) := by
        exact QueryImpl.run_withLogging_apply _ req
      rw [stepSign,bind_assoc]
      simp only [pure_bind]
      unfold act
      rw [← disclosureSign_reply p u ends bases req st.depths, bind_map_left]
      apply bind_congr
      rintro ⟨v,d⟩
      refine (ih v (DisclosureState.mk d (st.log ++ [⟨req,v⟩]))).trans ?_
      apply bind_congr
      rintro ⟨w,log⟩
      exact congrArg (f w) (List.append_assoc st.log [⟨req,v⟩] log)

private noncomputable def worldPr (c : HashSpec.QueryCache) (x : OracleComp World Bool) :=
  Pr{let b ← (simulateQ HashSpec.romImpl x).run' c}[b = true]

private theorem run_bind {α : Type} (c : HashSpec.QueryCache) (x : OracleComp World α)
    (f : α → OracleComp World Bool) :
    (simulateQ HashSpec.romImpl (x >>= f)).run' c =
      ((simulateQ HashSpec.romImpl x).run c >>= fun z ↦ (simulateQ HashSpec.romImpl (f z.1)).run' z.2) := by
  simp only [simulateQ_bind,StateT.run'_eq,StateT.run_bind,map_bind]

private theorem bind_mono {α : Type} (c : HashSpec.QueryCache) (x : OracleComp World α)
    (f g : α → OracleComp World Bool) (h : ∀ v c', worldPr c' (f v) ≤ worldPr c' (g v)) :
    worldPr c (x >>= f) ≤ worldPr c (x >>= g) := by
  simp only [worldPr,run_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun z ↦ h z.1 z.2

private theorem pr_true (c : HashSpec.QueryCache) : worldPr c (pure true) = 1 := by
  simp [worldPr, StateT.run'_eq]

private theorem pr_le_one (c : HashSpec.QueryCache) (x : OracleComp World Bool) : worldPr c x ≤ 1 :=
  prEvent_le_one _

attribute [local irreducible] worldPr

private theorem halt_ge {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (x : OracleComp (World + (SigningRequest →ₒ Option Signature)) α) (st : DisclosureState)
    (f : α → DisclosureState → OracleComp World Bool) (c : HashSpec.QueryCache) :
    worldPr c (installedUntil p u ends high bases false x st f) ≤
      worldPr c (installedFirst p u ends high bases x st f) := by
  induction x using OracleComp.inductionOn generalizing st c with
  | pure => exact le_rfl
  | query_bind t k ih =>
    rcases t with (n | x) | req
    · exact bind_mono c (liftM (World.query (.inl n)))
        (fun v ↦ installedUntil p u ends high bases false (k v) st f)
        (fun v ↦ installedFirst p u ends high bases (k v) st f) fun v c' ↦ ih v st c'
    · by_cases hit : contactAt p u st.depths x = true
      · change _ ≤ worldPr c (if contactAt p u st.depths x then pure true else _)
        rw [ite_eq_left hit]
        rw [pr_true]
        exact pr_le_one ..
      · change worldPr c (_ >>= _) ≤ worldPr c (if contactAt p u st.depths x then pure true else _)
        rw [ite_eq_right hit]
        exact bind_mono _ _ _ _ fun v c' ↦ ih v st c'
    · exact bind_mono _ (simulateQ (atTable u) (disclosureSign p ends bases req st.depths))
        (fun z ↦ installedUntil p u ends high bases false (k z.1) ⟨z.2,st.log ++ [⟨req,z.1⟩]⟩ f)
        (fun z ↦ installedFirst p u ends high bases (k z.1) ⟨z.2,st.log ++ [⟨req,z.1⟩]⟩ f)
        fun z c' ↦ ih z.1 _ c'

private theorem stop_le {α : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (f : α → OracleComp World Bool) (c : HashSpec.QueryCache) :
    worldPr c (stop u x f) ≤ worldPr c (stopOnMatch false u x f) +
      worldPr c (stop u x (fun _ ↦ pure false)) := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure => exact le_self_add
  | query_bind t k ih =>
    rcases t with t | (i | ⟨i,v⟩)
    · let act : OracleComp World (World.Range t) := liftM (World.query t)
      change worldPr c (act >>= fun v ↦ stop u (k v) f) ≤
        worldPr c (act >>= fun v ↦ stopOnMatch false u (k v) f) +
        worldPr c (act >>= fun v ↦ stop u (k v) (fun _ ↦ pure false))
      simp only [worldPr,run_bind]
      exact prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun z ↦ by simpa only [worldPr] using ih z.1 z.2
    · exact ih (u i) c
    · change worldPr c (if u i = v then pure true else _) ≤
        worldPr c (if u i = v then pure false else stopOnMatch false u (k ()) f) + worldPr c (if u i = v then pure true else _)
      split
      · exact le_add_self
      · exact ih () c

/-- For a fixed table, the original installed game's win probability is bounded
by the masked game's probability of a win without contact plus the probability of contact. -/
private theorem win_le_sum (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    worldPr ∅ (openingGame p u ends high bases a) ≤
      worldPr ∅ (stopOnMatch false u (disclosureGame p ends high bases a) pure) +
      worldPr ∅ (installedFirstContact p u ends high bases a) := by
  let win : (Forgery × Bool) → Log → OracleComp World Bool := fun res log ↦ pure
    (RandomPermutationModel.sufCmaScheme.winningCondition (log.map Rpm.SufCma.logEntry) res.1 && res.2)
  have cmp : worldPr ∅ (openingGame p u ends high bases a) ≤
      worldPr ∅ (stop u (disclosureGame p ends high bases a) pure) := by
    unfold openingGame disclosureGame stop
    rw [stop_bind, stop_zero _ _ (backingHash_zero _),ordinary_atTable]
    apply bind_mono
    intro root c
    let x := submitAndVerify a (PublicKeyFields.toPublicKey ⟨root,p⟩)
    rw [stop_bind]
    change worldPr c ((simulateQ (openingOracle p u ends high bases) x).run >>= fun z ↦ win z.1 z.2) ≤
      worldPr c (stopOnMatch true u ((simulateQ (disclosureOracle p ends high bases) x).run ⟨initialDepths,[]⟩)
        (fun z ↦ win z.1 z.2.log))
    rw [stop_run p u ends high bases x _ (fun res st ↦ win res st.log)]
    have h := halt_ge p u ends high bases x ⟨initialDepths,[]⟩ (fun res st ↦ win res st.log) c
    rw [installed_erase p u ends high bases x _ win] at h
    exact h
  refine cmp.trans ?_
  simpa only [stop_disclosureGame] using
    stop_le u (disclosureGame p ends high bases a) (pure : Bool → OracleComp World Bool) ∅

/-- A win without a matching blind probe in the masked forgery game, after drawing the hidden predecessors
independently of the fixed endpoints, high bits, public parameter and randomizer bases. -/
noncomputable def maskedCleanWin (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) : ℝ≥0∞ :=
  Pr{let b ← ($ᵗ (Position → Digest)) >>= fun u ↦
    (simulateQ HashSpec.romImpl (stopOnMatch false u (disclosureGame p ends high bases a) pure)).run' ∅}[b = true]

private theorem openingGame_le_of_contact (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) (loss : ℝ≥0∞)
    (bound : Pr{let u ← $ᵗ (Position → Digest)
                let b ← (simulateQ HashSpec.romImpl (installedFirstContact p u ends high bases a)).run' ∅}[b = true] ≤ loss) :
    Pr{let b ← ($ᵗ (Position → Digest)) >>= fun u ↦
      (simulateQ HashSpec.romImpl (openingGame p u ends high bases a)).run' ∅}[b = true] ≤
      maskedCleanWin p ends high bases a + loss := by
  refine le_trans (prEvent_bind_le_add_of_forall_le ($ᵗ (Position → Digest))
    (fun u ↦ (simulateQ HashSpec.romImpl (openingGame p u ends high bases a)).run' ∅)
    (fun u ↦ (simulateQ HashSpec.romImpl (stopOnMatch false u (disclosureGame p ends high bases a) pure)).run' ∅)
    (fun u ↦ (simulateQ HashSpec.romImpl (installedFirstContact p u ends high bases a)).run' ∅)
    (· = true) (· = true) (· = true) fun u ↦ by simpa only [worldPr] using win_le_sum p u ends high bases a) ?_
  refine add_le_add le_rfl ?_
  simpa only [← bind_pure_comp,bind_assoc] using bound

/-- The installed and masked games run the same bytes through verification. The
additive probability covers all hidden-predecessor contacts in the former game. -/
theorem openingGame_le_masked_clean (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) (q : Nat)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    Pr{let b ← ($ᵗ (Position → Digest)) >>= fun u ↦
      (simulateQ HashSpec.romImpl (openingGame p u ends high bases a)).run' ∅}[b = true] ≤
      maskedCleanWin p ends high bases a + ((q+69 : Nat) : ℝ≥0∞) / 2^144 :=
  openingGame_le_of_contact p ends high bases a _ (pr_installedFirstContact_le p ends high bases a q direct)

/-- The probability of a masked win without contact, averaged over the other independent chain and
derivation data. One shared hash cache services signing, verification and direct calls. -/
noncomputable def averageMaskedCleanWin (a : HashAdversary) : ℝ :=
  𝔼 p : Digest, 𝔼 base : LeafIndex × Message → Digest, 𝔼 r : Chain → ChainRest,
    (maskedCleanWin p (chainEndpoints r) (chainHigh r) (fun k m ↦ base (k,m)) a).toReal

/-- The ROM success probability in the conditional permutation reduction is at most
masked success without contact plus the cost of one guess per direct or verifier call. -/
theorem averageRomWin_le_masked_clean (a : HashAdversary) (q : Nat)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    averageRomWin a ≤ averageMaskedCleanWin a + (q+69 : ℝ) / 2^144 := by
  classical
  rw [averageRomWin_eq_installed, averageMaskedCleanWin]
  let c : ℝ := (q+69 : ℝ) / 2^144
  have addc {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
      (𝔼 i, f i) + c = 𝔼 i, (f i + c) := by rw [Finset.expect_add_distrib,Fintype.expect_const]
  rw [addc]
  apply Finset.expect_le_expect
  intro p _
  rw [addc]
  apply Finset.expect_le_expect
  intro base _
  rw [Finset.expect_comm,addc]
  apply Finset.expect_le_expect
  intro r _
  simp_rw [installedForgeryGame_eq_openings]
  rw [mean_success]
  have h := openingGame_le_masked_clean p (chainEndpoints r) (chainHigh r) (fun k m ↦ base (k,m)) a q direct
  have hm : maskedCleanWin p (chainEndpoints r) (chainHigh r) (fun k m ↦ base (k,m)) a ≠ ∞ :=
    ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
  have finiteUnits (n : Nat) : (n : ℝ≥0∞) / 2^144 ≠ ∞ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hf := finiteUnits (q+69)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hm,hf⟩) h
  rw [ENNReal.toReal_add hm hf] at hr
  have units (n : Nat) : ((n : ℝ≥0∞) / 2^144).toReal = (n : ℝ) / 2^144 := by simp
  rw [units] at hr
  simpa only [Nat.cast_add,Nat.cast_ofNat,c] using hr

/-- Expected blind-probe cost in the masked forgery game, capped at probability
one for each choice of public data and averaged over those choices. -/
noncomputable def averageProbeLoss (a : HashAdversary) : ℝ :=
  𝔼 p : Digest, 𝔼 base : LeafIndex × Message → Digest, 𝔼 r : Chain → ChainRest,
    (min 1 (expectedProbeLoss
      (disclosureGame p (chainEndpoints r) (chainHigh r) (fun k m ↦ base (k,m)) a) ∅)).toReal

/-- Retaining the expected number of blind probes lets the remaining witnesses
share the same adaptive caller's query budget. -/
theorem averageRomWin_le_masked_expected (a : HashAdversary) :
    averageRomWin a ≤ averageMaskedCleanWin a + averageProbeLoss a := by
  classical
  rw [averageRomWin_eq_installed, averageMaskedCleanWin, averageProbeLoss]
  simp_rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro p _
  apply Finset.expect_le_expect
  intro base _
  rw [Finset.expect_comm]
  apply Finset.expect_le_expect
  intro r _
  simp_rw [installedForgeryGame_eq_openings]
  rw [mean_success]
  let ends := chainEndpoints r
  let high := chainHigh r
  let bases := fun k m ↦ base (k,m)
  let loss := min 1 (expectedProbeLoss (disclosureGame p ends high bases a) ∅)
  have finite : loss ≠ ∞ := ((min_le_left ..).trans_lt ENNReal.one_lt_top).ne
  have hm : maskedCleanWin p ends high bases a ≠ ∞ :=
    ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
  have h := openingGame_le_of_contact p ends high bases a loss
    (le_min (prEvent_le_one _) (pr_installedFirstContact_le_expected ..))
  simpa only [ENNReal.toReal_add hm finite] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hm,finite⟩) h

end LeanXmss.ProgrammedChains
end
