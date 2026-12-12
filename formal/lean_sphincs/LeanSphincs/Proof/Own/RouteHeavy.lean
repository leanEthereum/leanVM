module

public import LeanSphincs.Proof.LargeBudget.HeavyRoute
public import LeanSphincs.Proof.Own.Heavy
public import LeanSphincs.Proof.Own.Saturation
public import LeanSphincs.Proof.Own.Verify
public import LeanSphincs.Proof.Own.Adversary

@[expose] public section

/-! The large-budget route with the weighted baseline and one heavy message, at the adversary's own count. The
level `x` is the number of paid hash queries: those of the adversary and of the final verification. The coin
only pays the rate of a live message with at most half of the level in cached digests, so the fair-rate
hypothesis is needed at `x / 2` cached digests; the interpreter budget `Q` is arbitrary. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal leanSphincs.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

section RestH

variable (parameter : PublicParameter) (data : PublicData) (wbar : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The rest of the game after key generation, with one heavy message: the level `total` is at least the `a`
hash queries of `M` plus the `nv` of the verification, the interpreter budget `Q` is arbitrary. -/
theorem rest_boundH (hcompat : Compatible tg model) (htrunc : UniformTruncation (R := HashOutput) tg)
    (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hclean : ∀ p call, initial (pblk parameter data p call) = none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hsearch : ∀ index lay, Keeps tg initial model (layerCostSearch parameter data index lay))
    (total : ℕ) (htotal : 2 * (total : ℝ) + 2 ≤ spaceReal) (Lmax : ℕ)
    (hfair : FairS wbar (total / 2) Lmax)
    (nv : ℕ) (hverify : ∀ forgery : SignedMessage,
      HashBound (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message forgery.signature) nv)
    (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (hnr : NoRepeat M []) (a : ℕ)
    (hown : OwnBound M a) (ha : a + nv ≤ total) (Q : ℕ) (known : Knowledge Coordinate) :
    Pr{let r ←
        interp tg initial model (advProg parameter data M []) Q (DebtState.start initial known) >>= fun result =>
          (fun table => (table, result)) <$> completion result.2.known}[Hit tg initial r.1 r.2.2 ∨ CoverOf parameter data r.2] ≤
      (1 - budget 0 total) + (total * (hValueH parameter data total wbar (baselineW total)
        (DebtState.start initial known) [] [] 0 signatureLimit total + failMass Fail) + signatureLimit * failMass Fail) +
        lam Lmax 0 total := by
  set start := DebtState.start initial known (D := HashInput) (R := HashOutput) (ι := Coordinate) with hstart
  set b0 := baselineW total with hb0def
  have hb0 : b0 ≠ ⊤ := baselineW_ne_top total
  have htotal1 : (total : ℝ) + 1 < spaceReal := by
    have : (0 : ℝ) ≤ total := Nat.cast_nonneg _
    linarith
  have htotal2 : (total : ℝ) ≤ spaceReal := by
    have : (0 : ℝ) ≤ total := Nat.cast_nonneg _
    linarith
  have hge : ∀ (z : ℕ) (s : State) (p : Pair) (call : DigestCall),
      weight tg initial s ≤ weightRate tg initial z s (pblk parameter data p call) := by
    intro z s p call
    unfold weightRate
    rw [ite_eq_left (hdigest p call)]
  have hgood := goodHW_advProg parameter data total wbar b0 Fail Lmax tg initial model hparse hkind hfail hfair
    le_rfl (weightRate tg initial) (rateInv_weightRate tg initial) hge nv hverify M [] a total hnr hown ha
    Q start [] [] 0 [] (start_prepared initial known)
    (start_pinv parameter data initial hclean known) (start_minv parameter data initial hclean known)
    (fun _ _ _ h => by cases h) ((start_total parameter data initial hclean known total).own [])
  have hw1 : weight tg initial start = 1 := weight_start tg initial known
  rw [hw1, one_mul] at hgood
  set W := payAdv tg initial model (weightRate tg initial) parameter data
    (fun forgery : SignedMessage => Concrete.verify (⟨data.root, parameter⟩ : PublicKey)
      forgery.message forgery.signature) M total Q start with hW
  have hsat : budget 0 total + b0 * W ≤
      ∑' out, Pr{let x ← interp tg initial model (advProg parameter data M []) Q start}[x = out] *
        weight tg initial out.2 :=
    saturationOwn_start tg initial model total b0 hcompat htrunc htotal1 (baselineW_payment total htotal2)
      parameter data nv hverify
      (fun m => calm_signCostSource tg initial model parameter data hparse hkind hsearch m) M a hown ha Q known
  set E := ∑' out, Pr{let x ← interp tg initial model (advProg parameter data M []) Q start}[x = out] *
    weight tg initial out.2 with hEdef
  have hE : E ≤ 1 :=
    le_trans (tsum_le_tsum fun out => mul_le_of_le_one_right' (weight_le_one tg initial out.2))
      (OracleComp.tsum_prEvent_le_one _)
  have hcompl : ∑' out, Pr{let x ← interp tg initial model (advProg parameter data M []) Q start}[x = out] *
      (1 - weight tg initial out.2) = 1 - E := by
    have hsum : ∑' out, Pr{let x ← interp tg initial model (advProg parameter data M []) Q start}[x = out] *
        (1 - weight tg initial out.2) + E = 1 := by
      rw [hEdef, ← tsum_add]
      calc _ = ∑' out, Pr{let x ← interp tg initial model (advProg parameter data M []) Q start}[x = out] :=
            tsum_congr fun out => by
              rw [← mul_add, tsub_add_cancel_of_le (weight_le_one tg initial out.2), mul_one]
        _ = 1 := OracleComp.tsum_prEvent_eq_one _
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hE) hsum
  have hle : budget 0 total + b0 * W ≤ 1 := le_trans hsat hE
  have hW1 : b0 * W ≤ 1 - budget 0 total := ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top hle
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc _ ≤ ∑' out, Pr{let x ← interp tg initial model (advProg parameter data M []) Q start}[x = out] *
        ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial [] out) :=
        tsum_le_tsum fun out => mul_le_mul_right (hit_or_cover_le parameter data tg initial out) _
    _ = (1 - E) + ∑' out, Pr{let x ← interp tg initial model (advProg parameter data M []) Q start}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial [] out) := by
        rw [← hcompl, ← tsum_add]
        exact tsum_congr fun out => mul_add _ _ _
    _ ≤ (1 - (budget 0 total + b0 * W)) +
          (potH parameter data total wbar b0 Fail tg initial Lmax start [] [] [] 0 total + b0 * W) :=
        add_le_add (tsub_le_tsub_left hsat _) hgood
    _ = (1 - budget 0 total) + potH parameter data total wbar b0 Fail tg initial Lmax start [] [] [] 0 total := by
        rw [tsub_add_eq_tsub_tsub,
          add_comm (potH parameter data total wbar b0 Fail tg initial Lmax start [] [] [] 0 total) (b0 * W),
          ← add_assoc, tsub_add_cancel_of_le hW1]
    _ ≤ _ := by
        refine le_trans (add_le_add le_rfl (potH_start_le parameter data total wbar b0 Fail tg initial Lmax start total))
          (le_of_eq ?_)
        rw [hValueH_start]
        ring

end RestH

section ChainH

open HiddenBridge Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

set_option maxRecDepth 100000 in
/-- One prepared sample, with one heavy message, from knowledge that exposes the value of every FORS leaf:
the adversary, hence the internalized one, makes at most `a` hash queries (`internalize_ownBound`), a
verification at most `verifierHashCalls`, the level `x` is at least their sum; the interpreter budget `Q`
only bounds the run. -/
theorem sample_boundH (hb : 0 < keptHeight topLayer) (adversary : Adversary) (hnr : adversary.NoRepeat) (Q : ℕ)
    (hQ : Q < 2 ^ 256) (a x : ℕ) (hown : adversary.OwnBound a) (hx : a + verifierHashCalls ≤ x)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (known : Knowledge Coordinate) (hk : known ∈ support (exposeR forsValueList (knownOf fixed)))
    (tg : Targeting HashInput HashOutput Coordinate)
    (hhit : ∀ table, tableExtending (knownOf fixed) table = table →
      ∀ s : State, Prepared prepared.2 s → Agrees s.known table →
        (CorrectGuess table s ∨ CacheMatch.Bad (TargetAssignment.targets (truncateHash keyOutput)
          (compTable keyOutput fixed highs remaining table prepared.1)) s.cache) →
        Hit tg prepared.2 table s)
    (hcompat : Compatible tg (sampleModel keyOutput highs remaining)) (htrunc : UniformTruncation (R := HashOutput) tg)
    (hmsg : ∀ input, IsMsgInput input → tg.kind input = .none ∧ tg.digest input)
    (hclean : ∀ input, IsMsgInput input → prepared.2 input = none)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared prepared.2 s1 →
      ∀ out ∈ support (interp tg prepared.2 (sampleModel keyOutput highs remaining)
        (finishRest (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining) m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (wbar : ℝ≥0∞) (htotal : 2 * ((x : ℕ) : ℝ) + 2 ≤ spaceReal) (Lmax : ℕ)
    (hfair : FairS wbar (x / 2) Lmax) :
    Pr{let r ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
        (erase (trace (richProgram (internalize adversary) Q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining))))
        known prepared.2}[(HiddenReveal.StopOr RichWin) r] ≤
      (1 - budget 0 x) + ((x : ℕ) * (hValueH (truncateHash keyOutput)
        (sampleData keyOutput fixed highs remaining) x wbar (baselineW x)
        (DebtState.start prepared.2 known) [] [] 0 signatureLimit
        x + failMass Fail) + signatureLimit * failMass Fail) + lam Lmax 0 x := by
  set param := truncateHash keyOutput with hparam
  set data := sampleData keyOutput fixed highs remaining with hdata
  set model := sampleModel keyOutput highs remaining with hmodel
  set start : State := DebtState.start prepared.2 known with hstart
  have hparse : ∀ p call, model.Plain (pblk param data p call) := fun p call =>
    hcompat.digestPlain _ (hmsg _ (msgInput_digestInput param data.root p.1 p.2 call)).2
  refine le_trans (stopped_le_interp_values hb adversary Q hQ keyOutput fixed highs remaining prepared hprepared tg
    known hk hhit) ?_
  unfold costGameX
  by_cases hK : keygenCost ≤ Q
  · rw [interp_tick_bind tg prepared.2 model _ _ Q start hK, bind_map_left]
    refine le_trans (le_of_eq ?_) (rest_boundH param data wbar Fail tg prepared.2 model hcompat htrunc hparse
      (fun p call => (hmsg _ (msgInput_digestInput param data.root p.1 p.2 call)).1)
      (fun p call => (hmsg _ (msgInput_digestInput param data.root p.1 p.2 call)).2)
      (fun p call => hclean _ (msgInput_digestInput param data.root p.1 p.2 call)) hfail
      (fun index lay => layerCostSearch_keeps keyOutput fixed highs remaining prepared hprepared tg index lay)
      x htotal Lmax hfair verifierHashCalls (fun forgery => verify_hashBound _ _ _)
      ((internalize adversary).main ⟨data.root, param⟩)
      (noRepeat_internalize_adversary adversary hnr _) a (internalize_ownBound adversary a hown _) hx
      (Q - keygenCost) known)
    rw [costRestX_eq, OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun out => ?_
    rw [prEvent_map, prEvent_map]
    rfl
  · rw [interp_tick_bind_abort tg prepared.2 model _ _ Q start hK, pure_bind]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun r hr hp => ?_) bot_le
    rw [support_map] at hr
    obtain ⟨table, _, rfl⟩ := hr
    rcases hp with hh | ⟨outcome, hres, _⟩
    · exact not_hit_start tg prepared.2 known table hh
    · cases hres

set_option maxRecDepth 100000 in
/-- The seed-free bound of the large route with one heavy message, at the adversary's own count. -/
theorem large_seedFree_boundH (hb : 0 < keptHeight topLayer) (adversary : Adversary) (hnr : adversary.NoRepeat)
    (Q : ℕ) (hQ : Q < 2 ^ 256) (a x : ℕ) (hown : adversary.OwnBound a) (hx : a + verifierHashCalls ≤ x)
    (htarget : ∀ keyOutput fixed highs remaining prepared,
      prepared ∈ support (preparation keyOutput fixed highs remaining) →
      ∃ tg : Targeting HashInput HashOutput Coordinate,
        Compatible tg (sampleModel keyOutput highs remaining) ∧ UniformTruncation (R := HashOutput) tg ∧
        (∀ input, IsMsgInput input → tg.kind input = .none ∧ tg.digest input) ∧
        ∀ table, tableExtending (knownOf fixed) table = table →
          ∀ s : State, Prepared prepared.2 s → Agrees s.known table →
            (CorrectGuess table s ∨ CacheMatch.Bad (TargetAssignment.targets (truncateHash keyOutput)
              (compTable keyOutput fixed highs remaining table prepared.1)) s.cache) →
            Hit tg prepared.2 table s)
    (hclean : ∀ keyOutput fixed highs remaining prepared,
      prepared ∈ support (preparation keyOutput fixed highs remaining) → ∀ input, IsMsgInput input → prepared.2 input = none)
    (wbar : ℝ≥0∞) (Lmax : ℕ) (hfair : FairS wbar (x / 2) Lmax)
    (htotal : 2 * ((x : ℕ) : ℝ) + 2 ≤ spaceReal) :
    Pr{let r ← seedFreeExperiment (internalize adversary) Q}[Win r] ≤
      ((1 - budget 0 x) + (x : ℕ) * startExcessH wbar (baselineW x) x + lam Lmax 0 x) +
      ((x : ℕ) + signatureLimit) * expectedFail := by
  refine le_trans (HiddenBridge.seedFree_le_stopped adversary Q fun _ => forsValueList) ?_
  set A := (1 - budget 0 x) + (x : ℕ) * startExcessH wbar (baselineW x) x + lam Lmax 0 x with hA
  set C : ℝ≥0∞ := ((x : ℕ) + signatureLimit) with hC
  have hsample : ∀ keyOutput fixed highs remaining prepared,
      prepared ∈ support (preparation keyOutput fixed highs remaining) →
      ∀ known ∈ support (exposeR forsValueList (knownOf fixed)),
      Pr{let r ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
          (erase (trace (richProgram (internalize adversary) Q (truncateHash keyOutput)
            (sampleData keyOutput fixed highs remaining))))
          known prepared.2}[(HiddenReveal.StopOr RichWin) r] ≤ A + C * failMass (failSet prepared.1) := by
    intro keyOutput fixed highs remaining prepared hprepared known hk
    obtain ⟨tg, hcompat, htrunc, hmsg, hhit⟩ := htarget keyOutput fixed highs remaining prepared hprepared
    refine le_trans (sample_boundH hb adversary hnr Q hQ a x hown hx keyOutput fixed highs remaining
      prepared hprepared known hk tg hhit
      hcompat htrunc hmsg (hclean _ _ _ _ _ hprepared) (failSet prepared.1)
      (fun m ρ digest budget s1 hprep out hout hnone => finishRest_fail keyOutput fixed highs remaining prepared
        hprepared tg m ρ digest budget s1 hprep out hout hnone) wbar htotal Lmax hfair) (le_of_eq ?_)
    rw [hValueH_start, hA, hC]
    ring
  simp only [OracleComp.prEvent_bind_eq_tsum]
  refine le_trans (tsum_bound_le _ _ A C (fun keyOutput => ∑' fixed, Pr{let z ← ($ᵗ HiddenGraph.Table : ProbComp HiddenGraph.Table)}[z = fixed] *
    ∑' highs, Pr{let z ← ($ᵗ CoordinateHighs : ProbComp CoordinateHighs)}[z = highs] *
    ∑' remaining, Pr{let z ← ($ᵗ RemainingOutputs : ProbComp RemainingOutputs)}[z = remaining] *
    ∑' prepared, Pr{let z ← preparation keyOutput fixed highs remaining}[z = prepared] *
      failMass (failSet prepared.1)) fun keyOutput _ => ?_) le_rfl
  refine tsum_bound_le _ _ A C _ fun fixed _ => ?_
  refine tsum_bound_le _ _ A C _ fun highs _ => ?_
  refine tsum_bound_le _ _ A C _ fun remaining _ => ?_
  refine tsum_bound_le _ _ A C _ fun prepared hprepared => ?_
  refine le_trans (tsum_bound_le _ _ A C (fun _ => failMass (failSet prepared.1))
    fun known hk => hsample keyOutput fixed highs remaining prepared hprepared known hk) ?_
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

end ChainH

end leanSphincs.Security.ForsPotential
