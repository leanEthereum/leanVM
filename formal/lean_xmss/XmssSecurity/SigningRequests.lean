module

public import XmssSecurity.Natural
public import XmssSecurity.Proof.TableHashBound
import Common.PermutationProgramming
import VCVio.OracleComp.QueryTracking.WeightedCap

/-!
# Signing requests on a winning leanXMSS transcript

Truncating an adversary before its first request beyond the lifetime preserves every original win:
a longer transcript repeats a leaf index, whatever the signer answered, and loses. The truncated
adversary makes at most `lifetime` signing requests and no more permutation calls of its own than
the original. A bound for capped ROM games thus gives a bound on the real game with only the
direct-query budget.
-/

public section

open OracleComp OracleSpec Common Common.SufCma LeanXmss LeanXmss.RandomPermutationModel
open scoped ENNReal

namespace LeanXmss.RequestLimit

private abbrev Inputs := RandomPermutationOracles + SigningOracleSpec
private abbrev Log := QueryLog SigningOracleSpec
private abbrev Edges := PermutationEdges LeanVM.Semantics.KeccakState

private noncomputable def clip (d : Forgery) (n : Nat) (p : OracleComp Inputs Forgery) :=
  (fun x => x.getD d) <$> WeightedCap.capCompOpt signingRequestCost n p

private theorem clip_pure (d f : Forgery) (n : Nat) : clip d n (pure f) = pure f := by
  simp [clip, WeightedCap.capCompOpt_pure]

private theorem clip_step (d : Forgery) (n : Nat) (t : Inputs.Domain)
    (next : Inputs.Range t → OracleComp Inputs Forgery) :
    clip d n (liftM (Inputs.query t) >>= next) =
      if signingRequestCost t ≤ n then
        liftM (Inputs.query t) >>= fun u => clip d (n - signingRequestCost t) (next u)
      else pure d := by
  by_cases h : signingRequestCost t ≤ n <;> simp [clip, WeightedCap.capCompOpt_query_bind, h]

private theorem budgets (d : Forgery) (p : OracleComp Inputs Forgery) :
    ∀ n q, QueryCostAtMost p adversaryPermutationCost q →
      QueryCostAtMost (clip d n p) signingRequestCost n ∧
      QueryCostAtMost (clip d n p) adversaryPermutationCost q := by
  induction p using OracleComp.inductionOn with
  | pure f => intros; rw [clip_pure]; simp [QueryCostAtMost]
  | query_bind t next ih =>
    intro n q h
    rw [clip_step]
    split
    next ht =>
      rw [QueryCostAtMost, isQueryBound_query_bind_iff] at h
      simp only [QueryCostAtMost, isQueryBound_query_bind_iff]
      exact ⟨⟨ht, fun u => (ih u _ _ (h.2 u)).1⟩, h.1, fun u => (ih u _ _ (h.2 u)).2⟩
    next => simp [QueryCostAtMost]

private noncomputable abbrev play (sk : SecretKey) (p : OracleComp Inputs Forgery)
    (k : Forgery → Log → OracleComp RandomPermutationOracles Bool) :=
  (simulateQ (QueryImpl.ofLift RandomPermutationOracles
    (WriterT Log (OracleComp RandomPermutationOracles)) +
    QueryImpl.withLogging (spec := SigningOracleSpec) (sufCmaSchemeVcv.sign sk)) p).run >>=
      fun z => k z.1 z.2

private def fragment (t : Inputs.Domain) (r : Inputs.Range t) : Log :=
  match t with
  | .inl _ => []
  | .inr s => [⟨s, r⟩]

private noncomputable def step (sk : SecretKey) (t : Inputs.Domain) :
    OracleComp RandomPermutationOracles (Inputs.Range t) :=
  match t with
  | .inl w => liftM (RandomPermutationOracles.query w)
  | .inr s => sufCmaSchemeVcv.sign sk s

private theorem play_step (sk : SecretKey) (t : Inputs.Domain)
    (p : Inputs.Range t → OracleComp Inputs Forgery)
    (k : Forgery → Log → OracleComp RandomPermutationOracles Bool) :
    play sk (liftM (Inputs.query t) >>= p) k = step sk t >>= fun r =>
      play sk (p r) (fun f tail => k f (fragment t r ++ tail)) := by
  unfold play
  rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind']
  cases t with
  | inl w => simp [step, fragment, bind_assoc]; rfl
  | inr s => simp [step, fragment, bind_assoc]

private noncomputable abbrev win (c : OracleComp RandomPermutationOracles Bool) (e : Edges) :=
  Pr{let b ← (simulateQ lazyRandomPermutationOracles c).run' e}[b = true]

private theorem win_bind_le {α : Type} (p : OracleComp RandomPermutationOracles α)
    (k k' : α → OracleComp RandomPermutationOracles Bool) (e : Edges)
    (h : ∀ x e', win (k x) e' ≤ win (k' x) e') : win (p >>= k) e ≤ win (p >>= k') e := by
  unfold win
  rw [run'_simulateQ_bind, run'_simulateQ_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun x => h x.1 x.2

private theorem win_bind_zero {α : Type} (p : OracleComp RandomPermutationOracles α)
    (k : α → OracleComp RandomPermutationOracles Bool) (e : Edges)
    (h : ∀ x e', win (k x) e' = 0) : win (p >>= k) e = 0 := by
  apply le_antisymm _ (bot_le)
  unfold win
  rw [run'_simulateQ_bind]
  exact prEvent_bind_le_of_forall_le _ _ _ fun x => (h x.1 x.2).le

private theorem win_clip (sk : SecretKey) (d : Forgery) (p : OracleComp Inputs Forgery) :
    ∀ n (k : Forgery → Log → OracleComp RandomPermutationOracles Bool) e,
    (∀ f log, n < log.length → ∀ s, win (k f log) s = 0) →
    win (play sk p k) e ≤ win (play sk (clip d n p) k) e := by
  induction p using OracleComp.inductionOn with
  | pure f => intro n k e _; rw [clip_pure]
  | query_bind t next ih =>
    intro n k e h
    rw [clip_step, play_step]
    split
    next ht =>
      rw [play_step]
      apply win_bind_le
      intro r e'
      apply ih
      intro f tail hlen s
      apply h
      have hf : (fragment t r).length = signingRequestCost t := by cases t <;> rfl
      rw [List.length_append, hf]
      omega
    next ht =>
      rw [win_bind_zero]
      · exact bot_le
      · intro r s
        apply win_bind_zero
        intro z s'
        apply h
        have hf : (fragment t r).length = signingRequestCost t := by cases t <;> rfl
        rw [List.length_append, hf]
        omega

private noncomputable abbrev finish (pk : PublicKey) (f : Forgery) (l : Log) :
    OracleComp RandomPermutationOracles Bool := do
  let b ← sufCmaSchemeVcv.verify pk f
  return sufCmaSchemeVcv.winningCondition l f && b

private theorem finish_zero (pk : PublicKey) (f : Forgery) (l : Log)
    (h : lifetime < l.length) (e : Edges) : win (finish pk f l) e = 0 := by
  have invalid : ¬ SigningTranscript.NoLeafIndexReusedVcv l := by
    intro hn
    have bound := hn.length_le_card
    simp only [List.length_map, Fintype.card_fin] at bound
    omega
  have loses : sufCmaSchemeVcv.winningCondition l f = false := by
    change decide (SigningTranscript.NoLeafIndexReusedVcv l ∧ _) = false
    simp [invalid]
  apply win_bind_zero
  intro b s
  simp [loses, win, StateT.run'_eq]


private theorem vcv_win (a : MasterSeed.Adversary) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true)) =
      win (forgeryGame sufCmaSchemeVcv fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk)) [] := by
  rw [Rpm.Pr_run]
  exact (Rpm.SufCma.run_forgeryGame_evalDistEq sufCmaScheme sufCmaSchemeVcv
    toProbComp_sampleSecretKey toOracleComp_generateKeys toOracleComp_sign toOracleComp_verify
    sufCmaScheme_winningCondition a).prEvent_eq _

/-- Every adversary with a direct-query bound has a lifetime-capped adversary with the same
direct-query bound and at least as much probability of winning the real byte-level game. -/
theorem exists_capped (a : MasterSeed.Adversary) (q : Nat)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    ∃ b : MasterSeed.Adversary,
      (∀ pk, (b pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) ∧
      (∀ pk, (b pk).QueryCostAtMost Rpm.SufCma.signingRequestCost lifetime) ∧
      Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤
        Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme b)) (· = true) := by
  let d : Forgery := ⟨⟨Vector.replicate 32 0⟩, ⟨Vector.replicate signatureByteCount 0⟩⟩
  let b := fun pk ↦ Rpm.SufCma.ofAdversaryOracleComp
    (clip d lifetime (Rpm.SufCma.adversaryToOracleComp (a pk)))
  have clip_eq pk : Rpm.SufCma.adversaryToOracleComp (b pk) =
      clip d lifetime (Rpm.SufCma.adversaryToOracleComp (a pk)) :=
    Rpm.SufCma.adversaryToOracleComp_ofAdversaryOracleComp _
  have direct pk : QueryCostAtMost (Rpm.SufCma.adversaryToOracleComp (a pk)) adversaryPermutationCost q := by
    rw [← Rpm.SufCma.queryCostAtMost_adversary_iff, ← Rpm.SufCma.adversaryPermutationCost_eq]
    exact hd pk
  refine ⟨b, ?_, ?_, ?_⟩
  · intro pk
    rw [Rpm.SufCma.adversaryPermutationCost_eq (SigningResponse := Option Signature),
      Rpm.SufCma.queryCostAtMost_adversary_iff, clip_eq]
    exact (budgets d _ _ _ (direct pk)).2
  · intro pk
    rw [Rpm.SufCma.signingRequestCost_eq (SigningResponse := Option Signature),
      Rpm.SufCma.queryCostAtMost_adversary_iff, clip_eq]
    exact (budgets d _ _ _ (direct pk)).1
  apply (Rat.cast_le (K := ℝ)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (Rpm.Pr_nonneg _ _))).mp
  rw [vcv_win, vcv_win]
  simp only [clip_eq]
  unfold forgeryGame
  apply win_bind_le
  intro seed e
  apply win_bind_le
  rintro ⟨pk, sk⟩ s
  exact win_clip sk d _ lifetime (finish pk) s (finish_zero pk)

end LeanXmss.RequestLimit

namespace LeanXmss.DerivationTable

/-- The remaining ROM estimate concerns any hash adversary and averages over the independent
derivation table. The verifier and honest signing calls are outside the direct hash budget. -/
@[expose] def RomEstimate (q : Nat) (u : ℝ) : Prop :=
  ∀ b : HashAdversary,
    (∀ pk, Common.QueryCostAtMost (b pk) Common.SufCma.advHashCalls q) →
    (∀ pk, Common.QueryCostAtMost (b pk) Common.SufCma.requestCalls lifetime) →
    averageRomWin b ≤ u

/-- The linear ROM estimate with additive slack `c`. -/
def RomBound (q c : Nat) : Prop := RomEstimate q (((q : ℝ) + c)/2^143)

/-- A bound on the averaged ROM game for lifetime-capped adversaries bounds the real
forgery probability of every adversary with at most `q` direct permutation queries. -/
theorem forgery_probability_le_unrestricted_of_meanHashWin (q c : Nat)
    (rom : q < 2^143 → RomBound q c)
    (a : MasterSeed.Adversary)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤
      ((q : Rat) + c + 1)/2^143 + q/2^254 := by
  obtain ⟨b, direct, requests, win⟩ := RequestLimit.exists_capped a q hd
  exact win.trans (forgery_probability_le_of_meanHashWin b q c direct requests
    fun hq ↦ rom hq (hashAdversary b) (fun pk ↦ (hashAdversary_cost b q lifetime direct requests pk).1)
      (fun pk ↦ (hashAdversary_cost b q lifetime direct requests pk).2))

/-- The same ROM estimate at constant 103 gives the shared SUF-CMA statement at 142 bits
and slack 52, for any signing-request budget. -/
theorem stronglyUnforgeable_of_meanHashWin
    (rom : ∀ q < 2^143, RomBound q 103) (n : Nat) :
    Rpm.SufCma.StronglyUnforgeable sufCmaScheme n 52 142 := by
  intro q a direct _
  have h := forgery_probability_le_unrestricted_of_meanHashWin q 103 (rom q) a direct
  apply h.trans
  have small : 1/(2:Rat)^254 ≤ 1/2^143 := by norm_num
  have scale := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := Rat) q)
  rw [mul_one_div, mul_one_div] at scale
  rw [show (2:Rat)^143 = 2^142 * 2 by rw [← pow_succ]] at *
  linarith

/-- Any ROM estimate covering the real game's target after reserving the transfer loss
gives the shared 142-bit statement. Budgets with `q + 52 ≥ 2^142` need no ROM estimate. -/
theorem stronglyUnforgeable_of_romEstimate
    (rom : ∀ q : Nat, q + 52 < 2^142 →
      RomEstimate q (((q : ℝ) + 52)/2^142 - 1/2^143 - q/2^254)) (n : Nat) :
    Rpm.SufCma.StronglyUnforgeable sufCmaScheme n 52 142 := by
  intro q a direct _
  by_cases small : q + 52 < 2^142
  · obtain ⟨b, hd, hr, win⟩ := RequestLimit.exists_capped a q direct
    let u : Rat := ((q : Rat) + 52)/2^142 - 1/2^143 - q/2^254
    have transferred := forgery_probability_le_rom_estimate b q u hd hr (by omega)
      (by
        dsimp [u]
        push_cast
        exact rom q small (hashAdversary b)
          (fun pk ↦ (hashAdversary_cost b q lifetime hd hr pk).1)
          (fun pk ↦ (hashAdversary_cost b q lifetime hd hr pk).2))
    apply (win.trans transferred).trans
    dsimp [u]
    linarith
  · apply (Rpm.PermutationProgramming.prob_le_one _ _).trans
    apply (le_div_iff₀ (by positivity)).mpr
    push_cast
    simpa using (show (2:Rat)^142 ≤ q + 52 by exact_mod_cast Nat.le_of_not_gt small)

/-- A quadratic ROM remainder of `q²/2^286` fits the 142-bit statement alongside the
seed correction throughout its nontrivial range. -/
theorem stronglyUnforgeable_of_quadratic_rom
    (rom : ∀ q : Nat, q + 52 < 2^142 →
      RomEstimate q (((q : ℝ) + 103)/2^143 + (q : ℝ)^2/2^286)) (n : Nat) :
    Rpm.SufCma.StronglyUnforgeable sufCmaScheme n 52 142 := by
  apply stronglyUnforgeable_of_romEstimate
  intro q small b hd hr
  apply (rom q small b hd hr).trans
  have upper : (q : ℝ) ≤ 2^142 := by exact_mod_cast (show q ≤ 2^142 by omega)
  have prod := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α := ℝ) q)
  rw [pow_two, show (2:ℝ)^286 = (2^143)^2 by rw [← pow_mul]]
  norm_num1 at prod ⊢
  linarith only [prod, Nat.cast_nonneg (α := ℝ) q]

/-- The shared 142-bit theorem implies the byte-level trusted end statement at its specified
lifetime, slack and exponent. -/
theorem endStatement_of_shared
    (h : Rpm.SufCma.StronglyUnforgeable sufCmaScheme lifetime 52 142) :
    LeanXmssStronglyUnforgeable := by
  intro q a hd hr
  apply (h q a hd hr).trans
  change ((q : Rat) + 52)/2^142 ≤ ((q : Rat) + 2^10)/2^127
  nlinarith only [Nat.cast_nonneg (α := Rat) q]

end LeanXmss.DerivationTable

end
