module

public import XmssSecurity.Proof.PackedRiskAverage
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedOccupancy
import all XmssSecurity.Proof.PackedProbeMean
import all XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedOpeningGame
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.ChainComparison
import all XmssSecurity.Proof.Bridge.Seed

/-! # Direct-query security of the packed independent-table hash game -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleSpec OracleComp Common Seeded LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
open scoped ENNReal BigOperators
set_option backward.isDefEq.respectTransparency false

private noncomputable abbrev winAt (a : Adversary1) (pk : PublicKey) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) (c : QueryCache HashSpec)
    (u : Position → Digest) :=
  (simulateQ romImpl (simulateQ (installedWorld pk.parameter u ends high)
    (gameRest (tableScheme rnd) (toModelAdversary a) pk
      (openingKey pk.parameter pk.root u ends (Concrete.replayHash c))))).run' c

private theorem expected_at (a : Adversary1) (pk : PublicKey) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) (c : QueryCache HashSpec) :
    let ctx := signingContext pk.parameter pk.root ends rnd c
    let x := checkedClient (toModelAdversary a) pk
    let us : ProbComp (Position → Digest) := $ᵗ (Position → Digest)
    Pr{let w ← us >>= winAt a pk ends high rnd c}[w = true] ≤
      mean us (fun u => Pr{let w ← maskedRunAt a pk ends high rnd c u}[w = true] +
        remaining pk.parameter u ends high ctx x ⟨initialDepths,[]⟩ c) := by
  intro ctx x us
  let contact u := (simulateQ romImpl (installedFirstContact pk.parameter u ends high ctx x)).run' c
  have h := prEvent_bind_le_add_of_forall_le us (winAt a pk ends high rnd c)
    (maskedRunAt a pk ends high rnd c) contact (· = true) (· = true) (· = true) (fun u => by
      rw [show pk = (⟨pk.root,pk.parameter⟩ : PublicKey) from rfl, winAt, installed_checkedClient]
      exact installed_win_le_clean_add_contact pk.parameter u ends high ctx x c transcriptWin)
  have same : us =ᵈ ($ᵗ (Position → HashSig.Digest) : ProbComp _) :=
    EvalDistEq.of_forall_prEvent_eq fun e => SampleableType.prEvent_uniformSample_inst_irrel _ _ e
  have hit : Pr{let w ← us >>= contact}[w = true] ≤ expectedProbeLoss (disclosureRun pk.parameter ends high ctx x) c := by
    rw [(same.bind_left contact).prEvent_eq]
    have raw := pr_installedFirstContact_le_expected pk.parameter ends high ctx x c
    simp only [← bind_pure_comp, show LeanXmss.HashSpec.romImpl = romImpl from rfl] at raw
    simpa only [← bind_pure_comp,bind_assoc,contact] using! raw
  refine h.trans (add_le_add le_rfl (hit.trans (expected_le_probe ..)) |>.trans_eq ?_)
  simp only [OracleComp.prEvent_bind_eq_tsum,mean,mul_add,tsum_add,us,
    SampleableType.prEvent_uniformSample_eq_singleton]
  rfl

private theorem swap_mean {A B : Type} (draw : ProbComp A) (draw' : ProbComp B) (f : A → B → ℝ≥0∞) :
    mean draw (fun a => mean draw' (f a)) = mean draw' (fun b => mean draw (fun a => f a b)) := by
  unfold mean
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr
  intro b
  exact tsum_congr fun a => mul_left_comm ..

private theorem uniform_le {A : Type} [Fintype A] [SampleableType A] (f : A → ℝ≥0∞) (v : ℝ≥0∞)
    (bound : ∑ a, f a ≤ ∑ _ : A, v) : mean ($ᵗ A) f ≤ v := by
  calc
    _ ≤ mean ($ᵗ A) (fun _ => v) := by
      simp only [mean,SampleableType.prEvent_uniformSample_eq_singleton,tsum_fintype,← Finset.mul_sum]
      exact mul_le_mul_right bound _
    _ ≤ v := mean_le_const _ _ _ (fun _ => le_rfl)

private theorem after_setup (a : Adversary1) (pk : PublicKey) (q : Nat) (bound : OwnBound1 a q)
    (small : q+103 ≤ 2^143) (ends : Ends) (high : Position → BitVec 112)
    (c : QueryCache HashSpec) (setup : (pk.root,c) ∈ support
      ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    Pr{let w ← sampleRandomizerOutputs >>= fun t => ($ᵗ (Position → Digest)) >>= winAt a pk ends high t c}[w = true] ≤ ((2*q + min 173 (2*q+105) : Nat) : ℝ≥0∞)/2^144 := by
  let x := checkedClient (toModelAdversary a) pk
  let ctx t := signingContext pk.parameter pk.root ends t c
  let cost t u := Pr{let w ← maskedRunAt a pk ends high t c u}[w = true] +
      remaining pk.parameter u ends high (ctx t) x ⟨initialDepths,[]⟩ c
  rw [OracleComp.prEvent_bind_eq_tsum]
  refine (mean_le (x := sampleRandomizerOutputs) (fun t => expected_at a pk ends high t c)).trans ?_
  change mean sampleRandomizerOutputs (fun t => mean ($ᵗ (Position → Digest)) (cost t)) ≤ _
  rw [swap_mean]
  refine mean_le_const _ _ _ (fun u => @uniform_le RandomizerOutputs _ randomizerOutputsSampleableType _ _ ?_)
  exact sum_masked_probe_le a pk q bound small u ends high c setup

private theorem bind_cap {A : Type} (draw : ProbComp A) (run : A → ProbComp Bool) (limit : ℝ≥0∞)
    (h : ∀ a ∈ support draw, Pr{let w ← run a}[w = true] ≤ limit) :
    Pr{let w ← draw >>= run}[w = true] ≤ limit := by
  rw [OracleComp.prEvent_bind_eq_tsum]
  exact (mean_mono_support draw (g := fun _ => limit) h).trans (mean_le_const _ _ _ (fun _ => le_rfl))

/-- The smaller of the weighted verifier allowance and the expected cost of blind probes
bounds the packed game whenever cached selections cost at most two units per query. -/
theorem cleanGame_weighted_bound (a : Adversary1) (q : Nat) (bound : OwnBound1 a q)
    (small : q+103 ≤ 2^143) :
    Pr{let w ← cleanGame a}[w = true] ≤ ((2*q + min 173 (2*q+105) : Nat) : ℝ≥0∞)/2^144 := by
  let after p (r : Chain → ChainRest) := do
    let (root,c) ← (simulateQ randomOracle (endpointNode p (chainEndpoints r) treeHeight Concrete.rootNode)).run ∅
    let t ← sampleRandomizerOutputs
    let u ← $ᵗ (Position → Digest)
    winAt a ⟨root,p⟩ (chainEndpoints r) (chainHigh r) t c u
  have eq : cleanGame a =ᵈ (Concrete.samplePublicParameter >>= fun p => ($ᵗ (Chain → ChainRest)) >>= after p) := by
    apply (setup_first a).trans
    unfold setup
    simp only [bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro p
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro r
    exact EvalDistEq.bind_bind_swap _ _ _
  rw [eq.prEvent_eq]
  apply bind_cap
  intro p _
  apply bind_cap
  intro r _
  unfold after
  apply bind_cap
  rintro ⟨root,c⟩ setup
  exact after_setup a ⟨root,p⟩ q bound small (chainEndpoints r) (chainHigh r) c setup

/-- A uniform two-unit allowance for all direct and verifier hash calls. -/
theorem cleanGame_short_bound (a : Adversary1) (q : Nat) (bound : OwnBound1 a q) :
    Pr{let w ← cleanGame a}[w = true] ≤ ((2*(q+103) : Nat) : ℝ≥0∞)/2^144 := by
  by_cases small : q+103 ≤ 2^143
  · exact (cleanGame_weighted_bound a q bound small).trans
      (ENNReal.div_le_div (Nat.cast_le.mpr (by omega)) le_rfl)
  · apply (prEvent_le_one _).trans
    apply (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mpr
    rw [one_mul]
    exact_mod_cast (show 2^144 ≤ 2*(q+103) by omega)

end XmssSecurity.Bridge.PackedAccounting
end
