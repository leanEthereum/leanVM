module

public import LeanVM.Privacy.MixedView
import Mathlib.Tactic.NormNum

/-!
# Statistical witness indistinguishability of the wrapper

The target of `doc/zk/recursion/paper/00-main.md` ("Target"): for any two accepted children
of the same statement and any observer of at most `2 ^ 32` queries, the two real views are
within `2⁻¹²⁹`. `WitnessIndistinguishable` states it.

`reference_reduction` derives it, with `RareFailure`, from the two transcript comparisons
against a reference law that may depend on the route and the observer but not on the child.
The fast comparison is required only when the synthetic test passes with frequency at
least `1 / 400000`, as in `private_choice`. `TranscriptComparisons.reference` shows that the
comparisons with a simulator are a special case.

Without a bound on the simulator's cost, `StatisticalPrivacy` and witness indistinguishability
are equivalent up to a factor two in the distance (`00-main.md`, "No efficiency"). One
direction is `SimulatedWithin.witnessIndistinguishable`. For the other, the honest experiment
at one fixed accepted child is a simulator (`Wrapper.honest`, `simulated_honest`), within the
distance that witness indistinguishability gives (`WitnessIndistinguishable.simulatedWithin`).
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {s : ChildStatement} {R S : Type} [Fintype R] [Nonempty R]

/-- **Statistical witness indistinguishability**: for every two accepted children and every
adaptive observer of at most `2 ^ 32` queries in either direction, the two real views, with
the same private route law `choice`, are within `2⁻¹²⁹` in total variation. -/
def WitnessIndistinguishable (g : Wrapper s R) (choice : Law Bool) : Prop :=
  ∀ (w u : Child s) (a : Observer (2 ^ 32)),
    tv (step choice fun b ↦ g.real w b a) (step choice fun b ↦ g.real u b a) <
      (1 / 2 : ℝ) ^ 129

/-- Total variation is symmetric. -/
private theorem tv_comm {X : Type*} [Fintype X] (p q : Law X) : tv p q = tv q p := by
  unfold tv
  exact congrArg (· / (2 : ℝ)) (Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _)

/-- A reference law per observer, within `2⁻¹³⁰` of every child's view, gives witness
indistinguishability. The reference must not depend on the child. -/
theorem witnessIndistinguishable_of_reference {g : Wrapper s R} {choice : Law Bool}
    (ref : Observer (2 ^ 32) → Law Bool)
    (h : ∀ (w : Child s) (a : Observer (2 ^ 32)),
      tv (step choice fun b ↦ g.real w b a) (ref a) < (1 / 2 : ℝ) ^ 130) :
    WitnessIndistinguishable g choice := by
  intro w u a
  refine (tv_triangle _ (ref a) _).trans_lt ?_
  rw [tv_comm (ref a)]
  exact (add_lt_add (h w a) (h u a)).trans_le (by norm_num)

/-! ### From transcript comparisons against a reference -/

section Reference

variable [DecidableEq R]

/-- `wrapper_budget` against any reference law on each route, with the fast comparison
needed only at a test frequency of at least `1 / 400000`. For one child and one observer,
the distance to the mixed reference plus the failure probability is below `2⁻¹³⁰`. -/
theorem reference_budget {n : ℕ} (g : Wrapper s R) (w : Child s) (a : Observer n)
    (test choice : Law Bool) (ref : Bool → Law Bool)
    (hc : choice.mass true ≤
      mean (outcomes 1024 test) (fun x ↦ if 64 ≤ passes x then 1 else 0))
    (hs : LowComparison g w a (ref false))
    (hf : 1 / 400000 ≤ test.mass true → FastComparison g w a (ref true) (test.mass true)) :
    tv (step choice fun b ↦ g.real w b a) (step choice ref) +
      (step choice fun b ↦ g.real w b (exhausted 0)).mass true < (1 / 2 : ℝ) ^ 130 := by
  obtain ⟨lowView, lowFail⟩ := hs.bound
  have view := private_choice test choice (fun b ↦ g.real w b a) ref hc lowView.le
    (fun h ↦ ((hf h).bound h).1.le.trans (by norm_num))
  have failure := failure_choice test choice (fun b ↦ g.real w b (exhausted 0))
    (e := (1 / 2 : ℝ) ^ 134) hc (lowFail.le.trans (by norm_num))
    (fun h ↦ ((hf h).bound h).2.le)
  have small : (1 / 2 : ℝ) ^ 512 ≤ (1 / 2 : ℝ) ^ 134 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
  exact (add_le_add (view.trans (add_le_add_right small _))
    (failure.trans (add_le_add_right small _))).trans_lt (by norm_num)

/-- The two transcript comparisons against a reference `ref route observer`, which does not
depend on the child: the slow comparison for every child and observer, and the fast one for
every child and observer whenever the synthetic list test passes with frequency at least
`1 / 400000`. Below that frequency the selector almost never takes the fast route. -/
def ReferenceComparisons (g : Wrapper s R) (rank : List Mixed.Position → Bool)
    (ref : Bool → Observer (2 ^ 32) → Law Bool) : Prop :=
  (∀ (w : Child s) (a : Observer (2 ^ 32)), LowComparison g w a (ref false a)) ∧
    (1 / 400000 ≤ (Mixed.testLaw (Mixed.criteria rank)).mass true →
      ∀ (w : Child s) (a : Observer (2 ^ 32)),
        Mixed.Comparison (Mixed.criteria rank) permutationLaw
          (fun π ↦ trial (uniform R) (kept (g.attempt w true π)))
          (g.readout w true a) (ref true a))

/-- **The reduction to the transcript comparisons.** Comparisons against a common reference
give statistical witness indistinguishability at `2⁻¹²⁹` and failure below `2⁻¹³⁰`, for the
bounded selector with the actual synthetic test and any rank predicate. -/
theorem reference_reduction (g : Wrapper s R) (rank : List Mixed.Position → Bool)
    (ref : Bool → Observer (2 ^ 32) → Law Bool) (h : ReferenceComparisons g rank ref) :
    WitnessIndistinguishable g (Mixed.choice (Mixed.criteria rank)) ∧
      RareFailure g (Mixed.choice (Mixed.criteria rank)) := by
  have budget (w : Child s) (a : Observer (2 ^ 32)) :=
    reference_budget g w a (Mixed.testLaw (Mixed.criteria rank))
      (Mixed.choice (Mixed.criteria rank)) (fun b ↦ ref b a)
      (Mixed.choice_le (Mixed.criteria rank)) (h.1 w a) (fun hh ↦ (h.2 hh w a).core)
  constructor
  · exact witnessIndistinguishable_of_reference
      (fun a ↦ step (Mixed.choice (Mixed.criteria rank)) fun b ↦ ref b a)
      fun w a ↦ lt_of_le_of_lt (le_add_of_nonneg_right (Law.nonneg _ _)) (budget w a)
  · exact fun w ↦ lt_of_le_of_lt (le_add_of_nonneg_left (tv_nonneg _ _))
      (budget w (exhausted (2 ^ 32)))

/-- The comparisons with a simulator are comparisons against the simulated views. -/
theorem TranscriptComparisons.reference [Fintype S] [Nonempty S] {g : Wrapper s R}
    {rank : List Mixed.Position → Bool} {sim : Simulator S}
    (h : TranscriptComparisons g rank sim) :
    ReferenceComparisons g rank (fun b a ↦ simulated sim b a) :=
  ⟨fun w a ↦ (h w a).1, fun _ w a ↦ (h w a).2⟩

end Reference

/-! ### Simulation and witness indistinguishability -/

/-- Statistical privacy at distance `ε`: one simulator within `ε` of every accepted child's
view for every observer. `StatisticalPrivacy` is the case `ε = 2⁻¹³⁰`. -/
def SimulatedWithin [Fintype S] [Nonempty S] (g : Wrapper s R) (choice : Law Bool)
    (sim : Simulator S) (ε : ℝ) : Prop :=
  ∀ (w : Child s) (a : Observer (2 ^ 32)),
    tv (step choice fun b ↦ g.real w b a) (step choice fun b ↦ simulated sim b a) < ε

/-- `StatisticalPrivacy` is simulation within `2⁻¹³⁰`. -/
theorem statisticalPrivacy_iff [Fintype S] [Nonempty S] (g : Wrapper s R)
    (choice : Law Bool) (sim : Simulator S) :
    StatisticalPrivacy g choice sim ↔ SimulatedWithin g choice sim ((1 / 2 : ℝ) ^ 130) :=
  Iff.rfl

/-- A simulator within `2⁻¹³⁰` gives witness indistinguishability, as
`StatisticalPrivacy.two_children`. -/
theorem SimulatedWithin.witnessIndistinguishable [Fintype S] [Nonempty S] {g : Wrapper s R}
    {choice : Law Bool} {sim : Simulator S}
    (h : SimulatedWithin g choice sim ((1 / 2 : ℝ) ^ 130)) :
    WitnessIndistinguishable g choice :=
  witnessIndistinguishable_of_reference (fun a ↦ step choice fun b ↦ simulated sim b a) h

/-- Statistical privacy implies witness indistinguishability. -/
theorem StatisticalPrivacy.witnessIndistinguishable [Fintype S] [Nonempty S]
    {g : Wrapper s R} {choice : Law Bool} {sim : Simulator S}
    (h : StatisticalPrivacy g choice sim) : WitnessIndistinguishable g choice :=
  SimulatedWithin.witnessIndistinguishable h

/-- The seed of the honest experiment: the permutation and the private draws of both routes.
Each route reads its own draws, since the cap depends on the route. -/
abbrev HonestSeed (R : Type) : Type := Native × (Fin (cap true) → R) × (Fin (cap false) → R)

/-- The honest experiment at the fixed child `w₀`, as a simulator: the seed's permutation and
the proof the wrapper publishes at `w₀` from the route's draws. -/
def Wrapper.honest (g : Wrapper s R) (w₀ : Child s) : Simulator (HonestSeed R)
  | true, u => (u.1, g.publish w₀ true u.1 u.2.1)
  | false, u => (u.1, g.publish w₀ false u.1 u.2.2)

/-- A kernel that ignores its input gives its own law. -/
private theorem step_ignore {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X) (q : Law Y) :
    step p (fun _ ↦ q) = q :=
  Law.ext_mass fun y ↦ by simp only [step, ← Finset.sum_mul, p.total, one_mul]

/-- A uniform pair is a uniform first coordinate, then an independent uniform second one. -/
private theorem step_uniform_prod {A B Y : Type*} [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] [Fintype Y] (K : A × B → Law Y) :
    step (uniform (A × B)) K = step (uniform A) fun a ↦ step (uniform B) fun b ↦ K (a, b) :=
  Law.ext_mass fun y ↦ by
    simp only [step, uniform, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
      Finset.mul_sum, mul_assoc]

/-- The honest simulator at `w₀` has exactly the law of the real experiment at `w₀`. -/
theorem simulated_honest (g : Wrapper s R) (w₀ : Child s) (fast : Bool) {n : ℕ}
    (a : Observer n) : simulated (g.honest w₀) fast a = g.real w₀ fast a := by
  cases fast <;>
    simp only [simulated, Wrapper.honest, Wrapper.real, permutationLaw, iid_uniform,
      step_uniform_prod, step_ignore]

/-- **The honest experiment at one accepted child is a simulator.** Witness
indistinguishability at `2⁻¹²⁹` gives simulation within `2⁻¹²⁹` by the honest experiment at
any fixed accepted child `w₀`. -/
theorem WitnessIndistinguishable.simulatedWithin {g : Wrapper s R} {choice : Law Bool}
    (h : WitnessIndistinguishable g choice) (w₀ : Child s) :
    SimulatedWithin g choice (g.honest w₀) ((1 / 2 : ℝ) ^ 129) := by
  intro w a
  simp only [simulated_honest]
  exact h w w₀ a

end

end LeanVM.Privacy
