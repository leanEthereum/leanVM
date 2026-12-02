/-
  Snark.Piop.Sumcheck

  The sumcheck as a claim reduction: a claimed sum over the cube of a family of bounded degree,
  reduced by the verifier program's plain sumcheck rounds to a claimed value at the point of its
  challenges.
-/

module

public import Iop.Interface.ClaimReduction.Basic
public import Snark.Gadgets.RbrSpec
public import Snark.Gadgets.SumcheckComplete

/-!
# The sumcheck as a claim reduction

The verifier program's sumcheck (`Iop.sumcheck`) in plain mode, `m` rounds of round polynomials of degree at most `d` (`d + 1` coefficients, the linear one derived from the running claim), is a claim reduction (`sumcheckReduction m d`) from a claimed sum to the point of its challenges and a final claim. For a family `Φ o` of functions of `m` coordinates of degree at most `d` in each (`DegreeLE`), the oracle `o` being whatever the functions read:

* `SumRel Φ m`: the claim is the sum of `Φ o` over the cube (`cubeSum`);
* `EvalRel Φ`: the final claim is `Φ o` at the point.

`sumcheck_sound`: the reduction is sound from `SumRel` to `EvalRel` in every context, each challenge charged `roundError 1 d = d/|E|`, with the continuation error `τ` charged on the last challenge, and entry error `0` when there is a round (`sumcheckEntry`, the first event is the prover's message). The invalid state is history-free: the running claim is not the sum over the remaining coordinates (`Off`). The rounds are the one proof of the wire's sumcheck, `sumcheckSpecC` (`Snark/Gadgets/RbrSpec.lean`), on the partial sums as a sumcheck family (`cubeFamily`, its honest polynomials the round polynomials' coefficients, consistent by `DegreeLE`) at the one candidate (`candsOne`), so with no context.

`sumcheck_complete`: the honest prover of `Snark/Gadgets/SumcheckComplete.lean` (`hSumcheck`), the running claim being the sum over the remaining coordinates, makes the run return a true final claim from a true sum.
-/

namespace Snark.Piop

open Common.Parameters Common.Transcript Iop Iop.VerifierProgram Common.Grinding
open Snark.Gadgets (roundError sumcheckEntry sumcheckEntry_le sumcheckSpecC candsOne
  historyInvalidState_one_iff candsStable_const candsBounded_one vecOf toList_vecOf toMessage wireDomain
  evaluate_toMessage)
open Snark.SumcheckComplete (PolyLE hSumcheck follows_sumcheck RoundSplit coeffsOf
  length_coeffsOf polyEval_coeffsOf)
open Iop.Prover (Follows interact_of_follows)
open Iop.Prover (Script)
open scoped ENNReal NNReal

@[expose] public section

/-! ## Continuation cover -/

/-- **The rounds that may return cover a continuation error within both errors.** -/
theorem _root_.Iop.ClaimReduction.ContinuationCovers.of_le {X Y : Type} {R : ClaimReduction X Y}
    {L ε τ : ℝ≥0∞} (hL : τ ≤ L) (hε : τ ≤ ε) : R.ContinuationCovers L ε τ := fun _ l _ _ ↦
  le_trans (mul_le_of_le_one_left zero_le (grindDiscount_le_one l))
    ((min_le_right _ _).trans (by split_ifs <;> assumption))

/-! ## Scalar-only programs with bounded proofs of work -/

/-- A scalar-only program whose proofs of work have at most `B` bits. -/
inductive ScalarLe (B : ℕ) {α : Type} : VerifierProgram α → Prop where
  | ret (a : α) : ScalarLe B (.ret a)
  | fail : ScalarLe B .fail
  | read {k : E → VerifierProgram α} : (∀ x, ScalarLe B (k x)) → ScalarLe B (.read k)
  | sample {k : E → VerifierProgram α} : (∀ c, ScalarLe B (k c)) → ScalarLe B (.sample k)
  | grind {b : ℕ} {k : VerifierProgram α} : b ≤ B → ScalarLe B k → ScalarLe B (.grind b k)

namespace ScalarLe

variable {B : ℕ} {α β : Type}

theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : ScalarLe B p)
    (hf : ∀ a, ScalarLe B (f a)) : ScalarLe B (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | fail => exact .fail
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind hb _ ih => exact .grind hb ih

theorem scalarOnly {p : VerifierProgram α} (hp : ScalarLe B p) : ScalarOnly p := by
  induction hp with
  | ret a => exact .ret a
  | fail => exact .fail
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind _ _ ih => exact .grind _ ih

theorem grind_le {p : VerifierProgram α} (hp : ScalarLe B p) :
    ∀ l b k, p.after l = some (.grind b k) → b ≤ B := by
  induction hp with
  | ret a => intro l b k h; rcases l with _ | ⟨e, l⟩ <;> [simp [after] at h; cases e <;> simp [after] at h]
  | fail => intro l b k h; rcases l with _ | ⟨e, l⟩ <;> [simp [after] at h; cases e <;> simp [after] at h]
  | read _ ih =>
    intro l b k h
    rcases l with _ | ⟨e, l⟩
    · simp [after] at h
    · cases e <;> simp only [after, reduceCtorEq] at h
      exact ih _ l b k h
  | sample _ ih =>
    intro l b k h
    rcases l with _ | ⟨e, l⟩
    · simp [after] at h
    · cases e <;> simp only [after, reduceCtorEq] at h
      exact ih _ l b k h
  | grind hb _ ih =>
    intro l b k h
    rcases l with _ | ⟨e, l⟩
    · simp only [after, Option.some.injEq, VerifierProgram.grind.injEq] at h
      exact h.1 ▸ hb
    · cases e <;> simp only [after, reduceCtorEq] at h
      split at h
      · exact ih l b k h
      · cases h

theorem readScalars : ∀ n, ScalarLe B (readScalars n)
  | 0 => .ret _
  | n + 1 => (ScalarLe.read fun x ↦ .ret x).bind fun _ ↦ (readScalars n).bind fun _ ↦ .ret _

theorem grindProofOfWork {b : ℕ} (hb : b ≤ B) : ScalarLe B (grindProofOfWork b) := by
  unfold VerifierProgram.grindProofOfWork
  split_ifs
  · exact .ret _
  · exact .grind hb (.ret _)

/-- The plain sumcheck rounds of `d + 1` coefficients, their grinds within `B` bits. -/
theorem sumcheck {d : ℕ} (hg : grindingBits d ≤ B) :
    ∀ (n : ℕ) (claim : E), ScalarLe B (Iop.sumcheck claim (d + 1) (List.replicate n none))
  | 0, _ => .ret _
  | n + 1, claim =>
    (((ScalarLe.read fun x ↦ .ret x).bind fun _ ↦ (readScalars _).bind fun _ ↦
        (grindProofOfWork (by simpa using hg)).bind fun _ ↦ .ret _).bind fun _ ↦
      (ScalarLe.sample fun c ↦ .ret c).bind fun _ ↦ (sumcheck hg n _).bind fun _ ↦ .ret _)

end ScalarLe

/-! ## Sums over the cube and degrees -/

/-- The point of `E` a Boolean vector names, coordinate `0` first. -/
def boolList {m : ℕ} (b : Fin m → Bool) : List E := List.ofFn fun i ↦ if b i then 1 else 0

/-- **The sum over the cube** of `m` coordinates. -/
def cubeSum (f : List E → E) (m : ℕ) : E := ∑ b : Fin m → Bool, f (boolList b)

theorem cubeSum_zero (f : List E → E) : cubeSum f 0 = f [] := by
  simp [cubeSum, boolList]

/-- The sum over the cube splits on the first coordinate. -/
theorem cubeSum_succ (f : List E → E) (m : ℕ) :
    cubeSum f (m + 1) = cubeSum (fun l ↦ f (0 :: l)) m + cubeSum (fun l ↦ f (1 :: l)) m := by
  unfold cubeSum
  rw [← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]
  simp [boolList, List.ofFn_succ, Fin.consEquiv]

/-- **`f` has degree at most `d` in each of its `m` coordinates.** -/
def DegreeLE (m d : ℕ) (f : List E → E) : Prop :=
  ∀ l : List E, l.length = m → ∀ k < m, PolyLE d fun x ↦ f (l.set k x)

/-- The round polynomial: summed over the coordinates after the next, a function of degree at
most `d` in each coordinate has degree at most `d` in the next one. -/
theorem DegreeLE.round {m d : ℕ} {f : List E → E} (hf : DegreeLE m d f) {r : List E} {n : ℕ}
    (h : r.length + 1 + n = m) : PolyLE d fun x ↦ cubeSum (fun b ↦ f (r ++ x :: b)) n := by
  refine PolyLE.sum _ fun b _ ↦ ?_
  refine (hf (r ++ 0 :: boolList b) (by simp [boolList]; omega) r.length (by omega)).congr
    fun x ↦ ?_
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.set_cons_zero]

/-! ## The relations and the reduction -/

variable {O : Type}

/-- **The claimed sum is the sum of `Φ o` over the cube** of `m` coordinates. -/
def SumRel (Φ : O → List E → E) (m : ℕ) : ClaimRel O E := fun claim o ↦ cubeSum (Φ o) m = claim

/-- **The final claim is `Φ o` at the point.** -/
def EvalRel (Φ : O → List E → E) : ClaimRel O (List E × E) := fun r o ↦ Φ o r.1 = r.2

/-- **The sumcheck as a claim reduction**: `m` plain rounds of `d + 1` coefficients, from the
claimed sum to the challenges and the final claim. -/
def sumcheckReduction (m d : ℕ) : ClaimReduction E (List E × E) where
  prog claim := Iop.sumcheck claim (d + 1) (List.replicate m none)
  scalarOnly claim := (ScalarLe.sumcheck (B := grindingBits d) le_rfl m claim).scalarOnly

/-! ## Soundness -/

section Sound

variable (Φ : O → List E → E) {m d : ℕ}

/-- **The partial sums as a sumcheck family**: after the challenges `cv`, the claim is the sum of
`Φ o` over the remaining coordinates, the honest polynomial its coefficients in the next
coordinate, the rounds plain, no side condition. The oracle is read through the public data. -/
noncomputable def cubeFamily (m d : ℕ) : SumcheckRound.Family E O NoOracle Unit d where
  claim ctx j cv := cubeSum (fun b ↦ Φ ctx.1.1 (cv.toList ++ b)) (m - j)
  poly ctx j cv := toMessage d (coeffsOf d fun x ↦
    cubeSum (fun b ↦ Φ ctx.1.1 (cv.toList ++ x :: b)) (m - (j + 1)))
  weight _ _ := wireDomain none
  inv _ _ _ := True

/-- The partial sums' honest polynomials pass the plain check and evaluate to the next claim. -/
theorem cubeFamily_consistent (hf : ∀ o, DegreeLE m d (Φ o)) : (cubeFamily Φ m d).Consistent m where
  check ctx j cv hj := by
    have hp := (hf ctx.1.1).round (r := cv.toList) (n := m - (j + 1)) (by simp; omega)
    simp only [cubeFamily, SumcheckRound.weightedSum, wireDomain, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [evaluate_toMessage _ (length_coeffsOf _ _), evaluate_toMessage _ (length_coeffsOf _ _),
      polyEval_coeffsOf hp, polyEval_coeffsOf hp, show m - j = m - (j + 1) + 1 by omega,
      cubeSum_succ]
  next ctx j cv x hj := by
    have hp := (hf ctx.1.1).round (r := cv.toList) (n := m - (j + 1)) (by simp; omega)
    simp only [cubeFamily]
    rw [evaluate_toMessage _ (length_coeffsOf _ _), polyEval_coeffsOf hp, Vector.toList_push]
    simp only [List.append_assoc, List.singleton_append]

/-- **The invalid state after some rounds**: the running claim is not the sum over the `n`
remaining coordinates after the challenges `r`. -/
def Off (o : O) (n : ℕ) (r : List E) (claim : E) : Prop :=
  cubeSum (fun b ↦ Φ o (r ++ b)) n ≠ claim

variable {εmax T : ℝ≥0∞}

/-- **The plain sumcheck rounds**, `n` of them after the challenges `r`: from the invalid state
on the running claim to a false final claim at the point; each challenge charged `d/|E|`, the
continuation error on the last. The rounds are `sumcheckSpecC` on the partial sums' family at
the one candidate. -/
noncomputable def roundsSpec (o : O) (hd : 1 ≤ d) (hf : ∀ o, DegreeLE m d (Φ o))
    (he : roundError 1 d + T ≤ εmax) (n : ℕ) (r : List E) (claim : E) (h : r.length + n = m) :
    Spec (Iop.sumcheck claim (d + 1) (List.replicate n none)) (fun _ ↦ Off Φ o n r claim)
      (fun res _ ↦ Φ o (r ++ res.1) ≠ res.2) εmax (sumcheckEntry (List.replicate n none) T) T :=
  (sumcheckSpecC (cubeFamily Φ m d) candsOne (cubeFamily_consistent Φ hf)
    (fun _ _ _ _ hinv ↦ absurd trivial hinv) (candsStable_const _) candsBounded_one hd he o
    (List.replicate n none) r.length (vecOf r.length r) claim (by simp; omega)
    (fun _ _ ↦ by simp [cubeFamily])).mono
    (fun h' hp ↦ (historyInvalidState_one_iff _ _ h').2 fun hin ↦ hp (by
      have hc := hin.2
      simp only [cubeFamily, SumcheckRound.ctxOf, toList_vecOf r rfl,
        show m - r.length = n by omega] at hc
      exact hc.symm))
    (fun res h' hp hev ↦ by
      have hc := ((historyInvalidState_one_iff _ _ h').1 hp.2)
      refine hc ⟨trivial, ?_⟩
      simp only [cubeFamily, SumcheckRound.ctxOf, toList_vecOf r rfl, Nat.sub_self, cubeSum_zero,
        List.append_nil]
      rw [toList_vecOf _ (by simpa using hp.1)]
      exact hev.symm)
    le_rfl le_rfl le_rfl

end Sound

/-- The sumcheck may return from its start only with no round. -/
theorem sumcheckReduction_tail {m d : ℕ} (τ : ℝ≥0∞) :
    (sumcheckReduction m d).ContinuationCovers (sumcheckEntry (List.replicate m none) τ)
      (roundError 1 d + τ) τ := by
  intro claim l _ hr
  refine le_trans (mul_le_of_le_one_left zero_le (grindDiscount_le_one l)) ?_
  split_ifs with hl
  · subst hl
    cases m with
    | zero => exact min_le_right _ _
    | succ n =>
      exfalso
      obtain ⟨k, hk⟩ : ∃ k, (sumcheckReduction (n + 1) d).prog claim = .read k := ⟨_, rfl⟩
      obtain ⟨mm, a, hm, ha⟩ := hr
      rw [hk] at ha
      rcases mm with _ | ⟨e, mm⟩
      · simp [after] at ha
      · cases e with
        | read x => exact hm _ List.mem_cons_self (by simp [EndsMove])
        | _ => simp [after] at ha
  · exact (min_le_right _ _).trans le_add_self

/-- **The sumcheck is sound** from the claimed sum of a family of degree at most `d` in each of
its `m` coordinates to its value at the point, in every context: every challenge charged `d/|E|`,
the continuation error `τ` on the last, entry error `0` when there is a round. -/
theorem sumcheck_sound (Φ : O → List E → E) {m d : ℕ} (hd : 1 ≤ d) (hg : grindingBits d ≤ 64)
    (hf : ∀ o, DegreeLE m d (Φ o)) (τ : ℝ≥0∞) :
    (sumcheckReduction m d).Sound (fun _ ↦ True) (SumRel Φ m) (EvalRel Φ)
      (sumcheckEntry (List.replicate m none) τ) (roundError 1 d + τ) τ :=
  ClaimReduction.sound_of_spec
    (fun claim o ↦ (roundsSpec Φ o hd hf le_rfl m [] claim (by simp)).mono
      (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
    (fun claim ↦ (ScalarLe.sumcheck hg m claim).grind_le) (sumcheckReduction_tail τ)

/-! ## Completeness -/

/-- The honest running claim after the challenges `pre`: the sum over the remaining
coordinates. -/
noncomputable def runningClaim (Φ : O → List E → E) (m : ℕ) (o : O) (pre : List E) : E :=
  cubeSum (fun b ↦ Φ o (pre ++ b)) (m - pre.length)

/-- **The honest sumcheck prover**: per round the true round polynomial (`hSumcheck`). -/
noncomputable def sumcheckProver (Φ : O → List E → E) (m d : ℕ) (_ : E) (o : O) : Script Unit :=
  (hSumcheck (d + 1) (runningClaim Φ m o) (List.replicate m none) []).bind fun _ ↦ .ret ()

/-- **The sumcheck is complete**: from a true claimed sum, the honest prover makes the run return
a true final claim, whatever the challenges. -/
theorem sumcheck_complete (Φ : O → List E → E) {m d : ℕ} (hd : 1 ≤ d)
    (hf : ∀ o, DegreeLE m d (Φ o)) :
    (sumcheckReduction m d).Complete (SumRel Φ m) (EvalRel Φ) (sumcheckProver Φ m d) := by
  intro claim o hin chal h
  have hstart : runningClaim Φ m o [] = claim := by simpa [runningClaim, SumRel] using hin
  have hfol := follows_sumcheck (d + 1) (by omega) (runningClaim Φ m o) (List.replicate m none)
    [] (commits h)
    (fun ext hext ↦ by
      simp only [List.length_replicate] at hext
      refine ((hf o).round (r := ext) (n := m - ext.length - 1) (by omega)).congr fun x ↦ ?_
      simp only [runningClaim, List.nil_append, List.length_append, List.length_singleton,
        List.append_assoc, List.singleton_append]
      congr 1)
    (fun ext hext ↦ by
      simp only [List.length_replicate] at hext
      simp only [List.getElem_replicate, RoundSplit, runningClaim, List.nil_append,
        List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
      obtain ⟨n, hn⟩ : ∃ n, m - ext.length = n + 1 := ⟨m - ext.length - 1, by omega⟩
      rw [hn, cubeSum_succ, show m - (ext.length + 1) = n by omega])
  rw [hstart] at hfol
  have hfol' := Follows.bind (R := fun _ (_ : Unit) (b : List E × E) ↦
      Φ o b.1 = b.2) (F := fun _ ↦ Script.ret ()) (G := VerifierProgram.ret)
    (fun _ a b ⟨_, _, hl, hb⟩ ↦ by
      show Φ o b.1 = b.2
      rw [hb]
      simp [runningClaim, hl, cubeSum_zero]) _ _ _ hfol
  rw [VerifierProgram.bind_ret] at hfol'
  obtain ⟨y, hy, _, _, hy'⟩ := interact_of_follows chal _ _ h hfol'
  exact ⟨y, hy, hy'⟩

end

end Snark.Piop
