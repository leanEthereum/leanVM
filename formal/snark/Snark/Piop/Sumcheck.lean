/-
  Snark.Piop.Sumcheck

  The sumcheck as a claim reduction: a claimed sum over the cube of a family of bounded degree,
  reduced by the verifier program's plain sumcheck rounds to a claimed value at the point of its
  challenges.
-/

module

public import Iop.Interface.ClaimReduction.Basic
public import Snark.Gadgets.BusSpec
public import Snark.Gadgets.SumcheckComplete

/-!
# The sumcheck as a claim reduction

The verifier program's sumcheck (`Iop.sumcheck`, `crates/verifier/src/transcript.rs`) in plain mode, `m` rounds of round polynomials of degree at most `d` (`d + 1` coefficients, the linear one derived from the running claim), is a claim reduction (`sumcheckReduction m d`) from a claimed sum to the point of its challenges and a final claim. For a family `Φ o` of functions of `m` coordinates of degree at most `d` in each (`DegreeLE`), the oracle `o` being whatever the functions read:

* `SumRel Φ m`: the claim is the sum of `Φ o` over the cube (`cubeSum`);
* `EvalRel Φ`: the final claim is `Φ o` at the point.

`sumcheck_sound`: the reduction is sound from `SumRel` to `EvalRel` in every context, each challenge charged `roundError 1 d = d/|E|` (two distinct polynomials of degree at most `d` agree at `d` points at most, `card_agree_le`), with the follower's allowance `τ` charged on the last challenge, and lead `0` when there is a round (`sumcheckLead`, the first event is the prover's message). The doom is history-free: the running claim is not the sum over the remaining coordinates (`Off`). The rounds are those of `wireSumcheckSpec` (`Snark/Gadgets/BusSpec.lean`), on one oracle instead of a candidate set read off the first commitment, so with no context; the round polynomial's specification and the grinds are its (`readNSpec`, `grindKeepSpec`).

`sumcheck_complete`: the honest prover of `Snark/Gadgets/SumcheckComplete.lean` (`hSumcheck`), the running claim being the sum over the remaining coordinates, makes the run return a true final claim from a true sum.
-/

namespace Snark.Piop

open LeanVM.Parameters LeanVM.Protocol.Compile Iop Iop.VerifierProgram Polynomial
open Snark.EndToEnd.Front (roundError sumcheckLead sumcheckLead_le grindKeepSpec grindLead_le
  readNSpec sumE_eq_sum)
open Snark.EndToEnd.Complete (PolyLE hSumcheck follows_sumcheck RoundSplit)
open Iop.Whir.Complete (Follows interact_of_follows)
open Iop.Prover (Script)
open scoped ENNReal NNReal

@[expose] public section

/-! ## Tail cover -/

/-- **The rounds that may return cover an allowance within both errors.** -/
theorem _root_.Iop.ClaimReduction.TailCovers.of_le {X Y : Type} {R : ClaimReduction X Y}
    {L ε τ : ℝ≥0∞} (hL : τ ≤ L) (hε : τ ≤ ε) : R.TailCovers L ε τ := fun _ l _ _ ↦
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

/-- **Two polynomial functions of degree at most `d` with different sums over `{0, 1}` agree at
`d` points at most.** -/
theorem card_agree_le {d : ℕ} {f g : E → E} (hf : PolyLE d f) (hg : PolyLE d g)
    (hne : f 0 + f 1 ≠ g 0 + g 1) : (Finset.univ.filter fun c ↦ f c = g c).card ≤ d := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  have h0 : P - Q ≠ 0 := fun h ↦ hne (by
    rw [sub_eq_zero] at h
    simp [hfP, hgQ, h])
  refine (card_le_degree_of_subset_roots (p := P - Q) ?_).trans
    ((natDegree_sub_le P Q).trans (max_le hP hQ))
  intro x hx
  rw [Finset.mem_val, Finset.mem_filter] at hx
  rw [mem_roots h0, IsRoot, eval_sub, ← hfP, ← hgQ, hx.2, sub_self]

/-- A coefficient list of length `d + 1` is a polynomial function of degree at most `d`. -/
theorem polyLE_polyEval {d : ℕ} {msg : List E} (hlen : msg.length = d + 1) :
    PolyLE d (polyEval msg) :=
  ⟨∑ i ∈ Finset.range (d + 1), C (msg.getD i 0) * X ^ i,
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
    fun x ↦ by
      rw [Snark.EndToEnd.Complete.polyEval_eq_sum, hlen]
      simp [Polynomial.eval_finsetSum]⟩

/-- `d/|E|` as the round error of one candidate. -/
theorem roundError_one_eq (d : ℕ) : roundError 1 d = (d : ℝ≥0∞) / Fintype.card E := by
  rw [roundError, Nat.cast_one, one_mul, Nat.card_eq_fintype_card,
    ENNReal.coe_div (by simp [Fintype.card_ne_zero]), ENNReal.coe_natCast, ENNReal.coe_natCast]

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

variable (Φ : O → List E → E) (o : O) {m d : ℕ}

/-- **Doom after some rounds**: the running claim is not the sum over the `n` remaining
coordinates after the challenges `r`. -/
def Off (n : ℕ) (r : List E) (claim : E) : Prop := cubeSum (fun b ↦ Φ o (r ++ b)) n ≠ claim

/-- What a plain round polynomial gives: `d + 1` coefficients whose values at `0` and `1` sum to
the running claim, and `P` kept. -/
def PlainPost (d : ℕ) (claim : E) (P : List Ev → Prop) (msg : List E) (h : List Ev) : Prop :=
  msg.length = d + 1 ∧ polyEval msg 0 + polyEval msg 1 = claim ∧ P h

variable {εmax T : ℝ≥0∞}

/-- **A plain round polynomial** keeps a property of the history that every extension keeps, and
returns `d + 1` coefficients that pass the round's check. It starts with a read: lead `0`. -/
noncomputable def plainRoundSpec (P : List Ev → Prop) (hP : ∀ h l, P h → P (h ++ l))
    (hd : 1 ≤ d) (claim : E) (hT : T ≤ εmax) :
    Spec (sumcheckRoundPoly (d + 1) claim none) P (PlainPost d claim P) εmax 0 T :=
  (Spec.readE (Post := fun _ h ↦ P h) (fun h₀ _ hp ↦ hP h₀ _ hp)
    ((grindLead_le _ T).trans hT)).bind' fun c ↦
    (readNSpec P (fun h _ hp ↦ hP h _ hp) ((grindLead_le _ T).trans hT) (d + 1 - 2)).bind'
      fun tail ↦
      (grindKeepSpec (fun h ↦ tail.length = d + 1 - 2 ∧ P h) (fun _ l hp ↦ ⟨hp.1, hP _ l hp.2⟩)
        (grindingBits (d + 1 - 1)) hT).bind' fun _ ↦
      (Spec.ret (Post := PlainPost d claim P) (c :: (claim + sumE tail) :: tail)).mono
        (fun _ hp ↦ ⟨by simp [hp.1]; omega, by
          rw [Snark.EndToEnd.Front.polyEval_zero, Snark.EndToEnd.Front.polyEval_one]
          simp only [List.sum_cons, sumE_eq_sum]
          linear_combination (CharTwo.add_self_eq_zero c) + CharTwo.add_self_eq_zero tail.sum,
          hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **A round's challenge** escapes doom with probability at most `d/|E|`: the round polynomial
received passes the check while the true one does not, and two polynomials of degree at most
`d` agree at `d` points at most. -/
noncomputable def challengeSpec (hf : DegreeLE m d (Φ o)) {r : List E} {n : ℕ}
    (h : r.length + 1 + n = m) (claim : E) (msg : List E) :
    Spec sampleChallenge (PlainPost d claim (fun _ ↦ Off Φ o (n + 1) r claim) msg)
      (fun c _ ↦ Off Φ o n (r ++ [c]) (polyEval msg c)) εmax (roundError 1 d + T) T :=
  Spec.sampleE (roundError 1 d) fun _ ⟨hlen, hchk, hoff⟩ ↦ by
    have hcard := card_agree_le (hf.round h) (polyLE_polyEval hlen) (by
      rw [hchk]
      have := cubeSum_succ (fun b ↦ Φ o (r ++ b)) n
      simpa [Off] using fun he ↦ hoff (this.trans he))
    rw [roundError_one_eq, ENNReal.div_eq_inv_mul]
    gcongr
    refine le_trans (Nat.cast_le.2 (le_trans (Finset.card_le_card fun c hc ↦ ?_) hcard)) le_rfl
    simp only [Off, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc ⊢
    simpa using hc

/-- **The plain sumcheck rounds**, `n` of them after the challenges `r`: from doom on the running
claim to a false final claim at the point; each challenge charged `d/|E|`, the follower's
allowance on the last. -/
noncomputable def roundsSpec (hd : 1 ≤ d) (hf : DegreeLE m d (Φ o))
    (he : roundError 1 d + T ≤ εmax) :
    (n : ℕ) → (r : List E) → (claim : E) → r.length + n = m →
      Spec (Iop.sumcheck claim (d + 1) (List.replicate n none)) (fun _ ↦ Off Φ o n r claim)
        (fun res _ ↦ Φ o (r ++ res.1) ≠ res.2) εmax (sumcheckLead (List.replicate n none) T) T
  | 0, r, claim, _ =>
    (Spec.ret (Post := fun res _ ↦ Φ o (r ++ res.1) ≠ res.2) ([], claim)).mono
      (fun _ hp ↦ by simpa [Off, cubeSum_zero] using hp) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, r, claim, h =>
    (plainRoundSpec (T := roundError 1 d + sumcheckLead (List.replicate n none) T)
      (fun _ ↦ Off Φ o (n + 1) r claim) (fun _ _ hp ↦ hp) hd claim
      (le_trans (by gcongr; exact sumcheckLead_le _ T) he)).bind' fun msg ↦
      (challengeSpec Φ o hf (n := n) (by omega) claim msg).bind' fun c ↦
        (roundsSpec hd hf he n (r ++ [c]) (polyEval msg c) (by simp; omega)).bind'
          fun ⟨pt, fin⟩ ↦ (Spec.ret (Post := fun res _ ↦ Φ o (r ++ res.1) ≠ res.2)
            (c :: pt, fin)).mono (fun _ hp ↦ by simpa using hp) (fun _ _ h ↦ h) le_rfl le_rfl
              le_rfl

end Sound

/-- The sumcheck may return from its start only with no round. -/
theorem sumcheckReduction_tail {m d : ℕ} (τ : ℝ≥0∞) :
    (sumcheckReduction m d).TailCovers (sumcheckLead (List.replicate m none) τ)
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
the follower's allowance `τ` on the last, lead `0` when there is a round. -/
theorem sumcheck_sound (Φ : O → List E → E) {m d : ℕ} (hd : 1 ≤ d) (hg : grindingBits d ≤ 64)
    (hf : ∀ o, DegreeLE m d (Φ o)) (τ : ℝ≥0∞) :
    (sumcheckReduction m d).Sound (fun _ ↦ True) (SumRel Φ m) (EvalRel Φ)
      (sumcheckLead (List.replicate m none) τ) (roundError 1 d + τ) τ :=
  ClaimReduction.sound_of_spec
    (fun claim o ↦ (roundsSpec Φ o hd (hf o) le_rfl m [] claim (by simp)).mono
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
