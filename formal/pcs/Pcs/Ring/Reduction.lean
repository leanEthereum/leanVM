/-
  Pcs.Ring.Reduction

  Ring switching specified in the doom calculus, from 64 bit-slice claims to the switched claim
  with its sixteen challenges one group, and as a claim reduction on a column of words: sound and
  complete.
-/

module

public import Pcs.RingVerifier
public import Pcs.Statement.RingReduction
public import Iop.Interface.ClaimReduction.Basic
public import Iop.RoundByRound.SpecRules.Leaves
public import Iop.RoundByRound.Script
import Iop.RoundByRound.Prob
import Common.Field

/-!
# Ring switching as a specification and as a claim reduction

`ringSwitch point s` (`crates/verifier/src/ring_switch.rs`; Annex A) grinds `batchGrindingBits = 13` bits, draws sixteen challenges `f_0..f_7, g_0..g_7`, and returns the target `Σ_i x^i Φ(s_i)` and the weight of `Φ(eq(point, ·))`, `Φ = frobPhi 8 f g` (`Ring.ringSwitch_eq`). The challenges the follower draws first (the stacked opening's batching challenge `λ`) are under the same grind: the sixteen and they are one group.

The bound of Annex A §A.4 holds for the sixteen jointly, not challenge by challenge (`f` is drawn before `g`, and a single challenge can cancel a nonzero family's first pairing): slice claims `s ≠ ẑ` meet the honest value at a fraction `2/|E|` of the challenge lists (`Ring.ringBad_ratio_le`). So the phase is one `Spec.ofNoMove` over the sixteen, after the grind (`Spec.grindPos`), with lead `L₀ · 2/|E|` plus the follower's.

## The specification

It is stated for a set `S` of candidates, a predicate `G` of the claims they must also meet, each candidate's true slices `z q`, and a reading `RC` of the returned ring claim on a candidate, assumed to hold only at a bad challenge list (`RingClaimBad`):

* `RingPre`: no candidate meets `G` with true slices equal to the claims;
* `RingPost`: no candidate meets `G` and the ring claim;
* `escRet_ring_le`: the group escapes with probability at most `L₀ · 2/|E|`;
* `ringSpec`: the phase.

## The claim reduction

On a column `col` of words on `n + 6` variables (`Pcs/Statement/RingReduction.lean`):

* `sum_eqEval_frob`: the column paired with `eq(point^(2^k), ·)` is `Σ_i x^i ẑ_i(point)^(2^k)`, `ẑ_i` the extension of bit slice `i` (`bitSliceExt`): a word is its bits packed by the powers of `x` (`ofK_eq_sum_bitOf`), and the Frobenius fixes bits and raises the equality weights;
* `sum_ringWeight_mul`: so the column paired with the program's weight at the drawn map is `Σ_i x^i Φ(ẑ_i(point))`, and the weighted claim holds only at a bad challenge list (`ringClaimBad_col`);
* `ringSwitchSound_holds`: ring switching is sound, `ringSpec` at the one candidate `col`, its one proof of work of 13 bits and its only round that may return the one after it;
* `ringSwitchComplete_holds`: and complete, the target at true slices being the honest value (`Ring.ringTarget_eq`).
-/

namespace Pcs.Ring

open LeanVM.Parameters Iop Iop.VerifierProgram

@[expose] public section

/-- **The challenges, then a return**: after any events, `sampleChallenges n` followed by a
return has drawn only challenges and stands at no prover move. -/
theorem after_sampleChallenges_ret {β : Type} (k : List E → β) :
    ∀ (n : ℕ) {l : List Ev} {q : VerifierProgram β},
      ((sampleChallenges n).bind fun ch ↦ .ret (k ch)).after l = some q →
        (∀ e ∈ l, ∃ c, e = Ev.sample c) ∧ ¬ q.IsMove
  | 0, l, q, h => by
    cases l with
    | nil =>
      simp only [after, Option.some.injEq] at h
      subst h
      exact ⟨by simp, by simp [sampleChallenges, IsMove]⟩
    | cons e l => cases e <;> simp [sampleChallenges, after] at h
  | n + 1, l, q, h => by
    have he : (sampleChallenges (n + 1)).bind (fun ch ↦ .ret (k ch)) =
        .sample fun c ↦ (sampleChallenges n).bind fun ch ↦ .ret (k (c :: ch)) := by
      show VerifierProgram.sample (fun c ↦ ((sampleChallenges n).bind fun xs ↦
        VerifierProgram.ret (c :: xs)).bind fun ch ↦ VerifierProgram.ret (k ch)) = _
      congr 1
      funext c
      rw [VerifierProgram.bind_assoc]
      rfl
    rw [he] at h
    cases l with
    | nil =>
      simp only [after, Option.some.injEq] at h
      subst h
      exact ⟨by simp, by simp [IsMove]⟩
    | cons e l =>
      cases e with
      | sample c =>
        simp only [after] at h
        obtain ⟨hl, hq⟩ := after_sampleChallenges_ret (fun ch ↦ k (c :: ch)) n h
        refine ⟨fun e he ↦ ?_, hq⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨c, rfl⟩
        · exact hl e he
      | _ => simp [after] at h

end
end Pcs.Ring

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters Pcs.Parameters LeanVM.Protocol.Compile Iop Pcs.Ring Iop.VerifierProgram Pcs
open scoped ENNReal

@[expose] public section

/-! ## The Frobenius of `E` and the weight -/

/-- The Frobenius `b ↦ b^(2^k)` is additive. -/
theorem ring_frob_add (a b : E) (k : ℕ) : (a + b) ^ 2 ^ k = a ^ 2 ^ k + b ^ 2 ^ k :=
  add_pow_char_pow a b 2 k

/-- The Frobenius commutes with finite sums. -/
theorem ring_frob_sum {ι : Type} (s : Finset ι) (f : ι → E) (k : ℕ) :
    (∑ i ∈ s, f i) ^ 2 ^ k = ∑ i ∈ s, f i ^ 2 ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ring_frob_add, ih]

/-- **The program's weight is `Σ_k c_k eq(r^(2^k), ·)`** (`Ring.ringWeight_fold`). -/
theorem ringWeight_eq_sum (r y cs : List E) :
    Verifier.ringWeight r y cs =
      ∑ k ∈ Finset.range cs.length, cs.getD k 0 * eqEval (r.map (· ^ 2 ^ k)) y := by
  rw [Verifier.ringWeight, Ring.ringWeight_fold, zero_add, idxSum_eq_sum_range]

/-! ## The specification -/

section Ring

variable {β : Type} (S : Set β) (G : β → Prop) (z : β → Fin 64 → E) (sv : Fin 64 → E)
  (RC : E × (List E → E) → β → Prop)

/-- What `ringSwitch point (List.ofFn sv)` returns at the challenge list `ch`. -/
def ringResult (point : List E) (sv : Fin 64 → E) (ch : List E) : E × (List E → E) :=
  (ringTarget (List.ofFn sv) (ch.take 8) (ch.drop 8),
    fun r' ↦ Verifier.ringWeight point r' (ringCoefficients (ch.take 8) (ch.drop 8)))

/-- The ring switch is the grind, then the challenges and the result. -/
theorem ringSwitch_eq_result (point : List E) (sv : Fin 64 → E) :
    Verifier.ringSwitch point (List.ofFn sv) =
      (grindProofOfWork Whir.batchGrindingBits).bind fun _ ↦
        (sampleChallenges 16).bind fun ch ↦ ret (ringResult point sv ch) :=
  ringSwitch_eq point _

/-- The reading of the ring claim holds only at bad challenge lists. -/
def RingClaimBad (point : List E) : Prop :=
  ∀ q ch, ch.length = 16 → RC (ringResult point sv ch) q → RingBad (List.ofFn sv) (z q) ch

/-- **Ring switching's precondition**: no candidate meets `G` with its true slices equal to the
claimed ones. -/
def RingPre (_ : List Ev) : Prop := ∀ q ∈ S, ¬ (G q ∧ z q = sv)

/-- **Ring switching's postcondition**: no candidate meets `G` and the returned ring claim. -/
def RingPost (r : E × (List E → E)) (_ : List Ev) : Prop := ∀ q ∈ S, ¬ (G q ∧ RC r q)

open Classical in
/-- **The group's escape**: from `RingPre`, the sixteen challenges reach `RingPost`'s failure with
probability at most `L₀ · 2/|E|`, a union over the candidates of `Ring.ringBad_ratio_le`. -/
theorem escRet_ring_le {point : List E} (hRC : RingClaimBad z sv RC point) (hS : S.Finite)
    {L₀ : ℕ} (hL : S.ncard ≤ L₀) (h₀ : List Ev) (hpre : RingPre S G z sv h₀) :
    escRet (RingPost S G RC) h₀ [] ((sampleChallenges 16).bind fun ch ↦ ret (ringResult point sv ch))
      ≤ L₀ * (2 / Fintype.card E) := by
  unfold escRet
  rw [Whir.Sound.retExp_bind]
  have hret : (fun (ch : List E) (h : List Ev) ↦ retExp (fun a h ↦ if RingPost S G RC a h then
      (0 : ℝ≥0∞) else 1) h [] (ret (ringResult point sv ch))) =
      fun ch _ ↦ if RingPost S G RC (ringResult point sv ch) [] then 0 else 1 := by
    funext ch h
    simp [retExp, RingPost]
  rw [hret, Whir.Sound.retExp_sampleN]
  set T := hS.toFinset
  -- The bad event is covered by the candidates' bad events.
  have hcover : ∀ f : Fin 16 → E,
      (if RingPost S G RC (ringResult point sv (List.ofFn f)) [] then 0 else 1 : ℝ≥0∞) ≤
        ∑ q ∈ T, (if RingBad (List.ofFn sv) (z q) (List.ofFn f) ∧ z q ≠ sv then 1 else 0) := by
    intro f
    split_ifs with hp
    · exact zero_le
    · simp only [RingPost, not_forall, not_not, exists_prop] at hp
      obtain ⟨q, hq, hG, hr⟩ := hp
      have hz : z q ≠ sv := fun h ↦ hpre q hq ⟨hG, h⟩
      have hb := hRC q (List.ofFn f) (List.length_ofFn) hr
      refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦
        (if RingBad (List.ofFn sv) (z q) (List.ofFn f) ∧ z q ≠ sv then (1 : ℝ≥0∞) else 0))
        (fun _ _ ↦ zero_le) (hS.mem_toFinset.2 hq))
      split_ifs with h
      · exact le_rfl
      · exact absurd ⟨hb, hz⟩ h
  calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 16 * ∑ f : Fin 16 → E, _
      ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 16 * ∑ f : Fin 16 → E, ∑ q ∈ T,
          (if RingBad (List.ofFn sv) (z q) (List.ofFn f) ∧ z q ≠ sv then (1 : ℝ≥0∞) else 0) := by
        gcongr with f; exact hcover f
    _ = ∑ q ∈ T, (Fintype.card E : ℝ≥0∞)⁻¹ ^ 16 * ∑ f : Fin 16 → E,
          (if RingBad (List.ofFn sv) (z q) (List.ofFn f) ∧ z q ≠ sv then (1 : ℝ≥0∞) else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _q ∈ T, 2 / (Fintype.card E : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        by_cases hz : z q = sv
        · simp [hz]
        · have hz' : sv ≠ z q := Ne.symm hz
          simpa [hz] using ringBad_ratio_le hz'
    _ = T.card * (2 / Fintype.card E) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L₀ * (2 / Fintype.card E) := by
        gcongr
        rw [← Set.ncard_eq_toFinset_card S hS]
        exact_mod_cast hL

variable {εmax T : ℝ≥0∞}

/-- **Ring switching's specification**: from `RingPre` to `RingPost`, the grind's boundary
discounting the group's escape `L₀ · 2/|E|` and the follower's lead `T` (the opening's `λ`).
Lead `0`. -/
noncomputable def ringSpec {point : List E} (hRC : RingClaimBad z sv RC point) (hS : S.Finite)
    {L₀ : ℕ} (hL : S.ncard ≤ L₀) (he : (L₀ : ℝ≥0∞) * (2 / Fintype.card E) < 1)
    (hε : (2 : ℝ≥0∞)⁻¹ ^ Whir.batchGrindingBits * (L₀ * (2 / Fintype.card E) + T) ≤ εmax) :
    Spec (Verifier.ringSwitch point (List.ofFn sv)) (RingPre S G z sv) (RingPost S G RC) εmax 0 T :=
  Spec.congr (ringSwitch_eq_result point sv).symm <|
    (Spec.grindPos (Post := fun _ h ↦ RingPre S G z sv h) (by decide) (fun _ h ↦ h) hε).bind
      fun _ ↦ Spec.ofNoMove (fun _ ha ↦ (after_sampleChallenges_ret _ 16 ha).2) he
        fun h₀ hpre ↦ escRet_ring_le S G z sv RC hRC hS hL h₀ hpre

end Ring

end
end LeanVM.Protocol.EndToEnd.Front

namespace Pcs.Ring

open LeanVM.Parameters Pcs.Parameters Iop Iop.EndToEnd Iop.VerifierProgram Pcs
open LeanVM.Protocol.EndToEnd.Front (ring_frob_add ring_frob_sum ringWeight_eq_sum ringResult
  RingClaimBad ringSpec)
open Iop.Whir.Complete
open scoped ENNReal

@[expose] public section

/-! ## The column -/

/-- The Frobenius fixes a bit. -/
theorem ite_one_zero_frob (p : Prop) [Decidable p] (k : ℕ) :
    (if p then (1 : E) else 0) ^ 2 ^ k = if p then 1 else 0 := by
  split_ifs <;> simp

/-- **The Frobenius passes through `eq` at a point of bits**: `eq(a, b)^(2^k) = eq(a^(2^k), b)`. -/
theorem eqEval_pow_frob (k : ℕ) :
    ∀ (a b : List E), (∀ y ∈ b, y ^ 2 ^ k = y) →
      eqEval a b ^ 2 ^ k = eqEval (a.map (· ^ 2 ^ k)) b
  | [], _, _ => by simp [eqEval_eq_prod]
  | _ :: _, [], _ => by simp [eqEval_eq_prod]
  | x :: a, y :: b, hb => by
    have ih := eqEval_pow_frob k a b fun z hz ↦ hb z (List.mem_cons_of_mem _ hz)
    have h1 : eqEval (x :: a) (y :: b) = (1 + x + y) * eqEval a b := by
      rw [eqEval_eq_prod, eqEval_eq_prod, List.zipWith_cons_cons, List.prod_cons]
    have h2 : eqEval ((x :: a).map (· ^ 2 ^ k)) (y :: b) =
        (1 + x ^ 2 ^ k + y) * eqEval (a.map (· ^ 2 ^ k)) b := by
      rw [List.map_cons, eqEval_eq_prod, eqEval_eq_prod, List.zipWith_cons_cons, List.prod_cons]
    rw [h1, h2, mul_pow, ih, ring_frob_add, ring_frob_add, one_pow, hb y List.mem_cons_self]

/-- The Frobenius passes through `eq` at a cube point. -/
theorem eqEval_boolPoint_frob (a : List E) (m u k : ℕ) :
    eqEval a (boolPoint m u) ^ 2 ^ k = eqEval (a.map (· ^ 2 ^ k)) (boolPoint m u) := by
  refine eqEval_pow_frob k a _ fun y hy ↦ ?_
  simp only [boolPoint, List.mem_map] at hy
  obtain ⟨i, -, rfl⟩ := hy
  exact ite_one_zero_frob _ k

/-- **The column at `point^(2^k)` packs the slices' Frobenius**:
`Σ_u eq(point^(2^k), u) col(u) = Σ_i x^i ẑ_i(point)^(2^k)`. -/
theorem sum_eqEval_frob (n : ℕ) (col : ℕ → K) (pt : List E) (k : ℕ) :
    ∑ u ∈ Finset.range (2 ^ (n + 6)), eqEval (pt.map (· ^ 2 ^ k)) (boolPoint (n + 6) u) *
        ofK (col u) =
      ∑ i : Fin 64, ringW i * bitSliceExt n col pt i ^ 2 ^ k := by
  simp only [bitSliceExt, ring_frob_sum, mul_pow, ite_one_zero_frob, eqEval_boolPoint_frob,
    ofK_eq_sum_bitOf, bitOf, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

/-- **The weighted claim at the drawn map**: the column paired with the program's weight at
`Φ = frobPhi 8 f g` is `Σ_i x^i Φ(ẑ_i(point))`. -/
theorem sum_ringWeight_mul (n : ℕ) (col : ℕ → K) (pt : List E) (f g : Fin 8 → E) :
    ∑ u ∈ Finset.range (2 ^ (n + 6)), Verifier.ringWeight pt (boolPoint (n + 6) u)
        (ringCoefficients (List.ofFn f) (List.ofFn g)) * ofK (col u) =
      ∑ i : Fin 64, ringW i * frobPhi 8 f g (bitSliceExt n col pt i) := by
  simp only [ringWeight_eq_sum, length_ringCoefficients, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ k ∈ Finset.range 64,
      ∑ u ∈ Finset.range (2 ^ (n + 6)), (ringCoefficients (List.ofFn f) (List.ofFn g)).getD k 0 *
          eqEval (pt.map (· ^ 2 ^ k)) (boolPoint (n + 6) u) * ofK (col u) =
        (ringCoefficients (List.ofFn f) (List.ofFn g)).getD k 0 *
          ∑ i : Fin 64, ringW i * bitSliceExt n col pt i ^ 2 ^ k := fun k _ ↦ by
    rw [← sum_eqEval_frob, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [Finset.sum_congr rfl e]
  simp only [frobPhi_eq_idxSum, idxSum_eq_sum_range, length_ringCoefficients, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **The weighted claim holds only at bad challenge lists**, against the true slices. -/
theorem ringClaimBad_col (n : ℕ) (pt : List E) (sv : Fin 64 → E) :
    RingClaimBad (fun col i ↦ bitSliceExt n col pt i) sv (fun r col ↦ RingClaimHolds n r col) pt := by
  intro col ch hch hq
  rw [ringBad_iff hch]
  simp only [RingClaimHolds, ringResult, take_eq_ofFn_fOf hch, drop_eq_ofFn_gOf hch] at hq
  rw [← hq, sum_ringWeight_mul]

/-- **True slices make a true weighted claim**: at any sixteen challenges, the target at the true
slices is the column paired with the weight. -/
theorem ringClaimHolds_of_slices {n : ℕ} {x : List E × List E} {col : ℕ → K}
    (hx : RingSlicesHold n x col) {ch : List E} (hch : ch.length = 16) :
    RingClaimHolds n (ringTarget x.2 (ch.take 8) (ch.drop 8),
      fun r' ↦ Verifier.ringWeight x.1 r' (ringCoefficients (ch.take 8) (ch.drop 8))) col := by
  obtain ⟨hlen, hs⟩ := hx
  have hsv : x.2 = List.ofFn fun i : Fin 64 ↦ bitSliceExt n col x.1 i := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have := hs i (by simpa using h2)
    rw [List.getD_eq_getElem _ _ h1] at this
    rw [this, List.getElem_ofFn]
  simp only [RingClaimHolds, take_eq_ofFn_fOf hch, drop_eq_ofFn_gOf hch]
  rw [sum_ringWeight_mul, hsv, ringTarget_eq]

/-! ## The program's histories -/

/-- The program is the grind, then the challenges and a return. -/
theorem ringSwitch_eq_grind (point s : List E) :
    Verifier.ringSwitch point s = .grind Whir.batchGrindingBits
      ((sampleChallenges 16).bind fun ch ↦ .ret (ringTarget s (ch.take 8) (ch.drop 8),
        fun r' ↦ Verifier.ringWeight point r' (ringCoefficients (ch.take 8) (ch.drop 8)))) := by
  rw [ringSwitch_eq]
  rfl

/-- **The program's histories**: the empty one, or the grind followed by challenges, standing at no
prover move. -/
theorem ringSwitch_after {point s : List E} {l : List Ev} {q : VerifierProgram (E × (List E → E))}
    (h : (Verifier.ringSwitch point s).after l = some q) :
    l = [] ∨ ∃ l₁, l = Ev.grind Whir.batchGrindingBits :: l₁ ∧ (∀ e ∈ l₁, ∃ c, e = Ev.sample c) ∧
      ¬ q.IsMove := by
  rw [ringSwitch_eq_grind] at h
  cases l with
  | nil => exact .inl rfl
  | cons e l =>
    refine .inr ?_
    cases e with
    | grind b =>
      simp only [after] at h
      split_ifs at h with hb
      subst hb
      exact ⟨l, rfl, after_sampleChallenges_ret _ 16 h⟩
    | _ => simp [after] at h

/-! ## Soundness and completeness -/

/-- `2/|E| < 1`. -/
theorem two_div_card_lt_one : (2 : ℝ≥0∞) / Fintype.card E < 1 := by
  rw [LeanVM.Protocol.card_E, ENNReal.div_lt_iff (by simp) (by simp), one_mul]
  exact_mod_cast (by norm_num : (2 : ℕ) < 2 ^ 128)

/-- **Ring switching's specification at a column**: `ringSpec` at the one candidate `col`, from
false slice claims (64 of them) to a false weighted claim. -/
noncomputable def ringReductionSpec (n : ℕ) (τ : ℝ≥0∞) (x : List E × List E) (col : ℕ → K) :
    Spec (ringReduction.prog x)
      (fun _ ↦ True ∧ ¬ (x.2.length = 64 → RingSlicesHold n x col))
      (fun y _ ↦ ¬ RingClaimHolds n y col)
      ((2 : ℝ≥0∞)⁻¹ ^ Whir.batchGrindingBits * (2 / Fintype.card E + τ)) 0 τ :=
  if hlen : x.2.length = 64 then
    have hsv : List.ofFn (fun i : Fin 64 ↦ x.2.getD i 0) = x.2 := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      rw [List.getElem_ofFn]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    ((ringSpec {col} (fun _ ↦ True) (fun c i ↦ bitSliceExt n c x.1 i) (fun i ↦ x.2.getD i 0)
        (fun r c ↦ RingClaimHolds n r c) (ringClaimBad_col n x.1 _) (Set.finite_singleton col)
        (L₀ := 1) (by simp) (by rw [Nat.cast_one, one_mul]; exact two_div_card_lt_one)
        (T := τ) (by rw [Nat.cast_one, one_mul])).congr (by rw [hsv]; rfl)).mono
      (fun _ hp q hq hz ↦ hp.2 fun _ ↦ ⟨hlen, fun i hi ↦ by
        rw [Set.mem_singleton_iff.1 hq] at hz
        exact (congrFun hz.2 ⟨i, hi⟩).symm⟩)
      (fun _ _ hp ho ↦ hp col rfl ⟨trivial, ho⟩) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hp.2 fun h ↦ absurd h hlen) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **Ring switching is sound** (`Pcs.RingSwitchSound`). -/
theorem ringSwitchSound_holds : RingSwitchSound := by
  intro n τ
  refine ClaimReduction.sound_of_spec (fun x col ↦ ringReductionSpec n τ x col) ?_ ?_
  · intro x l b k h
    rcases ringSwitch_after h with rfl | ⟨l₁, -, -, hq⟩
    · change (Verifier.ringSwitch x.1 x.2).after [] = _ at h
      rw [ringSwitch_eq_grind] at h
      simp only [after, Option.some.injEq, VerifierProgram.grind.injEq] at h
      rw [← h.1]
      decide
    · exact absurd trivial hq
  · rintro x l hl ⟨m, a, hm, ha⟩
    rcases ringSwitch_after ha with he | ⟨l₁, he, hs, -⟩
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he
      change (Verifier.ringSwitch x.1 x.2).after [] = _ at ha
      rw [ringSwitch_eq_grind] at ha
      simp [after] at ha
    · cases l with
      | nil =>
        rw [List.nil_append] at he
        subst he
        exact absurd (by simp [EndsMove]) (hm _ List.mem_cons_self)
      | cons e l₂ =>
        obtain ⟨rfl, hl₁⟩ := List.cons.inj he
        have hne : Ev.grind Whir.batchGrindingBits :: l₂ ≠ [] := List.cons_ne_nil _ _
        rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₃, y, rfl⟩
        · have h13 : min (grindBits [Ev.grind Whir.batchGrindingBits]) 64 =
              Whir.batchGrindingBits := rfl
          simp only [hne, ↓reduceIte, grindDiscount, h13]
          gcongr
          exact (min_le_right _ _).trans le_add_self
        · obtain ⟨c, rfl⟩ := hs y (by rw [← hl₁]; simp)
          rcases hl with h | h
          · exact absurd h hne
          · rw [EndsMove, List.concat_eq_append, ← List.cons_append, List.getLast?_append,
              List.getLast?_singleton, Option.some_or] at h
            exact False.elim h

attribute [local irreducible] Follows in
/-- **The honest script follows ring switching** wherever the slice claims hold, to a weighted claim
that holds. -/
theorem follows_ringScript {n : ℕ} {x : List E × List E} {col : ℕ → K}
    (hx : RingSlicesHold n x col) (cs : Commits) :
    Follows (fun _ _ b ↦ RingClaimHolds n b col) (ringScript x col)
      (Verifier.ringSwitch x.1 x.2) cs := by
  rw [ringSwitch_eq, ringScript, show 2 * Verifier.ringMapWidth = 16 from rfl]
  refine Follows.bind (fun _ _ _ _ ↦ ?_) _ _ _ (Follows.grindBits_grindP _ cs)
  refine Follows.bind (fun _ _ ch hc ↦ ?_) _ _ _ (Follows.sampleN_sampleN _ 16)
  exact Follows.ret_ret (ringClaimHolds_of_slices hx hc.2.2)

attribute [local irreducible] Follows in
/-- **Ring switching is complete** (`Pcs.RingSwitchComplete`). -/
theorem ringSwitchComplete_holds : RingSwitchComplete := by
  intro n x col hx chal h
  obtain ⟨b, hb, -, -, hR⟩ := interact_of_follows chal (ringScript x col)
    (Verifier.ringSwitch x.1 x.2) h (follows_ringScript hx _)
  exact ⟨b, hb, hR⟩

end
end Pcs.Ring
