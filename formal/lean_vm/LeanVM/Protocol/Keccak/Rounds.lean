/-
  LeanVM.Protocol.Keccak.Rounds

  Sumcheck rounds of the verifier program as specifications over doom "no candidate is alive":
  the round polynomial's reads, Schwartz–Zippel for its challenge, the plain rounds
  (`sumcheck … none`) and the equality-mode rounds of `keccakPackRounds`.
-/

module

import LeanVM.Protocol.Keccak.Multilinear
public import LeanVM.Protocol.EndToEnd.Front.FlockMech
public import LeanVM.Protocol.Verifier.KeccakPack
public import LeanVM.Protocol.EndToEnd.Complete.PolyLE
import LeanVM.Protocol.Keccak.Linear

/-!
# Sumcheck rounds as specifications

A sumcheck is stated for a family `F q acc` of claims, one per candidate `q` and per list `acc`
of challenges drawn so far: the running claim should be `F q acc`. The family is a valid
sumcheck family when, for each `acc`, `x ↦ F q (acc ++ [x])` is a polynomial of degree `d`
(`PolyLE`) and splits `F q acc` as the round's check reads it.

* `sz_escape`: two distinct polynomials of degree `d` agree at `d` points at most:
  `avgE [p(c) = q(c)] ≤ d/|E|` (`errE d`).
* `roundSpec`: the reads of `sumcheckRoundPoly` keep doom and return a message that passes
  the round's check (`RoundSplit`, by construction: the derived coefficient).
* `sumcheckSpec` (plain rounds, `crates/verifier/src/transcript.rs`): from doom of
  `claim = F q acc`, to doom
  of `final = F q (acc ++ point)`; each challenge escapes at `L₀ · d/|E|`.
* `packSpec` (`keccakPackRounds`, `crates/verifier/src/keccak.rs`): the normalized equality-mode rounds, from doom of `value = F q acc` to doom of `value' = F q (acc ++ point)`. Each challenge uses the conservative bound `L₀ · (d + 1)/|E|`, matching the deployed grinding schedule.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Polynomial
open scoped ENNReal

@[expose] public section

/-! ## Schwartz–Zippel -/

/-- The error of a degree-`d` check: `d/|E|`. -/
noncomputable def errE (d : ℕ) : ℝ≥0∞ := d * (Fintype.card E : ℝ≥0∞)⁻¹

theorem errE_mono {d d' : ℕ} (h : d ≤ d') : errE d ≤ errE d' := by
  unfold errE; gcongr

/-- **Schwartz–Zippel** in one variable: distinct polynomials of degree `d` agree at a fraction
`d/|E|` of the points at most. -/
theorem sz_escape {p q : E[X]} (hne : p ≠ q) {d : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    avgE (fun c ↦ indE (p.eval c = q.eval c)) ≤ errE d := by
  classical
  rw [← card_filter_eq_avgE, errE, mul_comm]
  gcongr
  have hsub : p - q ≠ 0 := sub_ne_zero.2 hne
  have hdeg : (p - q).natDegree ≤ d := (natDegree_sub_le p q).trans (max_le hp hq)
  have hcard : (Finset.univ.filter fun c ↦ p.eval c = q.eval c).card ≤ (p - q).natDegree := by
    refine card_le_degree_of_subset_roots fun z hz ↦ ?_
    rw [mem_roots hsub, IsRoot, eval_sub, sub_eq_zero]
    exact (Finset.mem_filter.1 hz).2
  exact_mod_cast hcard.trans hdeg

/-- A message as a polynomial. -/
noncomputable def listPoly (l : List E) : E[X] :=
  ∑ c ∈ Finset.range l.length, C (l.getD c 0) * X ^ c

theorem eval_listPoly (l : List E) (x : E) : (listPoly l).eval x = polyEval l x := by
  rw [polyEval_eq_sum, listPoly, eval_finsetSum]
  simp

theorem natDegree_listPoly (l : List E) : (listPoly l).natDegree ≤ l.length - 1 := by
  unfold listPoly
  refine natDegree_sum_le_of_forall_le _ _ fun c hc ↦ ?_
  have := Finset.mem_range.1 hc
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- A message that agrees with a polynomial of degree at most `d` at every point, and the
escape of its challenge when it does not. -/
theorem msg_escape {msg : List E} {d : ℕ} (hd : msg.length - 1 ≤ d) {f : E → E}
    (hf : PolyLE d f) (hne : ¬ ∀ x, polyEval msg x = f x) (g : E → E) {k : ℕ} (hg : PolyLE k g)
    (hg0 : ∃ x, g x ≠ 0) :
    avgE (fun c ↦ indE (g c * polyEval msg c = g c * f c)) ≤ errE (d + k) := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hg0
    exact hx (by simp [hgQ])
  have hne' : listPoly msg ≠ P := by
    rintro h
    exact hne fun x ↦ by rw [← eval_listPoly, h, hfP]
  have hne'' : Q * listPoly msg ≠ Q * P := fun h ↦ hne' (mul_left_cancel₀ hQ0 h)
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans (sz_escape hne'' (d := d + k) ?_ ?_)
  · rw [eval_mul, eval_mul, eval_listPoly, ← hgQ, ← hfP]; exact hc
  · exact (natDegree_mul_le).trans (by have := natDegree_listPoly msg; omega)
  · exact (natDegree_mul_le).trans (by omega)

/-! ## The round polynomial's reads -/

variable {β : Type} {C : List Ev → Set β} {εmax T : ℝ≥0∞}

/-- `n` reads keep doom; lead `T` (the reads' own lead is `0` when `n > 0`). -/
noncomputable def readNSpec (hst : Stable C) (A : β → Prop) (hT : T ≤ εmax) :
    (n : ℕ) → Spec (VerifierProgram.readScalars n) (Doomed C A) (fun xs h ↦ xs.length = n ∧ Doomed C A h) εmax T T
  | 0 => (Spec.ret (Post := fun xs h ↦ xs.length = 0 ∧ Doomed C A h) []).mono
      (fun _ h ↦ ⟨rfl, h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1 => (doomReadN hst A hT n).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

theorem split_none (c0 claim : E) (tail : List E) :
    RoundSplit none claim (polyEval (c0 :: (claim + sumE tail) :: tail) 0)
      (polyEval (c0 :: (claim + sumE tail) :: tail) 1) := by
  rw [RoundSplit, polyEval_zero_cons, polyEval_one, sumE_eq_sum]
  simp only [List.sum_cons]
  linear_combination (CharTwo.two_eq_zero (R := E)) * (c0 + tail.sum)

theorem split_some (r claim : E) (tail : List E) :
    RoundSplit (some r) claim (polyEval ((claim + r * sumE tail) :: tail) 0)
      (polyEval ((claim + r * sumE tail) :: tail) 1) := by
  rw [RoundSplit, polyEval_zero_cons, polyEval_one, sumE_eq_sum]
  simp only [List.sum_cons]
  linear_combination (CharTwo.two_eq_zero (R := E)) * (r * claim + r * r * tail.sum + r * tail.sum)

/-- A grind adds no commitment. -/
theorem commits_grindEvs (b : ℕ) : commits (Spec.grindEvs b) = [] := by
  unfold Spec.grindEvs
  split <;> rfl

/-- **A grind keeps doom**, and what else the history carries; the lead is the follower's at
zero bits, `0` otherwise. -/
noncomputable def doomGrind (hst : Stable C) (A : β → Prop) (Q : Prop) (b : ℕ)
    (hT : (2 : ℝ≥0∞)⁻¹ ^ b * T ≤ εmax) :
    Spec (VerifierProgram.grindProofOfWork b) (fun h ↦ Q ∧ Doomed C A h)
      (fun _ h ↦ Q ∧ Doomed C A h) εmax (if b = 0 then T else 0) T :=
  Spec.grindP b (fun _ hp ↦ ⟨hp.1, (Doomed.append hst (commits_grindEvs b)).mpr hp.2⟩) hT

/-- A bound on the follower's lead bounds it discounted. -/
theorem discount_le (b : ℕ) (hT : T ≤ εmax) : (2 : ℝ≥0∞)⁻¹ ^ b * T ≤ εmax :=
  le_trans (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (by norm_num))) hT

/-- The grind before a layer's evaluation point, for the product's degree `46`, is of six
bits. -/
theorem grindingBits_product : grindingBits (productBits - 1) = 6 := by
  have h : Nat.log2 45 = 5 := by
    rw [Nat.log2_eq_iff (by norm_num)]
    norm_num
  simp [grindingBits, securityBits, productBits, embedBits, h]

/-- A grind's lead is within `εmax` when its discounted follower's is. -/
theorem grindLead_le' (b : ℕ) (hT : (2 : ℝ≥0∞)⁻¹ ^ b * T ≤ εmax) :
    (if b = 0 then T else 0) ≤ εmax := by
  split_ifs with hb
  · rwa [hb, pow_zero, one_mul] at hT
  · exact zero_le

/-- **A round's message**: the reads keep doom, and the message the program builds passes the
round's check; the grind for the round's degree that follows keeps it, discounting the
follower's lead `T` (`hT`). Lead `0`. -/
noncomputable def roundSpec (hst : Stable C) (A : β → Prop) (count : ℕ)
    (hc : 2 ≤ count) (claim : E) (mode : Option E)
    (hT : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (count - 1 + if mode.isSome then 1 else 0) * T ≤ εmax) :
    Spec (sumcheckRoundPoly count claim mode) (Doomed C A)
      (fun msg h ↦ msg.length = count ∧
        RoundSplit mode claim (polyEval msg 0) (polyEval msg 1) ∧ Doomed C A h) εmax 0 T :=
  match mode with
  | none =>
    have hT : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (count - 1) * T ≤ εmax := by simpa using hT
    (doomRead hst A (grindLead_le' _ hT)).bind' fun c0 ↦
      (readNSpec hst A (grindLead_le' _ hT) (count - 2)).bind' fun tail ↦
      (doomGrind hst A (tail.length = count - 2) (grindingBits (count - 1)) hT).bind' fun _ ↦
      (Spec.ret (c0 :: (claim + sumE tail) :: tail)).mono
        (fun _ h ↦ ⟨by simp [h.1]; omega, split_none c0 claim tail, h.2⟩) (fun _ _ h ↦ h)
        le_rfl le_rfl le_rfl
  | some r =>
    have hT : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (count - 1 + 1) * T ≤ εmax := by simpa using hT
    Spec.congr (p := VerifierProgram.readScalars (count - 2 + 1) >>= fun tail ↦
        VerifierProgram.grindProofOfWork (grindingBits (count - 1 + 1)) >>= fun _ ↦
        VerifierProgram.ret ((claim + r * sumE tail) :: tail)) (by
          simp only [sumcheckRoundPoly, show count - 2 + 1 = count - 1 by omega]; rfl) <|
      (doomReadN hst A (grindLead_le' _ hT) (count - 2)).bind' fun tail ↦
      (doomGrind hst A (tail.length = count - 2 + 1) (grindingBits (count - 1 + 1)) hT).bind'
        fun _ ↦
        (Spec.ret ((claim + r * sumE tail) :: tail)).mono
          (fun _ h ↦ ⟨by simp [h.1]; omega, split_some r claim tail, h.2⟩) (fun _ _ h ↦ h)
          le_rfl le_rfl le_rfl

/-! ## Plain rounds -/

/-- A family of plain sumcheck claims, valid below `N` challenges: in each round the next claim
is a polynomial of degree `d` in the challenge, and its values at `0` and `1` add to the
current one. -/
def PlainFamily (F : β → List E → E) (d N : ℕ) : Prop :=
  ∀ q acc, acc.length < N →
    PolyLE d (fun x ↦ F q (acc ++ [x])) ∧ F q acc = F q (acc ++ [0]) + F q (acc ++ [1])

/-- The escape of a plain round's challenge. -/
theorem plain_escape {F : β → List E → E} {d N : ℕ} (hF : PlainFamily F d N) (R : β → Prop)
    {acc msg : List E} (hacc : acc.length < N) (hd : msg.length - 1 ≤ d) (q : β)
    (hq : ¬ ((∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)) :
    avgE (fun c ↦ indE (polyEval msg c = F q (acc ++ [c]) ∧ R q)) ≤ errE d := by
  by_cases hR : R q
  · have hne : ¬ ∀ x, polyEval msg x = F q (acc ++ [x]) := fun h ↦ hq ⟨h, hR⟩
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
      (msg_escape hd (hF q acc hacc).1 hne (fun _ ↦ 1) (PolyLE.const 0 1) ⟨0, one_ne_zero⟩)
    simp only [one_mul]
    exact hc.1
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2).trans ?_
    exact (avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le

variable [Finite β] {L₀ : ℕ}

/-- **Plain sumcheck rounds** as a specification: from doom of `claim = F q acc` to doom of
`final = F q (acc ++ point)`, each challenge escaping at `L₀ · d/|E|`, after the round's grind of
`grindingBits (count - 1)` bits (`he`). Lead `T` (`0` when a round is left, the follower's
otherwise). -/
noncomputable def sumcheckSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (R : β → Prop) {F : β → List E → E} {d N : ℕ} (hF : PlainFamily F d N) {count : ℕ}
    (hc : 2 ≤ count) (hcd : count - 1 ≤ d) (hT : T ≤ εmax)
    (he : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (count - 1) * ((L₀ : ℝ≥0∞) * errE d + T) ≤ εmax) :
    (n : ℕ) → (acc : List E) → (claim : E) → acc.length + n ≤ N →
      Spec (sumcheck claim count (List.replicate n none))
        (Doomed C (fun q ↦ claim = F q acc ∧ R q))
        (fun res h ↦ res.1.length = n ∧ Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ R q) h)
        εmax T T
  | 0, acc, claim, _ =>
    (Spec.ret (Post := fun (res : List E × E) h ↦ res.1.length = 0 ∧
        Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ R q) h) ([], claim)).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, acc, claim, hN => by
    refine ((roundSpec (T := (L₀ : ℝ≥0∞) * errE d + T) hst _ count hc claim none
      (by simpa using he)).mono
      (fun _ h ↦ h) (fun msg h (hm : msg.length = count ∧ _ ∧ _) ↦ hm) le_rfl zero_le
      le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = count
    · refine ((doomSample (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)
        (fun c q ↦ polyEval msg c = F q (acc ++ [c]) ∧ R q) (errE d)
        (fun q hq ↦ plain_escape hF R (by omega) (by omega) q hq)).mono
          (fun h (hh : msg.length = count ∧
              RoundSplit none claim (polyEval msg 0) (polyEval msg 1) ∧
              Doomed C (fun q ↦ claim = F q acc ∧ R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplit, hall, hall] at hs
              rw [← hs]
              exact (hF q acc (by omega)).2.symm, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      · refine (sumcheckSpec hst hcard R hF hc hcd hT he n (acc ++ [c]) (polyEval msg c)
          (by simp; omega)).bind' fun res ↦ ?_
        exact (Spec.ret (c :: res.1, res.2)).mono
          (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## Equality-mode rounds (`keccakPackRounds`) -/

/-- A family of equality-mode claims at the point `r`: the next claim is a polynomial of degree
`d` in the challenge, and the claim is its `(1 + r_k)·F(0) + r_k·F(1)`. -/
def EqFamily (F : β → List E → E) (r : List E) (d : ℕ) : Prop :=
  ∀ q acc, (h : acc.length < r.length) →
    PolyLE d (fun x ↦ F q (acc ++ [x])) ∧
      F q acc = (1 + r[acc.length]) * F q (acc ++ [0]) + r[acc.length] * F q (acc ++ [1])

omit [Finite β] in
/-- The escape of a normalized equality-mode round's challenge, with the existing conservative degree bound. -/
theorem eq_escape {F : β → List E → E} {r : List E} {d : ℕ} (hF : EqFamily F r d) (R : β → Prop)
    {acc msg : List E} (hacc : acc.length < r.length) (hd : msg.length - 1 ≤ d)
    (q : β) (hq : ¬ ((∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)) :
    avgE (fun c ↦ indE (polyEval msg c = F q (acc ++ [c]) ∧ R q)) ≤ errE (d + 1) := by
  by_cases hR : R q
  · have hne : ¬ ∀ x, polyEval msg x = F q (acc ++ [x]) := fun h ↦ hq ⟨h, hR⟩
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
      (msg_escape hd (hF q acc hacc).1 hne (fun _ ↦ 1) (PolyLE.const 1 1) ⟨0, one_ne_zero⟩)
    simp only [one_mul]
    exact hc.1
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2).trans ?_
    exact (avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le

/-- **The equality-mode rounds** of `keccakPackRounds` at the point `r`, from the challenges
`acc` drawn (`rs = r.drop acc.length` left): from doom of `value = F q acc` to doom of
`value' = F q (acc ++ point)`, each challenge escaping at `L₀ · (d + 1)/|E|`, after the round's
grind of `grindingBits 3` bits (`he`). Lead `0` when a round is left. -/
noncomputable def packSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (R : β → Prop) {F : β → List E → E} {r : List E} {d : ℕ} (hF : EqFamily F r d)
    (hd : 2 ≤ d) (hT : T ≤ εmax)
    (he : (2 : ℝ≥0∞)⁻¹ ^ grindingBits 3 * ((L₀ : ℝ≥0∞) * errE (d + 1) + T) ≤ εmax) :
    (rs : List E) → (acc : List E) → (value : E) → rs = r.drop acc.length →
      Spec (keccakPackRounds rs value)
        (Doomed C (fun q ↦ value = F q acc ∧ R q))
        (fun res h ↦ res.2.length = rs.length ∧
          Doomed C (fun q ↦ res.1 = F q (acc ++ res.2) ∧ R q) h)
        εmax T T
  | [], acc, value, _ =>
    (Spec.ret (Post := fun (res : E × List E) h ↦ res.2.length = 0 ∧
        Doomed C (fun q ↦ res.1 = F q (acc ++ res.2) ∧ R q) h)
      (value, [])).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | rk :: rs, acc, value, hrs => by
    have hlt : acc.length < r.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hrs
      exact List.cons_ne_nil _ _ hrs
    have hrk : r[acc.length] = rk := by
      have := congrArg List.head? hrs
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at this
      simpa using this.symm
    refine ((roundSpec (T := (L₀ : ℝ≥0∞) * errE (d + 1) + T) hst _ 3 (by norm_num) value
      (some rk) (by simpa using he)).mono (fun _ h ↦ h)
      (fun msg h (hm : msg.length = 3 ∧ _ ∧ _) ↦ hm) le_rfl zero_le le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = 3
    · refine ((doomSample (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)
        (fun c q ↦ polyEval msg c =
          F q (acc ++ [c]) ∧ R q) (errE (d + 1))
        (fun q hq ↦ eq_escape hF R hlt (by omega) q hq)).mono
          (fun h (hh : msg.length = 3 ∧
              RoundSplit (some rk) value (polyEval msg 0) (polyEval msg 1) ∧
              Doomed C (fun q ↦ value = F q acc ∧ R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplit, hall, hall, ← hrk] at hs
              rw [← hs, (hF q acc hlt).2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      · refine (packSpec hst hcard R hF hd hT he rs (acc ++ [c])
          (polyEval msg c) ?_).mono
          (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
          |>.bind' fun res ↦ ?_
        · rw [List.length_append, List.length_singleton, ← List.drop_drop, ← hrs]
          rfl
        · exact (Spec.ret (res.1, c :: res.2)).mono
            (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end
end LeanVM.Protocol.KeccakGkr
