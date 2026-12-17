module

public import LeanVM.Privacy.Grind
public import LeanVM.Privacy.QueryBits
public import LeanVM.Protocol.Compile.Rom.Encoding
import Mathlib.Algebra.BigOperators.Field

/-!
# One fresh reply, and the grind joined with the first queries

A fresh reply of the native permutation is modelled as a uniform state. The verifier reads
two things from it: the challenge `challengeOf`, from lanes `0` to `3`, and at a grind the
work bit `ok`, the low 17 bits of lane `3`. `powEquiv` splits a state into its challenge,
lane `3` and the 21 other lanes, the whole output capacity among them. Hence a uniform
reply is an independent work bit `bit` of success mass `2^-17`, then a uniform challenge,
then the conditional lane `3` (`powLane`) and the 21 other lanes (`fill`). This is
`reply_split`, with `conditional_eq` and `fill_challenge`.

The second part joins `Grind.disintegrate` with `QueryBits.disintegrate`. In the real
experiment (`real`) the prover searches `n` fresh replies for the first passing one. On
success nine further fresh replies follow, and the ten challenges, the winning reply's
first, are split by `QueryBits.split` into the 57 ordered positions of the first WHIR
level and the 324 unused bits. The ideal experiment (`ideal`) draws the geometric index
of the winner, the failed prefix from its failure law, the positions from
`Mixed.positions` and the unused bits uniformly. It then rebuilds the ten replies: the
winner from `fill true` at the first challenge, and each later reply from `fiber`, the
uniform state with the given challenge. `real_eq_ideal` equates the two laws for every
stochastic readout of the failed prefix and either the ten replies with their positions
and unused bits or exhaustion. The winner's challenge is the first of the ten: an
eleventh independent challenge in its place would change the joint law.

The readout sees the full replies, so the positions and unused bits it is also given are
functions of what it sees on the real side (`QueryBits.split_decode` identifies the
positions with the verifier's `decode`). Giving them explicitly shows that the ideal side
draws exactly these values. That the verifier's first challenge after a grind is the
winning reply's is `Grind.retained_challenge`. That fresh replies are independent uniform
states is a separate native comparison, not proved here.
-/

@[expose] public section

namespace LeanVM.Privacy.Duplex

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Semantics
open Mixed (Positions)

noncomputable section

/-! ## One fresh reply -/

/-- The deployed work predicate on a reply: the low 17 bits of lane `3` are zero. -/
def ok : KeccakState → Bool := Grind.work 17

/-- The work predicate is the verifier's at the deployed query grinding. -/
theorem ok_eq_work : ok = Grind.work Whir.queryGrindingBits := rfl

/-- The work predicate reads lane `3` with the verifier's `powOk`. -/
theorem ok_apply (u : KeccakState) : ok u = powOk 17 (Keccak.lane u 3) := rfl

/-- The law of the work bit: success with mass `2^-17`. -/
def bit : Law Bool where
  mass b := if b then (1 / 2 : ℝ) ^ 17 else 1 - (1 / 2) ^ 17
  nonneg b := by cases b <;> norm_num
  total := by rw [Fintype.sum_bool]; norm_num

/-- Both work bits have positive mass. -/
theorem bit_pos (b : Bool) : 0 < bit.mass b := by
  cases b <;> norm_num [bit]

/-- Exactly `2^47` lanes pass the 17-bit work predicate. -/
private theorem sum_lane_ok :
    ∑ w : UInt64, (if powOk 17 w = true then (1 : ℝ) else 0) = 2 ^ 47 := by
  rw [Fintype.sum_equiv uint64FinEquiv _
    (fun i : Fin (2 ^ 64) ↦ if i.val % 2 ^ 17 = 0 then (1 : ℝ) else 0)
    (fun w ↦ by simp only [powOk, decide_eq_true_eq]; rfl), Finset.sum_boole,
    card_filter_mod_pow_eq_zero (by norm_num)]
  norm_num

/-- The work bit of a uniform lane has the law `bit`. -/
theorem lane_bit : step (uniform UInt64) (fun w ↦ fixed (powOk 17 w)) = bit := by
  have h : (step (uniform UInt64) fun w ↦ fixed (powOk 17 w)).mass true = (1 / 2 : ℝ) ^ 17 := by
    simp only [step, uniform, fixed, ← Finset.mul_sum]
    rw [sum_lane_ok, card_uint64]
    norm_num
  refine Law.ext_mass fun b ↦ ?_
  cases b
  · rw [Grind.miss, Grind.miss bit, h]
    rfl
  · exact h

/-- Lane `3` of a uniform reply given its work bit: uniform on the lanes with that bit. -/
def powLane (b : Bool) : Law UInt64 where
  mass w := if powOk 17 w = b then (Fintype.card UInt64 : ℝ)⁻¹ / bit.mass b else 0
  nonneg w := by
    split
    · exact div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (bit.nonneg b)
    · exact le_rfl
  total := by
    have h := congrArg (fun L : Law Bool ↦ L.mass b) lane_bit
    simp only [step, uniform, fixed] at h
    have hs : ∑ w : UInt64,
        (if powOk 17 w = b then (Fintype.card UInt64 : ℝ)⁻¹ / bit.mass b else 0) =
          (∑ w : UInt64, (Fintype.card UInt64 : ℝ)⁻¹ * if powOk 17 w = b then 1 else 0) /
            bit.mass b := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : powOk 17 w = b
      · rw [ite_eq_left hw, ite_eq_left hw, mul_one]
      · rw [ite_eq_right hw, ite_eq_right hw, mul_zero, zero_div]
    refine hs.trans ?_
    rw [h, div_self (bit_pos b).ne']

/-- The work bit and the conditional lane recover a uniform lane. -/
theorem bit_mul_powLane (b : Bool) (w : UInt64) :
    bit.mass b * (powLane b).mass w =
      if powOk 17 w = b then (Fintype.card UInt64 : ℝ)⁻¹ else 0 := by
  change bit.mass b * (if powOk 17 w = b then _ / bit.mass b else 0) = _
  split
  · exact mul_div_cancel₀ _ (bit_pos b).ne'
  · exact mul_zero _

/-- The 21 lanes other than the challenge's four: lanes `4` to `24`. -/
abbrev Rest := Fin 21 → UInt64

/-- A state has as many values as its challenge, its lane `3` and its other lanes. -/
private theorem card_split :
    (Fintype.card KeccakState : ℝ)⁻¹ =
      (Fintype.card E : ℝ)⁻¹ * (Fintype.card UInt64 : ℝ)⁻¹ *
        (Fintype.card Rest : ℝ)⁻¹ := by
  rw [Fintype.card_congr powEquiv, Fintype.card_prod, Fintype.card_prod]
  push_cast
  rw [mul_inv, mul_inv]

/-- The reply given its work bit `b` and its challenge `x`: lane `3` from `powLane b`, the
21 other lanes uniform, assembled through `powEquiv`. -/
def fill (b : Bool) (x : E) : Law KeccakState :=
  step (powLane b) fun w ↦ step (uniform Rest) fun r ↦ fixed (powEquiv.symm ((x, w), r))

/-- The mass of a filled reply: zero off the challenge `x`, otherwise the mass of its lane
`3` times that of its other lanes. -/
theorem fill_mass (b : Bool) (x : E) (u : KeccakState) :
    (fill b x).mass u = if challengeOf u = x then
      (powLane b).mass (Keccak.lane u 3) * (Fintype.card Rest : ℝ)⁻¹ else 0 := by
  have h := powEquiv_fst u
  simp only [fill, step, uniform, fixed, Equiv.symm_apply_eq]
  generalize powEquiv u = z at h
  obtain ⟨⟨c, l⟩, r⟩ := z
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  simp only [Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases hx : challengeOf u = x
  · simp only [hx, ite_true]
  · simp only [hx, Ne.symm hx, ite_false]

/-- A filled reply has the challenge it was filled at. -/
theorem fill_challenge {b : Bool} {x : E} {u : KeccakState} (h : (fill b x).mass u ≠ 0) :
    challengeOf u = x := by
  by_contra hx
  rw [fill_mass, ite_eq_right hx] at h
  exact h rfl

/-- A reply given its work bit: a uniform challenge, then the filled reply. -/
def conditional (b : Bool) : Law KeccakState := step (uniform E) (fill b)

/-- The conditional reply draws its challenge uniformly and fills the rest. -/
theorem conditional_eq (b : Bool) : conditional b = step (uniform E) (fill b) := rfl

/-- The conditional reply is the uniform reply conditioned on its work bit. -/
theorem bit_mul_conditional (b : Bool) (u : KeccakState) :
    bit.mass b * (conditional b).mass u =
      if ok u = b then (Fintype.card KeccakState : ℝ)⁻¹ else 0 := by
  have hc : (conditional b).mass u = (Fintype.card E : ℝ)⁻¹ *
      ((powLane b).mass (Keccak.lane u 3) * (Fintype.card Rest : ℝ)⁻¹) := by
    simp only [conditional, step, uniform, fill_mass, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [hc, show ∀ a c d e : ℝ, a * (c * (d * e)) = c * e * (a * d) by intros; ring,
    bit_mul_powLane, ok_apply, card_split]
  split_ifs <;> ring

/-- **One fresh reply.** A uniform reply with its work bit is the work bit drawn first,
then the reply conditioned on it. -/
theorem reply_split :
    step (uniform KeccakState) (fun u ↦ fixed (ok u, u)) = joint bit conditional := by
  refine Law.ext_mass fun ⟨b, u⟩ ↦ ?_
  change _ = bit.mass b * (conditional b).mass u
  rw [bit_mul_conditional]
  simp only [step, uniform, fixed]
  rw [Finset.sum_eq_single u]
  · by_cases h : ok u = b
    · rw [ite_eq_left (by rw [h]), ite_eq_left h, mul_one]
    · rw [ite_eq_right fun e ↦ h (Prod.mk.inj e).1, ite_eq_right h, mul_zero]
  · intro v _ hv
    rw [ite_eq_right fun e ↦ hv (Prod.mk.inj e).2, mul_zero]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- A uniform reply given its challenge `x`: the work bit, then the filled reply. -/
def fiber (x : E) : Law KeccakState := step bit fun b ↦ fill b x

/-- `fiber x` is uniform on the states with challenge `x`. -/
theorem fiber_mass (x : E) (u : KeccakState) :
    (fiber x).mass u = if challengeOf u = x then
      (Fintype.card KeccakState : ℝ)⁻¹ * Fintype.card E else 0 := by
  have hE : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [fiber, step, fill_mass, mul_ite, mul_zero]
  split
  · rw [Fintype.sum_bool, ← mul_assoc, ← mul_assoc, bit_mul_powLane, bit_mul_powLane,
      card_split]
    generalize (Fintype.card E : ℝ) = e at hE ⊢
    generalize (Fintype.card UInt64 : ℝ)⁻¹ = c
    generalize (Fintype.card Rest : ℝ)⁻¹ = r
    cases powOk 17 (Keccak.lane u 3)
    · simp only [Bool.false_eq_true, ite_false, ite_true, zero_mul, zero_add]
      field_simp
    · simp only [Bool.true_eq_false, ite_false, ite_true, zero_mul, add_zero]
      field_simp
  · exact Finset.sum_const_zero

/-- A reply drawn from `fiber x` has challenge `x`. -/
theorem fiber_challenge {x : E} {u : KeccakState} (h : (fiber x).mass u ≠ 0) :
    challengeOf u = x := by
  by_contra hx
  rw [fiber_mass, ite_eq_right hx] at h
  exact h rfl

/-- A uniform reply is a uniform challenge, then the uniform reply with that challenge. -/
theorem uniform_eq : uniform KeccakState = step (uniform E) fiber := by
  have hE : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine Law.ext_mass fun u ↦ ?_
  simp only [step, uniform, fiber_mass, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  generalize (Fintype.card E : ℝ) = e at hE ⊢
  generalize (Fintype.card KeccakState : ℝ)⁻¹ = k
  field_simp

/-! ## Independent draws -/

variable {R Y : Type*} [Fintype R] [Fintype Y]

/-- Independent draws from a family of laws, one per index. -/
def indep {n : ℕ} (L : Fin n → Law R) : Law (Fin n → R) where
  mass r := ∏ i, (L i).mass (r i)
  nonneg r := Finset.prod_nonneg fun i _ ↦ (L i).nonneg (r i)
  total := by
    rw [← Fintype.prod_sum (fun i (x : R) ↦ (L i).mass x)]
    simp only [Law.total, Finset.prod_const_one]

/-- Each coordinate of an independent draw lies in the support of its law. -/
theorem indep_support {n : ℕ} {L : Fin n → Law R} {r : Fin n → R}
    (h : (indep L).mass r ≠ 0) (i : Fin n) : (L i).mass (r i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp (show ∏ i, (L i).mass (r i) ≠ 0 from h) i (Finset.mem_univ i)

/-- Independent draws of a mixture: draw the mixing indices, then the rows independently. -/
theorem iid_step {Z : Type*} [Fintype Z] (q : Law Z) (K : Z → Law R) (n : ℕ) :
    iid (step q K) n = step (iid q n) fun w ↦ indep fun i ↦ K (w i) := by
  refine Law.ext_mass fun r ↦ ?_
  simp only [iid, step, indep]
  rw [Fintype.prod_sum (fun i x ↦ q.mass x * (K x).mass (r i))]
  simp only [Finset.prod_mul_distrib]

/-- Two kernels that agree on the support of the input give the same output. -/
theorem step_congr {X : Type*} [Fintype X] {p : Law X} {K K' : X → Law Y}
    (h : ∀ x, p.mass x ≠ 0 → K x = K' x) : step p K = step p K' := by
  refine Law.ext_mass fun y ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p.mass x = 0
  · rw [hx, zero_mul, zero_mul]
  · rw [h x hx]

/-- The mass of an output is the average of its conditional masses. -/
private theorem step_mass {X : Type*} [Fintype X] (p : Law X) (K : X → Law Y) (y : Y) :
    (step p K).mass y = mean p (fun x ↦ (K x).mass y) := rfl

/-- Reverse two independent finite averages. -/
private theorem swap {X : Type*} [Fintype X] (p : Law X) (q : Law Y) (f : X → Y → ℝ) :
    mean p (fun x ↦ mean q (f x)) = mean q (fun y ↦ mean p (fun x ↦ f x y)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-! ## The grind joined with the first queries -/

/-- The ten challenges of ten replies, in order. -/
def challenges (replies : Fin 10 → KeccakState) : Fin 10 → E :=
  fun j ↦ challengeOf (replies j)

/-- What a readout sees after the search: the ten replies, the winner first, with the
ordered positions and the unused bits of their challenges, or exhaustion. -/
abbrev Outcome := Option ((Fin 10 → KeccakState) × Positions × QueryBits.Extra)

/-- After the search: on exhaustion the readout alone; on success nine further fresh
replies, then the readout of the ten replies and the split of their challenges. -/
def continueReal (readout : List KeccakState → Outcome → Law Y) (pre : List KeccakState) :
    Option KeccakState → Law Y
  | none => readout pre none
  | some a => step (iid (uniform KeccakState) 9) fun rest ↦
    let replies : Fin 10 → KeccakState := Fin.cons a rest
    readout pre (some (replies, QueryBits.split (challenges replies)))

/-- The real experiment: the grind on `n` fresh replies, then the first query list. -/
def real (n : ℕ) (readout : List KeccakState → Outcome → Law Y) : Law Y :=
  Grind.run (uniform KeccakState) ok n (continueReal readout)

/-- At a successful index: the positions and the unused bits first, then the winner filled
at the first challenge and each later reply at its own. -/
def idealWinner (readout : List KeccakState → Outcome → Law Y) (pre : List KeccakState) :
    Law Y :=
  step Mixed.positions fun ps ↦ step (uniform QueryBits.Extra) fun bits ↦
    let w := QueryBits.split.symm (ps, bits)
    step (fill true (w 0)) fun a ↦ step (indep fun j : Fin 9 ↦ fiber (w j.succ)) fun rest ↦
      readout pre (some (Fin.cons a rest, ps, bits))

/-- Given the geometric index: on exhaustion `n` failed replies; at index `i`, `i` failed
replies and the ideal first query list. -/
def idealAfter (readout : List KeccakState → Outcome → Law Y) (n : ℕ) :
    Option (Fin n) → Law Y
  | none => step (iid (conditional false) n) fun xs ↦ readout (List.ofFn xs) none
  | some i => step (iid (conditional false) i.val) fun xs ↦ idealWinner readout (List.ofFn xs)

/-- The ideal experiment: the geometric index of the first success, then `idealAfter`. -/
def ideal (n : ℕ) (readout : List KeccakState → Outcome → Law Y) : Law Y :=
  step (Grind.geometric bit n) (idealAfter readout n)

/-- Drawing the winner and nine fresh replies is drawing ten uniform challenges, then the
winner filled at the first and the later replies at theirs. -/
private theorem ten_mean (f : (Fin 10 → KeccakState) → ℝ) :
    mean (conditional true)
        (fun a ↦ mean (iid (uniform KeccakState) 9) fun rest ↦ f (Fin.cons a rest)) =
      mean (iid (uniform E) 10) fun w ↦ mean (fill true (w 0)) fun a ↦
        mean (indep fun j : Fin 9 ↦ fiber (w j.succ)) fun rest ↦ f (Fin.cons a rest) := by
  rw [mean_iid_succ, conditional, mean_step]
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine congrArg (mean (uniform E)) (funext fun x ↦ ?_)
  conv_rhs => rw [swap]
  refine congrArg (mean (fill true x)) (funext fun a ↦ ?_)
  rw [uniform_eq, iid_step, mean_step]

/-- On the support of the ideal winner and later replies, their challenges are `w`. -/
private theorem challenges_cons {a : KeccakState} {rest : Fin 9 → KeccakState}
    {w : Fin 10 → E} (h₀ : challengeOf a = w 0)
    (hs : ∀ j : Fin 9, challengeOf (rest j) = w j.succ) :
    challenges (Fin.cons a rest) = w := by
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · exact h₀
  · exact hs j

/-- At a successful index, the real winner and nine fresh replies give the ideal law. -/
theorem winner_eq (readout : List KeccakState → Outcome → Law Y) (pre : List KeccakState) :
    step (conditional true) (fun a ↦ continueReal readout pre (some a)) =
      idealWinner readout pre := by
  let view (w : Fin 10 → E) (r : Fin 10 → KeccakState) :=
    readout pre (some (r, QueryBits.split w))
  have h₁ : step (conditional true) (fun a ↦ continueReal readout pre (some a)) =
      step (iid (uniform E) 10) fun w ↦ step (fill true (w 0)) fun a ↦
        step (indep fun j : Fin 9 ↦ fiber (w j.succ)) fun rest ↦
          view (challenges (Fin.cons a rest)) (Fin.cons a rest) := by
    refine Law.ext_mass fun y ↦ ?_
    simp only [step_mass, continueReal]
    exact ten_mean fun r ↦ (view (challenges r) r).mass y
  have h₂ (w : Fin 10 → E) :
      (step (fill true (w 0)) fun a ↦ step (indep fun j : Fin 9 ↦ fiber (w j.succ))
          fun rest ↦ view (challenges (Fin.cons a rest)) (Fin.cons a rest)) =
        step (fill true (w 0)) fun a ↦ step (indep fun j : Fin 9 ↦ fiber (w j.succ))
          fun rest ↦ view w (Fin.cons a rest) :=
    step_congr fun a ha ↦ step_congr fun rest hr ↦ by
      rw [challenges_cons (fill_challenge ha) fun j ↦ fiber_challenge (indep_support hr j)]
  rw [h₁, funext h₂, QueryBits.disintegrate]
  simp only [view, Equiv.apply_symm_apply]
  rfl

/-- **The grind joined with the first queries.** For every cap `n` and every stochastic
readout of the failed prefix and either the ten replies with their ordered positions and
unused bits or exhaustion, the real experiment has the law of the ideal one: a geometric
index, failed replies from their failure law, 57 independent uniform positions and
uniform unused bits, the winner rebuilt at the first challenge and each later reply at
its own. -/
theorem real_eq_ideal (n : ℕ) (readout : List KeccakState → Outcome → Law Y) :
    real n readout = ideal n readout := by
  refine (Grind.disintegrate (uniform KeccakState) ok bit conditional reply_split n
    (continueReal readout)).trans (congrArg (step (Grind.geometric bit n)) (funext fun i ↦ ?_))
  cases i
  · rfl
  · exact congrArg (step (iid (conditional false) _)) (funext fun xs ↦ winner_eq readout _)

end


end LeanVM.Privacy.Duplex
