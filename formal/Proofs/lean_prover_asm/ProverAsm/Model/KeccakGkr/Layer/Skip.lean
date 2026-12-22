module

public import ProverAsm.Model.KeccakGkr.Layer.Pack
public import ProverAsm.Model.KeccakGkr.Ternary.Basic

/-!
# The bit-level rounds

`prove_layer`'s first `SKIP` rounds work on sums at the points of `{0, 1, ∞}^SKIP`, not on the
pack rows. At a ternary point `p` of the remaining `n` bit-level variables, the sum is
`Σ_g eq(point[SKIP..], g)·Ψ(p, g)`: over the groups `g`, the χ sum `F` of the rows' extension to
`p` (`ternE`), or its quadratic part `Q` where `p` has a coordinate at infinity (`ternSum`).

* `ternE`: a function on `{0, 1}^n` extended to `{0, 1, ∞}^n`, at infinity the sum of the values
  at `0` and `1`, as `Ternary.ternaryExtension` on `E`;
* `ternSum_fold`: the sums of the state folded at `c` are `skipFold`'s;
* `skipRound_eq`: `skipRound` from the sums is the statement's `packRound`;
* `skipRounds_eq`: the bit-level rounds are the statement's first `SKIP` pack rounds, given the
  sums of the state they start from (`SkipInv`).
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## Ternary points -/

/-- The extension of `v`, a function on `{0, 1}^n` (bit `k` of the argument is variable `k`), to
ternary point `p` of `{0, 1, ∞}^n`: digit `k` of `p` in base `3` is variable `k`'s point, `2`
(infinity) the sum of the values at `0` and `1`. -/
def ternE : ℕ → (ℕ → E) → ℕ → E
  | 0, v, _ => v 0
  | n + 1, v, p =>
    if p % 3 = 0 then ternE n (fun b ↦ v (2 * b)) (p / 3)
    else if p % 3 = 1 then ternE n (fun b ↦ v (2 * b + 1)) (p / 3)
    else ternE n (fun b ↦ v (2 * b)) (p / 3) + ternE n (fun b ↦ v (2 * b + 1)) (p / 3)

/-- Whether a ternary point of `n` variables has a coordinate at infinity. -/
def hasInf : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, p => p % 3 == 2 || hasInf n (p / 3)

theorem ternE_add_smul (n : ℕ) : ∀ (a d : ℕ → E) (c : E) (p : ℕ),
    ternE n (fun b ↦ a b + c * d b) p = ternE n a p + c * ternE n d p := by
  induction n with
  | zero => intro a d c p; rfl
  | succ n ih =>
    intro a d c p
    simp only [ternE]
    split_ifs
    · exact ih _ _ c _
    · exact ih _ _ c _
    · rw [ih, ih]; ring

theorem ternE_congr (n : ℕ) : ∀ {v u : ℕ → E}, (∀ b < 2 ^ n, v b = u b) → ∀ p,
    ternE n v p = ternE n u p := by
  induction n with
  | zero => intro v u h p; exact h 0 (by norm_num)
  | succ n ih =>
    intro v u h p
    have he : ∀ b < 2 ^ n, v (2 * b) = u (2 * b) := fun b hb ↦ h _ (by rw [pow_succ]; omega)
    have ho : ∀ b < 2 ^ n, v (2 * b + 1) = u (2 * b + 1) := fun b hb ↦ h _ (by rw [pow_succ]; omega)
    simp only [ternE, ih he, ih ho]

/-- A function equal everywhere on the cube vanishes at a point with a coordinate at infinity. -/
theorem ternE_const (n : ℕ) : ∀ {v : ℕ → E}, (∀ b < 2 ^ n, v b = v 0) → ∀ p, hasInf n p = true →
    ternE n v p = 0 := by
  induction n with
  | zero => intro v _ p h; simp [hasInf] at h
  | succ n ih =>
    intro v hv p hp
    have h1 : v 1 = v 0 := hv 1 (by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega)
    have he : ∀ b < 2 ^ n, (fun b ↦ v (2 * b)) b = (fun b ↦ v (2 * b)) 0 := fun b hb ↦ by
      simp only [Nat.mul_zero]; exact hv _ (by rw [pow_succ]; omega)
    have ho : ∀ b < 2 ^ n, (fun b ↦ v (2 * b + 1)) b = (fun b ↦ v (2 * b + 1)) 0 := fun b hb ↦ by
      simp only [Nat.mul_zero, Nat.zero_add, h1]; exact hv _ (by rw [pow_succ]; omega)
    have heo : ∀ b < 2 ^ n, v (2 * b) = v (2 * b + 1) := fun b hb ↦ by
      rw [hv _ (by rw [pow_succ]; omega), hv (2 * b + 1) (by rw [pow_succ]; omega)]
    simp only [hasInf, Bool.or_eq_true, beq_iff_eq] at hp
    simp only [ternE]
    rcases hp with h2 | hi
    · rw [ite_eq_right (show ¬p % 3 = 0 by omega), ite_eq_right (show ¬p % 3 = 1 by omega),
        ternE_congr n heo, add_self_E]
    · rw [ih he _ hi, ih ho _ hi]
      split_ifs <;> simp

/-- The ternary point's value as a `Nat` extension, evaluated at `s`, is the extension of the
values. -/
theorem polyAt_ternaryExtension (s : E) (n : ℕ) : ∀ (v : ℕ → ℕ) (p : ℕ),
    polyAt 24 (ternaryExtension n v p) s = ternE n (fun b ↦ polyAt 24 (v b) s) p := by
  induction n with
  | zero => intro v p; rfl
  | succ n ih =>
    intro v p
    simp only [ternaryExtension, ternE]
    have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [h, ih, Eval.polyAt_xor]

theorem ternE_add (n : ℕ) (a d : ℕ → E) (p : ℕ) :
    ternE n (fun b ↦ a b + d b) p = ternE n a p + ternE n d p := by
  have h := ternE_add_smul n a d 1 p
  simp only [one_mul] at h
  exact h

/-! ## Binary points -/

/-- `ternary` reads a binary point digit by digit. -/
theorem ternary_succ : ∀ b < 16, ternary b = b % 2 + 3 * ternary (b / 2) := by decide

theorem ternary_zero : ternary 0 = 0 := by decide

/-- **At a binary point** the extension is the function, with no coordinate at infinity. -/
theorem ternE_ternary : ∀ (m : ℕ), m ≤ 4 → ∀ (u : ℕ → E) (b : ℕ), b < 2 ^ m →
    ternE m u (ternary b) = u b ∧ hasInf m (ternary b) = false ∧ ternary b < 3 ^ m
  | 0, _, u, b, hb => by
    obtain rfl : b = 0 := by simpa using hb
    simp [ternE, hasInf, ternary_zero]
  | m + 1, hm, u, b, hb => by
    have hb16 : b < 16 := lt_of_lt_of_le hb (by
      calc 2 ^ (m + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hm
        _ = 16 := rfl)
    have hb2 : b / 2 < 2 ^ m := by rw [pow_succ] at hb; omega
    obtain ⟨ih1, ih2, ih3⟩ := ternE_ternary m (by omega) (fun b' ↦ u (2 * b' + b % 2)) (b / 2) hb2
    have ht := ternary_succ b hb16
    have hmod : ternary b % 3 = b % 2 := by omega
    have hdiv : ternary b / 3 = ternary (b / 2) := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [ternE, hmod, hdiv]
      rcases Nat.mod_two_eq_zero_or_one b with h | h
      · rw [ite_eq_left (by rw [h])]
        have := ih1; simp only [h, Nat.add_zero] at this
        rw [this, show 2 * (b / 2) = b by omega]
      · rw [ite_eq_right (by rw [h]; decide), ite_eq_left h]
        have := ih1; simp only [h] at this
        rw [this, show 2 * (b / 2) + 1 = b by omega]
    · simp only [hasInf, hdiv, ih2, Bool.or_false, beq_eq_false_iff_ne]
      omega
    · rw [pow_succ]; omega

/-! ## The sums at the ternary points -/

/-- `Ψ`: the χ sum of the rows' extension to ternary point `p`, or its quadratic part where `p`
has a coordinate at infinity. -/
def ternSum (κ : E) (w : Array E) (n : ℕ) (V : ℕ → ℕ → E) (p : ℕ) : E :=
  if hasInf n p then quadSum w (fun j ↦ ternE n (fun b ↦ V b j) p)
  else chiSum κ w (fun j ↦ ternE n (fun b ↦ V b j) p)

theorem ternSum_congr (κ : E) (w : Array E) (n : ℕ) {V U : ℕ → ℕ → E}
    (h : ∀ b < 2 ^ n, ∀ j < 1600, V b j = U b j) (p : ℕ) :
    ternSum κ w n V p = ternSum κ w n U p := by
  unfold ternSum
  have hrow : ∀ j < 1600, ternE n (fun b ↦ V b j) p = ternE n (fun b ↦ U b j) p :=
    fun j hj ↦ ternE_congr n (fun b hb ↦ h b hb j hj) p
  rw [chiSum_congr κ w hrow, quadSum_congr w hrow]

/-- **The sums of the folded rows** are `skipFold`'s: the quadratic in the bound variable from its
values at `0`, `1` and infinity. -/
theorem ternSum_fold (κ : E) (w : Array E) (n : ℕ) (V : ℕ → ℕ → E) (c : E) (p : ℕ) :
    ternSum κ w n (fun b j ↦ V (2 * b) j + c * (V (2 * b) j + V (2 * b + 1) j)) p =
      ternSum κ w (n + 1) V (3 * p) + c * (ternSum κ w (n + 1) V (3 * p) +
        ternSum κ w (n + 1) V (3 * p + 1)) + (c * c + c) * ternSum κ w (n + 1) V (3 * p + 2) := by
  have h0 : (3 * p) % 3 = 0 := by omega
  have h1 : (3 * p + 1) % 3 = 1 := by omega
  have h2 : (3 * p + 2) % 3 = 2 := by omega
  have d0 : 3 * p / 3 = p := by omega
  have d1 : (3 * p + 1) / 3 = p := by omega
  have d2 : (3 * p + 2) / 3 = p := by omega
  set X : ℕ → E := fun j ↦ ternE n (fun b ↦ V (2 * b) j) p
  set Y : ℕ → E := fun j ↦ ternE n (fun b ↦ V (2 * b + 1) j) p
  have hline : (fun j ↦ ternE n (fun b ↦ V (2 * b) j + c * (V (2 * b) j + V (2 * b + 1) j)) p) =
      fun j ↦ X j + c * (X j + Y j) := by
    funext j; rw [ternE_add_smul, ternE_add]
  have e0 : (fun j ↦ ternE (n + 1) (fun b ↦ V b j) (3 * p)) = X := by
    funext j; simp only [ternE, h0, d0, ite_true]; rfl
  have e1 : (fun j ↦ ternE (n + 1) (fun b ↦ V b j) (3 * p + 1)) = Y := by
    funext j; simp only [ternE, h1, d1]; rfl
  have e2 : (fun j ↦ ternE (n + 1) (fun b ↦ V b j) (3 * p + 2)) = fun j ↦ X j + Y j := by
    funext j; simp only [ternE, h2, d2]; rfl
  have i0 : hasInf (n + 1) (3 * p) = hasInf n p := by simp [hasInf, h0, d0]
  have i1 : hasInf (n + 1) (3 * p + 1) = hasInf n p := by simp [hasInf, h1, d1]
  have i2 : hasInf (n + 1) (3 * p + 2) = true := by simp [hasInf, h2]
  have hXY : (fun j ↦ X j + (X j + Y j)) = Y := by funext j; ring2
  unfold ternSum
  rw [hline, e0, e1, e2, i0, i1, i2, ite_eq_left (rfl : true = true)]
  split_ifs
  · rw [quadSum_line, hXY]; ring
  · rw [chiSum_line, hXY]; ring

/-- The sums of the bit-level rounds on the state `st`, `n` bit-level variables left: at each
ternary point of them, `Σ_g eq(point[SKIP..], g)·Ψ(p, g)` over the groups. -/
structure SkipInv (κ : E) (w : Array E) (point : List E) (n : ℕ) (sums : Array E)
    (st : PackState) : Prop where
  le : n ≤ 4
  len : 4 ≤ point.length
  rest : st.rest = point.drop (4 - n)
  size : sums.size = 3 ^ n
  get : ∀ p < 3 ^ n, sums.getD p 0 =
    ∑ g ∈ Finset.range (2 ^ (point.length - 4)), (eqTable (point.drop 4)).getD g 0 *
      ternSum κ w n (fun b ↦ st.get (b + 2 ^ n * g)) p

theorem getD_skipFold (sums : Array E) (c : E) {p : ℕ} (hp : p < sums.size / 3) :
    (skipFold sums c).getD p 0 = sums.getD (3 * p) 0 + c * (sums.getD (3 * p) 0 +
      sums.getD (3 * p + 1) 0) + (c * c + c) * sums.getD (3 * p + 2) 0 := by
  rw [skipFold, getD_ofFn_lt _ hp]

/-- **The fold keeps the sums**, one variable down. -/
theorem skipInv_fold {κ : E} {w : Array E} {point : List E} {m : ℕ} {sums : Array E}
    {st : PackState} (h : SkipInv κ w point (m + 1) sums st) (c : E) :
    SkipInv κ w point m (skipFold sums c) (packFold st c) where
  le := by have := h.le; omega
  len := h.len
  rest := by
    rw [show (packFold st c).rest = st.rest.tail from rfl, h.rest, List.tail_drop]
    congr 1; have := h.le; omega
  size := by rw [skipFold, Array.size_ofFn, h.size, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  get p hp := by
    have hp3 : p < (sums.size) / 3 := by
      rw [h.size, pow_succ, Nat.mul_div_cancel _ (by norm_num)]; exact hp
    have hlt (d : ℕ) (hd : d < 3) : 3 * p + d < 3 ^ (m + 1) := by rw [pow_succ]; omega
    rw [getD_skipFold _ _ hp3, h.get (3 * p) (by simpa using hlt 0 (by norm_num)),
      h.get _ (hlt 1 (by norm_num)), h.get _ (hlt 2 (by norm_num))]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hg := Finset.mem_range.1 hg
    have hlen : st.rest.length - 1 = point.length - 4 + m := by
      rw [h.rest, List.length_drop]; have := h.le; have := h.len; omega
    rw [ternSum_congr κ w m (V := fun b ↦ (packFold st c).get (b + 2 ^ m * g))
      (U := fun b j ↦ st.get (2 * b + 2 ^ (m + 1) * g) j + c * (st.get (2 * b + 2 ^ (m + 1) * g) j +
        st.get (2 * b + 1 + 2 ^ (m + 1) * g) j)) (fun b hb j hj ↦ by
          rw [packFold_get st c (by
            rw [hlen, pow_add]
            calc b + 2 ^ m * g < 2 ^ m + 2 ^ m * g := by omega
              _ = 2 ^ m * (g + 1) := by ring
              _ ≤ 2 ^ m * 2 ^ (point.length - 4) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 ^ (point.length - 4) * 2 ^ m := by ring) hj]
          rw [show 2 * (b + 2 ^ m * g) = 2 * b + 2 ^ (m + 1) * g by ring,
            show 2 * b + 2 ^ (m + 1) * g + 1 = 2 * b + 1 + 2 ^ (m + 1) * g by ring]) p,
      ternSum_fold κ w m (fun b ↦ st.get (b + 2 ^ (m + 1) * g)) c p]
    ring

/-! ## A round -/

/-- A sum over the cube of `e ++ D` at its equality weights, as a sum over `e`'s cube of sums over
`D`'s. -/
theorem sum_eqTable_append (e D : List E) (G : ℕ) (Φ : ℕ → E) :
    ∑ z ∈ Finset.range (2 ^ (G + e.length)), (eqTable (e ++ D)).getD z 0 * Φ z =
      ∑ b ∈ Finset.range (2 ^ e.length), (eqTable e).getD b 0 *
        ∑ g ∈ Finset.range (2 ^ G), (eqTable D).getD g 0 * Φ (b + 2 ^ e.length * g) := by
  rw [pow_add, sum_range_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb := Finset.mem_range.1 hb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [eqTable_append_getD, show (2 ^ e.length * g + b) % 2 ^ e.length = b by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb],
    show (2 ^ e.length * g + b) / 2 ^ e.length = g by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hb,
        Nat.zero_add],
    Nat.add_comm (2 ^ e.length * g) b]
  ring

/-- A ternary sum at digit `d` of the bound variable and a binary point `b` of the others. -/
theorem ternSum_digit (κ : E) (w : Array E) {m : ℕ} (hm : m ≤ 3) (V : ℕ → ℕ → E) {b : ℕ}
    (hb : b < 2 ^ m) :
    ternSum κ w (m + 1) V (0 + 3 * ternary b) = chiSum κ w (V (2 * b)) ∧
    ternSum κ w (m + 1) V (1 + 3 * ternary b) = chiSum κ w (V (2 * b + 1)) ∧
    ternSum κ w (m + 1) V (2 + 3 * ternary b) =
      quadSum w (fun j ↦ V (2 * b) j + V (2 * b + 1) j) := by
  obtain ⟨he, hi, -⟩ := ternE_ternary m (by omega) (fun b' ↦ V (2 * b') 0) b hb
  have hE (u : ℕ → E) : ternE m u (ternary b) = u b := (ternE_ternary m (by omega) u b hb).1
  have hI : hasInf m (ternary b) = false := hi
  clear he
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ternSum, ternE, hasInf] <;>
    simp [show ∀ d < 3, (d + 3 * ternary b) % 3 = d by omega,
      show ∀ d < 3, (d + 3 * ternary b) / 3 = ternary b by omega, hI, hE]

/-- **A bit-level round is the statement's pack round.** -/
theorem skipRound_eq {κ : E} {w : Array E} {point : List E} {m : ℕ} {sums : Array E}
    {st : PackState} (h : SkipInv κ w point (m + 1) sums st) :
    skipRound ((point.take skipVars).drop (4 - m)) sums = packRound κ w st := by
  have hm := h.le
  have hl := h.len
  set e := (point.take skipVars).drop (4 - m) with he
  have hel : e.length = m := by simp [e, skipVars]; omega
  have htail : st.rest.tail = e ++ point.drop 4 := by
    rw [h.rest, List.tail_drop, show 4 - (m + 1) + 1 = 4 - m by omega, he, skipVars,
      ← List.drop_append_of_le_length (by simp; omega), List.take_append_drop]
  have hlen : st.rest.length - 1 = (point.length - 4) + e.length := by
    rw [h.rest, List.length_drop, hel]; omega
  have hsum (d : ℕ) (hd : d < 3) :
      sumRange (eqTable e).size (fun b ↦ (eqTable e).getD b 0 * sums.getD (d + 3 * ternary b) 0) =
      ∑ b ∈ Finset.range (2 ^ e.length), (eqTable e).getD b 0 *
        ∑ g ∈ Finset.range (2 ^ (point.length - 4)), (eqTable (point.drop 4)).getD g 0 *
          ternSum κ w (m + 1) (fun b' ↦ st.get (b' + 2 ^ (m + 1) * g)) (d + 3 * ternary b) := by
    rw [sumRange_eq, size_eqTable]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb : b < 2 ^ m := by rw [← hel]; exact Finset.mem_range.1 hb
    have ht := (ternE_ternary m (by omega) (fun _ ↦ (0 : E)) b hb).2.2
    rw [h.get _ (by rw [pow_succ]; omega)]
  -- The rows of the pairs a binary point of the later variables and a group name.
  have hrow0 (b g : ℕ) : st.get (2 * b + 2 ^ (m + 1) * g) = st.get (2 * (b + 2 ^ e.length * g)) := by
    rw [hel]; congr 1; ring
  have hrow1 (b g : ℕ) : st.get (2 * b + 1 + 2 ^ (m + 1) * g) =
      st.get (2 * (b + 2 ^ e.length * g) + 1) := by
    rw [hel]; congr 1; ring
  have hdig (b : ℕ) (hb : b < 2 ^ e.length) (g : ℕ) :=
    ternSum_digit κ w (m := m) (by omega) (fun b' ↦ st.get (b' + 2 ^ (m + 1) * g))
      (b := b) (by rw [← hel]; exact hb)
  unfold skipRound
  dsimp only
  rw [packRound_eq, hlen, htail, sum_eqTable_append, sum_eqTable_append, sum_eqTable_append,
    hsum 0 (by norm_num), hsum 1 (by norm_num), hsum 2 (by norm_num)]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sum_congr rfl fun b hb ↦ congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
    rw [(hdig b (Finset.mem_range.1 hb) g).1, hrow0]
  · simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun b hb ↦ congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
    obtain ⟨h0, h1, h2⟩ := hdig b (Finset.mem_range.1 hb) g
    rw [h0, h1, h2, hrow0, hrow1]
  · refine Finset.sum_congr rfl fun b hb ↦ congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
    rw [(hdig b (Finset.mem_range.1 hb) g).2.2, hrow0, hrow1]

/-! ## The rounds -/

theorem drop_eq_cons {point : List E} {k : ℕ} (hk : k < point.length) :
    ∃ r, point.drop k = r :: point.drop (k + 1) := by
  cases h : point.drop k with
  | nil => simp at h; omega
  | cons r t =>
    refine ⟨r, ?_⟩
    have := congrArg List.tail h
    rw [List.tail_drop] at this
    rw [this]; rfl

/-- **The bit-level rounds are the statement's first pack rounds**: from sums that stand for the
state `st` (`SkipInv`) and the claim on it, they send what the statement sends and end on the
statement's state, the claim on it and the challenges. -/
theorem skipRounds_eq {β : Type} (κ : E) (w : Array E) (point : List E)
    (K : E → List E → Script β) : ∀ (m : ℕ) (sums : Array E) (value : E) (pt : List E)
    (st : PackState), SkipInv κ w point m sums st → value = fullSum κ w st →
    (skipRounds point (List.range' (4 - m) m) (sums, value, pt)).bind (fun x ↦ K x.2.1 x.2.2) =
      (sumcheckBy (packRound κ w) packFold (((point.drop (4 - m)).take m).map some) st).bind
        fun r ↦ K (fullSum κ w r.2) (pt ++ r.1)
  | 0, sums, value, pt, st, _, hv => by
    simp only [List.range'_zero, skipRounds, List.take_zero, List.map_nil, sumcheckBy,
      Script.ret_bind, List.append_nil, hv]
  | m + 1, sums, value, pt, st, h, hv => by
    have hm := h.le
    have hl := h.len
    obtain ⟨r, hr⟩ := drop_eq_cons (point := point) (k := 4 - (m + 1)) (by omega)
    rw [show 4 - (m + 1) + 1 = 4 - m by omega] at hr
    rw [List.range'_succ, hr, List.take_succ_cons, List.map_cons]
    simp only [skipRounds, show 4 - (m + 1) + 1 = 4 - m by omega, skipRound_eq h, bindRound,
      sumcheckBy, wire, Script.bind_assoc]
    refine Script.bind_congr fun _ _ ↦ ?_
    simp only [Script.sampleE, Script.bind]
    congr 1
    funext c
    rw [skipRounds_eq κ w point K m _ _ _ _ (skipInv_fold h c) (polyEval_packRound κ w st c)]
    refine Script.bind_congr fun r _ ↦ ?_
    rw [List.append_assoc, List.singleton_append]

end

end ProverAsm.Model.KeccakGkr.Layer
