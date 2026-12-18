module

public import LeanVM.Pcs.Zk.RefusalRare
public import LeanVM.Pcs.Zk.RefusalTight
public import LeanVM.Pcs.Zk.Step.LeafBad

/-!
# The refusals' bound of completeness, from the leaves' bad histories

`zkRefusal_le_of_leaf`: if the histories of the leaves turn bad with probability at most `ε Q`,
with `ε Q` within `leafBadBound Q`, the refusals of the honest prover are at most
`zkRefusalBound Q` (`Complete.ZkRefusalAtMost`): leaving the real world costs `leaveErrorTight ε Q`
(`lazyLeReal_tight`), and the Merkle-lazy world refuses within `refusalErrorZk Q`
(`lazyRefusalRare`), which together fit below `2^189` calls (`refusal_fit`).
`leafBad_le_tight`: the histories turn bad within `leafBadTrue Q`, the true terms of
`Step/LeafBad.lean`, which is within `leafBadBound Q`.
-/

@[expose] public section

namespace LeanPcs.Zk

open OracleComp OracleSpec
open scoped ENNReal

/-- **The error of the leaves' bad histories**, the true terms: a bad challenge, a leaf not hidden
by an opening, the freshness of the opening's challenges and a grind that finds no nonce. -/
noncomputable def leafBadTrue (Q : Nat) : ℚ :=
  6 / 2 ^ 128 + 51 / 2 ^ 192 + 1024 / 2 ^ 256 + 2 ^ 36 / 2 ^ 192 +
    (((Q : ℚ) + 2 ^ 36) / 2 ^ 191 + ((Q : ℚ) + 2 ^ 36) / 2 ^ 309) + 1 / 2 ^ 200

/-- **The bound on the leaves' bad histories that the fit asks**. -/
noncomputable def leafBadBound (Q : Nat) : ℚ :=
  ((Q : ℚ) + 2 ^ 40) / 2 ^ 191 + ((Q : ℚ) + 2 ^ 37) / 2 ^ 309 + 100 / 2 ^ 128

theorem leafBadTrue_nonneg (Q : Nat) : 0 ≤ leafBadTrue Q := by unfold leafBadTrue; positivity

/-- A term of the fit: a fraction of `2^m` over `2^k` is at most `1 / 2^128` if `m + 128 ≤ k`. -/
theorem small_div {c : ℚ} {m k : ℕ} (hc : c ≤ 2 ^ m) (hk : m + 128 ≤ k) :
    c / 2 ^ k ≤ 1 / 2 ^ 128 := by
  have h1 : c / 2 ^ k ≤ 2 ^ m / 2 ^ k := div_le_div_of_nonneg_right hc (by positivity)
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hk

/-- A square over a power of two is linear. -/
theorem sq_div_le {W : ℚ} {a b : ℕ} (hW0 : 0 ≤ W) (hW : W ≤ 2 ^ a) :
    W ^ 2 / 2 ^ (a + b) ≤ W / 2 ^ b := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, sq]
  have : W * W ≤ W * 2 ^ a := mul_le_mul_of_nonneg_left hW hW0
  nlinarith [pow_pos (by norm_num : (0 : ℚ) < 2) b]

/-- A fraction decreases with its denominator's exponent. -/
theorem div_pow_le {x : ℚ} {j k : ℕ} (hx : 0 ≤ x) (h : j ≤ k) : x / 2 ^ k ≤ x / 2 ^ j :=
  div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- A term `(q + 2^m) / 2^k` is within `q / 2^j + 1 / 2^128`, for `j ≤ k` and `m + 128 ≤ k`. -/
theorem lin_div_le {q : ℚ} {m j k : ℕ} (hq : 0 ≤ q) (hjk : j ≤ k) (hmk : m + 128 ≤ k) :
    (q + 2 ^ m) / 2 ^ k ≤ q / 2 ^ j + 1 / 2 ^ 128 := by
  rw [add_div]
  exact add_le_add (div_pow_le hq hjk) (small_div le_rfl hmk)

set_option exponentiation.threshold 1700 in
/-- **The errors fit the statement's bound** below `2^189` calls. -/
theorem refusal_fit {Q : Nat} (hQ : Q < 2 ^ 189) {ε : ℕ → ℚ} (hε : ε Q ≤ leafBadBound Q) :
    leaveErrorTight ε Q + refusalErrorZk Q ≤ Complete.zkRefusalBound Q := by
  have hq0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg Q
  have hq : (Q : ℚ) ≤ 2 ^ 189 := by exact_mod_cast hQ.le
  have hW : (Q : ℚ) + 2 ^ 82 ≤ 2 ^ 190 := by
    have h82 : (2 : ℚ) ^ 82 ≤ 2 ^ 189 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h190 : (2 : ℚ) ^ 190 = 2 * 2 ^ 189 := pow_succ' 2 189
    linarith
  have hW0 : (0 : ℚ) ≤ (Q : ℚ) + 2 ^ 82 := by positivity
  have tA : ((Q : ℚ) + 2 ^ 82) ^ 2 / 2 ^ 508 ≤ (Q : ℚ) / 2 ^ 200 + 1 / 2 ^ 128 := by
    have h := sq_div_le (a := 190) (b := 318) hW0 hW
    have e : (2 : ℚ) ^ (190 + 318) = 2 ^ 508 := by norm_num
    rw [e] at h
    exact h.trans (lin_div_le hq0 (by norm_num) (by norm_num))
  have tS : ((Q : ℚ) + 2 ^ 82) ^ 2 / 2 ^ 1600 ≤ (Q : ℚ) / 2 ^ 200 + 1 / 2 ^ 128 := by
    have h := sq_div_le (a := 190) (b := 1410) hW0 hW
    have e : (2 : ℚ) ^ (190 + 1410) = 2 ^ 1600 := by norm_num
    rw [e] at h
    exact h.trans (lin_div_le hq0 (by norm_num) (by norm_num))
  have tC : 3 * ((Q : ℚ) + 2 ^ 82) * (2 ^ 31 / 2 ^ 1088) ≤ (Q : ℚ) / 2 ^ 200 + 1 / 2 ^ 128 := by
    have e : 3 * ((Q : ℚ) + 2 ^ 82) * (2 ^ 31 / 2 ^ 1088) =
        (Q : ℚ) * (3 * 2 ^ 31) / 2 ^ 1088 + (3 * 2 ^ 113) / 2 ^ 1088 := by ring
    rw [e]
    refine add_le_add ?_ (small_div (m := 115) (by norm_num) (by norm_num))
    rw [mul_div_assoc]
    have : (3 * 2 ^ 31 : ℚ) / 2 ^ 1088 ≤ 1 / 2 ^ 200 := by norm_num
    calc (Q : ℚ) * ((3 * 2 ^ 31) / 2 ^ 1088) ≤ (Q : ℚ) * (1 / 2 ^ 200) :=
          mul_le_mul_of_nonneg_left this hq0
      _ = (Q : ℚ) / 2 ^ 200 := by ring
  have tH := lin_div_le (m := 40) (j := 200) hq0 le_rfl (by norm_num)
  have tB := lin_div_le (m := 40) (j := 191) hq0 le_rfl (by norm_num)
  have tD : (1 : ℚ) / 2 ^ 200 ≤ 1 / 2 ^ 128 := div_pow_le (by norm_num) (by norm_num)
  have tK := lin_div_le (m := 37) (j := 200) hq0 (by norm_num) (by norm_num) (k := 309)
  have tK' := lin_div_le (m := 36) (j := 200) hq0 (by norm_num) (by norm_num) (k := 309)
  have tB' := lin_div_le (m := 36) (j := 191) hq0 le_rfl (by norm_num)
  have hε' : ε Q ≤ ((Q : ℚ) / 2 ^ 191 + 1 / 2 ^ 128) + ((Q : ℚ) / 2 ^ 200 + 1 / 2 ^ 128) +
      100 / 2 ^ 128 :=
    by unfold leafBadBound at hε; linarith [tB, tK]
  have tD2 : m2Error ≤ 1 / 2 ^ 128 := by unfold m2Error; exact tD
  have hq' : (Q : ℚ) / 2 ^ 189 = 4 * ((Q : ℚ) / 2 ^ 191) := by
    rw [show (2 : ℚ) ^ 191 = 2 ^ 189 * 4 by norm_num]; field_simp
  have h200 : (Q : ℚ) / 2 ^ 200 ≤ (Q : ℚ) / 2 ^ 191 / 8 := by
    rw [show (2 : ℚ) ^ 200 = 2 ^ 191 * 512 by norm_num]
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [pow_pos (by norm_num : (0:ℚ) < 2) 191])
  have h51 : (0 : ℚ) ≤ 2 ^ 51 / 2 ^ 189 := by positivity
  unfold leaveErrorTight lazyErrorTight refusalErrorZk srcNodupError Complete.zkRefusalBound
  have tG : (1 : ℚ) / 2 ^ 200 ≤ 1 / 2 ^ 128 := tD
  have hc : (1 : ℚ) / 2 ^ 120 = 256 / 2 ^ 128 := by norm_num
  have hq2 : ((Q : ℚ) + 2 ^ 51) / 2 ^ 189 = (Q : ℚ) / 2 ^ 189 + 2 ^ 51 / 2 ^ 189 := add_div _ _ _
  rw [hc, hq2]
  have hn : (0 : ℚ) ≤ (Q : ℚ) / 2 ^ 191 := by positivity
  have hU : (1 : ℚ) / 2 ^ 128 ≥ 0 := by positivity
  nlinarith [tA, tS, tC, tH, tB', tK', tD2, tG, hε', hq', h200, h51, hn, hU]

set_option exponentiation.threshold 400 in
/-- **The histories of the leaves turn bad within the true terms.** -/
theorem leafBad_le_tight : LeafBadPlainLe fun Q ↦ ENNReal.ofReal (leafBadTrue Q) := by
  intro distinguisher Q hD
  have hideal := run_le_ideal (hidingDistinguisher_callsAtMost hD) LeafOpen
    (ENNReal.ofReal (goodError + leafError))
    fun n logInvRate hvalid choose hchoose queries hqueries ↦
      idealOpening_leafOpen_le hvalid choose hchoose queries hqueries
  rw [choiceRun_hiding, bind_assoc] at hideal
  simp only [pure_bind] at hideal
  refine ((prEvent_bind_mono _ _ _ fun c ↦
    (turnsLeafBadPlain_le_hiding c).trans (turnsLeafBadPlain_hiding_le c)).trans hideal).trans ?_
  have h0 : (0 : ℝ) ≤ goodError + leafError := by unfold goodError leafError; positivity
  have h1 : (0 : ℝ) ≤ freshError Q := by unfold freshError; positivity
  have h2 : (0 : ℝ) ≤ grindError := by unfold grindError; positivity
  rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (add_nonneg h0 h1) h2]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold leafBadTrue goodError leafError freshError grindError
  push_cast
  ring

set_option exponentiation.threshold 400 in
/-- The true terms are within the bound that the fit asks. -/
theorem leafBadTrue_le (Q : Nat) : leafBadTrue Q ≤ leafBadBound Q := by
  have hq0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg Q
  have h1 : (51 : ℚ) / 2 ^ 192 ≤ 1 / 2 ^ 128 := small_div (m := 6) (by norm_num) (by norm_num)
  have h2 : (2 : ℚ) ^ 36 / 2 ^ 192 ≤ 1 / 2 ^ 128 := small_div (m := 36) le_rfl (by norm_num)
  have h3 : (1 : ℚ) / 2 ^ 200 ≤ 1 / 2 ^ 128 := div_pow_le (by norm_num) (by norm_num)
  have h4 : (1024 : ℚ) / 2 ^ 256 ≤ 1 / 2 ^ 128 := small_div (m := 10) (by norm_num) (by norm_num)
  have h5 : ((Q : ℚ) + 2 ^ 36) / 2 ^ 191 ≤ ((Q : ℚ) + 2 ^ 40) / 2 ^ 191 :=
    div_le_div_of_nonneg_right (by linarith [show (2 : ℚ) ^ 36 ≤ 2 ^ 40 by norm_num])
      (by positivity)
  have h6 : ((Q : ℚ) + 2 ^ 36) / 2 ^ 309 ≤ ((Q : ℚ) + 2 ^ 37) / 2 ^ 309 :=
    div_le_div_of_nonneg_right (by linarith [show (2 : ℚ) ^ 36 ≤ 2 ^ 37 by norm_num])
      (by positivity)
  unfold leafBadTrue leafBadBound
  linarith

/-- **The refusals of the honest prover are rare**, from the histories of the leaves turning bad
within `ε Q`, which is within the bound that fits. -/
theorem zkRefusal_le_of_leaf {ε : ℕ → ℚ} (hε0 : ∀ Q, 0 ≤ ε Q)
    (hbad : LeafBadPlainLe fun Q ↦ ENNReal.ofReal (ε Q)) (hle : ∀ Q, ε Q ≤ leafBadBound Q) :
    Complete.ZkRefusalAtMost Complete.zkRefusalBound :=
  Complete.zkRefusal_le_of_zk
    (fun Q ↦ by
      unfold leaveErrorTight lazyErrorTight m2Error
      have := hε0 Q
      positivity)
    refusalErrorZk_nonneg (lazyLeReal_tight hε0 hbad) lazyRefusalRare fun Q hQ ↦
      refusal_fit hQ (hle Q)

/-- **The refusals of the honest prover are rare.** -/
theorem zkRefusal_le_zk : Complete.ZkRefusalAtMost Complete.zkRefusalBound :=
  zkRefusal_le_of_leaf leafBadTrue_nonneg leafBad_le_tight leafBadTrue_le

end LeanPcs.Zk

end
