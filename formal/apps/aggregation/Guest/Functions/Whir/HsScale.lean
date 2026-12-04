/-
  Guest.Functions.Whir.HsScale

  The high parts' normalizers the template bakes are `hsNorm`'s: the inverses of the subspace
  roots over a coefficient's bits, at the mid levels times `W_μ(β_μ)⁻¹`.
-/

module

public import Guest.Functions.Whir.Template
public import Guest.Functions.Whir.Vanish
public import Guest.Pow
public import Guest.Functions.Opening.NovelEval

/-!
# The normalizers' values

`hsScale v bits c init` (`Template.lean`) multiplies `init` by `VANISH_INVS_BY_COLS[v + i]` over the set
bits `i < bits` of `c` with `Pow.mulN`, the product of `K` on words (`Pow.ofBits_mulN`).

* `ofBits_hsScale`: `hsScale` multiplies `init` by the inverses' words over `c`'s bits;
* `ofBits_hsScale_norm`: where the tables hold the roots (`vanishOk v (μ + 1)`),
  `hsScale v bits c init` is `init · hsNorm μ bits c`;
* `hsScale_all`: at every level the high bits are at most `logCols + 1`, and the final level's
  tables hold `yrLog + 1` roots (`vanishOk`), decided by the kernel;
* `hsScale_mid` (`osHsMid`): a mid level's normalizer is `W_μ(β_μ)⁻¹ · hsNorm μ highBits c`,
  `μ = logCols`;
* `hsScale_final` (`osHsFinal`): the final lane's is `hsNorm yrLog (yrLog + 1) c`.

With `NovelEval.residual_high_eq` and `NovelEval.novelSum_eq_novelEval` these turn the guest's
`novel_eval` into the verifier's `novelEval`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Protocol Pcs LeanVM.Guest.Functions Common.Parameters

@[expose] public section

/-- Level `l`'s high bits fit. -/
def hsMidOk (m l : ℕ) : Bool := decide ((osLv m l).highBits ≤ (osLv m l).logCols + 1)

/-- The final level's tables hold `yrLog + 1` roots. -/
def hsFinOk (m : ℕ) (lv : OsLv) : Bool := vanishOk lv.vanish ((osCfg m).yrLog + 1)

/-- Candidate `m`'s normalizers' conditions. -/
def hsScaleOk (m : ℕ) : Bool :=
  ((List.range (osNLevels m)).all fun l ↦ hsMidOk m l) && hsFinOk m (osLv m (osCfg m).yrLevel)

/-- **Every candidate's normalizers' conditions.** -/
theorem hsScale_all : ∀ m < ligNSizes, hsScaleOk m = true := by
  decide +kernel

theorem ofBits_hsScale (v c init : ℕ) : ∀ bits : ℕ,
    K.ofBits (hsScale v bits c init) = K.ofBits init *
      ∏ i ∈ Finset.range bits, if c.testBit i then K.ofBits (vanishInv (v + i)) else 1
  | 0 => by simp [hsScale]
  | b + 1 => by
    have ih := ofBits_hsScale v c init b
    unfold hsScale at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.prod_range_succ]
    split
    · rw [Pow.ofBits_mulN, ih]; ring
    · rw [ih, mul_one]

/-- **A normalizer's value**, where the tables hold the roots. -/
theorem ofBits_hsScale_norm {v mu bits c init : ℕ} (hv : vanishOk v (mu + 1) = true)
    (hb : bits ≤ mu + 1) : K.ofBits (hsScale v bits c init) = K.ofBits init * hsNorm mu bits c := by
  rw [ofBits_hsScale, hsNorm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [vanish_inv hv i (by have := Finset.mem_range.1 hi; omega)]

theorem hsScaleOk_mid {m l : ℕ} (hm : m < ligNSizes) (hl : l < osNLevels m) : hsMidOk m l = true := by
  have h := hsScale_all m hm
  simp only [hsScaleOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.1 l hl

/-- **A mid level's normalizer** (`osHsMid`): `W_μ(β_μ)⁻¹ · hsNorm μ highBits c`, `μ = logCols`. -/
theorem hsScale_mid {m l c : ℕ} (hm : m < ligNSizes) (hl : l < osNLevels m) (_hc : c < (osLv m l).folds) :
    K.ofBits (hsScale (osLv m l).vanish (osLv m l).highBits c
        (vanishInv ((osLv m l).vanish + (osLv m l).logCols))) =
      ((Verifier.subspaceRoots (osLv m l).logCols).getD (osLv m l).logCols 0)⁻¹ *
        hsNorm (osLv m l).logCols (osLv m l).highBits c := by
  have h := hsScaleOk_mid hm hl
  simp only [hsMidOk, decide_eq_true_eq] at h
  have hv := vanish_all m hm l hl
  rw [ofBits_hsScale_norm hv h, vanish_inv hv _ le_rfl]

/-- The final level's row. -/
abbrev osLvFin (m : ℕ) : OsLv := osLv m (osCfg m).yrLevel

theorem hsScaleOk_fin {m : ℕ} (hm : m < ligNSizes) : hsFinOk m (osLvFin m) = true := by
  have h := hsScale_all m hm
  simp only [hsScaleOk, Bool.and_eq_true] at h
  exact h.2

/-- **The final lane's normalizer** (`osHsFinal`): `hsNorm yrLog (yrLog + 1) c`. -/
theorem hsScale_final {m c : ℕ} (hm : m < ligNSizes) (_hc : c < (osCfg m).yrLen + (osLvFin m).folds) :
    K.ofBits (hsScale (osLvFin m).vanish ((osCfg m).yrLog + 1) c 1) =
      hsNorm (osCfg m).yrLog ((osCfg m).yrLog + 1) c := by
  have h := hsScaleOk_fin hm
  rw [ofBits_hsScale_norm h le_rfl, show K.ofBits 1 = 1 from rfl, one_mul]

end
end LeanVM.Guest.Functions.Whir
