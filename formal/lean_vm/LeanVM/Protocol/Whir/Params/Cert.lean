/-
  LeanVM.Protocol.Whir.Params.Cert

  A level's Johnson certificate: a dyadic slack and a dyadic bracket of `√ρ₋`, the natural-number
  bounds they give on ArkLib's threshold and exception count, and the uniform exact line agreement
  of the level's code at the certificate's threshold.
-/

module

public import LeanVM.Protocol.ToArkLib.Whir.Fold
public import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds

/-!
# Level certificates

A fold round's bad challenges are counted by ArkLib's Johnson exceptional set
(`lineExactAgreementBound_johnson`), a real number of a level's `n = 2^(κ+R)`, `D = 2^κ − 1` and
slack `η`, at the threshold `⌈(√ρ₋ + η) n⌉₊`, `ρ₋ = D / n`. A `Cert` fixes `κ`, `R`, the slack
`η = e / 2^22` and a bracket `s / 2^40 ≤ √ρ₋ ≤ (s + 1) / 2^40`, and computes from them, by rounding
the bracket's ends outward, natural numbers `thrLo ≤ ⌈(√ρ₋ + η) n⌉₊ ≤ thrHi` and an exception count
`excHi` (`Cert.OK` records the rounding inequalities, each a `Nat` comparison).

* `Cert.lineExact`: **a checked certificate's code has uniform exact line agreement at the
  threshold `thrHi`, at most `excHi` exceptional challenges per pair of words**, over any field and
  domain of `n` points. `thrHi` is the threshold the level's analysis runs at.
* `Cert.D_lt_thrHi`: the threshold exceeds the degree.

The module depends on no field of leanVM, so that the parameters' kernel check imports little.
-/

namespace LeanVM.Protocol.Whir.Params

open ReedSolomon.HiddenDerivative

@[expose] public section

/-- The denominator of the bracket of `√ρ₋`. -/
abbrev sqrtDen : ℕ := 2 ^ 40

/-- The denominator of the Johnson slack. -/
abbrev slackDen : ℕ := 2 ^ 22

/-- A level's certificate: message variables `κ`, rate exponent `R`, Johnson slack
`η = e / 2^22`, and the bracket `s / 2^40 ≤ √ρ₋ ≤ (s + 1) / 2^40`. -/
structure Cert where
  /-- The message variables. -/
  κ : ℕ
  /-- The log inverse rate. -/
  R : ℕ
  /-- The numerator of the slack `η = e / 2^22`. -/
  e : ℕ
  /-- The numerator of the lower end of the bracket of `√ρ₋`. -/
  s : ℕ

namespace Cert

variable (c : Cert)

/-- The block length `2^(κ+R)`. -/
def n : ℕ := 2 ^ (c.κ + c.R)

/-- The degree bound `2^κ − 1`. -/
def D : ℕ := 2 ^ c.κ - 1

/-- `⌈((s + 1)/2^40 + η) n⌉`, above ArkLib's threshold: the level's threshold. -/
def thrHi : ℕ :=
  (((c.s + 1) * slackDen + c.e * sqrtDen) * c.n + sqrtDen * slackDen - 1) / (sqrtDen * slackDen)

/-- `⌈(s/2^40 + η) n⌉`, below ArkLib's threshold. -/
def thrLo : ℕ :=
  ((c.s * slackDen + c.e * sqrtDen) * c.n + sqrtDen * slackDen - 1) / (sqrtDen * slackDen)

/-- `max ⌈((s + 1)/2^40)/(2η)⌉ 3`, above ArkLib's multiplicity `johnsonM`. -/
def mHi : ℕ := max (((c.s + 1) * slackDen + 2 * c.e * sqrtDen - 1) / (2 * c.e * sqrtDen)) 3

/-- Above ArkLib's `johnsonMu = ⌈t/√ρ₋⌉ − 1`, `t = johnsonM + 1/2`. -/
def muHi : ℕ := ((2 * c.mHi + 1) * sqrtDen + 2 * c.s - 1) / (2 * c.s) - 1

/-- Above ArkLib's `johnsonH = ⌈t²/(3ρ₋)⌉ − 1`. -/
def hHi : ℕ := ((2 * c.mHi + 1) ^ 2 * c.n + 12 * c.D - 1) / (12 * c.D) - 1

/-- The numerator of the exception count at the bounds, over `thrLo − D`. -/
def excNum : ℕ :=
  ((2 * c.muHi - 1) * c.hHi + (c.n - c.D - 1) * c.muHi) * (c.thrLo - c.D) +
    (c.n - c.D) * (c.hHi + c.muHi + 4 * c.D * c.muHi * c.hHi)

/-- `⌊excNum / (thrLo − D)⌋`, above ArkLib's exception count. -/
def excHi : ℕ := c.excNum / (c.thrLo - c.D)

/-- **A checked certificate**: the code's side conditions, the bracket of `√ρ₋`, and the rounding
inequalities of the computed bounds. -/
structure OK : Prop where
  /-- At least one message variable. -/
  hκ : 1 ≤ c.κ
  /-- Rate at most `1/2`. -/
  hR : 1 ≤ c.R
  /-- Positive slack. -/
  he : 0 < c.e
  /-- Positive lower end of the bracket. -/
  hs : 0 < c.s
  /-- `s/2^40 ≤ √(D/n)`. -/
  sqrtLo : c.s ^ 2 * c.n ≤ c.D * sqrtDen ^ 2
  /-- `√(D/n) ≤ (s+1)/2^40`. -/
  sqrtHi : c.D * sqrtDen ^ 2 ≤ (c.s + 1) ^ 2 * c.n
  /-- `thrHi` rounds the threshold's upper end up. -/
  thrHi : ((c.s + 1) * slackDen + c.e * sqrtDen) * c.n ≤ c.thrHi * (sqrtDen * slackDen)
  /-- `thrLo − 1` is below the threshold's lower end. -/
  thrLo : (c.thrLo - 1) * (sqrtDen * slackDen) < (c.s * slackDen + c.e * sqrtDen) * c.n
  /-- `thrLo` is positive. -/
  thrLo_pos : 1 ≤ c.thrLo
  /-- `mHi` is above the multiplicity's ceiling argument. -/
  mHi : (c.s + 1) * slackDen ≤ c.mHi * (2 * c.e * sqrtDen)
  /-- `mHi` is at least `3`. -/
  mHi_ge : 3 ≤ c.mHi
  /-- `muHi + 1` is above `t/√ρ₋`. -/
  muHi : (2 * c.mHi + 1) * sqrtDen ≤ 2 * (c.muHi + 1) * c.s
  /-- `hHi + 1` is above `t²/(3ρ₋)`. -/
  hHi : (2 * c.mHi + 1) ^ 2 * c.n ≤ 12 * c.D * (c.hHi + 1)
  /-- The threshold's lower bound exceeds the degree. -/
  D_lt : c.D < c.thrLo
  /-- `excHi + 1` exceeds the exception count's bound. -/
  excHi : c.excNum < (c.excHi + 1) * (c.thrLo - c.D)

/-- `OK` as a conjunction, for its decision procedure. -/
theorem ok_iff : c.OK ↔
    1 ≤ c.κ ∧ 1 ≤ c.R ∧ 0 < c.e ∧ 0 < c.s ∧
      c.s ^ 2 * c.n ≤ c.D * sqrtDen ^ 2 ∧ c.D * sqrtDen ^ 2 ≤ (c.s + 1) ^ 2 * c.n ∧
      ((c.s + 1) * slackDen + c.e * sqrtDen) * c.n ≤ c.thrHi * (sqrtDen * slackDen) ∧
      (c.thrLo - 1) * (sqrtDen * slackDen) < (c.s * slackDen + c.e * sqrtDen) * c.n ∧
      1 ≤ c.thrLo ∧ (c.s + 1) * slackDen ≤ c.mHi * (2 * c.e * sqrtDen) ∧ 3 ≤ c.mHi ∧
      (2 * c.mHi + 1) * sqrtDen ≤ 2 * (c.muHi + 1) * c.s ∧
      (2 * c.mHi + 1) ^ 2 * c.n ≤ 12 * c.D * (c.hHi + 1) ∧ c.D < c.thrLo ∧
      c.excNum < (c.excHi + 1) * (c.thrLo - c.D) :=
  ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ ↦
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
   fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ ↦
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩⟩

/-- `OK` is decided by its conjunction. -/
instance : Decidable c.OK := decidable_of_iff _ c.ok_iff.symm

/-! ## The bracket in `ℝ` -/

variable {c}

/-- The block length is positive. -/
theorem n_pos : 0 < c.n := Nat.two_pow_pos _

theorem one_le_D (h : c.OK) : 1 ≤ c.D := by
  have : 2 ≤ 2 ^ c.κ :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ c.κ := Nat.pow_le_pow_right (by norm_num) h.hκ
  simp only [D]; omega

theorem D_le (h : c.OK) : c.D ≤ c.n - 2 := by
  have : 2 * 2 ^ c.κ ≤ 2 ^ (c.κ + c.R) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ c.R := Nat.pow_le_pow_right (by norm_num) h.hR)
  have := one_le_D h
  simp only [D, n] at *; omega

/-- The bracket of `√ρ₋`. -/
theorem sqrt_mem (h : c.OK) :
    (c.s : ℝ) / sqrtDen ≤ √(johnsonRhoMinus c.n c.D) ∧
      √(johnsonRhoMinus c.n c.D) ≤ ((c.s + 1 : ℕ) : ℝ) / sqrtDen := by
  have hlo := h.sqrtLo
  have hhi := h.sqrtHi
  have hn : (0 : ℝ) < c.n := by exact_mod_cast n_pos
  have hS : (0 : ℝ) < sqrtDen := by positivity
  rw [johnsonRhoMinus]
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) hn]
    exact_mod_cast hlo
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ hn (by positivity)]
    exact_mod_cast hhi

/-- The slack as a real. -/
noncomputable def eta (c : Cert) : ℝ := (c.e : ℝ) / slackDen

/-- The slack is positive. -/
theorem eta_pos (h : c.OK) : 0 < c.eta := by
  have := h.he
  unfold eta
  positivity

/-- The agreement fraction is below `((s + 1)·2^22 + e·2^40) / 2^62`. -/
theorem agreement_le (h : c.OK) :
    johnsonAgreement c.n c.D c.eta ≤
      (((c.s + 1) * slackDen + c.e * sqrtDen : ℕ) : ℝ) / (sqrtDen * slackDen : ℕ) := by
  rw [johnsonAgreement]
  have h1 := (sqrt_mem h).2
  have : ((c.s + 1 : ℕ) : ℝ) / sqrtDen + c.eta =
      (((c.s + 1) * slackDen + c.e * sqrtDen : ℕ) : ℝ) / (sqrtDen * slackDen : ℕ) := by
    unfold eta
    push_cast
    field_simp
  linarith

/-- The agreement fraction is above `(s·2^22 + e·2^40) / 2^62`. -/
theorem agreement_ge (h : c.OK) :
    (((c.s * slackDen + c.e * sqrtDen : ℕ) : ℝ) / (sqrtDen * slackDen : ℕ)) ≤
      johnsonAgreement c.n c.D c.eta := by
  rw [johnsonAgreement]
  have h1 := (sqrt_mem h).1
  have : (c.s : ℝ) / sqrtDen + c.eta =
      (((c.s * slackDen + c.e * sqrtDen : ℕ) : ℝ) / (sqrtDen * slackDen : ℕ)) := by
    unfold eta
    push_cast
    field_simp
  linarith

/-- ArkLib's threshold at the certificate's slack. -/
noncomputable def thr (c : Cert) : ℕ := ⌈johnsonAgreement c.n c.D c.eta * c.n⌉₊

/-! ## The bounds -/

/-- **ArkLib's threshold is at most `thrHi`.** -/
theorem thr_le (h : c.OK) : c.thr ≤ c.thrHi := by
  have hb := h.thrHi
  refine Nat.ceil_le.mpr ?_
  have hn : (0 : ℝ) ≤ c.n := by positivity
  refine (mul_le_mul_of_nonneg_right (agreement_le h) hn).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact_mod_cast hb

/-- **ArkLib's threshold is at least `thrLo`.** -/
theorem thrLo_le (h : c.OK) : c.thrLo ≤ c.thr := by
  have hb := h.thrLo
  have h1 := h.thrLo_pos
  have hlt : c.thrLo - 1 < c.thr := by
    refine Nat.lt_ceil.mpr ?_
    have hn : (0 : ℝ) ≤ c.n := by positivity
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (agreement_ge h) hn)
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    exact_mod_cast hb
  omega

/-- **The threshold exceeds the degree.** -/
theorem D_lt_thrHi (h : c.OK) : c.D < c.thrHi :=
  h.D_lt.trans_le ((thrLo_le h).trans (thr_le h))

/-- ArkLib's multiplicity is at most `mHi`. -/
theorem johnsonM_le (h : c.OK) : johnsonM c.n c.D c.eta ≤ c.mHi := by
  have hb := h.mHi
  have h3 := h.mHi_ge
  refine max_le (Nat.ceil_le.mpr ?_) h3
  have hhi := (sqrt_mem h).2
  have hη := eta_pos h
  rw [div_le_iff₀ (by positivity)]
  refine hhi.trans ?_
  unfold eta
  rw [div_le_iff₀ (by positivity)]
  have : (c.mHi : ℝ) * (2 * ((c.e : ℝ) / slackDen)) * sqrtDen =
      ((c.mHi * (2 * c.e * sqrtDen) : ℕ) : ℝ) / slackDen := by
    push_cast
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  exact_mod_cast hb

/-- ArkLib's degree bound `johnsonMu` is at most `muHi`. -/
theorem johnsonMu_le (h : c.OK) : johnsonMu c.n c.D c.eta ≤ c.muHi := by
  have hs := h.hs
  have hb := h.muHi
  have hm := johnsonM_le h
  have hlo := (sqrt_mem h).1
  have hlo0 : (0 : ℝ) < (c.s : ℝ) / sqrtDen := by positivity
  suffices hc : ⌈johnsonT c.n c.D c.eta / √(johnsonRhoMinus c.n c.D)⌉₊ ≤ c.muHi + 1 by
    unfold johnsonMu
    omega
  refine Nat.ceil_le.mpr ?_
  have ht : johnsonT c.n c.D c.eta ≤ ((2 * c.mHi + 1 : ℕ) : ℝ) / 2 := by
    unfold johnsonT
    have : (johnsonM c.n c.D c.eta : ℝ) ≤ c.mHi := by exact_mod_cast hm
    push_cast
    linarith
  have ht0 : 0 ≤ johnsonT c.n c.D c.eta := by unfold johnsonT; positivity
  calc johnsonT c.n c.D c.eta / √(johnsonRhoMinus c.n c.D)
      ≤ (((2 * c.mHi + 1 : ℕ) : ℝ) / 2) / ((c.s : ℝ) / sqrtDen) :=
        div_le_div₀ (by positivity) ht hlo0 hlo
    _ ≤ _ := by
        rw [div_div_eq_mul_div, div_le_iff₀ (by positivity), div_mul_eq_mul_div,
          div_le_iff₀ (by positivity)]
        have : ((c.muHi + 1 : ℕ) : ℝ) * c.s * 2 = ((2 * (c.muHi + 1) * c.s : ℕ) : ℝ) := by
          push_cast; ring
        push_cast at this ⊢
        rw [this]
        exact_mod_cast hb

/-- ArkLib's height `johnsonH` is at most `hHi`. -/
theorem johnsonH_le (h : c.OK) : johnsonH c.n c.D c.eta ≤ c.hHi := by
  have hb := h.hHi
  have hm := johnsonM_le h
  have hD : 1 ≤ c.D := one_le_D h
  have hn := n_pos (c := c)
  suffices hc : ⌈johnsonT c.n c.D c.eta ^ 2 / (3 * johnsonRhoMinus c.n c.D)⌉₊ ≤ c.hHi + 1 by
    unfold johnsonH
    omega
  refine Nat.ceil_le.mpr ?_
  have ht : johnsonT c.n c.D c.eta ≤ ((2 * c.mHi + 1 : ℕ) : ℝ) / 2 := by
    unfold johnsonT
    have : (johnsonM c.n c.D c.eta : ℝ) ≤ c.mHi := by exact_mod_cast hm
    push_cast
    linarith
  have ht0 : 0 ≤ johnsonT c.n c.D c.eta := by unfold johnsonT; positivity
  have hD' : (0 : ℝ) < c.D := by exact_mod_cast hD
  have hn' : (0 : ℝ) < c.n := by exact_mod_cast hn
  rw [johnsonRhoMinus, div_le_iff₀ (by positivity)]
  calc johnsonT c.n c.D c.eta ^ 2 ≤ (((2 * c.mHi + 1 : ℕ) : ℝ) / 2) ^ 2 := by gcongr
    _ ≤ _ := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        have hb' : (((2 * c.mHi + 1) ^ 2 * c.n : ℕ) : ℝ) ≤ ((12 * c.D * (c.hHi + 1) : ℕ) : ℝ) := by
          exact_mod_cast hb
        push_cast at hb'
        have : ((c.hHi + 1 : ℕ) : ℝ) * (3 * ((c.D : ℝ) / c.n)) * 2 ^ 2 =
            (12 * c.D * (c.hHi + 1)) / c.n := by
          push_cast
          field_simp
          ring
        rw [this, le_div_iff₀ hn']
        push_cast
        linarith

/-- **ArkLib's exception count is below `excHi + 1`.** -/
theorem exc_lt (h : c.OK) : johnsonExceptionCount c.n c.D c.thr c.eta < c.excHi + 1 := by
  have hDA := h.D_lt
  have hb := h.excHi
  have hlo := thrLo_le h
  have hmu := johnsonMu_le h
  have hh := johnsonH_le h
  have hθ : johnsonTheta c.n c.D c.thr ≤ ((c.n - c.D : ℕ) : ℝ) / (c.thrLo - c.D : ℕ) := by
    unfold johnsonTheta
    gcongr
    exact_mod_cast Nat.sub_pos_of_lt hDA
  have hθ0 : 0 ≤ johnsonTheta c.n c.D c.thr := by unfold johnsonTheta; positivity
  have hpos : (0 : ℝ) < (c.thrLo - c.D : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hDA
  calc johnsonExceptionCount c.n c.D c.thr c.eta
      ≤ ((2 * c.muHi - 1 : ℕ) : ℝ) * c.hHi +
          ((c.n - c.D : ℕ) : ℝ) / (c.thrLo - c.D : ℕ) *
            (c.hHi + c.muHi + 4 * c.D * c.muHi * c.hHi) + ((c.n - c.D - 1 : ℕ) : ℝ) * c.muHi := by
        unfold johnsonExceptionCount
        simp only
        gcongr
    _ = (c.excNum : ℝ) / (c.thrLo - c.D : ℕ) := by
        rw [eq_div_iff hpos.ne', excNum]
        push_cast
        field_simp
        ring
    _ < _ := by
        rw [div_lt_iff₀ hpos]
        exact_mod_cast hb

/-- A uniform exact line agreement bound with a real bound holds with its floor. -/
theorem lineExact_floor {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {domain : ι ↪ F}
    {k A : ℕ} {B : ℝ} (hB : ReedSolomon.LineExactAgreementBound domain k A B) :
    ReedSolomon.LineExactAgreementBound domain k A (⌊B⌋₊ : ℝ) := fun f g ↦
  (hB f g).imp fun _ hex ↦ ⟨by exact_mod_cast Nat.le_floor hex.1, hex.2⟩

/-- **The code of a checked certificate has uniform exact line agreement** at the threshold
`thrHi`, at most `excHi` exceptional challenges per pair of words, over any field. -/
theorem lineExact (h : c.OK) {F : Type*} [Field F] [DecidableEq F] (domain : Fin c.n ↪ F) :
    ReedSolomon.LineExactAgreementBound domain (2 ^ c.κ) c.thrHi c.excHi := by
  have hk : 2 ^ c.κ = c.D + 1 := by have := one_le_D h; simp only [D] at *; omega
  rw [hk]
  refine (lineExactAgreementBound_mono_threshold (lineExact_floor
    (lineExactAgreementBound_johnson domain (one_le_D h) (D_le h) (eta_pos h))) (thr_le h)).mono ?_
  exact_mod_cast Nat.lt_succ_iff.mp ((Nat.floor_lt' (Nat.succ_ne_zero _)).mpr (by
    push_cast; exact exc_lt h))

end Cert

end
end LeanVM.Protocol.Whir.Params
