/-
  LeanVM.Guest.Ref.Aff

  Affine normal forms of terms: two terms whose products all have a constant factor denote the
  same word under every valuation when their forms' coefficients agree, a check the kernel
  evaluates on 128-bit patterns.
-/

module

public import LeanVM.Guest.Ref.Lang
public import LeanVM.Parameters.MulN
public import LeanVM.Guest.Value.Tower

/-!
# Affine forms

A term built from names, constants, sums and products by a constant (`Tm.aff`) is affine in its
names: a constant plus a sum of names times constants (`Aff`), the constants as their 128-bit
patterns (`eToNat`, read back by `eOfNat128`), a product of constants computed on the patterns by
`emulN` (`eOfNat128_emulN`). A name may occur several times; its coefficient is the XOR of its
occurrences' (`Aff.coeff`).

`Tm.eval_eq_of_affEq`: two terms whose forms have the same constant and the same coefficient of
every name they hold (`Tm.affEq`, which the kernel evaluates) denote the same word under every
valuation.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The product on patterns -/

/-- The product of `E` on 128-bit patterns, limb `0` the low: `(a₀ + a₁y)(b₀ + b₁y)` with
`y² = x·y + 1`. -/
def emulN (a b : ℕ) : ℕ :=
  (mulN (a % 2 ^ 64) (b % 2 ^ 64) ^^^ mulN (a / 2 ^ 64 % 2 ^ 64) (b / 2 ^ 64 % 2 ^ 64)) % 2 ^ 64 +
    2 ^ 64 * ((mulN (a % 2 ^ 64) (b / 2 ^ 64 % 2 ^ 64) ^^^ mulN (a / 2 ^ 64 % 2 ^ 64) (b % 2 ^ 64) ^^^
      mulN 2 (mulN (a / 2 ^ 64 % 2 ^ 64) (b / 2 ^ 64 % 2 ^ 64))) % 2 ^ 64)

/-- **`emulN` is the product of `E`.** -/
theorem eOfNat128_emulN (a b : ℕ) : eOfNat128 (emulN a b) = eOfNat128 a * eOfNat128 b := by
  have hlo : ∀ x y : ℕ, (x % 2 ^ 64 + 2 ^ 64 * (y % 2 ^ 64)) / 2 ^ 64 = y % 2 ^ 64 := fun x y => by
    have := Nat.mod_lt x (show 2 ^ 64 > 0 by positivity)
    omega
  have hmod : ∀ x y : ℕ, (x % 2 ^ 64 + 2 ^ 64 * (y % 2 ^ 64)) % 2 ^ 64 = x % 2 ^ 64 := fun x y => by
    omega
  rw [eOfNat128, eOfNat128, eOfNat128, mul_limbs, emulN, hlo, ← K.ofBits_mod, hmod, K.ofBits_mod,
    K.ofBits_mod, ofLimbs_inj]
  refine ⟨?_, ?_⟩
  · rw [K.ofBits_xor, ofBits_mulN, ofBits_mulN, K.ofBits_mod, K.ofBits_mod, K.ofBits_mod,
      K.ofBits_mod]
  · rw [K.ofBits_xor, K.ofBits_xor, ofBits_mulN, ofBits_mulN, ofBits_mulN, ofBits_mulN,
      K.ofBits_mod, K.ofBits_mod, K.ofBits_mod, K.ofBits_mod]
    rfl

/-! ## Forms -/

variable {X : Type}

/-- An affine form: names with their coefficients' patterns, and the constant's. -/
abbrev Aff (X : Type) := List (X × ℕ) × ℕ

/-- A form times a constant. -/
def Aff.scale (c : ℕ) (f : Aff X) : Aff X :=
  (f.1.map fun p => (p.1, emulN p.2 c), emulN f.2 c)

/-- The affine form of a term whose products have a constant factor; `none` otherwise. -/
def Tm.aff : Tm X → Option (Aff X)
  | .v x => some ([(x, 1)], 0)
  | .const w => some ([], eToNat w)
  | .add a b => match a.aff, b.aff with
    | some fa, some fb => some (fa.1 ++ fb.1, fa.2 ^^^ fb.2)
    | _, _ => none
  | .mul a b => match a.aff, b.aff with
    | some fa, some fb =>
      if fb.1.isEmpty then some (Aff.scale fb.2 fa)
      else if fa.1.isEmpty then some (Aff.scale fa.2 fb) else none
    | _, _ => none

/-- The word a form denotes. -/
def Aff.eval (ρ : X → E) (f : Aff X) : E :=
  eOfNat128 f.2 + (f.1.map fun p => ρ p.1 * eOfNat128 p.2).sum

theorem Aff.eval_scale (ρ : X → E) (c : ℕ) (f : Aff X) :
    (Aff.scale c f).eval ρ = f.eval ρ * eOfNat128 c := by
  simp only [Aff.eval, Aff.scale, List.map_map, Function.comp_def, eOfNat128_emulN, add_mul,
    ← List.sum_map_mul_right, mul_assoc]

private theorem eOfNat128_one : eOfNat128 1 = 1 := by
  rw [eOfNat128_of_lt (by decide), eOfNat_one]

/-- **A term is its form.** -/
theorem Tm.eval_aff (ρ : X → E) : ∀ {t : Tm X} {f : Aff X}, t.aff = some f → t.eval ρ = f.eval ρ
  | .v x, f, h => by
    simp only [Tm.aff, Option.some.injEq] at h
    subst h
    simp [Aff.eval, Tm.eval, eOfNat128_zero, eOfNat128_one]
  | .const w, f, h => by
    simp only [Tm.aff, Option.some.injEq] at h
    subst h
    simp [Aff.eval, Tm.eval, eOfNat128_eToNat]
  | .add a b, f, h => by
    simp only [Tm.aff] at h
    split at h
    · rename_i fa fb ha hb
      simp only [Option.some.injEq] at h
      subst h
      rw [Tm.eval, Tm.eval_aff ρ ha, Tm.eval_aff ρ hb]
      simp only [Aff.eval, eOfNat128_xor, List.map_append, List.sum_append]
      ring
    · cases h
  | .mul a b, f, h => by
    simp only [Tm.aff] at h
    split at h
    · rename_i fa fb ha hb
      rw [Tm.eval, Tm.eval_aff ρ ha, Tm.eval_aff ρ hb]
      split_ifs at h with h1 h2
      · simp only [Option.some.injEq] at h
        subst h
        obtain ⟨l, c⟩ := fb
        simp only [List.isEmpty_iff] at h1
        subst h1
        rw [Aff.eval_scale]
        simp [Aff.eval]
      · simp only [Option.some.injEq] at h
        subst h
        obtain ⟨l, c⟩ := fa
        simp only [List.isEmpty_iff] at h2
        subst h2
        rw [Aff.eval_scale]
        simp only [Aff.eval, List.map_nil, List.sum_nil, add_zero]
        ring
    · cases h

/-! ## Coefficients -/

variable [DecidableEq X]

/-- A name's coefficient: the XOR of its occurrences'. -/
def Aff.coeff : List (X × ℕ) → X → ℕ
  | [], _ => 0
  | p :: l, x => (if p.1 = x then p.2 else 0) ^^^ Aff.coeff l x

/-- A form's sum over the names of a set holding all of its names, each times its coefficient. -/
theorem Aff.sum_coeff (ρ : X → E) (U : Finset X) :
    ∀ l : List (X × ℕ), (∀ p ∈ l, p.1 ∈ U) →
      (l.map fun p => ρ p.1 * eOfNat128 p.2).sum = ∑ x ∈ U, ρ x * eOfNat128 (Aff.coeff l x)
  | [], _ => by simp [Aff.coeff, eOfNat128_zero]
  | p :: l, h => by
    have ih := Aff.sum_coeff ρ U l fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp : p.1 ∈ U := h p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, Aff.coeff, eOfNat128_xor, mul_add,
      Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.sum_eq_single_of_mem p.1 hp fun x _ hx => by
      simp [Ne.symm hx, eOfNat128_zero]]
    simp

/-- Two forms with the same constant and the same coefficient of every name either holds. -/
def Aff.eqb (f g : Aff X) : Bool :=
  Nat.beq f.2 g.2 && (f.1 ++ g.1).all fun p => Nat.beq (Aff.coeff f.1 p.1) (Aff.coeff g.1 p.1)

theorem Aff.eval_eq_of_eqb (ρ : X → E) {f g : Aff X} (h : Aff.eqb f g = true) :
    f.eval ρ = g.eval ρ := by
  obtain ⟨hc, hl⟩ := Bool.and_eq_true_iff.mp h
  have hl' := List.all_eq_true.mp hl
  have hf : ∀ p ∈ f.1, p.1 ∈ ((f.1 ++ g.1).map Prod.fst).toFinset := fun p hp =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, List.mem_append_left _ hp, rfl⟩)
  have hg : ∀ p ∈ g.1, p.1 ∈ ((f.1 ++ g.1).map Prod.fst).toFinset := fun p hp =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, List.mem_append_right _ hp, rfl⟩)
  have e1 := Aff.sum_coeff ρ _ f.1 hf
  have e2 := Aff.sum_coeff ρ _ g.1 hg
  have e3 : ∑ x ∈ ((f.1 ++ g.1).map Prod.fst).toFinset, ρ x * eOfNat128 (Aff.coeff f.1 x) =
      ∑ x ∈ ((f.1 ++ g.1).map Prod.fst).toFinset, ρ x * eOfNat128 (Aff.coeff g.1 x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    rw [Nat.eq_of_beq_eq_true (hl' p hp)]
  unfold Aff.eval
  rw [e1, e2, e3, Nat.eq_of_beq_eq_true hc]

/-- **Two terms with the same affine form.** -/
def Tm.affEq (t t' : Tm X) : Bool :=
  match t.aff, t'.aff with
  | some f, some g => Aff.eqb f g
  | _, _ => false

/-- **Two terms with the same affine form denote the same word.** -/
theorem Tm.eval_eq_of_affEq {t t' : Tm X} (h : t.affEq t' = true) (ρ : X → E) :
    t.eval ρ = t'.eval ρ := by
  unfold Tm.affEq at h
  split at h
  · rename_i f g hf hg
    rw [Tm.eval_aff ρ hf, Tm.eval_aff ρ hg, Aff.eval_eq_of_eqb ρ h]
  · cases h

end
end LeanVM.Guest.Ref
