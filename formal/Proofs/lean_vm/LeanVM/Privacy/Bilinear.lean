module

public import LeanVM.Privacy.Binary
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Polar maps of binary quadratic formulas

Only the shift argument of the polar map is restricted to the kernel of the disclosure.
The other argument ranges over all switch bits. Counting the kernel gives the reciprocal
image size for each nonconstant mask.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {ι X C : Type*} [AddCommGroup X]

/-- A constant, an additive part and the diagonal of a biadditive map. -/
def quad (c : ι → ZMod 2) (l : X →+ (ι → ZMod 2))
    (B : X →+ X →+ (ι → ZMod 2)) (x : X) : ι → ZMod 2 :=
  c + l x + B x x

variable (c : ι → ZMod 2) (l : X →+ (ι → ZMod 2)) (B : X →+ X →+ (ι → ZMod 2))

/-- A vector of bits cancels itself. -/
theorem bits_cancel (v : ι → ZMod 2) : v + v = 0 :=
  funext fun i ↦ (show ∀ a : ZMod 2, a + a = 0 by decide) (v i)

/-- The mixed terms give the linear part of a first difference. -/
theorem quad_diff (h x : X) :
    quad c l B x + quad c l B (x + h) =
      (quad c l B 0 + quad c l B (0 + h)) + (B x h + B h x) := by
  simp only [quad, map_add, map_zero, AddMonoidHom.add_apply, AddMonoidHom.zero_apply]
  calc
    _ = c + c + l h + B h h + (B x h + B h x) + (l x + l x) + (B x x + B x x) := by
      abel
    _ = _ := by rw [bits_cancel (l x), bits_cancel (B x x)]; abel

/-- The first difference is affine in the base point. -/
theorem quad_affine (h x y : X) :
    quad c l B (x + y) + quad c l B (x + y + h) =
      (quad c l B x + quad c l B (x + h)) +
        ((quad c l B 0 + quad c l B (0 + h)) + (quad c l B y + quad c l B (y + h))) := by
  rw [quad_diff c l B h (x + y), quad_diff c l B h x, quad_diff c l B h y]
  simp only [map_add, AddMonoidHom.add_apply]
  generalize quad c l B 0 + quad c l B (0 + h) = u
  rw [← add_assoc u u, bits_cancel u]
  abel

variable [Fintype ι] [AddCommGroup C] (m : X →+ C)

/-- Pair the polar form with a binary mask, restricting only its shift. -/
def polarMap (t : ι → ZMod 2) : m.ker →+ (X → ZMod 2) where
  toFun h x := ∑ i, t i * (B x h + B h x) i
  map_zero' := by ext x; simp
  map_add' h k := by
    funext x
    simp only [AddSubgroup.coe_add, map_add, AddMonoidHom.add_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add, add_add_add_comm]

/-- A parity is one exactly when its bit is zero. -/
theorem parity_eq_one (t a : ι → ZMod 2) : parity t a = 1 ↔ ∑ i, t i * a i = 0 := by
  unfold parity bitSign
  split <;> simp_all
  exact ne_of_lt (lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_one)

/-- The flat directions are exactly the kernel of the restricted polar map. -/
theorem flat_iff (t : ι → ZMod 2) (h : X) :
    flat m (parity t ∘ quad c l B) h ↔
      ∃ hm : h ∈ m.ker, polarMap B m t ⟨h, hm⟩ = 0 := by
  simp only [flat, map_zero, Function.comp_apply, diffSign, ← parity_add]
  have he (x : X) : parity t (quad c l B x + quad c l B (x + h)) =
      parity t (quad c l B 0 + quad c l B (0 + h)) ↔
        ∑ i, t i * (B x h + B h x) i = 0 := by
    rw [quad_diff, parity_add, ← parity_eq_one]
    have hn : parity t (quad c l B 0 + quad c l B (0 + h)) ≠ 0 := by
      intro hz
      have hs := parity_square t (quad c l B 0 + quad c l B (0 + h))
      rw [hz, zero_mul] at hs
      exact zero_ne_one hs
    exact mul_eq_left₀ hn
  simp only [he]
  exact ⟨fun ⟨hm, hf⟩ ↦ ⟨hm, funext hf⟩, fun ⟨hm, hf⟩ ↦ ⟨hm, congrFun hf⟩⟩

variable [Fintype X]

/-- Inclusion of the kernel gives a bijection with the counted directions. -/
theorem flatCount_eq (t : ι → ZMod 2) :
    flatCount m (parity t ∘ quad c l B) = Nat.card (polarMap B m t).ker := by
  classical
  let S := Finset.univ.filter (flat m (parity t ∘ quad c l B))
  have mem (h : X) : h ∈ S ↔ ∃ hm : h ∈ m.ker, polarMap B m t ⟨h, hm⟩ = 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, flat_iff]
  let f : (polarMap B m t).ker → S := fun h ↦
    ⟨h.val.val, (mem _).mpr ⟨h.val.property, h.property⟩⟩
  have hb : Function.Bijective f := by
    constructor
    · exact fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg (fun h : S ↦ h.val) he))
    · intro h
      obtain ⟨hm, ht⟩ := (mem _).mp h.property
      exact ⟨⟨⟨h.val, hm⟩, ht⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hb), Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-- The range size measures the remaining polar rank under a surjective disclosure. -/
theorem polar_card [Fintype C] (hm : Function.Surjective m) (t : ι → ZMod 2) :
    Fintype.card C * flatCount m (parity t ∘ quad c l B) *
      Nat.card (polarMap B m t).range = Fintype.card X := by
  rw [flatCount_eq, mul_assoc, AddSubgroup.card_ker_mul_card_range, mul_comm]
  simpa only [Nat.card_eq_fintype_card] using
    AddSubgroup.card_ker_mul_card_of_surjective hm

/-- The polar estimate for an explicit quadratic formula and a linear disclosure. -/
theorem tv_bilinear [Fintype C] [DecidableEq C] [DecidableEq ι]
    (hm : Function.Surjective m) :
    (2 * tv (sample (fun x ↦ (m x, quad c l B x)))
      (joint (sample m) (fun _ ↦ uniform (ι → ZMod 2)))) ^ 2 ≤
        ∑ t : {t : ι → ZMod 2 // t ≠ 0}, (Nat.card (polarMap B m t).range : ℝ)⁻¹ := by
  have hshift (x h : X) : m x = m (x + h) ↔ m h = m 0 := by
    rw [map_add, map_zero, eq_comm, add_eq_left]
  refine (tv_binary m (quad c l B) hshift (quad_affine c l B)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h := congrArg Nat.cast (polar_card c l B m hm t) (α := ℕ) (β := ℝ)
  simp only [Nat.cast_mul] at h
  rw [div_mul_eq_mul_div]
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (div_eq_iff hn).mpr
  rw [← h, mul_left_comm, mul_comm (Nat.card _ : ℝ)⁻¹, mul_assoc]
  rw [mul_inv_cancel₀ ((mul_ne_zero_iff.mp (h ▸ hn)).2), mul_one]

end

end LeanVM.Privacy
