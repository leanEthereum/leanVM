module

public import LeanVM.Privacy.ProductCount

/-!
# Enumerating the product classes by twelve label prices

At a label the graph argument of `doc/zk/recursion/shared.md` assigns a price
index from 0 through 96. At index `i` there are at most `2 ^ (64 * i + 5)`
local choices. Count assignments of twelve indices and then the corresponding
fibers to obtain the price in `ProductClasses`.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {L : Type*} [Fintype L] [DecidableEq L] {D : L → Type*} [∀ l, Fintype (D l)]

/-- At one index there are at most 32 counting methods in the graph argument. -/
def LabelPrices (c : (l : L) → D l → Fin 97) : Prop :=
  ∀ l i, (Finset.univ.filter fun x ↦ c l x = i).card ≤ 2 ^ (64 * i.val + 5)

/-- Sum the twelve local price indices in their original order. -/
def totalPrice (c : (l : L) → D l → Fin 97) (x : (l : L) → D l) : ℕ :=
  ∑ l, (c l (x l)).val

/-- Code set for a positive total. Total zero is reserved for the zero character. -/
def priceCodes (c : (l : L) → D l → Fin 97) (j : Fin 1152) : Finset ((l : L) → D l) :=
  Finset.univ.filter fun x ↦ totalPrice c x = j.val + 1

omit [DecidableEq L] [∀ l, Fintype (D l)] in
/-- The largest possible total for twelve labels is 1152. -/
theorem totalPrice_le (hl : Fintype.card L = 12) (c : (l : L) → D l → Fin 97)
    (x : (l : L) → D l) : totalPrice c x ≤ 1152 := by
  have h (l : L) : (c l (x l)).val ≤ 96 := Nat.le_of_lt_succ (c l (x l)).isLt
  refine (Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ h l)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, hl, smul_eq_mul]

/-- A positive total places a code in one of the 1152 classes. -/
theorem mem_priceCodes {c : (l : L) → D l → Fin 97} (hl : Fintype.card L = 12)
    {x : (l : L) → D l} (hx : 0 < totalPrice c x) :
    ∃ j : Fin 1152, x ∈ priceCodes c j := by
  have h := totalPrice_le hl c x
  refine ⟨⟨totalPrice c x - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact (Nat.sub_add_cancel hx).symm

/-- Seven bits per label specify the price indices, then the local class
bounds multiply. There is no requirement of probabilistic independence. -/
theorem LabelPrices.card {c : (l : L) → D l → Fin 97} (hc : LabelPrices c)
    (hl : Fintype.card L = 12) (j : Fin 1152) :
    (priceCodes c j).card ≤ 2 ^ productPrice j := by
  let M := priceCodes c j
  let key (x : (l : L) → D l) (l : L) := c l (x l)
  have hprice : (M.image key).card ≤ 2 ^ (12 * 7) := by
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, hl]
    decide
  rw [productPrice, show 64 * (j.val + 1) + 12 * (5 + 7) =
    64 * (j.val + 1) + 12 * 5 + 12 * 7 by omega, pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hprice)
  apply Finset.card_le_mul_card_image
  intro i hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  let S (l : L) := Finset.univ.filter fun d ↦ c l d = key x l
  let A := M.filter fun y ↦ key y = key x
  have hs (y : A) (l : L) : y.val l ∈ S l :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun (Finset.mem_filter.mp y.property).2 l⟩
  let f (y : A) (l : L) : S l := ⟨y.val l, hs y l⟩
  have hin : Function.Injective f := by
    intro y z h
    exact Subtype.ext (funext fun l ↦ congrArg Subtype.val (congrFun h l))
  have hf := Fintype.card_le_of_injective f hin
  simp only [Fintype.card_pi, Fintype.card_coe] at hf
  refine hf.trans ?_
  refine (Finset.prod_le_prod (s := Finset.univ) fun l _ ↦ hc l (key x l)).trans_eq ?_
  have ht : ∑ l, (key x l).val = j.val + 1 := (Finset.mem_filter.mp hx).2
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ht,
    Finset.sum_const, Finset.card_univ, hl, smul_eq_mul]

/-- Construct the product classes from local enumeration and a rank moment
for each code. The caller need only supply the moment at the actual total. -/
def LabelPrices.classes {Ω : Type*} [Fintype Ω] (p : Law Ω)
    {c : (l : L) → D l → Fin 97} (hc : LabelPrices c) (hl : Fintype.card L = 12)
    (r : Ω → ((l : L) → D l) → ℕ)
    (hr : ∀ j : Fin 1152, ∀ x, totalPrice c x = j.val + 1 →
      mean p (fun w ↦ ((2 : ℝ) ^ r w x)⁻¹) ≤
        ((2 : ℝ) ^ (productPrice j + productSaving j))⁻¹) :
    ProductClasses p ((l : L) → D l) where
  codes := priceCodes c
  rank := r
  card := hc.card hl
  moment := fun j x hx ↦ hr j x (Finset.mem_filter.mp hx).2

end

end LeanVM.Privacy
