module

public import LeanVM.Privacy.EndpointBounds
public import LeanVM.Privacy.MaskCount
import Mathlib.FieldTheory.Finiteness

/-!
# Counting the endpoint choices

The count by the last nonzero piece in `doc/zk/recursion/graph-count.md` uses
the difference of two masks in a fiber, once per step. Every subtraction in
this module uses two members of the original family. The differences from
one step are never subtracted again at the next step.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

local notation "𝔽" => ZMod 2

variable {E : Type*} [Field E] [DecidableEq E] {n : ℕ}

/-- Locations of the nonzero coefficients in one endpoint test. -/
def endpointSupport (x : Fin n → E) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i ≠ 0

/-- A coefficient outside the support is zero. -/
private theorem outside_support (x : Fin n → E) {i : Fin n} (hi : i ∉ endpointSupport x) :
    x i = 0 := by
  by_contra h
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- A zero support bound forces the zero vector. -/
private theorem support_zero (x : Fin n → E) (h : (endpointSupport x).card ≤ 0) : x = 0 := by
  have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  exact funext fun i ↦ outside_support x (by simp [he])

/-- At a fixed support, recording only the values on that support is injective.
The support itself requires at most one bit per position. -/
private theorem count_vectors [Fintype E] (he : Fintype.card E = 2 ^ 192)
    (M : Finset (Fin n → E)) (a : ℕ) (ha : ∀ x ∈ M, (endpointSupport x).card ≤ a) :
    M.card ≤ 2 ^ (n + 192 * a) := by
  have hs : (M.image endpointSupport).card ≤ 2 ^ n := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using
      (M.image endpointSupport).card_le_univ
  rw [pow_add, mul_comm]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hs)
  apply Finset.card_le_mul_card_image
  intro S hS
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
  let D := endpointSupport x
  let A := M.filter fun y ↦ endpointSupport y = D
  let key (y : Fin n → E) : D → E := fun i ↦ y i
  have hin : Set.InjOn key ↑A := by
    intro y hy z hz h
    funext i
    by_cases hi : i ∈ D
    · exact congrFun h ⟨i, hi⟩
    have hy' := (Finset.mem_filter.mp hy).2
    have hz' := (Finset.mem_filter.mp hz).2
    rw [outside_support y (hy' ▸ hi), outside_support z (hz' ▸ hi)]
  rw [← Finset.card_image_iff.mpr hin]
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_fun, Fintype.card_coe, he, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (ha x hx))

/-- Subtract any one representative before counting. If all pairwise
differences have empty support, there is at most one vector. -/
private theorem count_endpoint [Fintype E] (he : Fintype.card E = 2 ^ 192)
    {k hi : ℕ} (M : Finset (Fin (endpointWidth k) → E))
    (ha : ∀ x ∈ M, ∀ y ∈ M, (endpointSupport (x - y)).card ≤ endpointLimit hi k) :
    M.card ≤ 2 ^ endpointBits hi k := by
  rw [endpointBits]
  split
  · rename_i h
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact sub_eq_zero.mp (support_zero _ ((ha x hx y hy).trans_eq h))
  rcases M.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  rw [← Finset.card_image_of_injective M
    (show Function.Injective (fun y ↦ y - x) from fun _ _ h ↦ sub_left_inj.mp h)]
  refine count_vectors he _ _ ?_
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  exact ha y hy x hx

variable {X C Y P L : Type*} [AddCommGroup X] [Module 𝔽 X] [Module 𝔽 E]
    [AddCommGroup Y] [Module 𝔽 Y] [AddCommGroup C] [Module 𝔽 C]
    {V : L → Type*} [∀ l, AddCommGroup (V l)] [∀ l, Module 𝔽 (V l)]
    {m : X →ₗ[𝔽] C} {B : X →ₗ[𝔽] X →ₗ[𝔽] Y} {left : P → X}
    {e : (l : L) → V l →ₗ[𝔽] Y}

/-- The endpoint coefficients of a mask, with paired and single blocks indexed
as in `endpointWidth`. Only indices below 18 are used. -/
abbrev EndpointMap (E Y : Type*) [Field E] [Module 𝔽 E] [AddCommGroup Y] [Module 𝔽 Y] :=
  (k : ℕ) → Dual 𝔽 Y →ₗ[𝔽] (Fin (endpointWidth k) → E)

variable {a : EndpointMap E Y}

/-- Rank hypotheses on a mask with zero label coefficients. At any endpoint only
higher numbered blocks must vanish. The last right block uses the full rank.
Every other block uses the rank after projecting the columns to the left. -/
def EndpointTests (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (e : (l : L) → V l →ₗ[𝔽] Y) (left : P → X) (a : EndpointMap E Y) : Prop :=
  ∀ t : Dual 𝔽 Y, (∀ l, t.comp (e l) = 0) → ∀ k < 18,
    (∀ j, k < j → j < 18 → a j t = 0) →
    endpointRank k (endpointSupport (a k t)).card ≤
      if k = 17 then polarRank m B t else leftRank m B left t

/-- An earlier mask with all endpoint coefficients zero is a product mask. -/
def ProductOnly (a : EndpointMap E Y) (t : Dual 𝔽 Y) : Prop :=
  ∀ k < 18, a k t = 0

/-- Use a rank interval to bound the current support. -/
theorem EndpointTests.support (ht : EndpointTests m B e left a)
    {t : Dual 𝔽 Y} (he : ∀ l, t.comp (e l) = 0)
    {k : ℕ} (hk : k < 18) (hz : ∀ j, k < j → j < 18 → a j t = 0)
    {s v hi : ℕ} (hs : s ≤ 12) (hv : 1536 * s ≤ v) (hhi : v ≤ hi)
    (hr : polarRank m B t ≤ 2 * (v + 1536 * s) ∧
      leftRank m B left t + 3072 * s ≤ 2 * (v + 1536 * s)) :
    (endpointSupport (a k t)).card ≤ endpointLimit hi k := by
  have hn : (endpointSupport (a k t)).card ≤ endpointWidth k := by
    simpa only [Fintype.card_fin] using (endpointSupport (a k t)).card_le_univ
  refine endpointLimit_ge hk hn hs hv hhi ((ht t he k hk hz).trans ?_)
  split <;> omega

/-- At a small threshold the first nonzero endpoint would require too much rank.
Thus the original masks can be counted without subtracting a representative. -/
theorem EndpointTests.product_only (ht : EndpointTests m B e left a)
    {t : Dual 𝔽 Y} (he : ∀ l, t.comp (e l) = 0)
    {s v : ℕ} {b : RankBand} (hb : b.Valid) (hlo : b.lo ≤ v) (hhi : v ≤ b.hi)
    (hs : s ≤ 12) (hv : 1536 * s ≤ v) (hsmall : v < 768)
    (hr : polarRank m B t ≤ 2 * (v + 1536 * s) ∧
      leftRank m B left t + 3072 * s ≤ 2 * (v + 1536 * s)) :
    ProductOnly a t := by
  have h (k : ℕ) (hk : k ≤ 18) : ∀ j, k ≤ j → j < 18 → a j t = 0 := by
    induction hk using Nat.decreasingInduction with
    | self => intro j hj hj'; omega
    | of_succ k hk ih =>
      intro j hj hj'
      rcases hj.eq_or_lt with rfl | h
      · exact support_zero _ ((ht.support he hk ih hs hv hhi hr).trans_eq
          (hb.empty hk hlo hsmall))
      exact ih j h hj'
  exact fun k hk ↦ h 0 (by decide) k (Nat.zero_le _) hk

variable [Fintype L] [Fintype Y] [DecidableEq Y] [∀ l, Fintype (V l)]
    {s v : ℕ} {M : Finset (Dual 𝔽 Y)}

/-- Removing members preserves both the individual and pairwise bounds. -/
theorem EarlierFamily.subset {N : Finset (Dual 𝔽 Y)} (hm : EarlierFamily m B e left s v M)
    (hn : N ⊆ M) : EarlierFamily m B e left s v N :=
  ⟨hn.trans hm.1, fun t ht u hu ↦ hm.2 t (hn ht) u (hn hu)⟩

/-- A pairwise difference is still zero on the label coordinates. -/
theorem EarlierFamily.zero_labels (hm : EarlierFamily m B e left s v M)
    {t u : Dual 𝔽 Y} (ht : t ∈ M) (hu : u ∈ M) (l : L) : (t - u).comp (e l) = 0 := by
  have h₁ := (Finset.mem_filter.mp (hm.1 ht)).2.1 l
  have h₂ := (Finset.mem_filter.mp (hm.1 hu)).2.1 l
  rw [sub_comp, h₁, h₂, sub_self]

/-- Peel off the eighteen tests in descending order. The last fiber has all
endpoint coefficients fixed, so the differences to count there are product
masks. The empty family needs no representative. -/
theorem EndpointTests.count [Fintype E] (ht : EndpointTests m B e left a)
    (hE : finrank 𝔽 E = 192) {hi d : ℕ} (hs : s ≤ 12) (hv : 1536 * s ≤ v) (hhi : v ≤ hi)
    (hprod : ∀ N, EarlierFamily m B e left s (v + 1536 * s) N →
      (∀ t ∈ N, ∀ u ∈ N, ProductOnly a (t - u)) → N.card ≤ d) :
    earlierCapacity m B e left s (v + 1536 * s) ≤ 2 ^ endpointTotal hi 18 * d := by
  have he : Fintype.card E = 2 ^ 192 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := 𝔽), hE,
      Nat.card_eq_fintype_card, ZMod.card]
  have h (k : ℕ) (hk : k ≤ 18) (N : Finset (Dual 𝔽 Y))
      (hm : EarlierFamily m B e left s (v + 1536 * s) N)
      (hz : ∀ t ∈ N, ∀ u ∈ N, ∀ j, k ≤ j → j < 18 → a j t = a j u) :
      N.card ≤ 2 ^ endpointTotal hi k * d := by
    induction k generalizing N with
    | zero =>
      rw [endpointTotal, pow_zero, one_mul]
      apply hprod N hm
      intro t h₁ u h₂ j hj
      rw [map_sub, hz t h₁ u h₂ j (Nat.zero_le _) hj, sub_self]
    | succ k ih =>
      have hcard : (N.image (a k)).card ≤ 2 ^ endpointBits hi k := by
        apply count_endpoint he
        intro x hx y hy
        obtain ⟨t, h₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨u, h₂, rfl⟩ := Finset.mem_image.mp hy
        rw [← map_sub]
        apply ht.support (hm.zero_labels h₁ h₂) hk _ hs hv hhi (hm.2 t h₁ u h₂)
        intro j hj hj'
        rw [map_sub, hz t h₁ u h₂ j hj hj', sub_self]
      rw [endpointTotal, pow_add, mul_right_comm]
      refine le_trans ?_ (Nat.mul_le_mul_left _ hcard)
      apply Finset.card_le_mul_card_image
      intro x _
      apply ih (Nat.le_of_succ_le hk) _ (hm.subset (Finset.filter_subset _ _))
      intro t h₁ u h₂ j hj hj'
      obtain ⟨ht', ht''⟩ := Finset.mem_filter.mp h₁
      obtain ⟨hu', hu''⟩ := Finset.mem_filter.mp h₂
      rcases hj.eq_or_lt with rfl | h
      · exact ht''.trans hu''.symm
      exact hz t ht' u hu' j h hj'
  apply earlierCapacity_le
  intro N hm
  exact h 18 le_rfl N hm (fun _ _ _ _ _ hj hj' ↦ (hj'.not_ge hj).elim)

end

end LeanVM.Privacy
