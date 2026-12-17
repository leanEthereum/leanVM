module

public import LeanVM.Privacy.Certificate
public import LeanVM.Privacy.EndpointCount
public import LeanVM.Privacy.ProductCount
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The earlier mask count for the 376-pair comparison

Combine the endpoint rank tests of `doc/zk/recursion/graph-count.md` with
the class prices and product moments of `doc/zk/recursion/shared.md`. The
representative in each endpoint fiber may depend on the tape. The unconditional
product moments suffice because the counting bound covers all differences
to this representative at once.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

local notation "𝔽" => ZMod 2

variable {X C Y P L E Ω D : Type*} [AddCommGroup X] [Module 𝔽 X]
    [AddCommGroup Y] [Module 𝔽 Y] [AddCommGroup C] [Module 𝔽 C]
    [Fintype Ω] {p : Law Ω} [Field E] [Module 𝔽 E]
    {V : L → Type*} [∀ l, AddCommGroup (V l)] [∀ l, Module 𝔽 (V l)]

/-- Every nonzero product mask on this draw is represented by a code from
some class. The uncorrected rank of the code can exceed the rank tested on
the left columns by at most 576 bits. The map from codes to masks may vary
with the tape. -/
def ProductCover (G : ProductClasses p D) (w : Ω) (emit : D → Dual 𝔽 Y)
    (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y) (e : (l : L) → V l →ₗ[𝔽] Y)
    (left : P → X) (a : EndpointMap E Y) : Prop :=
  ∀ t : Dual 𝔽 Y, t ≠ 0 → (∀ l, t.comp (e l) = 0) → ProductOnly a t →
    ∃ j, ∃ x ∈ G.codes j, emit x = t ∧ G.rank w x ≤ leftRank m B left t + 576

variable [Fintype Y] [DecidableEq Y] [Fintype L] [∀ l, Fintype (V l)] [DecidableEq E]

/-- A family is covered either directly, or after subtracting one representative.
No choice of representative needs to be made in advance. -/
private theorem count_with_representative {T J : Type*} [AddCommGroup T]
    [DecidableEq T] [Fintype J] (M : Finset T) (A : J → Finset D) (f : D → T) (v : ℕ)
    (hs : v < 768 → ∀ t ∈ M, ∃ j, ∃ x ∈ A j, f x = t)
    (hd : ∀ t ∈ M, ∀ r ∈ M, t - r ≠ 0 → ∃ j, ∃ x ∈ A j, f x = t - r) :
    M.card ≤ uncharged v + ∑ j, (A j).card := by
  let U := Finset.univ.biUnion fun j ↦ (A j).image f
  have hu : U.card ≤ ∑ j, (A j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
  have hu' {t} (h : ∃ j, ∃ x ∈ A j, f x = t) : t ∈ U := by
    obtain ⟨j, x, hx, he⟩ := h
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨x, hx, he⟩⟩
  rw [uncharged]
  split
  · rcases M.eq_empty_or_nonempty with h | ⟨r, hr⟩
    · simp [h]
    let F := M.image (fun t ↦ t - r)
    have hf : F ⊆ insert 0 U := by
      intro d hd'
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd'
      by_cases h : t - r = 0
      · exact Finset.mem_insert.mpr (Or.inl h)
      exact Finset.mem_insert.mpr (Or.inr (hu' (hd t ht r hr h)))
    have hf' : F.card = M.card :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)
    rw [← hf', add_comm]
    exact (Finset.card_le_card hf).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right hu _))
  rename_i hsmall
  rw [zero_add]
  exact (Finset.card_le_card fun t ht ↦ hu' (hs (Nat.lt_of_not_ge hsmall) t ht)).trans hu

/-- Count a single endpoint fiber. At small thresholds every member is itself
a nonzero product mask. Otherwise subtract a member of the fiber and pay once
for the resulting zero mask. -/
theorem ProductCover.count {G : ProductClasses p D} {w : Ω} {emit : D → Dual 𝔽 Y}
    {m : X →ₗ[𝔽] C} {B : X →ₗ[𝔽] X →ₗ[𝔽] Y} {left : P → X}
    {e : (l : L) → V l →ₗ[𝔽] Y} {a : EndpointMap E Y}
    (hc : ProductCover G w emit m B e left a) (ht : EndpointTests m B e left a)
    {s v : ℕ} {b : RankBand} (hb : b.Valid) (hlo : b.lo ≤ v) (hhi : v ≤ b.hi)
    (hs : s ≤ 12) (hv : 1536 * s ≤ v)
    (M : Finset (Dual 𝔽 Y)) (hm : EarlierFamily m B e left s (v + 1536 * s) M)
    (hz : ∀ t ∈ M, ∀ u ∈ M, ProductOnly a (t - u)) :
    M.card ≤ G.allowance v w := by
  have h (t : Dual 𝔽 Y) (hn : t ≠ 0) (he : ∀ l, t.comp (e l) = 0) (hp : ProductOnly a t)
      (hr : leftRank m B left t + 3072 * s ≤ 2 * (v + 1536 * s)) :
      ∃ j, ∃ x ∈ G.low v w j, emit x = t := by
    obtain ⟨j, x, hx, hx', hr'⟩ := hc t hn he hp
    exact ⟨j, x, Finset.mem_filter.mpr ⟨hx, by omega⟩, hx'⟩
  refine count_with_representative M (G.low v w) emit v ?_ ?_
  · intro hsmall t ht'
    obtain ⟨_, he, hn, hr⟩ := Finset.mem_filter.mp (hm.1 ht')
    exact h t (hn (by omega)) he (ht.product_only he hb hlo hhi hs hv hsmall hr) hr.2
  intro t ht' r hr hn
  exact h _ hn (hm.zero_labels ht' hr) (hz t ht' r hr) (hm.2 t ht' r hr).2

/-- From the two rank tests and the product class estimates, derive the
shifted count required by `tv_certificate_376`. There is no conditioning on
the outcome of the public tests in any product moment. -/
theorem earlierCount_of_tests [Fintype E] (hE : finrank 𝔽 E = 192)
    {good : Ω → Prop} [DecidablePred good]
    {m : Ω → X →ₗ[𝔽] C} {B : Ω → X →ₗ[𝔽] X →ₗ[𝔽] Y} {left : Ω → P → X}
    {e : Ω → (l : L) → V l →ₗ[𝔽] Y}
    (a : Ω → EndpointMap E Y) (G : ProductClasses p D) (emit : Ω → D → Dual 𝔽 Y)
    (ht : ∀ w, good w → EndpointTests (m w) (B w) (e w) (left w) (a w))
    (hc : ∀ w, good w → ProductCover G w (emit w) (m w) (B w) (e w) (left w) (a w)) :
    EarlierCountBound p good m B e left := by
  intro s hs v hv hu
  obtain ⟨b, hb, hlo, hhi, hvalid⟩ := rankBand_exists v ((Nat.le_add_right _ _).trans hu)
  refine le_trans ?_ (G.mean_allowance hb hvalid hlo hhi)
  have hcost : Nat.choose 12 s * 2 ^ (576 * s) * 2 ^ endpointTotal b.hi 18 ≤ 2 ^ b.bits := by
    refine (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow 12 s))).trans ?_
    rw [← pow_add, ← pow_add]
    have hs' : s ≤ maxLabels b.hi := by unfold maxLabels; omega
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 576 hs') 12) _).trans
        hvalid.1)
  unfold mean
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [mul_left_comm _ (p.mass w), mul_left_comm _ (p.mass w)]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg w)
  by_cases hw : good w
  · simp only [ite_eq_left hw]
    have h := (ht w hw).count hE hs hv hhi
      ((hc w hw).count (ht w hw) hvalid hlo hhi hs hv)
    have h' := Nat.mul_le_mul_left (Nat.choose 12 s * 2 ^ (576 * s)) h
    rw [← mul_assoc] at h'
    have h'' := h'.trans (Nat.mul_le_mul_right (G.allowance v w) hcost)
    exact_mod_cast h''
  simp only [ite_eq_right hw, mul_zero]
  positivity

omit [DecidableEq E] in
/-- The field size proved by `E.card` in `Common.FieldLaws` gives the binary
degree used in the polar response and endpoint estimates. -/
theorem binary_degree_192 [Fintype E] (hE : Fintype.card E = 2 ^ 192) :
    finrank 𝔽 E = 192 := by
  have h := Module.natCard_eq_pow_finrank (K := 𝔽) (V := E)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, hE] at h
  exact Nat.pow_right_injective (by decide : 1 < 2) h.symm

/-- The 376-pair comparison with explicit rank and moment tests. There are 792
earlier field coordinates, twelve labels, 200 linear readings per label and
sixteen responses per label. The endpoint and product hypotheses replace the
cumulative count in `tv_certificate_376`. This bounds the contribution of the
good draws to the mean distance, before any conditioning on success. -/
theorem tv_certificate_tests [Fintype E] [Fintype C] [DecidableEq C] [Fintype X]
    [DecidableEq L] [∀ l, DecidableEq (V l)] [∀ l, Module E (V l)]
    {good : Ω → Prop} [DecidablePred good]
    {m : Ω → X →ₗ[𝔽] C} {B : Ω → X →ₗ[𝔽] X →ₗ[𝔽] Y} {left : Ω → P → X}
    {e : Ω → (l : L) → V l →ₗ[𝔽] Y} {col : Ω → L → Fin 16 → E → P}
    {O : L → Type*} [∀ l, AddCommGroup (O l)] [∀ l, Module E (O l)]
    (hE : Fintype.card E = 2 ^ 192) (hl : Fintype.card L = 12)
    (q : Ω → X → Y) (hq : ∀ w, good w → IsPolar (q w) (B w))
    (base : Ω → (Fin 792 → E) → Y)
    (hspan : ∀ w, good w → ∀ a, ∃ z : Fin 792 → E, ∃ v : (l : L) → V l,
      base w z + ∑ l, e w l (v l) = a)
    (y : Ω → L → (Fin 376 → E) →ₗ[E] (Fin 200 → E))
    (b : Ω → (l : L) → (Fin 376 → E) →ₗ[E] (Fin 16 → V l))
    (read : Ω → (l : L) → (Fin 200 → E) × (Fin 16 → V l) →ₗ[E] O l)
    (hr : ∀ w, good w → ∀ l, 200 + 16 * finrank E (V l) ≤
      finrank E (range ((read w l).comp ((y w l).prod (b w l)))))
    (hj : ∀ w, good w → ∀ d : L → Fin 376 → E, (∀ l, y w l (d l) = 0) →
      ∃ h : ker (m w),
        (∀ l i z, B w h (left w (col w l i z)) = e w l (z • b w l (d l) i)) ∧
        (∀ a, ∃ v : (l : L) → V l, B w h (left w a) = ∑ l, e w l (v l)))
    (a : Ω → EndpointMap E Y) (G : ProductClasses p D) (emit : Ω → D → Dual 𝔽 Y)
    (ht : ∀ w, good w → EndpointTests (m w) (B w) (e w) (left w) (a w))
    (hc : ∀ w, good w → ProductCover G w (emit w) (m w) (B w) (e w) (left w) (a w)) :
    mean p (fun w ↦ if good w then tv (sample (fun x ↦ (m w x, q w x)))
      (joint (sample (m w)) (fun _ ↦ uniform Y)) else 0) ≤ ((2 : ℝ) ^ 181)⁻¹ := by
  have hdeg := binary_degree_192 hE
  have hz : Fintype.card (Fin 792 → E) ≤ 2 ^ (192 * 12 * (32 + 2 * 17)) := by
    rw [Fintype.card_fun, Fintype.card_fin, hE, ← pow_mul]
  exact tv_certificate_376 hdeg hl q hq base hz hspan y b read hr hj
    (earlierCount_of_tests hdeg a G emit ht hc)

end

end LeanVM.Privacy
