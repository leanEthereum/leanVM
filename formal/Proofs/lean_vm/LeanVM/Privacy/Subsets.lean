module

public import LeanVM.Privacy.Compression
public import LeanVM.Privacy.Ranks

/-!
# The comparison over subsets of active labels

In `doc/zk/recursion/compression.md`, each label has some retained low-rank
outputs and some outputs to refresh. For a mask active on a given subset, disclose
the extra linear data for computing retained outputs only outside that subset.
The complementary measurements and the earlier checks are refreshed together.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

local notation "𝔽" => ZMod 2

variable {X Y C L : Type*} {V U W : L → Type*}
    [AddCommGroup Y] [Module 𝔽 Y] [Fintype L] [DecidableEq L]
    [∀ l, AddCommGroup (V l)] [∀ l, Module 𝔽 (V l)] [∀ l, Fintype (V l)]

/-- Labels whose refreshed outputs occur in a binary mask. -/
def activeSet (e : (l : L) → V l →ₗ[𝔽] Y) (t : Dual 𝔽 Y) : Finset L :=
  Finset.univ.filter fun l ↦ t.comp (e l) ≠ 0

omit [DecidableEq L] in
/-- Its size is the support count in the common-row estimate. -/
theorem activeSet_card (e : (l : L) → V l →ₗ[𝔽] Y) (t : Dual 𝔽 Y) :
    (activeSet e t).card = activeCount e t := by
  rw [activeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

variable [AddCommGroup X] [Module 𝔽 X] [AddCommGroup C] [Module 𝔽 C]
    [∀ l, AddCommGroup (U l)] [∀ l, Module 𝔽 (U l)]
    [∀ l, AddCommGroup (W l)] [∀ l, Module 𝔽 (W l)]

/-- Keep the common linear data and the extra linear readings at inactive labels. -/
def inactiveDisclosure (m : X →ₗ[𝔽] C) (a : (l : L) → X →ₗ[𝔽] W l) (S : Finset L) :
    X →ₗ[𝔽] C × ((l : ↥(Sᶜ)) → W l) :=
  m.prod (LinearMap.pi fun l ↦ a l)

/-- Keep the polar rows for the refreshed outputs and for retained active outputs. -/
def activePolar (B : X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (A : X →ₗ[𝔽] X →ₗ[𝔽] ((l : L) → U l)) (S : Finset L) :
    X →ₗ[𝔽] X →ₗ[𝔽] Y × ((l : S) → U l) :=
  LinearMap.mk₂ 𝔽 (fun h x ↦ (B h x, fun l : S ↦ A h x l))
    (by intros; ext <;> simp) (by intros; ext <;> simp)
    (by intros; ext <;> simp) (by intros; ext <;> simp)

omit [Fintype L] [DecidableEq L] in
/-- The mixed differences of a pair restrict to the same labels as the measurements. -/
theorem IsPolar.active {q : X → Y} {v : X → (l : L) → U l}
    {B : X →ₗ[𝔽] X →ₗ[𝔽] Y} {A : X →ₗ[𝔽] X →ₗ[𝔽] ((l : L) → U l)}
    (hq : IsPolar q B) (hv : IsPolar v A) (S : Finset L) :
    IsPolar (fun x ↦ (q x, fun l : S ↦ v x l)) (activePolar B A S) := by
  intro h x
  exact Prod.ext (hq h x) (funext fun l ↦ congrFun (hv h x) l.val)

variable [Fintype Y] [DecidableEq Y] [∀ l, Fintype (U l)] [∀ l, DecidableEq (U l)]
    (m : X →ₗ[𝔽] C) (a : (l : L) → X →ₗ[𝔽] W l) (e : (l : L) → V l →ₗ[𝔽] Y)

/-- Sum over the nonzero masks with exactly this support, allowing every mask
on the retained values within the support. This includes the empty support. -/
def subsetEnergy (B : X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (A : X →ₗ[𝔽] X →ₗ[𝔽] ((l : L) → U l)) (S : Finset L) : ℝ :=
  ∑ t ∈ (masks Y).erase 0 with activeSet e t = S, ∑ s ∈ masks ((l : S) → U l),
    ((2 : ℝ) ^ polarRank (inactiveDisclosure m a S) (activePolar B A S) (t.coprod s))⁻¹

/-- Retain the common linear data and the low-rank outputs. If each such output
is determined by the corresponding extra linear reading, the distance to refreshing
all other outputs costs at most half the sum of square roots of the subset energies. -/
theorem tv_subsets [Fintype X] [Fintype C] [DecidableEq C] {q : X → Y}
    {v : X → (l : L) → U l} {B : X →ₗ[𝔽] X →ₗ[𝔽] Y}
    {A : X →ₗ[𝔽] X →ₗ[𝔽] ((l : L) → U l)}
    (hq : IsPolar q B) (hv : IsPolar v A) (g : (l : L) → W l → U l)
    (hg : ∀ l x, g l (a l x) = v x l) :
    2 * tv (sample (fun x ↦ ((m x, v x), q x)))
      (joint (sample (fun x ↦ (m x, v x))) (fun _ ↦ uniform Y)) ≤
      ∑ S, Real.sqrt (subsetEnergy m a e B A S) := by
  let read (S : Finset L) (p : C × ((l : ↥(Sᶜ)) → W l)) (u : (l : S) → U l) :=
    (p.1, fun l ↦ if h : l ∈ S then u ⟨l, h⟩ else g l (p.2 ⟨l, Finset.mem_compl.mpr h⟩))
  have hr (S : Finset L) (x : X) :
      read S (inactiveDisclosure m a S x) (fun l ↦ v x l) = (m x, v x) := by
    refine Prod.ext rfl (funext fun l ↦ ?_)
    by_cases hl : l ∈ S <;> simp [read, hl, inactiveDisclosure, hg]
  exact tv_compression (V := fun S : Finset L ↦ (l : S) → U l) (B := activePolar B A)
    (fun x ↦ (m x, v x)) q (activeSet e) (inactiveDisclosure m a)
    (fun S x (l : S) ↦ v x l) read hr (fun S ↦ hq.active hv S)

/-- If earlier and label coordinates span the refreshed outputs, count earlier masks
once and pay for both kinds of coordinates only at the active labels. -/
theorem subset_mask_count {Z : Type*} [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
    [DecidableEq Z] [∀ l, DecidableEq (V l)] (base : Z →ₗ[𝔽] Y)
    (hspan : ∀ y, ∃ z : Z, ∃ v : (l : L) → V l, base z + ∑ l, e l (v l) = y)
    (S : Finset L) {n : ℕ} (hn : ∀ l, Fintype.card (V l) * Fintype.card (U l) ≤ n) :
    (((masks Y).erase 0).filter fun t ↦ activeSet e t = S).card *
      (masks ((l : S) → U l)).card ≤ Fintype.card Z * n ^ S.card := by
  let T := ((masks Y).erase 0).filter fun t ↦ activeSet e t = S
  let f : T → ↥(masks Z) × ((l : S) → ↥(masks (V l))) := fun t ↦
    (⟨t.val.comp base, mem_masks _⟩, fun l ↦ ⟨t.val.comp (e l), mem_masks _⟩)
  have hi : Function.Injective f := by
    intro t u he
    have he₀ : t.val.comp base = u.val.comp base := congrArg (fun p ↦ p.1.val) he
    have hel (l : L) : t.val.comp (e l) = u.val.comp (e l) := by
      by_cases hl : l ∈ S
      · exact congrArg (fun p ↦ (p.2 ⟨l, hl⟩).val) he
      have hz (a : T) : a.val.comp (e l) = 0 := by
        by_contra h
        apply hl
        rw [← (Finset.mem_filter.mp a.property).2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hz, hz]
    refine Subtype.ext (LinearMap.ext fun y ↦ ?_)
    obtain ⟨z, v, rfl⟩ := hspan y
    rw [map_add, map_add, map_sum, map_sum]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun he₀ z)
      (Finset.sum_congr rfl fun l _ ↦ DFunLike.congr_fun (hel l) (v l))
  have hc := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi, card_masks] at hc
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [card_masks, Fintype.card_pi, mul_assoc, ← Finset.prod_mul_distrib]
  have hp : (∏ l : S, Fintype.card (V l) * Fintype.card (U l)) ≤ ∏ _ : S, n :=
    Finset.prod_le_prod fun l _ ↦ hn l
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hp
  exact Nat.mul_le_mul_left _ hp

end

end LeanVM.Privacy
