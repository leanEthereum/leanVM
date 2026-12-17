module

public import LeanVM.Privacy.Fourier
public import LeanVM.Privacy.Responses
import Mathlib.FieldTheory.Finiteness

/-!
# Independent responses at several labels

The public observations of `doc/zk/recursion/certificate.md` certify an extension-field
response map at each label. Joint realization on a rectangle gives binary rank on all
active labels at once. Two masks agreeing on these outputs share rows after projection
to the test columns, giving the subtraction in `doc/zk/recursion/shared.md`.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

local notation "𝔽" => ZMod 2

variable {X C Y L I K : Type*} [AddCommGroup X] [Module 𝔽 X]
    [AddCommGroup Y] [Module 𝔽 Y] [AddCommGroup C] [Module 𝔽 C]
    {V : L → Type*} [∀ l, AddCommGroup (V l)] [∀ l, Module 𝔽 (V l)]
    [Field K] [∀ l, Module K (V l)]
    {m : X →ₗ[𝔽] C} {B : X →ₗ[𝔽] X →ₗ[𝔽] Y}
    {e : (l : L) → V l →ₗ[𝔽] Y} {col : L → I → K → X}

/-- A shift preserving the disclosure can prescribe all responses at once.
The columns at each label include every field multiple, and the response there
changes only the outputs included by `e` for that label. -/
def ResponseRectangle (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (e : (l : L) → V l →ₗ[𝔽] Y) (col : L → I → K → X) : Prop :=
  ∀ w : (l : L) → I → V l, ∃ h : ker m, ∀ l i z, B h (col l i z) = e l (z • w l i)

omit [∀ l, Module 𝔽 (V l)] in
/-- Each observed rank covers all the required local linear data and responses.
Thus every table of responses occurs with the local linear data set to zero. -/
theorem responses_of_readout {D W O : L → Type*} [∀ l, AddCommGroup (D l)]
    [∀ l, Module K (D l)] [∀ l, AddCommGroup (W l)] [∀ l, Module K (W l)]
    [∀ l, AddCommGroup (O l)] [∀ l, Module K (O l)] [Fintype I]
    [∀ l, FiniteDimensional K (W l)] [∀ l, FiniteDimensional K (V l)]
    (y : (l : L) → D l →ₗ[K] W l) (b : (l : L) → D l →ₗ[K] (I → V l))
    (read : (l : L) → W l × (I → V l) →ₗ[K] O l)
    (hr : ∀ l, finrank K (W l) + Fintype.card I * finrank K (V l) ≤
      finrank K (range ((read l).comp ((y l).prod (b l)))))
    (w : (l : L) → I → V l) :
    ∃ d : (l : L) → D l, (∀ l, y l (d l) = 0) ∧ (∀ l, b l (d l) = w l) := by
  have onto (l : L) : Function.Surjective ((y l).prod (b l)) := by
    apply onto_of_readout _ (read l)
    simpa only [finrank_prod, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] using hr l
  choose d hd using fun l ↦ onto l (0, w l)
  exact ⟨d, fun l ↦ congrArg Prod.fst (hd l), fun l ↦ congrArg Prod.snd (hd l)⟩

/-- Count labels on which a binary mask induces a nonzero functional. -/
def activeCount (e : (l : L) → V l →ₗ[𝔽] Y) (t : Dual 𝔽 Y) : ℕ :=
  Nat.card {l // t.comp (e l) ≠ 0}

/-- Read a binary linear functional on the selected columns. -/
def readColumns (col : L → I → K → X) : Dual 𝔽 X →ₗ[𝔽] (L → I → K → 𝔽) :=
  LinearMap.pi fun l ↦ LinearMap.pi fun i ↦ LinearMap.pi fun z ↦ Dual.eval 𝔽 X (col l i z)

/-- The row space after projection to the selected columns. -/
def columnRows (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (col : L → I → K → X) (t : Dual 𝔽 Y) : ker m →ₗ[𝔽] (L → I → K → 𝔽) :=
  (readColumns col).comp (polarRows m B t)

omit [Field K] in
/-- Each entry of a projected row is the mask applied to one mixed difference. -/
theorem columnRows_apply (t : Dual 𝔽 Y) (h : ker m) (l : L) (i : I) (z : K) :
    columnRows m B col t h l i z = t (B h (col l i z)) := rfl

/-- Along a direction detected by the mask, all field scalars give different
binary functions of the column multiplier. -/
private theorem multiplier_injective {W : Type*} [AddCommGroup W] [Module K W]
    [Module 𝔽 W] {a : Dual 𝔽 W} {w : W} (hw : a w ≠ 0) :
    Function.Injective (fun x : K ↦ fun z : K ↦ a (z • x • w)) := by
  intro x y he
  by_contra hn
  have hz : a ((x - y)⁻¹ • x • w) = a ((x - y)⁻¹ • y • w) := congrFun he _
  rw [← sub_eq_zero, ← map_sub, ← smul_sub, ← sub_smul, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr hn), one_smul] at hz
  exact hw hz

variable [Finite X] [Finite L] [Finite I] [Finite K] [Module 𝔽 K]

/-- A binary row space containing all prescribed responses contains as many independent
bits as the degree of the field times the number of active label and column pairs. -/
theorem rank_of_responses (e : (l : L) → V l →ₗ[𝔽] Y) (t : Dual 𝔽 Y)
    (S : Submodule 𝔽 (L → I → K → 𝔽))
    (hs : ∀ w : (l : L) → I → V l, (fun l i z ↦ t (e l (z • w l i))) ∈ S) :
    finrank 𝔽 K * Nat.card I * activeCount e t ≤ finrank 𝔽 S := by
  classical
  let A := {l // t.comp (e l) ≠ 0}
  have hex (l : A) : ∃ v, t.comp (e l) v ≠ 0 := DFunLike.ne_iff.mp l.property
  choose v hv using hex
  let w (c : A → I → K) (l : L) (i : I) : V l :=
    if h : t.comp (e l) ≠ 0 then c ⟨l, h⟩ i • v ⟨l, h⟩ else 0
  let f : (A → I → K) → S := fun c ↦ ⟨_, hs (w c)⟩
  have hi : Function.Injective f := by
    intro c d hd
    funext l i
    apply multiplier_injective (K := K) (hv l)
    funext z
    have he := congrArg (fun p : S ↦ p.val l i z) hd
    simpa only [f, w, dite_eq_left l.property, comp_apply] using he
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_fun, Nat.card_fun, Module.natCard_eq_pow_finrank (K := 𝔽) (V := K),
    Module.natCard_eq_pow_finrank (K := 𝔽) (V := S), Nat.card_eq_fintype_card (α := 𝔽),
    ZMod.card, ← pow_mul, ← pow_mul, ← mul_assoc] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

omit [Finite X] in
/-- Two masks with equal restrictions at each label have a common space of projected
rows of dimension at least the number of active responses times the field degree. -/
theorem ResponseRectangle.shared (hr : ResponseRectangle m B e col) {t u : Dual 𝔽 Y}
    (he : ∀ l, t.comp (e l) = u.comp (e l)) :
    finrank 𝔽 K * Nat.card I * activeCount e t ≤
      finrank 𝔽 ↥(range (columnRows m B col t) ⊓ range (columnRows m B col u)) := by
  apply rank_of_responses
  intro w
  obtain ⟨h, hh⟩ := hr w
  refine ⟨⟨h, ?_⟩, h, ?_⟩
  · funext l i z
    rw [columnRows_apply, hh]
  · funext l i z
    rw [columnRows_apply, hh]
    exact DFunLike.congr_fun (he l).symm _

omit [Finite K] [Module 𝔽 K] [Field K] [Finite L] [Finite I] in
/-- Reading selected columns never raises the rank. -/
theorem columnRows_rank (t : Dual 𝔽 Y) :
    finrank 𝔽 (range (columnRows m B col t)) ≤ polarRank m B t := by
  rw [columnRows, range_comp]
  exact Submodule.finrank_map_le _ _

/-- Each active label contributes one full field element per test column to the rank
used in the Fourier comparison. -/
theorem ResponseRectangle.rank (hr : ResponseRectangle m B e col) (t : Dual 𝔽 Y) :
    finrank 𝔽 K * Nat.card I * activeCount e t ≤ polarRank m B t :=
  (hr.shared (t := t) (u := t) (fun _ ↦ rfl)).trans
    ((Submodule.finrank_mono inf_le_left).trans (columnRows_rank t))

/-- For two masks agreeing at every label, the rank of the projected difference
plus the shared response count is at most the sum of the unrestricted ranks. -/
theorem ResponseRectangle.difference (hr : ResponseRectangle m B e col)
    {t u : Dual 𝔽 Y} (he : ∀ l, t.comp (e l) = u.comp (e l)) :
    finrank 𝔽 (range (columnRows m B col (t - u))) +
      finrank 𝔽 K * Nat.card I * activeCount e t ≤ polarRank m B t + polarRank m B u := by
  have hadd : columnRows m B col (t - u) = columnRows m B col t + columnRows m B col u := by
    rw [ZModModule.sub_eq_add]
    rfl
  rw [hadd]
  refine (Nat.add_le_add (Submodule.finrank_mono (range_add_le _ _)) (hr.shared he)).trans ?_
  rw [Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (columnRows_rank t) (columnRows_rank u)

/-- Sixteen columns per label in a binary extension of degree 192 give the
`3072` binary rows per active label in `doc/zk/recursion/certificate.md`. -/
theorem rank_sixteen {cols : L → Fin 16 → K → X} (hr : ResponseRectangle m B e cols)
    (hK : finrank 𝔽 K = 192) (t : Dual 𝔽 Y) :
    3072 * activeCount e t ≤ polarRank m B t := by
  simpa only [hK, Nat.card_eq_fintype_card (α := Fin 16), Fintype.card_fin] using hr.rank t

end

end LeanVM.Privacy
