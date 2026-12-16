/-
  LeanVM.Pcs.Zk.Seeds

  The seeds of a leanPCS lane: interpolation on the opened leaves, the entropy left in an unopened
  column, and the collision of two leaves.
-/

module

public import LeanVM.Protocol.Whir.NovelBasis
public import Spec.Schemes.LeanPcsProver
import LeanVM.Protocol.Whir.Sound.Novel
import LeanVM.Parameters.Field
import Common.Log2Ceil
import Mathlib.LinearAlgebra.Lagrange

/-!
# The seeds of a lane

A lane's codeword is the evaluation at the domain points `K(x) = K.ofBits x` of the polynomial
whose novel-basis coefficients are the lane's cells in the coefficient order `[r | s | f | v]`
(`Prover.encode`). The seeds `r` are its first `ω + 1` coefficients, and `deg X_j = j`. ZOOK
Lemma 3.29 and Appendix B (Lemma B.1 and the distinct leaves) read:

* **Interpolation** (`exists_seedEval_eq`, `exists_seeds_encode_eq`): on at most `ω + 1` leaves,
  some seeds give a lane any values there, whatever its other cells. At level `0` the seeds are
  in `K` when the values are.
* **The coset lemma** (`card_column_mul_le`, `card_column_mul_le_ext`, `card_column_mul_le_ofK`):
  given a lane's values on at most `ω` leaves and the folded seed `Σ_u c_u r_u`, every column
  value at another leaf is taken by at most a `|G| / |F|^|U|` share of the seeds, for seeds in
  `F`, fold coefficients in `G` and `|U|` lanes: `2^-(64 (|U| - 3))` at level `0` and
  `|E|^-(|U| - 1)` later.
* **Two leaves** (`card_column_eq_mul_le`, `card_column_eq_mul_le_ext`,
  `card_column_eq_mul_le_ofK`): two distinct leaves have equal columns for at most a
  `|F|^-|U|` share of the seeds, as the seed of index `1` weighs `X_1(K(x)) - X_1(K(x')) ≠ 0`.

The counts are over a finite set `s` of randomness `(r, ω)`, the seeds `r` of every lane and the
rest `ω`, closed under the changes of seeds that the hypotheses allow: the uniform law on such a
set gives each event at most the stated share.

The proofs translate the seeds by an invisible direction (`card_filter_mul_card_le`): `y_u z`
on lane `u`, with `z` a seed vector that vanishes on the opened leaves and is `1` at the
unopened one, and `Σ_u c_u y_u = 0`.
-/

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Verifier Polynomial Finset
open LeanVM.Protocol.Whir.Sound (polyOf novelEval_eq eval_polyOf)

@[expose] public section

/-! ## A triangular basis -/

section Triangular

variable {F : Type*} [Field F]

/-- `Σ_j r_j B_j(a)`: the value at `a` of the polynomial with the coefficients `r` in the basis
`B`. -/
def seedEval (B : ℕ → F[X]) {m : ℕ} (r : Fin m → F) (a : F) : F :=
  ∑ j, r j * (B j).eval a

/-- The values of a combination of the basis are its coefficients' sum. -/
theorem eval_sum_smul (B : ℕ → F[X]) {m : ℕ} (r : Fin m → F) (a : F) :
    (∑ j, r j • B j).eval a = seedEval B r a := by
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, seedEval]

/-- `seedEval` along a direction: `r + y z` adds `y` times the value of `z`. -/
theorem seedEval_add_mul (B : ℕ → F[X]) {m : ℕ} (r z : Fin m → F) (y a : F) :
    seedEval B (fun j ↦ r j + y * z j) a = seedEval B r a + y * seedEval B z a := by
  simp only [seedEval, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- The span of `B_0, ..., B_(n-1)`, for the induction of `exists_eq_sum_smul`. -/
private theorem exists_eq_sum_range (B : ℕ → F[X]) {m : ℕ} (hB : ∀ j < m, (B j).degree = j) :
    ∀ n ≤ m, ∀ p : F[X], p.degree < n → ∃ c : ℕ → F, p = ∑ j ∈ range n, c j • B j := by
  intro n
  induction n with
  | zero =>
    intro _ p hp
    refine ⟨0, ?_⟩
    have h0 : p.degree < 0 := by exact_mod_cast hp
    rw [degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp h0)]
    simp
  | succ n ih =>
    intro hn p hp
    have hBn := hB n (by omega)
    have hne : B n ≠ 0 := fun h ↦ by rw [h, degree_zero] at hBn; exact WithBot.bot_ne_coe hBn
    have hnat : (B n).natDegree = n := natDegree_eq_of_degree_eq_some hBn
    have hlc : (B n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
    set a := p.coeff n / (B n).leadingCoeff
    have hq : (p - a • B n).degree < n := by
      rw [degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le hk with h | hk
      · have hlead : (B n).coeff n = (B n).leadingCoeff := by rw [leadingCoeff, hnat]
        rw [← h, hlead, div_mul_cancel₀ _ hlc, sub_self]
      · rw [degree_lt_iff_coeff_zero] at hp
        rw [hp k (by exact_mod_cast hk), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero,
          sub_zero]
    obtain ⟨c, hc⟩ := ih (by omega) _ hq
    refine ⟨Function.update c n a, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self]
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_range.mp hj).ne]]
    rw [← hc, sub_add_cancel]

/-- **A triangular basis spans**: if `deg B_j = j` for `j < m`, every polynomial of degree below
`m` is a combination of `B_0, ..., B_(m-1)`. -/
theorem exists_eq_sum_smul (B : ℕ → F[X]) {m : ℕ} (hB : ∀ j < m, (B j).degree = j) {p : F[X]}
    (hp : p.degree < m) : ∃ c : Fin m → F, p = ∑ j, c j • B j := by
  obtain ⟨c, hc⟩ := exists_eq_sum_range B hB m le_rfl p hp
  exact ⟨fun j ↦ c j, by rw [hc, Fin.sum_univ_eq_sum_range (fun j ↦ c j • B j)]⟩

/-- **Interpolation in a triangular basis**: at most `m` distinct points `P i`, `i ∈ S`, take any
values for some coefficients. -/
theorem exists_seedEval_eq (B : ℕ → F[X]) {m : ℕ} (hB : ∀ j < m, (B j).degree = j) {ι : Type*}
    [DecidableEq ι] {S : Finset ι} (P : ι → F) (hP : Set.InjOn P S) (hS : S.card ≤ m)
    (t : ι → F) : ∃ r : Fin m → F, ∀ i ∈ S, seedEval B r (P i) = t i := by
  obtain ⟨r, hr⟩ := exists_eq_sum_smul B hB
    ((Lagrange.degree_interpolate_lt (r := t) hP).trans_le (by exact_mod_cast hS))
  refine ⟨r, fun i hi ↦ ?_⟩
  rw [← eval_sum_smul, ← hr, Lagrange.eval_interpolate_at_node _ hP hi]

/-- **A separating seed**: coefficients that vanish on fewer than `m` points `P i`, `i ∈ S`, and
are `1` at another point. -/
theorem exists_seedEval_separator (B : ℕ → F[X]) {m : ℕ} (hB : ∀ j < m, (B j).degree = j)
    {ι : Type*} [DecidableEq ι] {S : Finset ι} {x : ι} (P : ι → F)
    (hP : Set.InjOn P (insert x S)) (hS : S.card < m) (hx : x ∉ S) :
    ∃ z : Fin m → F, (∀ i ∈ S, seedEval B z (P i) = 0) ∧ seedEval B z (P x) = 1 := by
  obtain ⟨z, hz⟩ := exists_seedEval_eq B hB (S := insert x S) P (by rwa [Finset.coe_insert])
    (by rw [Finset.card_insert_of_notMem hx]; omega) fun i ↦ if i = x then 1 else 0
  refine ⟨z, fun i hi ↦ ?_, ?_⟩
  · rw [hz i (Finset.mem_insert_of_mem hi)]
    simp [show i ≠ x by rintro rfl; exact hx hi]
  · rw [hz x (Finset.mem_insert_self _ _)]
    simp

end Triangular

/-! ## Counting by translation -/

section Counting

/-- **Counting by translation**: if each `T n` is injective, keeps `s`, and moves `col` by
`δ n`, with `δ` injective, then each value of `col` is taken on at most a `1 / |N|` share of
`s`. -/
theorem card_filter_mul_card_le {Ω N V : Type*} [Fintype N] [AddGroup V] [DecidableEq V]
    (s : Finset Ω) (T : N → Ω → Ω) (col : Ω → V) (δ : N → V) (hδ : Function.Injective δ)
    (hT : ∀ n, Function.Injective (T n)) (hs : ∀ ρ ∈ s, ∀ n, T n ρ ∈ s)
    (hcol : ∀ ρ n, col (T n ρ) = col ρ + δ n) (v : V) :
    (s.filter (col · = v)).card * Fintype.card N ≤ s.card := by
  rw [← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p ↦ T p.2 p.1) (fun p hp ↦ ?_) fun p hp q hq hpq ↦ ?_
  · simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq] at hp
    exact hs _ hp.1.1 _
  · simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    have hcol' := congrArg col hpq
    simp only [hcol, hp.1.2, hq.1.2, add_right_inj] at hcol'
    have h2 := hδ hcol'
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only at h2 hpq
    subst h2
    rw [hT _ hpq]

/-- **The folded seeds** `Σ_u c_u r_u`, the seed cells of the folded lane, for seeds `r_u` in
`F` and fold coefficients `c_u` in `G`. -/
def foldSeeds {U F G : Type*} [Fintype U] [CommSemiring F] [Semiring G] [Algebra F G] {m : ℕ}
    (c : U → G) (r : U → Fin m → F) : Fin m → G :=
  fun j ↦ ∑ u, c u * algebraMap F G (r u j)

/-- **The kernel of a fold** `y ↦ Σ_u c_u y_u` has at least `|F|^|U| / |G|` elements. -/
theorem card_pow_le_card_fold_kernel_mul {U F G : Type*} [Fintype U] [DecidableEq U] [Field F]
    [Fintype F] [DecidableEq F] [CommRing G] [Algebra F G] [Fintype G] [DecidableEq G] (c : U → G) :
    Fintype.card F ^ Fintype.card U ≤
      Fintype.card {y : U → F // ∑ u, c u * algebraMap F G (y u) = 0} * Fintype.card G := by
  set L : (U → F) → G := fun y ↦ ∑ u, c u * algebraMap F G (y u)
  have hL : ∀ y y', L (y - y') = L y - L y' := fun y y' ↦ by
    simp only [L, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [← Fintype.card_fun, ← Finset.card_univ]
  refine (Finset.card_le_mul_card_image (f := L) _ _ fun b hb ↦ ?_).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_univ _))
  obtain ⟨y0, -, rfl⟩ := Finset.mem_image.mp hb
  refine (Finset.card_le_card (t := (Finset.univ.image fun k : {y : U → F // L y = 0} ↦ k.1 + y0))
    fun y hy ↦ ?_).trans Finset.card_image_le
  have hy : L y = L y0 := (Finset.mem_filter.mp hy).2
  exact Finset.mem_image.mpr ⟨⟨y - y0, by rw [hL, hy, sub_self]⟩, Finset.mem_univ _,
    sub_add_cancel _ _⟩

end Counting

/-! ## The coset lemma and two leaves, in a triangular basis -/

section Coset

variable {F G U Ω : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing G] [Algebra F G]
  [Fintype G] [Fintype U] [DecidableEq U]

/-- **The coset lemma** (ZOOK Lemma B.1). Lanes `u ∈ U` have the seeds `r_u` (`m` coefficients
in the triangular basis `B`) and take `Σ_j r_(u,j) B_j(a) + w_u(ω)` at a point `a`. On a set `s`
that holds every change of the seeds keeping the values at the distinct points `P i`, `i ∈ S`,
`|S| < m`, and the folded seed `Σ_u c_u r_u`, the column at another point `P x` takes each value
`v` on at most a `|G| / |F|^|U|` share of `s`. -/
theorem card_column_mul_le (B : ℕ → F[X]) {m : ℕ} (hB : ∀ j < m, (B j).degree = j) {ι : Type*}
    [DecidableEq ι] {S : Finset ι} {x : ι} (P : ι → F) (hP : Set.InjOn P (insert x S))
    (hS : S.card < m) (hx : x ∉ S) (c : U → G) (w : Ω → U → F)
    (s : Finset ((U → Fin m → F) × Ω))
    (hs : ∀ ρ ∈ s, ∀ r : U → Fin m → F,
      (∀ u, ∀ i ∈ S, seedEval B (r u) (P i) = seedEval B (ρ.1 u) (P i)) →
        foldSeeds c r = foldSeeds c ρ.1 → (r, ρ.2) ∈ s)
    (v : U → F) :
    (s.filter fun ρ ↦ ∀ u, seedEval B (ρ.1 u) (P x) + w ρ.2 u = v u).card *
        Fintype.card F ^ Fintype.card U ≤ s.card * Fintype.card G := by
  classical
  obtain ⟨z, hzS, hzx⟩ := exists_seedEval_separator B hB P hP hS hx
  set N := {y : U → F // ∑ u, c u * algebraMap F G (y u) = 0}
  let T : N → (U → Fin m → F) × Ω → (U → Fin m → F) × Ω :=
    fun y ρ ↦ (fun u j ↦ ρ.1 u j + y.1 u * z j, ρ.2)
  have hcount := card_filter_mul_card_le s T (fun ρ u ↦ seedEval B (ρ.1 u) (P x) + w ρ.2 u)
    (fun y ↦ y.1) Subtype.val_injective
    (fun y ρ ρ' h ↦ by
      obtain ⟨r, ω⟩ := ρ
      obtain ⟨r', ω'⟩ := ρ'
      simp only [T, Prod.mk.injEq] at h
      refine Prod.ext (funext fun u ↦ funext fun j ↦ ?_) h.2
      simpa using congrFun (congrFun h.1 u) j)
    (fun ρ hρ y ↦ hs ρ hρ _ (fun u i hi ↦ by rw [seedEval_add_mul, hzS i hi, mul_zero, add_zero])
      (funext fun j ↦ by
        simp only [foldSeeds, map_add, map_mul, mul_add, Finset.sum_add_distrib, add_eq_left,
          ← mul_assoc]
        have hy : ∑ u, c u * algebraMap F G (y.1 u) = 0 := y.2
        rw [← Finset.sum_mul, hy, zero_mul]))
    (fun ρ y ↦ funext fun u ↦ by
      simp only [T, seedEval_add_mul, hzx, mul_one, Pi.add_apply]
      ring)
    v
  have hfilter : (s.filter fun ρ ↦ ∀ u, seedEval B (ρ.1 u) (P x) + w ρ.2 u = v u) =
      s.filter fun ρ ↦ (fun u ↦ seedEval B (ρ.1 u) (P x) + w ρ.2 u) = v :=
    Finset.filter_congr fun ρ _ ↦ funext_iff.symm
  rw [hfilter]
  calc _ ≤ (s.filter fun ρ ↦ (fun u ↦ seedEval B (ρ.1 u) (P x) + w ρ.2 u) = v).card *
        (Fintype.card N * Fintype.card G) :=
        Nat.mul_le_mul_left _ (card_pow_le_card_fold_kernel_mul c)
    _ ≤ s.card * Fintype.card G := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hcount

/-- **Two points** (ZOOK Appendix B, distinct leaves): on a set `s` that holds every change of
the seeds, with `m ≥ 2` seeds a lane, the columns at two distinct points are equal on at most a
`1 / |F|^|U|` share of `s`. -/
theorem card_column_eq_mul_le (B : ℕ → F[X]) {m : ℕ} (hB : ∀ j < m, (B j).degree = j)
    (hm : 2 ≤ m) {x x' : F} (hxx : x ≠ x') (w w' : Ω → U → F)
    (s : Finset ((U → Fin m → F) × Ω)) (hs : ∀ ρ ∈ s, ∀ r : U → Fin m → F, (r, ρ.2) ∈ s) :
    (s.filter fun ρ ↦ ∀ u, seedEval B (ρ.1 u) x + w ρ.2 u = seedEval B (ρ.1 u) x' + w' ρ.2 u).card *
        Fintype.card F ^ Fintype.card U ≤ s.card := by
  classical
  have h1 := hB 1 (by omega)
  have hlin := eq_X_add_C_of_degree_le_one h1.le
  have hne : B 1 ≠ 0 := fun h ↦ by rw [h, degree_zero] at h1; exact WithBot.bot_ne_coe h1
  have hc1 : (B 1).coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hne
    rwa [leadingCoeff, natDegree_eq_of_degree_eq_some h1] at this
  set d := (B 1).eval x - (B 1).eval x'
  have hd : d ≠ 0 := by
    simp only [d]
    rw [hlin]
    simp only [eval_add, eval_mul, eval_C, eval_X, add_sub_add_right_eq_sub, ← mul_sub]
    exact mul_ne_zero hc1 (sub_ne_zero.mpr hxx)
  set z : Fin m → F := fun j ↦ if (j : ℕ) = 1 then d⁻¹ else 0
  have hz : seedEval B z x - seedEval B z x' = 1 := by
    simp only [seedEval, z, ite_mul, zero_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single ⟨1, by omega⟩ (fun j _ hj ↦ by
      have : (j : ℕ) ≠ 1 := fun h ↦ hj (Fin.ext h)
      simp [this]) (by simp)]
    simp only [↓reduceIte, ← mul_sub]
    exact inv_mul_cancel₀ hd
  let col : (U → Fin m → F) × Ω → U → F := fun ρ u ↦
    (seedEval B (ρ.1 u) x + w ρ.2 u) - (seedEval B (ρ.1 u) x' + w' ρ.2 u)
  let T : (U → F) → (U → Fin m → F) × Ω → (U → Fin m → F) × Ω :=
    fun y ρ ↦ (fun u j ↦ ρ.1 u j + y u * z j, ρ.2)
  have hcount := card_filter_mul_card_le s T col id Function.injective_id
    (fun y ρ ρ' h ↦ by
      obtain ⟨r, ω⟩ := ρ
      obtain ⟨r', ω'⟩ := ρ'
      simp only [T, Prod.mk.injEq] at h
      refine Prod.ext (funext fun u ↦ funext fun j ↦ ?_) h.2
      simpa using congrFun (congrFun h.1 u) j)
    (fun ρ hρ y ↦ hs ρ hρ _)
    (fun ρ y ↦ funext fun u ↦ by
      simp only [col, T, seedEval_add_mul, Pi.add_apply, id]
      linear_combination y u * hz)
    0
  rw [Fintype.card_fun] at hcount
  refine le_of_eq_of_le ?_ hcount
  congr 2
  exact Finset.filter_congr fun ρ _ ↦ by
    simp only [col, funext_iff, Pi.zero_apply, sub_eq_zero]

end Coset

/-! ## The novel basis and the domain -/

/-- `deg X_j = j` for `j < 2^64`. -/
theorem degree_novel {j : ℕ} (hj : j < 2 ^ 64) : (novel j).degree = j := by
  rw [degree_eq_natDegree (novel_ne_zero j), natDegree_novel hj]

/-- `deg X_j = j` over `E`, for `j < 2^64`. -/
theorem degree_novelE {j : ℕ} (hj : j < 2 ^ 64) : (novelE j).degree = j := by
  rw [novelE, degree_map, degree_novel hj]

/-- Distinct leaves below `2^64` have distinct domain points. -/
theorem ofBits_ne_ofBits {x x' : ℕ} (hx : x < 2 ^ 64) (hx' : x' < 2 ^ 64) (h : x ≠ x') :
    K.ofBits x ≠ K.ofBits x' :=
  fun he ↦ h (K.ofBits_injOn hx hx' he)

/-- The domain points of the leaves below `2^64` are distinct in `E`. -/
private theorem point_injOn {T : Set ℕ} (hT : ∀ a ∈ T, a < 2 ^ 64) :
    Set.InjOn (fun a ↦ ofK (K.ofBits a)) T :=
  fun _ ha _ hb h ↦ K.ofBits_injOn (hT _ ha) (hT _ hb) (ofK_injective h)

/-! ## The lanes of a level -/

/-- **The cells of a lane other than its seeds**: the main cells `f`, the mask `s` and the aux
cells `v`. -/
structure LaneRest (A : Type) where
  main : List A
  mask : List A
  aux : List A

namespace LaneRest

/-- The lane `[f | r | s | v]` in the weight order, with the seeds `r`. -/
def lane {A : Type} (rest : LaneRest A) {m : ℕ} (r : Fin m → A) : List A :=
  rest.main ++ List.ofFn r ++ rest.mask ++ rest.aux

/-- The cells fit `level`: `2^(d_i)` main cells, `p_i` mask cells and `a_i` aux cells. -/
def Fits {A : Type} (rest : LaneRest A) (level : Level) : Prop :=
  rest.main.length = 2 ^ level.mainVars ∧ rest.mask.length = level.maskLen ∧
    rest.aux.length = level.auxLen

end LaneRest

/-! ### The codeword of a lane -/

private theorem two_le_laneLen (level : Level) : 2 ≤ level.laneLen := by
  have := Nat.one_le_two_pow (n := level.mainVars)
  unfold Level.laneLen Level.seedMaskAuxLen Level.seedMaskLen Level.seedLen
  omega

/-- A lane fits the novel basis of `subspaceAtLeaf`. -/
private theorem laneLen_le (level : Level) : level.laneLen ≤ 2 ^ (level.logLaneLen - 1 + 1) := by
  have h1 : 1 ≤ level.logLaneLen := by
    rw [Level.logLaneLen, LeanVM.log2Ceil_eq_clog]
    exact Nat.clog_pos (by norm_num) (two_le_laneLen level)
  rw [Nat.sub_add_cancel h1, Level.logLaneLen, LeanVM.log2Ceil_eq_clog]
  exact Nat.le_pow_clog (by norm_num) _

private theorem seedLen_lt (level : Level) (hlog : level.logLaneLen ≤ 64) {j : ℕ}
    (hj : j < level.seedLen) : j < 2 ^ 64 := by
  have h1 : level.seedLen ≤ level.laneLen := by
    unfold Level.laneLen Level.seedMaskAuxLen Level.seedMaskLen
    generalize 2 ^ level.mainVars = d
    omega
  exact hj.trans_le (h1.trans ((laneLen_le level).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))))

private theorem encode_getD (level : Level) (lane : List E) {x : ℕ}
    (hx : x < 2 ^ level.logDomain) :
    (Prover.encode level lane).getD x 0 =
      novelEval (toCoefficientOrder level lane) (subspaceAtLeaf level x) := by
  simp [Prover.encode, Array.getD, hx]

private theorem toCoefficientOrder_lane {A : Type} (level : Level) {rest : LaneRest A}
    (hfit : rest.Fits level) (r : Fin level.seedLen → A) :
    toCoefficientOrder level (rest.lane r) =
      List.ofFn r ++ (rest.mask ++ (rest.main ++ rest.aux)) := by
  obtain ⟨h1, h2, h3⟩ := hfit
  simp [toCoefficientOrder, LaneRest.lane, Level.seedMaskLen, List.take_append, List.drop_append,
    List.take_of_length_le, List.drop_eq_nil_of_le, h1, h2]

private theorem polyOf_ofFn_append {k : ℕ} (r : Fin k → E) (T : List E) :
    polyOf (List.ofFn r ++ T) =
      ∑ j, r j • novelE j + polyOf (List.ofFn (0 : Fin k → E) ++ T) := by
  have hlow : ∀ (r' : Fin k → E), ∀ c ∈ range k,
      (List.ofFn r' ++ T).getD c 0 • novelE c = (List.ofFn r').getD c 0 • novelE c :=
    fun r' c hc ↦ by
      rw [List.getD_append _ _ _ _ (by simpa using Finset.mem_range.mp hc)]
  have hhigh : ∀ (r' : Fin k → E) (i : ℕ), (List.ofFn r' ++ T).getD (k + i) 0 = T.getD i 0 :=
    fun r' i ↦ by rw [List.getD_append_right _ _ _ _ (by simp)]; simp
  simp only [polyOf, List.length_append, List.length_ofFn, Finset.sum_range_add,
    hhigh]
  rw [Finset.sum_congr rfl (hlow r), Finset.sum_congr rfl (hlow 0), ← add_assoc]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun c ↦ (List.ofFn r).getD c 0 • novelE c),
    ← Fin.sum_univ_eq_sum_range (fun c ↦ (List.ofFn (0 : Fin k → E)).getD c 0 • novelE c)]
  simp [List.getD_eq_getElem?_getD]

/-- **The seeds enter a lane's codeword linearly**: at leaf `x`, the codeword is
`Σ_j r_j X_j(K(x))` plus the codeword of the lane with zero seeds. -/
theorem encode_getD_lane (level : Level) (hlog : level.logLaneLen ≤ 64) {rest : LaneRest E}
    (hfit : rest.Fits level) (r : Fin level.seedLen → E) {x : ℕ} (hx : x < 2 ^ level.logDomain) :
    (Prover.encode level (rest.lane r)).getD x 0 =
      seedEval novelE r (ofK (K.ofBits x)) +
        (Prover.encode level (rest.lane (0 : Fin level.seedLen → E))).getD x 0 := by
  have hmu : level.logLaneLen - 1 < 64 := by omega
  have hlen : ∀ r' : Fin level.seedLen → E,
      (List.ofFn r' ++ (rest.mask ++ (rest.main ++ rest.aux))).length ≤
        2 ^ (level.logLaneLen - 1 + 1) := fun r' ↦ by
    have := laneLen_le level
    obtain ⟨h1, h2, h3⟩ := hfit
    simp only [List.length_append, List.length_ofFn, h1, h2, h3]
    unfold Level.laneLen Level.seedMaskAuxLen Level.seedMaskLen at this
    omega
  rw [encode_getD level _ hx, encode_getD level _ hx, toCoefficientOrder_lane level hfit,
    toCoefficientOrder_lane level hfit, subspaceAtLeaf, novelEval_eq hmu _ (hlen r),
    novelEval_eq hmu _ (hlen 0), polyOf_ofFn_append, eval_add, eval_sum_smul]

/-- The lane of `K` as a lane of `E`. -/
private theorem lane_map_ofK {rest : LaneRest K} {m : ℕ} (r : Fin m → K) :
    (rest.lane r).map ofK =
      (⟨rest.main.map ofK, rest.mask.map ofK, rest.aux.map ofK⟩ : LaneRest E).lane
        fun j ↦ ofK (r j) := by
  simp [LaneRest.lane, List.map_ofFn, Function.comp_def]

private theorem fits_map_ofK {level : Level} {rest : LaneRest K} (hfit : rest.Fits level) :
    (⟨rest.main.map ofK, rest.mask.map ofK, rest.aux.map ofK⟩ : LaneRest E).Fits level := by
  obtain ⟨h1, h2, h3⟩ := hfit
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

/-- `X_j(a)` over `E` at a point of `K`. -/
theorem eval_novelE_ofK (j : ℕ) (a : K) :
    (novelE j).eval (ofK a) = ofK ((novel j).eval a) := by
  rw [novelE, eval_map, show ofK a = algebraMap K E a from rfl, eval₂_hom]
  rfl

/-- A combination of the basis with coefficients in `K`, over `E` at a point of `K`. -/
theorem seedEval_ofK {m : ℕ} (r : Fin m → K) (a : K) :
    seedEval novelE (fun j ↦ ofK (r j)) (ofK a) = ofK (seedEval novel r a) := by
  simp only [seedEval, eval_novelE_ofK]
  simp only [← algebraMap_apply_eq_ofK, ← map_mul, ← map_sum]

/-- The codeword of a lane of `K` is in `K`. -/
private theorem exists_encode_getD_ofK (level : Level) (hlog : level.logLaneLen ≤ 64)
    {rest : LaneRest K} (hfit : rest.Fits level) (r : Fin level.seedLen → K) {x : ℕ}
    (hx : x < 2 ^ level.logDomain) :
    ∃ k : K, (Prover.encode level ((rest.lane r).map ofK)).getD x 0 = ofK k := by
  have hmu : level.logLaneLen - 1 < 64 := by omega
  have hfit' := fits_map_ofK hfit
  set cs := List.ofFn r ++ (rest.mask ++ (rest.main ++ rest.aux))
  have hcs : List.ofFn (fun j ↦ ofK (r j)) ++ (rest.mask.map ofK ++ (rest.main.map ofK ++
      rest.aux.map ofK)) = cs.map ofK := by
    simp [cs, List.map_ofFn, Function.comp_def]
  have hlen : (cs.map ofK).length ≤ 2 ^ (level.logLaneLen - 1 + 1) := by
    have := laneLen_le level
    obtain ⟨h1, h2, h3⟩ := hfit
    simp only [cs, List.length_map, List.length_append, List.length_ofFn, h1, h2, h3]
    unfold Level.laneLen Level.seedMaskAuxLen Level.seedMaskLen at this
    omega
  rw [lane_map_ofK, encode_getD level _ hx, toCoefficientOrder_lane level hfit', hcs,
    subspaceAtLeaf, novelEval_eq hmu _ hlen, eval_polyOf]
  refine ⟨∑ c ∈ range (cs.map ofK).length, cs.getD c 0 * novelAt c (K.ofBits x), ?_⟩
  simp only [← algebraMap_apply_eq_ofK, map_sum, map_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [algebraMap_apply_eq_ofK]
  rw [show (0 : E) = ofK 0 from ofK_zero.symm, List.getD_map]

/-- **A lane of `K` has its codeword in `K`**, and its seeds enter it linearly. -/
theorem encode_getD_lane_ofK (level : Level) (hlog : level.logLaneLen ≤ 64) {rest : LaneRest K}
    (hfit : rest.Fits level) (r : Fin level.seedLen → K) {x : ℕ} (hx : x < 2 ^ level.logDomain) :
    (Prover.encode level ((rest.lane r).map ofK)).getD x 0 =
      ofK (seedEval novel r (K.ofBits x) +
        ((Prover.encode level ((rest.lane (0 : Fin level.seedLen → K)).map ofK)).getD x 0).c0) := by
  obtain ⟨k, hk⟩ := exists_encode_getD_ofK level hlog hfit 0 hx
  have h0 : (0 : Fin level.seedLen → E) = fun j ↦ ofK ((0 : Fin level.seedLen → K) j) :=
    funext fun _ ↦ ofK_zero.symm
  rw [lane_map_ofK, encode_getD_lane level hlog (fits_map_ofK hfit) _ hx, seedEval_ofK, h0,
    ← lane_map_ofK, hk, ← ofK_add]
  rfl

/-! ## Interpolation on the opened leaves -/

private theorem lt_two_pow_64 {level : Level} (hdom : level.logDomain ≤ 64) {a : ℕ}
    (ha : a < 2 ^ level.logDomain) : a < 2 ^ 64 :=
  ha.trans_le (Nat.pow_le_pow_right (by norm_num) hdom)

/-- **Interpolation** (ZOOK Lemma 3.29): on at most `ω + 1` leaves of a level, some seeds give
a lane any values, whatever its other cells. -/
theorem exists_seeds_encode_eq (level : Level) (hlog : level.logLaneLen ≤ 64)
    (hdom : level.logDomain ≤ 64) {rest : LaneRest E} (hfit : rest.Fits level) {S : Finset ℕ}
    (hS : S.card ≤ level.seedLen) (hSdom : ∀ a ∈ S, a < 2 ^ level.logDomain) (t : ℕ → E) :
    ∃ r : Fin level.seedLen → E, ∀ a ∈ S, (Prover.encode level (rest.lane r)).getD a 0 = t a := by
  obtain ⟨r, hr⟩ := exists_seedEval_eq novelE (fun j hj ↦ degree_novelE (seedLen_lt level hlog hj))
    (S := S) _ (point_injOn fun a ha ↦ lt_two_pow_64 hdom (hSdom a ha)) hS
    fun a ↦ t a - (Prover.encode level (rest.lane (0 : Fin level.seedLen → E))).getD a 0
  refine ⟨r, fun a ha ↦ ?_⟩
  rw [encode_getD_lane level hlog hfit r (hSdom a ha), hr a ha, sub_add_cancel]

/-- **Interpolation in `K`**, for the lanes of level `0`: values in `K` need seeds in `K` only. -/
theorem exists_seeds_encode_eq_ofK (level : Level) (hlog : level.logLaneLen ≤ 64)
    (hdom : level.logDomain ≤ 64) {rest : LaneRest K} (hfit : rest.Fits level) {S : Finset ℕ}
    (hS : S.card ≤ level.seedLen) (hSdom : ∀ a ∈ S, a < 2 ^ level.logDomain) (t : ℕ → K) :
    ∃ r : Fin level.seedLen → K,
      ∀ a ∈ S, (Prover.encode level ((rest.lane r).map ofK)).getD a 0 = ofK (t a) := by
  obtain ⟨r, hr⟩ := exists_seedEval_eq novel (fun j hj ↦ degree_novel (seedLen_lt level hlog hj))
    (S := S) K.ofBits (fun _ ha _ hb h ↦ K.ofBits_injOn (lt_two_pow_64 hdom (hSdom _ ha))
      (lt_two_pow_64 hdom (hSdom _ hb)) h) hS
    fun a ↦
      t a - ((Prover.encode level ((rest.lane (0 : Fin level.seedLen → K)).map ofK)).getD a 0).c0
  refine ⟨r, fun a ha ↦ ?_⟩
  rw [encode_getD_lane_ofK level hlog hfit r (hSdom a ha), hr a ha, sub_add_cancel]

/-! ## The coset lemma on a level -/

/-- **The coset lemma on a level of `E`** (ZOOK Lemma B.1): lanes `u ∈ U` with the other cells
`rest ω u` and the seeds `r_u`. On a set `s` that holds every change of the seeds keeping each
lane's values on at most `ω` leaves `S` and the folded seed `Σ_u c_u r_u`, the column at a leaf
`x ∉ S` takes each value on at most a `|E|^-(|U| - 1)` share of `s`. -/
theorem card_column_mul_le_ext (level : Level) (hlog : level.logLaneLen ≤ 64)
    (hdom : level.logDomain ≤ 64) {U Ω : Type*} [Fintype U] [DecidableEq U]
    (rest : Ω → U → LaneRest E) (hfit : ∀ ω u, (rest ω u).Fits level) {S : Finset ℕ}
    (hS : S.card ≤ level.queries) (hSdom : ∀ a ∈ S, a < 2 ^ level.logDomain) {x : ℕ} (hx : x ∉ S)
    (hxdom : x < 2 ^ level.logDomain) (c : U → E) (s : Finset ((U → Fin level.seedLen → E) × Ω))
    (hs : ∀ ρ ∈ s, ∀ r : U → Fin level.seedLen → E,
      (∀ u, ∀ a ∈ S, (Prover.encode level ((rest ρ.2 u).lane (r u))).getD a 0 =
        (Prover.encode level ((rest ρ.2 u).lane (ρ.1 u))).getD a 0) →
        foldSeeds c r = foldSeeds c ρ.1 → (r, ρ.2) ∈ s)
    (v : U → E) :
    (s.filter fun ρ ↦ ∀ u, (Prover.encode level ((rest ρ.2 u).lane (ρ.1 u))).getD x 0 = v u).card *
        2 ^ (192 * Fintype.card U) ≤ s.card * 2 ^ 192 := by
  set w : Ω → U → E := fun ω u ↦
    (Prover.encode level ((rest ω u).lane (0 : Fin level.seedLen → E))).getD x 0
  have hdom' : ∀ a ∈ insert x (S : Set ℕ), a < 2 ^ 64 := fun a ha ↦ by
    rcases ha with rfl | ha
    · exact lt_two_pow_64 hdom hxdom
    · exact lt_two_pow_64 hdom (hSdom a ha)
  have h := card_column_mul_le novelE (fun j hj ↦ degree_novelE (seedLen_lt level hlog hj))
    (S := S) (x := x) _ (point_injOn hdom') (Nat.lt_succ_of_le hS) hx c w s
    (fun ρ hρ r hr hfold ↦ hs ρ hρ r (fun u a ha ↦ by
      rw [encode_getD_lane level hlog (hfit _ u) (r u) (hSdom a ha),
        encode_getD_lane level hlog (hfit _ u) (ρ.1 u) (hSdom a ha), hr u a ha]) hfold) v
  rw [Finset.filter_congr fun ρ _ ↦ forall_congr' fun u ↦ by
    rw [encode_getD_lane level hlog (hfit _ _) (ρ.1 u) hxdom]]
  simp only [E.card] at h
  rwa [← pow_mul] at h

/-- **The coset lemma on level `0`** (ZOOK Lemma B.1 with seeds in `K`): as
`card_column_mul_le_ext` for lanes of `K`, the fold coefficients in `E`. Each column value is
taken on at most a `2^-(64 (|U| - 3))` share of `s`. -/
theorem card_column_mul_le_ofK (level : Level) (hlog : level.logLaneLen ≤ 64)
    (hdom : level.logDomain ≤ 64) {U Ω : Type*} [Fintype U] [DecidableEq U]
    (rest : Ω → U → LaneRest K) (hfit : ∀ ω u, (rest ω u).Fits level) {S : Finset ℕ}
    (hS : S.card ≤ level.queries) (hSdom : ∀ a ∈ S, a < 2 ^ level.logDomain) {x : ℕ} (hx : x ∉ S)
    (hxdom : x < 2 ^ level.logDomain) (c : U → E) (s : Finset ((U → Fin level.seedLen → K) × Ω))
    (hs : ∀ ρ ∈ s, ∀ r : U → Fin level.seedLen → K,
      (∀ u, ∀ a ∈ S, (Prover.encode level (((rest ρ.2 u).lane (r u)).map ofK)).getD a 0 =
        (Prover.encode level (((rest ρ.2 u).lane (ρ.1 u)).map ofK)).getD a 0) →
        foldSeeds c r = foldSeeds c ρ.1 → (r, ρ.2) ∈ s)
    (v : U → E) :
    (s.filter fun ρ ↦
        ∀ u, (Prover.encode level (((rest ρ.2 u).lane (ρ.1 u)).map ofK)).getD x 0 = v u).card *
        2 ^ (64 * Fintype.card U) ≤ s.card * 2 ^ 192 := by
  set w : Ω → U → K := fun ω u ↦
    ((Prover.encode level (((rest ω u).lane (0 : Fin level.seedLen → K)).map ofK)).getD x 0).c0
  have hdom' : ∀ a ∈ insert x (S : Set ℕ), a < 2 ^ 64 := fun a ha ↦ by
    rcases ha with rfl | ha
    · exact lt_two_pow_64 hdom hxdom
    · exact lt_two_pow_64 hdom (hSdom a ha)
  have h := card_column_mul_le novel (fun j hj ↦ degree_novel (seedLen_lt level hlog hj))
    (S := S) (x := x) K.ofBits (fun _ ha _ hb he ↦ K.ofBits_injOn (hdom' _ ha) (hdom' _ hb) he)
    (Nat.lt_succ_of_le hS) hx c w s
    (fun ρ hρ r hr hfold ↦ hs ρ hρ r (fun u a ha ↦ by
      rw [encode_getD_lane_ofK level hlog (hfit _ u) (r u) (hSdom a ha),
        encode_getD_lane_ofK level hlog (hfit _ u) (ρ.1 u) (hSdom a ha), hr u a ha]) hfold)
    fun u ↦ (v u).c0
  simp only [K.card, E.card, ← pow_mul] at h
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun ρ hρ ↦ ?_)) h
  rw [Finset.mem_filter] at hρ ⊢
  refine ⟨hρ.1, fun u ↦ ?_⟩
  have hu := hρ.2 u
  rw [encode_getD_lane_ofK level hlog (hfit _ _) (ρ.1 u) hxdom] at hu
  rw [← hu]
  rfl

/-! ## Two leaves of a level -/

/-- **Two leaves of a level of `E`**: on a set `s` that holds every change of the seeds, the
columns at two distinct leaves are equal on at most a `|E|^-|U|` share of `s`. -/
theorem card_column_eq_mul_le_ext (level : Level) (hlog : level.logLaneLen ≤ 64)
    (hdom : level.logDomain ≤ 64) (hq : 1 ≤ level.queries) {U Ω : Type*} [Fintype U]
    [DecidableEq U] (rest : Ω → U → LaneRest E) (hfit : ∀ ω u, (rest ω u).Fits level) {x x' : ℕ}
    (hxx : x ≠ x') (hx : x < 2 ^ level.logDomain) (hx' : x' < 2 ^ level.logDomain)
    (s : Finset ((U → Fin level.seedLen → E) × Ω))
    (hs : ∀ ρ ∈ s, ∀ r : U → Fin level.seedLen → E, (r, ρ.2) ∈ s) :
    (s.filter fun ρ ↦ ∀ u, (Prover.encode level ((rest ρ.2 u).lane (ρ.1 u))).getD x 0 =
        (Prover.encode level ((rest ρ.2 u).lane (ρ.1 u))).getD x' 0).card *
        2 ^ (192 * Fintype.card U) ≤ s.card := by
  have h := card_column_eq_mul_le novelE (fun j hj ↦ degree_novelE (seedLen_lt level hlog hj))
    (show 2 ≤ level.queries + 1 by omega)
    (fun he ↦ ofBits_ne_ofBits (lt_two_pow_64 hdom hx) (lt_two_pow_64 hdom hx') hxx
      (ofK_injective he))
    (fun ω u ↦ (Prover.encode level ((rest ω u).lane (0 : Fin level.seedLen → E))).getD x 0)
    (fun ω u ↦ (Prover.encode level ((rest ω u).lane (0 : Fin level.seedLen → E))).getD x' 0)
    s hs
  rw [Finset.filter_congr fun ρ _ ↦ forall_congr' fun u ↦ by
    rw [encode_getD_lane level hlog (hfit _ _) (ρ.1 u) hx,
      encode_getD_lane level hlog (hfit _ _) (ρ.1 u) hx']]
  simp only [E.card] at h
  rwa [← pow_mul] at h

/-- **Two leaves of level `0`**: as `card_column_eq_mul_le_ext` for lanes of `K`, a
`2^-(64 |U|)` share. -/
theorem card_column_eq_mul_le_ofK (level : Level) (hlog : level.logLaneLen ≤ 64)
    (hdom : level.logDomain ≤ 64) (hq : 1 ≤ level.queries) {U Ω : Type*} [Fintype U]
    [DecidableEq U] (rest : Ω → U → LaneRest K) (hfit : ∀ ω u, (rest ω u).Fits level) {x x' : ℕ}
    (hxx : x ≠ x') (hx : x < 2 ^ level.logDomain) (hx' : x' < 2 ^ level.logDomain)
    (s : Finset ((U → Fin level.seedLen → K) × Ω))
    (hs : ∀ ρ ∈ s, ∀ r : U → Fin level.seedLen → K, (r, ρ.2) ∈ s) :
    (s.filter fun ρ ↦ ∀ u, (Prover.encode level (((rest ρ.2 u).lane (ρ.1 u)).map ofK)).getD x 0 =
        (Prover.encode level (((rest ρ.2 u).lane (ρ.1 u)).map ofK)).getD x' 0).card *
        2 ^ (64 * Fintype.card U) ≤ s.card := by
  have h := card_column_eq_mul_le novel (fun j hj ↦ degree_novel (seedLen_lt level hlog hj))
    (show 2 ≤ level.queries + 1 by omega)
    (ofBits_ne_ofBits (lt_two_pow_64 hdom hx) (lt_two_pow_64 hdom hx') hxx)
    (fun ω u ↦
      ((Prover.encode level (((rest ω u).lane (0 : Fin level.seedLen → K)).map ofK)).getD x 0).c0)
    (fun ω u ↦
      ((Prover.encode level (((rest ω u).lane (0 : Fin level.seedLen → K)).map ofK)).getD x' 0).c0)
    s hs
  rw [Finset.filter_congr fun ρ _ ↦ forall_congr' fun u ↦ by
    rw [encode_getD_lane_ofK level hlog (hfit _ _) (ρ.1 u) hx,
      encode_getD_lane_ofK level hlog (hfit _ _) (ρ.1 u) hx', ofK_injective.eq_iff]]
  simp only [K.card] at h
  rwa [← pow_mul] at h

end

end LeanPcs
