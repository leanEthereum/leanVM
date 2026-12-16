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
import Mathlib.LinearAlgebra.Lagrange

/-!
# The seeds of a lane

A lane's codeword is the evaluation at the domain points `K(x) = K.ofBits x` of the polynomial
whose novel-basis coefficients are the lane's cells in the coefficient order `[r | s | f | v]`
(`Prover.encode`). The seeds `r` are its first `ω + 1` coefficients, and `deg X_j = j`. ZOOK
Lemma 3.29 and Appendix B (Lemmas B.1, B.2) read:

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
  `|F|^-|U|` share of the seeds, as the seed of index `1` weighs `K(x) - K(x') ≠ 0`.

The counts are over a finite set `s` of randomness `(r, ω)`, the seeds `r` of every lane and the
rest `ω`, closed under the changes of seeds that the hypotheses allow: the uniform law on such a
set gives each event at most the stated share.

The proofs translate the seeds by an invisible direction (`card_filter_mul_card_le`): `y_u z`
on lane `u`, with `z` a seed vector that vanishes on the opened leaves and is `1` at the
unopened one, and `Σ_u c_u y_u = 0`.
-/

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Verifier Polynomial Finset

@[expose] public section

/-! ## A triangular basis -/

section Triangular

variable {F : Type*} [Field F]

/-- `Σ_j r_j B_j(a)`: the value at `a` of the polynomial with the coefficients `r` in the basis
`B`. -/
def seedEval (B : ℕ → F[X]) {m : ℕ} (r : Fin m → F) (a : F) : F :=
  ∑ j, r j * (B j).eval a

/-- **A triangular basis spans**: if `deg B_j = j` for `j < m`, every polynomial of degree below
`m` is a combination of `B_0, ..., B_(m-1)`. -/
theorem exists_eq_sum_smul (B : ℕ → F[X]) {m : ℕ} (hB : ∀ j < m, (B j).degree = j) {p : F[X]}
    (hp : p.degree < m) : ∃ c : Fin m → F, p = ∑ j, c j • B j := by
  sorry

/-- **Interpolation in a triangular basis**: on at most `m` points, some coefficients give any
values. -/
theorem exists_seedEval_eq (B : ℕ → F[X]) {m : ℕ} (hB : ∀ j < m, (B j).degree = j)
    {S : Finset F} (hS : S.card ≤ m) (t : F → F) : ∃ r : Fin m → F, ∀ a ∈ S, seedEval B r a = t a := by
  sorry

/-- **A separating seed**: coefficients that vanish on fewer than `m` points and are `1` at another
point. -/
theorem exists_seedEval_separator (B : ℕ → F[X]) {m : ℕ} (hB : ∀ j < m, (B j).degree = j)
    {S : Finset F} (hS : S.card < m) {x : F} (hx : x ∉ S) :
    ∃ z : Fin m → F, (∀ a ∈ S, seedEval B z a = 0) ∧ seedEval B z x = 1 := by
  sorry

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
  sorry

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
  sorry

end Counting

/-! ## The coset lemma and two leaves, in a triangular basis -/

section Coset

variable {F G U Ω : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing G] [Algebra F G]
  [Fintype G] [Fintype U] [DecidableEq U]

/-- **The coset lemma** (ZOOK Lemma B.1). Lanes `u ∈ U` have the seeds `r_u` (`m` coefficients
in the triangular basis `B`) and take `Σ_j r_(u,j) B_j(a) + w_u(ω)` at a point `a`. On a set `s`
that holds every change of the seeds keeping the values on the points `S`, `|S| < m`, and the
folded seed `Σ_u c_u r_u`, the column at a point `x ∉ S` takes each value `v` on at most a
`|G| / |F|^|U|` share of `s`. -/
theorem card_column_mul_le (B : ℕ → F[X]) {m : ℕ} (hB : ∀ j < m, (B j).degree = j)
    {S : Finset F} (hS : S.card < m) {x : F} (hx : x ∉ S) (c : U → G) (w : Ω → U → F)
    (s : Finset ((U → Fin m → F) × Ω))
    (hs : ∀ ρ ∈ s, ∀ r : U → Fin m → F,
      (∀ u, ∀ a ∈ S, seedEval B (r u) a = seedEval B (ρ.1 u) a) →
        foldSeeds c r = foldSeeds c ρ.1 → (r, ρ.2) ∈ s)
    (v : U → F) :
    (s.filter fun ρ ↦ ∀ u, seedEval B (ρ.1 u) x + w ρ.2 u = v u).card *
        Fintype.card F ^ Fintype.card U ≤ s.card * Fintype.card G := by
  sorry

/-- **Two points** (ZOOK Appendix B, distinct leaves): on a set `s` that holds every change of
the seeds, with `m ≥ 2` seeds a lane, the columns at two distinct points are equal on at most a
`1 / |F|^|U|` share of `s`. -/
theorem card_column_eq_mul_le (B : ℕ → F[X]) {m : ℕ} (hB : ∀ j < m, (B j).degree = j)
    (hm : 2 ≤ m) {x x' : F} (hxx : x ≠ x') (w w' : Ω → U → F)
    (s : Finset ((U → Fin m → F) × Ω)) (hs : ∀ ρ ∈ s, ∀ r : U → Fin m → F, (r, ρ.2) ∈ s) :
    (s.filter fun ρ ↦ ∀ u, seedEval B (ρ.1 u) x + w ρ.2 u = seedEval B (ρ.1 u) x' + w' ρ.2 u).card *
        Fintype.card F ^ Fintype.card U ≤ s.card := by
  sorry

end Coset

/-! ## The novel basis and the domain -/

/-- `deg X_j = j` for `j < 2^64`. -/
theorem degree_novel {j : ℕ} (hj : j < 2 ^ 64) : (novel j).degree = j := by
  sorry

/-- `deg X_j = j` over `E`, for `j < 2^64`. -/
theorem degree_novelE {j : ℕ} (hj : j < 2 ^ 64) : (novelE j).degree = j := by
  sorry

/-- Distinct leaves below `2^64` have distinct domain points. -/
theorem ofBits_ne_ofBits {x x' : ℕ} (hx : x < 2 ^ 64) (hx' : x' < 2 ^ 64) (h : x ≠ x') :
    K.ofBits x ≠ K.ofBits x' := by
  sorry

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

/-- **The seeds enter a lane's codeword linearly**: at leaf `x`, the codeword is
`Σ_j r_j X_j(K(x))` plus the codeword of the lane with zero seeds. -/
theorem encode_getD_lane (level : Level) (hlog : level.logLaneLen ≤ 64) {rest : LaneRest E}
    (hfit : rest.Fits level) (r : Fin level.seedLen → E) {x : ℕ} (hx : x < 2 ^ level.logDomain) :
    (Prover.encode level (rest.lane r)).getD x 0 =
      seedEval novelE r (ofK (K.ofBits x)) + (Prover.encode level (rest.lane (0 : Fin level.seedLen → E))).getD x 0 := by
  sorry

/-- **A lane of `K` has its codeword in `K`**, and its seeds enter it linearly. -/
theorem encode_getD_lane_ofK (level : Level) (hlog : level.logLaneLen ≤ 64) {rest : LaneRest K}
    (hfit : rest.Fits level) (r : Fin level.seedLen → K) {x : ℕ} (hx : x < 2 ^ level.logDomain) :
    (Prover.encode level ((rest.lane r).map ofK)).getD x 0 =
      ofK (seedEval novel r (K.ofBits x) + ((Prover.encode level ((rest.lane (0 : Fin level.seedLen → K)).map ofK)).getD x 0).c0) := by
  sorry

/-! ## Interpolation on the opened leaves -/

/-- **Interpolation** (ZOOK Lemma 3.29): on at most `ω + 1` leaves of a level, some seeds give
a lane any values, whatever its other cells. -/
theorem exists_seeds_encode_eq (level : Level) (hlog : level.logLaneLen ≤ 64)
    (hdom : level.logDomain ≤ 64) {rest : LaneRest E} (hfit : rest.Fits level) {S : Finset ℕ}
    (hS : S.card ≤ level.seedLen) (hSdom : ∀ a ∈ S, a < 2 ^ level.logDomain) (t : ℕ → E) :
    ∃ r : Fin level.seedLen → E, ∀ a ∈ S, (Prover.encode level (rest.lane r)).getD a 0 = t a := by
  sorry

/-- **Interpolation in `K`**, for the lanes of level `0`: values in `K` need seeds in `K` only. -/
theorem exists_seeds_encode_eq_ofK (level : Level) (hlog : level.logLaneLen ≤ 64)
    (hdom : level.logDomain ≤ 64) {rest : LaneRest K} (hfit : rest.Fits level) {S : Finset ℕ}
    (hS : S.card ≤ level.seedLen) (hSdom : ∀ a ∈ S, a < 2 ^ level.logDomain) (t : ℕ → K) :
    ∃ r : Fin level.seedLen → K,
      ∀ a ∈ S, (Prover.encode level ((rest.lane r).map ofK)).getD a 0 = ofK (t a) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end

end LeanPcs
