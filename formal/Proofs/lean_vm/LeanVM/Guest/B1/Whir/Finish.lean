/-
  LeanVM.Guest.B1.Whir.Finish

  The body after the closing rounds: the final polynomial at the tail challenges, the point, the basis
  rows, the residual sums, the out-of-domain weights and the returns, against the Spec's
  terminal.
-/

module

public import LeanVM.Guest.B1.Whir.Residuals
public import LeanVM.Guest.B1.Whir.Bases
public import LeanVM.Guest.B1.Whir.Level
public import LeanVM.Guest.B1.Opening.NovelEval
import LeanVM.Protocol.Whir.SubspaceAt
public import LeanVM.Guest.B1.Whir.Point
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.SimpleRing.Basic

/-!
## The Spec's glued weights at the terminal point against the guest's residual sums, scales and  out-of-domain weights.
-/

/-!
# The glued weights, algebraically

* `inducedWeight_sum`: `inducedWeight` with the weights `powers λ Q` is
  `Σ_k λ^k Π_t (1 + p_t·(1 + Ŵ_t(x_k)))`;
* `what_factor`: `1 + Ŵ_t(x)` is `1 + W_t(x)·inv_t`, the guest's chain times the vanishing
  inverse;
* `level_inner`: a level's scale times its product chain is `λ³` times its induced weight;
* `glued_terms`: a level's three terms on plain numbers, `lvl_terms` its instance at a level's row;
* `eqEval_prod`: an out-of-domain weight is `Π (1 + z_t + p_t)`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

theorem foldl_zip_mul {α β : Type} (f : α → β → E) :
    ∀ (a : List α) (b : List β) (w : E) (da : α) (db : β),
      (List.zip a b).foldl (fun prod (p : α × β) ↦ prod * f p.1 p.2) w =
        w * ∏ t ∈ Finset.range (min a.length b.length), f (a.getD t da) (b.getD t db)
  | [], _, w, _, _ => by simp
  | _ :: _, [], w, _, _ => by simp
  | x :: a, y :: b, w, da, db => by
    rw [List.zip_cons_cons, List.foldl_cons, foldl_zip_mul f a b _ da db, List.length_cons,
      List.length_cons, Nat.add_min_add_right, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem foldl_zip_sum {α β : Type} (g : α → β → E) :
    ∀ (a : List α) (b : List β) (w : E) (da : α) (db : β),
      (List.zip a b).foldl (fun tot (p : α × β) ↦ tot + g p.1 p.2) w =
        w + ∑ k ∈ Finset.range (min a.length b.length), g (a.getD k da) (b.getD k db)
  | [], _, w, _, _ => by simp
  | _ :: _, [], w, _, _ => by simp
  | x :: a, y :: b, w, da, db => by
    rw [List.zip_cons_cons, List.foldl_cons, foldl_zip_sum g a b _ da db, List.length_cons,
      List.length_cons, Nat.add_min_add_right, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem length_subspaceAt (mu : ℕ) (x : K) : (subspaceAt mu x).length = mu + 1 := by
  rw [LeanVM.Protocol.Whir.subspaceAt_eq]; simp

/-- **`inducedWeight` at the weights `powers λ Q`.** -/
theorem inducedWeight_sum (mu : ℕ) (qs : List ℕ) (lam : E) (x : List E) :
    inducedWeight mu qs (powers lam qs.length) x =
      ∑ k ∈ Finset.range qs.length, lam ^ k * ∏ t ∈ Finset.range (min x.length (mu + 1)),
        (1 + x.getD t 0 * ofK (1 + (subspaceAt mu (K.ofBits (qs.getD k 0))).getD t 0)) := by
  unfold inducedWeight
  have e := foldl_zip_sum (fun (w : E) (q : ℕ) ↦ (List.zip x (subspaceAt mu (K.ofBits q))).foldl
      (fun product (p : E × K) ↦ product * (1 + p.1 * ofK (1 + p.2))) w)
    (powers lam qs.length) qs 0 0 0
  rw [e, zero_add, powers, length_powersFrom, min_self]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [foldl_zip_mul (fun (a : E) (b : K) ↦ 1 + a * ofK (1 + b)) x _ _ 0 0, length_subspaceAt,
    getD_powersFrom _ _ _ _ (Finset.mem_range.mp hk), one_mul]

/-- **`1 + Ŵ_t(x)` is `1 + W_t(x)·inv_t`**, the guest's chain over the roots times the
vanishing inverse. -/
theorem what_factor {mu t : ℕ} (ht : t ≤ mu) (x : K) (vals : List E)
    (hv : ∀ i < mu, vals.getD i 0 = ofK ((subspaceRoots mu).getD i 0)) (inv : E)
    (hinv : inv = ofK ((subspaceRoots mu).getD t 0)⁻¹) :
    ofK (1 + (subspaceAt mu x).getD t 0) = 1 + residualChain vals (ofK x) t * inv := by
  rw [residualChain_vanishing x vals hv t ht, hinv, subspaceRoots_getD ht,
    LeanVM.Protocol.Whir.subspaceAt_eq,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
    Option.getD_some, LeanVM.Protocol.Whir.normVanishingAt, ofK_add, ofK_mul, ofK_one]

theorem getD_map_eOfNat (qs : List ℕ) (k : ℕ) (hk : k < qs.length) :
    (qs.map eOfNat).getD k 0 = ofK (K.ofBits (qs.getD k 0)) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getD_eq_getElem _ _ hk]
  rfl

/-- **A level's scale times its product chain** (`μ = 1/λ`) is its induced weight, times
`λ^Q`'s share already in the scale. -/
theorem level_inner {lam li : E} (hli : lam * li = 1) (qs : List ℕ) {mu vo : ℕ} (x : List E)
    (hx : x.length = mu)
    (hval : ∀ i < mu, (osVals vo mu).getD i 0 = ofK ((subspaceRoots mu).getD i 0))
    (hinv : ∀ t < mu, word (vanishInv (vo + t)) 0 = ofK ((subspaceRoots mu).getD t 0)⁻¹)
    (hne : ∀ t < mu, x.getD t 0 * word (vanishInv (vo + t)) 0 ≠ 0) :
    lam ^ qs.length * (∏ t ∈ Finset.range mu, (x.getD t 0 * word (vanishInv (vo + t)) 0)) *
        (qs.map eOfNat).foldl (fun a p ↦ (a + residualProd (osVals vo mu) p
          (fun t ↦ (1 + x.getD t 0) / (x.getD t 0 * word (vanishInv (vo + t)) 0)) mu) * li) 0 =
      inducedWeight mu qs (powers lam qs.length) x := by
  have h := chain_mul_pow hli (fun p ↦ residualProd (osVals vo mu) p
    (fun t ↦ (1 + x.getD t 0) / (x.getD t 0 * word (vanishInv (vo + t)) 0)) mu) (qs.map eOfNat) 0
  rw [List.length_map] at h
  rw [mul_comm (lam ^ _), mul_assoc, h, zero_add, Finset.mul_sum, inducedWeight_sum, hx,
    min_eq_left (by omega)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  have e1 : ∏ t ∈ Finset.range mu, (1 + x.getD t 0 *
      ofK (1 + (subspaceAt mu (K.ofBits (qs.getD k 0))).getD t 0)) =
      ∏ t ∈ Finset.range mu, (1 + x.getD t 0 * (1 + residualChain (osVals vo mu)
        (ofK (K.ofBits (qs.getD k 0))) t * word (vanishInv (vo + t)) 0)) :=
    Finset.prod_congr rfl fun t ht ↦ by
      rw [what_factor (by have := Finset.mem_range.mp ht; omega) _ _ hval _
        (hinv t (Finset.mem_range.mp ht))]
  rw [e1, residual_prod _ _ (fun t ↦ x.getD t 0) (fun t ↦ word (vanishInv (vo + t)) 0) mu hne,
    getD_map_eOfNat qs k hk']
  ring

/-- **`eqEval`, as a product.** -/
theorem eqEval_prod : ∀ (z x : List E),
    eqEval z x = ∏ t ∈ Finset.range (min z.length x.length), (1 + z.getD t 0 + x.getD t 0) := by
  have key : ∀ (z x : List E) (a : E),
      (List.zipWith (fun x z ↦ 1 + x + z) z x).foldl (· * ·) a =
        a * ∏ t ∈ Finset.range (min z.length x.length), (1 + z.getD t 0 + x.getD t 0) := by
    intro z
    induction z with
    | nil => intro x a; simp
    | cons b z ih =>
      intro x a
      rcases x with _ | ⟨y, x⟩
      · simp
      · rw [List.zipWith_cons_cons, List.foldl_cons, ih]
        simp only [List.length_cons, Nat.add_min_add_right, Finset.prod_range_succ',
          List.getD_cons_succ, List.getD_cons_zero]
        ring
  intro z x
  rw [eqEval, key, one_mul]

end
end LeanVM.Guest.B1.Whir

/-!
# The finish

`osFinish_sound`: from the levels' records in memory (`RecStored`), every `α` in
`fold_challenges`, the tail challenges at `tch`, the final polynomial at `final_msg` and the guest's
closing claim, the body after the closing rounds returns the Spec's terminal: the closing claim
plus the deficit times the closing challenges (the chains of values, `chain_range_mul_pow`), the
rotated point and one plus it, the glued weight (the product chains `level_inner` and the
out-of-domain weights `eqEval_prod`) and the final polynomial at the tail challenges
(`fold_final_msg`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-! ## Helpers -/

theorem readsAt_take {p : E} {xs ys : List E} (h1 : ReadsAt rd p xs) (h2 : ReadsAt rd p ys)
    (hl : xs.length ≤ ys.length) : xs = ys.take xs.length := by
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  rw [List.getElem_take]
  exact loadHolds_unique (h1 i hi) (h2 i (by omega))

theorem prod_getD_range (l : List E) : ∏ t ∈ Finset.range l.length, l.getD t 0 = l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.prod_range_succ', List.prod_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

theorem readsAt_padded {p : E} {P : List E} {n : ℕ} (f : E → E)
    (h : ∀ i < P.length + n, LoadHolds rd p i (f (P.getD i 0))) :
    ReadsAt rd p (P.map f ++ List.replicate n (f 0)) := by
  intro k hk
  simp only [List.length_append, List.length_map, List.length_replicate] at hk
  by_cases h1 : k < P.length
  · rw [List.getElem_append_left (by simpa using h1), List.getElem_map]
    have := h k hk
    rwa [List.getD_eq_getElem _ _ h1] at this
  · rw [List.getElem_append_right (by simpa using h1), List.getElem_replicate]
    have := h k hk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at this

theorem ofK_ne_zero {a : K} (h : a ≠ 0) : ofK a ≠ 0 := by
  intro h0
  exact h ((algebraMap K E).injective (by rw [map_zero]; exact h0))

/-! ## A non-final level's terms -/

/-- A non-final level's static facts the finish reads. -/
structure LvFin (c : OsCfg) (lv lv' : OsLv) : Prop where
  pre : lv.prefixLen + c.yrLog = lv.logCols
  rfo : lv.resFoldOff = lv.foldsOff + lv.folds
  le : lv.foldsOff + lv.folds ≤ c.nFolds
  cols : c.nFolds - (lv.foldsOff + lv.folds) + c.yrLog = lv.logCols
  next : lv'.foldsOff = lv.foldsOff + lv.folds
  ml1 : 1 ≤ lv.logCols
  mu64 : lv.logCols < 64
  posOff : lv.posOff < u128Bound
  qu : lv.queries < u128Bound
  van : lv.vanish = lv.logCols * (lv.logCols + 1) / 2
  val : ∀ t ≤ lv.logCols, K.ofBits (vanishVal (lv.vanish + t)) = (subspaceRoots lv.logCols).getD t 0
  inv : ∀ t ≤ lv.logCols,
    K.ofBits (vanishInv (lv.vanish + t)) = ((subspaceRoots lv.logCols).getD t 0)⁻¹

/-- The terminal point from a level's folds on: `(G ++ T).drop F`. -/
abbrev ptFrom (G T : List E) (F : ℕ) : List E := (G ++ T).drop F

/-- A level's basis row. -/
def dOf (lv : OsLv) (X : ℕ → E) (t : ℕ) : E := (1 + X t) / (X t * invW lv t)

theorem osVals_ofK {vo mu : ℕ} (hF : ∀ t ≤ mu,
    K.ofBits (vanishVal (vo + t)) = (subspaceRoots mu).getD t 0) :
    ∀ i < mu, (osVals vo mu).getD i 0 = ofK ((subspaceRoots mu).getD i 0) := by
  intro i hi
  rw [osVals_getD hi, word_eOfNat, eOfNat, hF i (by omega)]

theorem invW_ofK {vo mu : ℕ} (hF : ∀ t ≤ mu,
    K.ofBits (vanishInv (vo + t)) = ((subspaceRoots mu).getD t 0)⁻¹) :
    ∀ t < mu, word (vanishInv (vo + t)) 0 = ofK ((subspaceRoots mu).getD t 0)⁻¹ := by
  intro t ht
  rw [word_eOfNat, eOfNat, hF t (by omega)]

theorem invW_ne {vo mu : ℕ} (hmu : mu < 64) (hF : ∀ t ≤ mu,
    K.ofBits (vanishInv (vo + t)) = ((subspaceRoots mu).getD t 0)⁻¹) :
    ∀ t < mu, word (vanishInv (vo + t)) 0 ≠ 0 := by
  intro t ht
  rw [invW_ofK hF t ht]
  refine ofK_ne_zero (inv_ne_zero ?_)
  rw [subspaceRoots_getD (by omega)]
  exact LeanVM.Protocol.Whir.vanishingAt_basisVec_ne_zero (by omega)

theorem range_map_pos (qs : List ℕ) :
    (List.range qs.length).map (fun k ↦ eOfNat (qs.getD k 0)) = qs.map eOfNat := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

/-- **A slow level's sum**: `level_residual_slow`'s unfactored sum is `λ²` times the induced
weight. -/
theorem slow_inner {lam : E} (qs : List ℕ) {mu vo Q : ℕ} (hQ : qs.length = Q) (x : List E)
    (hx : x.length = mu)
    (hval : ∀ i < mu, (osVals vo mu).getD i 0 = ofK ((subspaceRoots mu).getD i 0))
    (hinv : ∀ t < mu, word (vanishInv (vo + t)) 0 = ofK ((subspaceRoots mu).getD t 0)⁻¹) :
    lam ^ 2 * ∑ k ∈ Finset.range Q, lam ^ k * slowQuery (osVals vo mu)
        (fun t ↦ word (vanishInv (vo + t)) 0) (fun t ↦ x.getD t 0) mu (eOfNat (qs.getD k 0)) =
      lam * lam * inducedWeight mu qs (powers lam qs.length) x := by
  rw [inducedWeight_sum, hx, min_eq_left (by omega), ← hQ, pow_two]
  refine congrArg (lam * lam * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  refine congrArg (lam ^ k * ·) (Finset.prod_congr rfl fun t ht ↦ ?_)
  rw [what_factor (by have := Finset.mem_range.mp ht; omega) _ _ hval _
    (hinv t (Finset.mem_range.mp ht))]
  have e : eOfNat (qs.getD k 0) = ofK (K.ofBits (qs.getD k 0)) := rfl
  rw [e]
  ring

/-- A level's `d` at coordinate `t`, the vanishing inverses from `vo`: `dZv` at the zero flag of the
product of its `n` coordinates `X` (`dZ`, on plain numbers). -/
def dZN (vo n : ℕ) (X : ℕ → E) (t : ℕ) : E :=
  dZv (X t) (word (vanishInv (vo + t)) 0) (zeroOf (∏ s ∈ Finset.range n, X s))

/-- The chains over the `Q` queries of a level of `mu` columns, the vanishing values from `vo`
(`resAll`, on plain numbers): `MeaningLevelResidual`'s two returns, at `vo = lrVo mu`. -/
def resAllN (Q mu vo : ℕ) (D : ℕ → E) (Pos Fold : ℕ → E) (li : E) : E × E :=
  resFold (fun x ↦ residualProd (osVals vo mu) x D mu) li (0, 0)
    ((List.range Q).map fun k ↦ (Pos k, Fold k))

theorem resAll_eq (lv : OsLv) (D Pos Fold : ℕ → E) (li : E) :
    resAll lv D Pos Fold li = resAllN lv.queries lv.logCols lv.vanish D Pos Fold li := rfl

theorem dZ_eq (lv : OsLv) (n : ℕ) (X : ℕ → E) : dZ lv n X = dZN lv.vanish n X := rfl

/-- **A level's three terms, on plain numbers**: for a level of `mu` columns whose vanishing tables
start at `vo`, its `Q` queries `qs` with their rows' folds `folds`, its out-of-domain point `z0`,
its challenge `lam` with `li` its inverse where it is not zero, and the `mu` coordinates `x` of the
closing point after its folds. The scale `λ²·λ^Q·Π_t (x_t·inv_t)` times the product chain plus the
slow sum is `λ²` times its induced weight; `λ²·λ^Q` times the coordinates' product times the chain
of folds is `λ²` times the batch `Σ_k λ^k fold_k` times the coordinates' product; and the
out-of-domain weight is `λ·eqEval`. Where the coordinates' product is zero the scale is, and the
slow sum is the weight; where `λ` is zero every term is. -/
theorem glued_terms {Q mu vo : ℕ} (hmu : mu < 64)
    (hval : ∀ t ≤ mu, K.ofBits (vanishVal (vo + t)) = (subspaceRoots mu).getD t 0)
    (hinv : ∀ t ≤ mu, K.ofBits (vanishInv (vo + t)) = ((subspaceRoots mu).getD t 0)⁻¹)
    {lam li : E} (hli : lam ≠ 0 → lam * li = 1) {qs : List ℕ} (hql : qs.length = Q)
    (folds : List E) {z0 x : List E} (hz0 : z0.length = mu) (hx : x.length = mu) :
    lam ^ 2 * lam ^ Q * (∏ t ∈ Finset.range mu, (x.getD t 0 * word (vanishInv (vo + t)) 0)) *
        (resAllN Q mu vo (dZN vo mu fun t ↦ x.getD t 0) (fun k ↦ eOfNat (qs.getD k 0))
          (fun k ↦ folds.getD k 0) li).1 +
      slowVal Q mu vo (fun k ↦ eOfNat (qs.getD k 0)) (fun t ↦ x.getD t 0) lam
        (zeroOf (∏ t ∈ Finset.range mu, x.getD t 0)) =
      lam * lam * inducedWeight mu qs (powers lam qs.length) x ∧
    lam ^ 2 * lam ^ Q * (∏ t ∈ Finset.range mu, x.getD t 0) *
        (resAllN Q mu vo (dZN vo mu fun t ↦ x.getD t 0) (fun k ↦ eOfNat (qs.getD k 0))
          (fun k ↦ folds.getD k 0) li).2 =
      lam ^ 2 * (∑ k ∈ Finset.range Q, lam ^ k * folds.getD k 0) * x.prod ∧
    lam * ∏ t ∈ Finset.range mu, (1 + z0.getD t 0 + x.getD t 0) = lam * eqEval z0 x := by
  have hpos : (List.range Q).map (fun k ↦ eOfNat (qs.getD k 0)) = qs.map eOfNat := by
    rw [← hql]; exact range_map_pos qs
  refine ⟨?_, ?_, ?_⟩
  · by_cases hP0 : ∏ t ∈ Finset.range mu, x.getD t 0 = 0
    · -- a zero challenge: the scale is zero, the slow sum the weight
      have hs0 : ∏ t ∈ Finset.range mu, (x.getD t 0 * word (vanishInv (vo + t)) 0) = 0 := by
        rw [Finset.prod_mul_distrib, hP0, zero_mul]
      rw [hs0, mul_zero, zero_mul, zero_add, slowVal, zeroOf_eq_one hP0]
      simp only [one_ne_zero, ↓reduceIte]
      exact slow_inner qs hql x hx (osVals_ofK hval) (invW_ofK hinv)
    · rw [slowVal, zeroOf_eq_zero hP0]
      simp only [↓reduceIte, add_zero]
      by_cases hl0 : lam = 0
      · simp [hl0]
      have hne : ∀ t < mu, x.getD t 0 * word (vanishInv (vo + t)) 0 ≠ 0 :=
        fun t ht ↦ mul_ne_zero (prod_ne_factor hP0 ht) (invW_ne hmu hinv t ht)
      have hd : dZN vo mu (fun t ↦ x.getD t 0) =
          fun t ↦ (1 + x.getD t 0) / (x.getD t 0 * word (vanishInv (vo + t)) 0) := by
        funext t
        simp only [dZN, dZv, zeroOf_eq_zero hP0, add_zero, mul_one]
      rw [hd, resAllN, resFold_fst, List.map_map,
        show (Prod.fst ∘ fun k ↦ (eOfNat (qs.getD k 0), folds.getD k 0)) =
          fun k ↦ eOfNat (qs.getD k 0) from rfl, hpos,
        ← level_inner (hli hl0) qs x hx (osVals_ofK hval) (invW_ofK hinv) hne, hql]
      ring
  · by_cases hl0 : lam = 0
    · simp [hl0]
    have hp : ∏ t ∈ Finset.range mu, x.getD t 0 = x.prod := by rw [← hx]; exact prod_getD_range x
    have e : lam ^ Q * (resAllN Q mu vo (dZN vo mu fun t ↦ x.getD t 0)
        (fun k ↦ eOfNat (qs.getD k 0)) (fun k ↦ folds.getD k 0) li).2 =
        ∑ k ∈ Finset.range Q, lam ^ k * folds.getD k 0 := by
      rw [resAllN, resFold_snd, List.map_map]
      exact chain_range_mul_pow (hli hl0) (fun k ↦ folds.getD k 0) Q
    rw [hp]
    linear_combination (lam ^ 2 * x.prod) * e
  · rw [eqEval_prod, hz0, hx, min_self]

/-- **A level's three terms**: the scale times the product chain plus the slow sum is `λ³` times
its induced weight, the batching scalar times the product after times the chain of values is
`λ²·recH` times the challenges after the level, and the out-of-domain weights are `λ·eqEval`,
`λ²·eqEval` (`glued_terms` at the level's row).
Where the coordinates' product is zero the scale is, and the slow sum is the weight; where `λ` is
zero every term is. -/
theorem lvl_terms {c : OsCfg} {lv lv' : OsLv} (hF : LvFin c lv lv') {r : OsRec} {G T : List E}
    (hG : G.length = c.nFolds) (hT : T.length = c.yrLog) (hrF : r.F = lv.foldsOff + lv.folds)
    (hrmu : r.mu = lv.logCols) (hql : r.qs.length = lv.queries)
    (hz0 : r.z0.length = lv.logCols)
    {li : E} (hli : r.lam ≠ 0 → r.lam * li = 1) :
    r.lam ^ 2 * r.lam ^ lv.queries *
        (∏ t ∈ Finset.range lv.logCols, ((ptFrom G T r.F).getD t 0 * invW lv t)) *
        (resAll lv (dZ lv lv.logCols fun t ↦ (ptFrom G T r.F).getD t 0) (fun k ↦ eOfNat (r.qs.getD k 0))
          (fun k ↦ r.folds.getD k 0) li).1 +
      slowVal lv.queries lv.logCols lv.vanish (fun k ↦ eOfNat (r.qs.getD k 0))
        (fun t ↦ (ptFrom G T r.F).getD t 0) r.lam
        (zeroOf (∏ t ∈ Finset.range lv.logCols, (ptFrom G T r.F).getD t 0)) =
      r.lam * r.lam * inducedWeight r.mu r.qs (powers r.lam r.qs.length) (ptFrom G T r.F) ∧
    r.lam ^ 2 * r.lam ^ lv.queries * (∏ t ∈ Finset.range lv.logCols, (ptFrom G T r.F).getD t 0) *
        (resAll lv (dZ lv lv.logCols fun t ↦ (ptFrom G T r.F).getD t 0) (fun k ↦ eOfNat (r.qs.getD k 0))
          (fun k ↦ r.folds.getD k 0) li).2 =
      T.prod * (r.lam ^ 2 * recH r * (G.drop r.F).prod) ∧
    r.lam * ∏ t ∈ Finset.range lv.logCols, (1 + r.z0.getD t 0 + (ptFrom G T r.F).getD t 0) =
      r.lam * eqEval r.z0 (ptFrom G T r.F) := by
  have hPl : (ptFrom G T r.F).length = lv.logCols := by
    simp only [ptFrom, List.length_drop, List.length_append, hG, hT, hrF]
    have := hF.cols; have := hF.le; omega
  have hp : (ptFrom G T r.F).prod = (G.drop r.F).prod * T.prod := by
    rw [ptFrom, List.drop_append_of_le_length (by rw [hG, hrF]; exact hF.le), List.prod_append]
  obtain ⟨h1, h2, h3⟩ := glued_terms hF.mu64 hF.val hF.inv hli hql r.folds hz0 hPl
  rw [hrmu, resAll_eq, dZ_eq]
  refine ⟨h1, h2.trans ?_, h3⟩
  rw [hp, recH, hql]
  ring

/-! ## The point -/

/-- The rotated point `(G ++ T).drop lane ++ (G ++ T).take lane`. -/
abbrev rotPt (G T : List E) (lane : ℕ) : List E := (G ++ T).drop lane ++ (G ++ T).take lane

/-- **The point's sources**: entry `i` of the rotated point is the fold or tail challenge
`osPtSrc` names, zero past it. -/
theorem ptSrc_ok {c : OsCfg} {tch : ℕ} {G T : List E} (hG : G.length = c.nFolds)
    (hT : T.length = c.yrLog) (hl : (c.levels.headD default).folds ≤ c.nFolds)
    (hfch : ∀ j (h : j < G.length), LoadHolds rd (σ (.n (osFch c))) j G[j])
    (htch : ReadsAt rd (σ (.n tch)) T) (i : ℕ) :
    PtSrcOk rd σ (osPtSrc c tch i)
      ((rotPt G T (c.levels.headD default).folds).getD i 0) := by
  set lane := (c.levels.headD default).folds with hlane
  have hlen : (G ++ T).length = c.nFolds + c.yrLog := by simp [hG, hT]
  unfold osPtSrc
  simp only [← hlane]
  by_cases h1 : i < c.nFolds - lane
  · simp only [h1, ↓reduceIte, PtSrcOk]
    rw [List.getD_eq_getElem _ _ (by simp [hG, hT]; omega), List.getElem_append_left (by simp [hG, hT]; omega),
      List.getElem_drop, List.getElem_append_left (by omega)]
    exact hfch _ (by omega)
  · by_cases h2 : i < c.nFolds - lane + c.yrLog
    · simp only [h1, h2, ↓reduceIte, PtSrcOk]
      rw [List.getD_eq_getElem _ _ (by simp [hG, hT]; omega), List.getElem_append_left (by simp [hG, hT]; omega),
        List.getElem_drop, List.getElem_append_right (by omega)]
      have := htch (i - (c.nFolds - lane)) (by omega)
      convert this using 2
      omega
    · by_cases h3 : i < c.nFolds + c.yrLog
      · simp only [h1, h2, h3, ↓reduceIte, PtSrcOk]
        rw [List.getD_eq_getElem _ _ (by simp [hG, hT]; omega), List.getElem_append_right (by simp [hG, hT]; omega),
          List.getElem_take, List.getElem_append_left (by simp [hG, hT]; omega)]
        have := hfch (i - (c.nFolds - lane) - c.yrLog) (by omega)
        convert this using 2
        simp [hG, hT]; omega
      · simp only [h1, h2, h3, ↓reduceIte, PtSrcOk]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hG, hT]; omega),
          Option.getD_none]

end
end LeanVM.Guest.B1.Whir
