/-
  Snark.Piop.GkrComplete

  Completeness of the grand-product GKR over `n` trees: the honest prover's roots-to-leaves walk
  (the round polynomials of every layer's equality-mode sumcheck and the trees' children), against
  which the verifier program returns the leaves' extensions at its point.
-/

module

public import Snark.Piop.GkrSound
public import Snark.Gadgets.SumcheckComplete
public import Iop.Verifier.Tables
public import Iop.Interface.ClaimReduction.Basic
import Iop.ToMathlib.Finset
import Iop.ToMathlib.List
import Snark.Gadgets.LayoutArith

/-!
# Completeness of the grand-product GKR

A tree over the leaves `L` of `2^D` entries has, `k` levels above the leaves, the layer
`up k L`: adjacent pairs multiplied `k` times (`mulPairs`). Entry `i` of `up k L` is the product
of the `2^k` leaves `j + 2^k·i` (`getD_up`): the node's index is the leaves' high bits. Its root
`up D L` is `[L.prod]`.

A step of `step` levels over the trees `C t = up k (L t)` starts at a state whose values are the
layers' extensions at the point `p` (`GkrInv`). The claim is
`Σ_t λ^t · C̃ₜ⁽ˢᵗᵉᵖ⁾(p) = Σ_b eq(p, b) · F(b)`, `F(z) = Σ_t λ^t Π_j C̃_t(j, z)` (`stepF`), a
product of `2^step` multilinear factors per tree. The honest sumcheck (`hSumcheck`, equality mode
on `p`) takes the running claim `Σ_b eq(p_{≥k}, b) F(x, b)` (`stepClaim`), a polynomial of degree
`2^step` in each challenge; the children it sends are `C̃_t(j, x)` for every `j` (`child`), whose
products close the step; the new values are the children's extensions at the fresh `y`, which are
`C̃_t(y, x)` (`multilinearEval_child`), at the point `y ++ x`.

* `follows_gkrStep`, `follows_gkrLayers`: the honest prover follows a step and the walk; no
  `require` fails.
* `gkrReduction_complete`: the claim reduction `gkrReduction W n μ` is complete from `GkrIn` to
  the output relation `GkrOut` with the point of `μ` coordinates and `n` values.
-/

namespace Snark.Piop

open Iop Snark.EndToEnd.Complete
open Iop.Prover (Script)
open LeanVM.Parameters LeanVM.Protocol.Compile Iop
open Finset CompPoly CMlPolynomialEval
open Iop.Prover (Commits Follows interact_of_follows)

@[expose] public section

/-! ## Cube points and extensions -/

/-- The equality weight of two cube points is the indicator of their equality. (Under the
namespace leanVM's stack readings cite it by.) -/
theorem _root_.LeanVM.Protocol.EndToEnd.Complete.eqEval_boolPoint_boolPoint :
    ∀ (m i j : ℕ), i < 2 ^ m → j < 2 ^ m →
    eqEval (boolPoint m i) (boolPoint m j) = if i = j then 1 else 0
  | 0, i, j, hi, hj => by
    obtain rfl : i = 0 := by simpa using hi
    obtain rfl : j = 0 := by simpa using hj
    simp
  | m + 1, i, j, hi, hj => by
    rw [pow_succ] at hi hj
    rw [boolPoint_succ, boolPoint_succ, eqEval_cons,
      LeanVM.Protocol.EndToEnd.Complete.eqEval_boolPoint_boolPoint m (i / 2) (j / 2) (by omega)
        (by omega)]
    by_cases hij : i = j
    · subst hij
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
        simp [h, Nat.testBit_zero, CharTwo.add_self_eq_zero]
    · by_cases hh : i / 2 = j / 2
      · have hb : i % 2 ≠ j % 2 := fun hb ↦ hij (by omega)
        simp only [hh, ↓reduceIte, mul_one, hij, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one i with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;>
          simp_all [CharTwo.add_self_eq_zero]
      · simp [hh, hij]

/-- The extension of a table at a cube point is the table's entry. -/
theorem multilinearEval_boolPoint {m : ℕ} {t : List E} (ht : t.length = 2 ^ m) {l : ℕ}
    (hl : l < 2 ^ m) : multilinearEval t (boolPoint m l) = t.getD l 0 := by
  rw [multilinearEval_eq_sum m t _ ht (length_boolPoint m l)]
  rw [sum_congr rfl fun i hi ↦ by
    rw [LeanVM.Protocol.EndToEnd.Complete.eqEval_boolPoint_boolPoint m i l (mem_range.mp hi) hl]]
  simp [mem_range.mpr hl]

/-- **Partial evaluation by blocks.** Fixing the first `a` coordinates at `y`: the extension at
`y ++ x` is the extensions at the cube points `j ++ x`, weighted by `eq(j, y)`. -/
theorem multilinearEval_append {a d : ℕ} {t : List E} (ht : t.length = 2 ^ (a + d)) {y x : List E}
    (hy : y.length = a) (hx : x.length = d) :
    multilinearEval t (y ++ x) =
      ∑ j ∈ range (2 ^ a), multilinearEval t (boolPoint a j ++ x) * eqEval (boolPoint a j) y := by
  have hfold : ∀ r : List E, r.length = a →
      multilinearEval t (r ++ x) = multilinearEval (foldAll t r) x := fun r _ ↦ by
    rw [multilinearEval_eq_foldAll, multilinearEval_eq_foldAll, foldAll_append]
  have hlen : ∀ r : List E, r.length = a → (foldAll t r).length = 2 ^ d := fun r hr ↦
    length_foldAll r t d (by rw [hr, ht])
  have hentry : ∀ r : List E, r.length = a → ∀ i ∈ range (2 ^ d),
      (foldAll t r).getD i 0 =
        ∑ j ∈ range (2 ^ a), eqEval (boolPoint a j) r * t.getD (j + 2 ^ a * i) 0 :=
    fun r hr i hi ↦ by
      rw [getD_foldAll r t d i (by rw [hr, ht]) (mem_range.mp hi), hr]
  rw [hfold y hy, multilinearEval_eq_sum d _ x (hlen y hy) hx,
    sum_congr rfl fun i hi ↦ by rw [hentry y hy i hi]]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [hfold _ (length_boolPoint a j),
    multilinearEval_eq_sum d _ x (hlen _ (length_boolPoint a j)) hx, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hentry _ (length_boolPoint a j) i hi]
  rw [sum_congr rfl fun j' hj' ↦ by
    rw [LeanVM.Protocol.EndToEnd.Complete.eqEval_boolPoint_boolPoint a j' j (mem_range.mp hj')
      (mem_range.mp hj)]]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', hj, ↓reduceIte]
  rw [eqEval_comm]
  ring

/-! ## Polynomial dependence on one coordinate -/

/-- The equality weight is affine in any one coordinate of its second point. -/
theorem polyLE_eqEval : ∀ (u a v : List E), PolyLE 1 fun X ↦ eqEval a (u ++ X :: v)
  | [], [], v => (PolyLE.const 1 1).congr fun X ↦ by simp
  | [], a₀ :: a, v =>
    ((PolyLE.affine (1 + a₀) 1).mul (PolyLE.const 0 (eqEval a v))).congr fun X ↦ by
      rw [List.nil_append, eqEval_cons]; ring
  | _ :: _, [], v => (PolyLE.const 1 1).congr fun X ↦ by simp
  | u₀ :: u, a₀ :: a, v =>
    ((polyLE_eqEval u a v).const_mul (1 + a₀ + u₀)).congr fun X ↦ by
      rw [List.cons_append, eqEval_cons]

/-- A table's extension is affine in any one coordinate. -/
theorem polyLE_multilinearEval {t : List E} (u v : List E)
    (ht : t.length = 2 ^ (u.length + 1 + v.length)) :
    PolyLE 1 fun X ↦ multilinearEval t (u ++ X :: v) := by
  refine (PolyLE.sum (range (2 ^ (u.length + 1 + v.length))) fun i _ ↦
    (polyLE_eqEval u (boolPoint (u.length + 1 + v.length) i) v).const_mul
      (t.getD i 0)).congr fun X ↦ ?_
  rw [multilinearEval_eq_sum _ t _ ht (by simp; omega)]

/-- A product of polynomial functions, along a list. -/
theorem polyLE_listProd {ι : Type} {d : ℕ} (F : ι → E → E) :
    ∀ l : List ι, (∀ i ∈ l, PolyLE d (F i)) → PolyLE (l.length * d) fun x ↦ (l.map (F · x)).prod
  | [], _ => (PolyLE.const _ 1).congr fun x ↦ by simp
  | i :: l, h =>
    ((PolyLE.mul (h i (by simp)) (polyLE_listProd F l fun j hj ↦ h j (by simp [hj]))).mono
      (by rw [List.length_cons]; nlinarith)).congr fun x ↦ by simp

/-- Horner on `n` values is their sum against the powers. -/
theorem polyEval_ofFn {n : ℕ} (f : Fin n → E) (c : E) :
    polyEval (List.ofFn f) c = ∑ t : Fin n, f t * c ^ (t : ℕ) := by
  rw [polyEval_eq_sum, List.length_ofFn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [List.getD_eq_getElem?_getD]

/-! ## The trees -/

/-- Adjacent pairs multiplied: one level up a product tree. -/
def mulPairs : List E → List E
  | a :: b :: t => a * b :: mulPairs t
  | _ => []

/-- The layer `k` levels above the leaves `L`. -/
def up (k : ℕ) (L : List E) : List E := mulPairs^[k] L

theorem length_mulPairs : ∀ t : List E, (mulPairs t).length = t.length / 2
  | [] => rfl
  | [_] => by simp [mulPairs]
  | a :: b :: t => by
    simp only [mulPairs, List.length_cons, length_mulPairs t]
    omega

theorem getD_mulPairs : ∀ (t : List E) (j : ℕ), 2 * j + 1 < t.length →
    (mulPairs t).getD j 0 = t.getD (2 * j) 0 * t.getD (2 * j + 1) 0
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: t, 0, _ => by simp [mulPairs]
  | a :: b :: t, j + 1, h => by
    simp only [mulPairs, List.getD_cons_succ, List.length_cons] at h ⊢
    rw [getD_mulPairs t j (by omega), show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp

/-- Multiplying adjacent pairs keeps the product of a list of even length. -/
theorem prod_mulPairs : ∀ t : List E, Even t.length → (mulPairs t).prod = t.prod
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: t, h => by
    have ht : Even t.length := by
      simpa [List.length_cons, Nat.even_add_one] using h
    simp only [mulPairs, List.prod_cons, prod_mulPairs t ht, mul_assoc]

theorem up_succ (k : ℕ) (L : List E) : up (k + 1) L = mulPairs (up k L) :=
  Function.iterate_succ_apply' _ _ _

theorem up_add (a b : ℕ) (L : List E) : up (a + b) L = up a (up b L) :=
  Function.iterate_add_apply _ _ _ _

theorem length_up : ∀ (k m : ℕ) (L : List E), L.length = 2 ^ (m + k) → (up k L).length = 2 ^ m
  | 0, m, L, h => by simpa [up] using h
  | k + 1, m, L, h => by
    rw [up_succ, length_mulPairs, length_up k (m + 1) L (by rw [h]; ring_nf), pow_succ,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **A node of the tree** is the product of the leaves below it: entry `i` of the layer `k`
levels up is the product of the leaves `j + 2^k·i`. -/
theorem getD_up : ∀ (k m : ℕ) (L : List E), L.length = 2 ^ (m + k) → ∀ i, i < 2 ^ m →
    (up k L).getD i 0 = ((List.range (2 ^ k)).map fun j ↦ L.getD (j + 2 ^ k * i) 0).prod
  | 0, m, L, _, i, _ => by simp [up]
  | k + 1, m, L, h, i, hi => by
    have hl := length_up k (m + 1) L (by rw [h]; ring_nf)
    rw [up_succ, getD_mulPairs _ i (by rw [hl, pow_succ]; omega),
      getD_up k (m + 1) L (by rw [h]; ring_nf) (2 * i) (by rw [pow_succ]; omega),
      getD_up k (m + 1) L (by rw [h]; ring_nf) (2 * i + 1) (by rw [pow_succ]; omega),
      pow_succ, mul_two, List.range_add, List.map_append, List.prod_append, List.map_map]
    congr 2
    · refine List.map_congr_left fun j _ ↦ ?_
      rw [show j + 2 ^ k * (2 * i) = j + (2 ^ k + 2 ^ k) * i by ring]
    · refine List.map_congr_left fun j _ ↦ ?_
      rw [Function.comp_apply, show j + 2 ^ k * (2 * i + 1) = 2 ^ k + j + (2 ^ k + 2 ^ k) * i by
        ring]

/-- The product of the layers is the product of the leaves. -/
theorem prod_up : ∀ (k m : ℕ) (L : List E), L.length = 2 ^ (m + k) → (up k L).prod = L.prod
  | 0, _, _, _ => rfl
  | k + 1, m, L, h => by
    have hl := length_up k (m + 1) L (by rw [h]; ring_nf)
    rw [up_succ, prod_mulPairs _ (by rw [hl, pow_succ]; exact ⟨2 ^ m, by ring⟩),
      prod_up k (m + 1) L (by rw [h]; ring_nf)]

/-- The root of a tree is the leaves' product. -/
theorem multilinearEval_up_root {D : ℕ} {L : List E} (h : L.length = 2 ^ D) :
    multilinearEval (up D L) [] = L.prod := by
  have hl := length_up D 0 L (by rw [h, zero_add])
  obtain ⟨a, ha⟩ : ∃ a, up D L = [a] := by
    match hu : up D L, hl with
    | [a], _ => exact ⟨a, rfl⟩
  rw [← prod_up D 0 L (by rw [h, zero_add]), ha]
  simp [multilinearEval]

/-! ## One step -/

/-- The children a step of `step` levels sends of the layer `C`: `C̃(j, x)` for every `j`. -/
def child (C : List E) (step : ℕ) (x : List E) : List E :=
  (List.range (2 ^ step)).map fun j ↦ multilinearEval C (boolPoint step j ++ x)

section Step

variable {n : ℕ}

/-- The children's products, batched in the Horner order of `polyEval`: the step's polynomial
`F(x)`. -/
def stepF (C : Fin n → List E) (step : ℕ) (c : E) (x : List E) : E :=
  polyEval (List.ofFn fun t ↦ (child (C t) step x).prod) c

/-- The running claim of the step's sumcheck after the challenges `pre`:
`Σ_b eq(p_{≥|pre|}, b) · F(pre, b)`. -/
def stepClaim (C : Fin n → List E) (step : ℕ) (p : List E) (c : E) (pre : List E) : E :=
  ∑ b ∈ range (2 ^ (p.length - pre.length)),
    eqEval (p.drop pre.length) (boolPoint (p.length - pre.length) b) *
      stepF C step c (pre ++ boolPoint (p.length - pre.length) b)

/-- The children's extension at `y` is the layer's extension at `y ++ x`. -/
theorem multilinearEval_child {C : List E} {step d : ℕ} (hC : C.length = 2 ^ (step + d))
    {x y : List E} (hx : x.length = d) (hy : y.length = step) :
    multilinearEval (child C step x) y = multilinearEval C (y ++ x) := by
  rw [multilinearEval_append hC hy hx, multilinearEval_eq_sum step _ y (by simp [child]) hy]
  refine sum_congr rfl fun j hj ↦ ?_
  simp [child, List.getD_eq_getElem?_getD, mem_range.mp hj]

/-- A child at a cube point is a node of the layer. -/
theorem child_boolPoint {C : List E} {step d : ℕ} (hC : C.length = 2 ^ (step + d)) {b : ℕ}
    (hb : b < 2 ^ d) :
    child C step (boolPoint d b) =
      (List.range (2 ^ step)).map fun j ↦ C.getD (j + 2 ^ step * b) 0 := by
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' := List.mem_range.mp hj
  rw [← boolPoint_add step d j b hj', multilinearEval_boolPoint hC]
  rw [pow_add]
  exact add_mul_lt hj' hb

/-- **The start of the step.** The batched values of the layers at `p` are the sumcheck's
claim. -/
theorem stepClaim_nil {C : Fin n → List E} {step : ℕ} {p : List E}
    (hC : ∀ t, (C t).length = 2 ^ (step + p.length)) (c : E) :
    polyEval (List.ofFn fun t ↦ multilinearEval (up step (C t)) p) c =
      stepClaim C step p c [] := by
  have hT : ∀ t, multilinearEval (up step (C t)) p =
      ∑ b ∈ range (2 ^ p.length), (child (C t) step (boolPoint p.length b)).prod *
        eqEval (boolPoint p.length b) p := fun t ↦ by
    have hl := length_up step p.length (C t) (by rw [hC t, add_comm])
    rw [multilinearEval_eq_sum p.length _ p hl rfl]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [getD_up step p.length (C t) (by rw [hC t, add_comm]) b (mem_range.mp hb),
      child_boolPoint (hC t) (mem_range.mp hb)]
  rw [polyEval_ofFn, stepClaim]
  simp only [hT, List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, stepF,
    polyEval_ofFn, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun t _ ↦ ?_
  rw [eqEval_comm]
  ring

/-- **A round of the step.** The next claims at `0` and `1` split the claim as the equality-mode
round checks it, with the point's coordinate `p_k`. -/
theorem stepClaim_split (C : Fin n → List E) (step : ℕ) (p : List E) (c : E) (pre : List E)
    (hk : pre.length < p.length) :
    RoundSplit (some p[pre.length]) (stepClaim C step p c pre)
      (stepClaim C step p c (pre ++ [0])) (stepClaim C step p c (pre ++ [1])) := by
  obtain ⟨m, hm⟩ : ∃ m, p.length - pre.length = m + 1 := ⟨p.length - pre.length - 1, by omega⟩
  have hm' : p.length - (pre.length + 1) = m := by omega
  simp only [RoundSplit, stepClaim, List.length_append, List.length_singleton, hm, hm']
  rw [pow_succ', Finset.sum_range_two_mul, List.drop_eq_getElem_cons hk, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [boolPoint_two_mul, boolPoint_two_mul_add_one, eqEval_cons, eqEval_cons,
    show pre ++ 0 :: boolPoint m j = pre ++ [0] ++ boolPoint m j by simp,
    show pre ++ 1 :: boolPoint m j = pre ++ [1] ++ boolPoint m j by simp]
  linear_combination (-(eqEval (p.drop (pre.length + 1)) (boolPoint m j) *
    stepF C step c (pre ++ [1] ++ boolPoint m j))) * two_eq_zero_E

/-- **The degree of a round.** The next claim is a polynomial of degree `2^step` in the next
challenge. -/
theorem stepClaim_polyLE {C : Fin n → List E} {step : ℕ} {p : List E}
    (hC : ∀ t, (C t).length = 2 ^ (step + p.length)) (c : E) (pre : List E)
    (hk : pre.length < p.length) :
    PolyLE (2 ^ step) fun X ↦ stepClaim C step p c (pre ++ [X]) := by
  have hchild : ∀ t (b : ℕ),
      PolyLE (2 ^ step) fun X ↦
        (child (C t) step (pre ++ [X] ++ boolPoint (p.length - (pre.length + 1)) b)).prod := by
    intro t b
    have := polyLE_listProd (d := 1) (fun j X ↦ multilinearEval (C t)
      ((boolPoint step j ++ pre) ++ X :: boolPoint (p.length - (pre.length + 1)) b))
      (List.range (2 ^ step)) fun j _ ↦ polyLE_multilinearEval _ _ (by
        rw [hC t]; simp only [List.length_append, length_boolPoint]; congr 1; omega)
    simp only [List.length_range, mul_one] at this
    refine this.congr fun X ↦ ?_
    simp [child]
  have hF : ∀ b, PolyLE (2 ^ step) fun X ↦
      stepF C step c (pre ++ [X] ++ boolPoint (p.length - (pre.length + 1)) b) := by
    intro b
    refine ((PolyLE.sum Finset.univ fun t _ ↦
      ((hchild t b).mul (PolyLE.const 0 (c ^ (t : ℕ)))).mono (by simp))).congr fun X ↦ ?_
    simp only [stepF, polyEval_ofFn]
  refine (PolyLE.sum (range (2 ^ (p.length - (pre.length + 1)))) fun b _ ↦
    (hF b).const_mul (eqEval (p.drop (pre.length + 1))
      (boolPoint (p.length - (pre.length + 1)) b))).congr fun X ↦ ?_
  simp only [stepClaim, List.length_append, List.length_singleton]

/-- **The end of the step.** With every coordinate bound, the claim is `F` at the challenges. -/
theorem stepClaim_self (C : Fin n → List E) (step : ℕ) (p : List E) (c : E) (x : List E)
    (hx : x.length = p.length) : stepClaim C step p c x = stepF C step c x := by
  simp [stepClaim, hx]

end Step

/-! ## The honest prover -/

/-- Send lists in order. -/
def sendLists : List (List E) → Script Unit
  | [] => .ret ()
  | L :: Ls => (Script.sendList L).bind fun _ ↦ (sendLists Ls).bind fun _ ↦ .ret ()

/-- Sending `n` lists of `k` scalars meets reading them. -/
theorem follows_sendLists_readChildren (k : ℕ) (cs : Commits) :
    ∀ Ls : List (List E), (∀ L ∈ Ls, L.length = k) →
      Follows (fun cs' _ b ↦ cs' = cs ∧ b = Ls) (sendLists Ls) (readChildren k Ls.length) cs
  | [], _ => ⟨rfl, rfl⟩
  | L :: Ls, h => by
    simp only [sendLists, List.length_cons, readChildren, VerifierProgram.bind_eq]
    have hL : L.length = k := h L (by simp)
    have h1 := Follows.sendList_readN cs L
    rw [hL] at h1
    refine Follows.bind (fun cs' _ b hb ↦ ?_) _ _ _ h1
    obtain ⟨rfl, rfl⟩ := hb
    refine Follows.bind (fun cs'' _ b' hb' ↦ ?_) _ _ _
      (follows_sendLists_readChildren k cs' Ls fun L' hL' ↦ h L' (by simp [hL']))
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨rfl, rfl⟩

/-- `prodE` is the product. -/
theorem prodE_eq (l : List E) : prodE l = l.prod := by
  rw [prodE, List.foldl_mul_eq_mul_prod, one_mul]

section Walk

variable {n : ℕ}

/-- **The walk's invariant** `r` levels above the leaves `L` of depth `D`: the point has the
layer's coordinates, and the values are the layers' extensions there. -/
structure GkrInv (L : Fin n → List E) (D r : ℕ) (s : GkrState) : Prop where
  /-- The layer is in the tree. -/
  le : r ≤ D
  /-- The point has the layer's coordinates. -/
  point_length : s.point.length = D - r
  /-- The values are the layers' extensions at the point. -/
  values : s.values = List.ofFn fun t ↦ multilinearEval (up r (L t)) s.point

/-- **The honest prover of one step** of `step` levels, down to the layers `k` levels above the
leaves: after a grind and the combiner, the sumcheck's round polynomials, every tree's children,
then a grind for their degree in the fresh coordinates (doubled on the `last` step) and the fresh
coordinates. Returns the verifier's next state. -/
noncomputable def hStep (L : Fin n → List E) (k step : ℕ) (last : Bool) (s : GkrState) :
    Script GkrState :=
  (Script.grindBits (grindingBits (n - 1))).bind fun _ ↦
  Script.sampleE.bind fun c ↦
  (hSumcheck (2 ^ step + 1) (stepClaim (fun t ↦ up k (L t)) step s.point c)
      (s.point.map some) []).bind fun r ↦
    (sendLists (List.ofFn fun t ↦ child (up k (L t)) step r.1)).bind fun _ ↦
    (Script.grindBits (grindingBits (if last then 2 * step else step))).bind fun _ ↦
    (Script.sampleN step).bind fun y ↦
    .ret ⟨List.ofFn fun t ↦ multilinearEval (child (up k (L t)) step r.1) y, y ++ r.1⟩

/-- **One step keeps the invariant**: from the layers `k + step` levels above the leaves to the
layers `k` levels above them. Every `require` of the step holds. -/
theorem follows_gkrStep {L : Fin n → List E} {D : ℕ} (hL : ∀ t, (L t).length = 2 ^ D)
    (k step : ℕ) (last : Bool) (s : GkrState) (hI : GkrInv L D (k + step) s) (cs : Commits) :
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ GkrInv L D k b)
      (hStep L k step last s) (gkrStep n step last s) cs := by
  obtain ⟨hle, hpl, hv⟩ := hI
  have hC : ∀ t, (up k (L t)).length = 2 ^ (step + s.point.length) := fun t ↦
    length_up k (step + s.point.length) (L t) (by rw [hL t]; congr 1; omega)
  have hclaim : ∀ c, polyEval s.values c =
      stepClaim (fun t ↦ up k (L t)) step s.point c [] := fun c ↦ by
    rw [hv, ← stepClaim_nil hC c]
    congr 2
    funext t
    rw [Nat.add_comm, up_add]
  unfold gkrStep hStep
  simp only [VerifierProgram.bind_eq]
  refine Follows.bind (fun cs' _ _ h ↦ ?_) _ _ _ (Follows.grindBits_grindP _ cs)
  subst h
  refine Follows.bind (fun cs₀ c c' h ↦ ?_) _ _ _ (Follows.sampleE_sampleE _)
  obtain ⟨rfl, rfl⟩ := h
  rw [hclaim]
  refine Follows.bind (fun cs₁ r r' h ↦ ?_) _ _ _
    (follows_sumcheck (2 ^ step + 1) (by have := Nat.one_le_two_pow (n := step); omega) _
      (s.point.map some) [] cs₀
      (fun ext hext ↦ by
        simpa using stepClaim_polyLE hC c ext (by simpa using hext))
      (fun ext hext ↦ by
        simpa using stepClaim_split (fun t ↦ up k (L t)) step s.point c ext
          (by simpa using hext)))
  obtain ⟨rfl, rfl, hl, hf⟩ := h
  obtain ⟨x, fin⟩ := r
  simp only [List.length_map, List.nil_append] at hl hf
  subst hf
  have hlen : ∀ L' ∈ List.ofFn (fun t ↦ child (up k (L t)) step x), L'.length = 2 ^ step := by
    intro L' hL'
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hL'
    simp [child]
  have hfol := follows_sendLists_readChildren (2 ^ step) cs₁ _ hlen
  rw [List.length_ofFn] at hfol
  refine Follows.bind (fun cs₂ _ chs h ↦ ?_) _ _ _ hfol
  obtain ⟨rfl, rfl⟩ := h
  have hreq : stepClaim (fun t ↦ up k (L t)) step s.point c x =
      polyEval ((List.ofFn fun t ↦ child (up k (L t)) step x).map prodE) c := by
    rw [stepClaim_self _ _ _ _ _ hl]
    simp only [stepF, List.map_ofFn, Function.comp_def, prodE_eq]
  simp only [VerifierProgram.require, hreq, ↓reduceIte, VerifierProgram.ret_bind]
  refine Follows.bind (fun cs₃ _ _ h ↦ ?_) _ _ _ (Follows.grindBits_grindP _ cs₂)
  subst h
  refine Follows.bind (fun cs₄ y y' h ↦ ?_) _ _ _ (Follows.sampleN_sampleN _ step)
  obtain ⟨rfl, rfl, hy⟩ := h
  refine ⟨rfl, by simp [List.map_ofFn, Function.comp_def], by omega, by simp; omega, ?_⟩
  simp only [List.map_ofFn, Function.comp_def]
  congr 1
  funext t
  exact multilinearEval_child (hC t) hl hy

/-- The honest prover of the walk (`gkrLayers`) from the layers `r` levels above the leaves: one
level first when `r` is odd, two at a time after. -/
noncomputable def hLayers (L : Fin n → List E) : ℕ → GkrState → Script GkrState
  | 0, s => .ret s
  | 1, s => (hStep L 0 1 true s).bind (hLayers L 0)
  | r + 2, s =>
    if r % 2 = 1 then (hStep L (r + 1) 1 false s).bind (hLayers L (r + 1))
    else (hStep L r 2 (r = 0) s).bind (hLayers L r)

/-- **The walk reaches the leaves**: from the invariant `r` levels up, the honest prover follows
`gkrLayers n r` to a state whose values are the leaves' extensions at its point. -/
theorem follows_gkrLayers {L : Fin n → List E} {D : ℕ} (hL : ∀ t, (L t).length = 2 ^ D) :
    ∀ (r : ℕ) (s : GkrState) (cs : Commits), GkrInv L D r s →
      Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ GkrInv L D 0 b)
        (hLayers L r s) (gkrLayers n r s) cs
  | 0, s, cs, hI => ⟨rfl, rfl, hI⟩
  | 1, s, cs, hI => by
    simp only [hLayers, gkrLayers, VerifierProgram.bind_eq]
    refine Follows.bind (fun cs' a b h ↦ ?_) _ _ _ (follows_gkrStep hL 0 1 true s hI cs)
    obtain ⟨rfl, rfl, hI'⟩ := h
    exact follows_gkrLayers hL 0 a cs' hI'
  | r + 2, s, cs, hI => by
    simp only [hLayers, gkrLayers]
    split_ifs
    · simp only [VerifierProgram.bind_eq]
      refine Follows.bind (fun cs' a b h ↦ ?_) _ _ _
        (follows_gkrStep hL (r + 1) 1 false s hI cs)
      obtain ⟨rfl, rfl, hI'⟩ := h
      exact follows_gkrLayers hL (r + 1) a cs' hI'
    · simp only [VerifierProgram.bind_eq]
      refine Follows.bind (fun cs' a b h ↦ ?_) _ _ _
        (follows_gkrStep hL r 2 (r = 0) s hI cs)
      obtain ⟨rfl, rfl, hI'⟩ := h
      exact follows_gkrLayers hL r a cs' hI'

end Walk

/-! ## The claim reduction -/

section Reduction

variable {W O : Type} {n μ : ℕ} (leaves : W → O → Fin n → CMlPolynomialEval E μ)
  (riders : W → O → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))

/-- **The honest prover of the GKR** over the leaves `L`: the walk from the roots. -/
noncomputable def gkrHonest (μ : ℕ) (L : Fin n → List E) (roots : Fin n → E) : Script Unit :=
  (hLayers L μ ⟨List.ofFn roots, []⟩).bind fun _ ↦ .ret ()

/-- **Completeness of the grand-product GKR**: wherever every rider table is zero and every root
is its tree's product, the honest prover (`gkrHonest`) makes the program return, whatever the
challenges, a point of `μ` coordinates and `n` values in the output relation. -/
theorem gkrReduction_complete :
    (gkrReduction W n μ).Complete (GkrIn leaves riders)
      (fun y o ↦ y.2.1.length = μ ∧ y.2.2.length = n ∧ GkrOut leaves riders y o)
      fun x o ↦ gkrHonest μ (fun t ↦ (leaves x.1 o t).toList) x.2 := by
  intro x o hin chal h
  have hL : ∀ t, (leaves x.1 o t).toList.length = 2 ^ μ := fun t ↦ by simp
  have hI : GkrInv (fun t ↦ (leaves x.1 o t).toList) μ μ ⟨List.ofFn x.2, []⟩ := by
    refine ⟨le_rfl, by simp, ?_⟩
    show List.ofFn x.2 = _
    congr 1
    funext t
    rw [multilinearEval_up_root (hL t), hin.2 t, prod_eq_prod_vecOf _ (hL t), Snark.EndToEnd.Front.vecOf_toList]
  have hk : ∀ cs' (a b : GkrState), (cs' = commits h ∧ a = b ∧
      GkrInv (fun t ↦ (leaves x.1 o t).toList) μ 0 b) →
      Follows (fun _ _ y ↦ y.2.1.length = μ ∧ y.2.2.length = n ∧ GkrOut leaves riders y o)
        (Script.ret ()) (VerifierProgram.ret (x.1, b.point, b.values)) cs' := by
    rintro cs' a b ⟨-, -, -, hpl, hv⟩
    have hpl' : b.point.length = μ := by simpa using hpl
    refine ⟨hpl', by simp [hv], fun t ↦ ?_, fun r hr ↦ ?_⟩
    · show evalMle (leaves x.1 o t) (Snark.EndToEnd.Front.vecOf μ b.point) = b.values.getD t 0
      rw [hv, ← Snark.EndToEnd.Front.multilinearEval_eq_evalMle,
        Snark.EndToEnd.Front.toList_vecOf _ hpl']
      simp [List.getD_eq_getElem?_getD, up]
    · rw [evalMle_eq_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hin.1 r hr i, zero_mul]
  obtain ⟨y, hy, -, -, hR⟩ := interact_of_follows chal _ ((gkrReduction W n μ).prog x) h
    (Follows.bind hk _ _ _ (follows_gkrLayers hL μ ⟨List.ofFn x.2, []⟩ (commits h) hI))
  exact ⟨y, hy, hR⟩

end Reduction

end
end Snark.Piop
