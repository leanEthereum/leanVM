/-
  LeanVM.Guest.Batch.Prove

  The batching is complete: on children whose claims on the bytecode hold, the hints of its honest
  prover pass, and the claim it defers holds.
-/

module

public import LeanVM.Guest.Batch.Run
public import Spec.Aggregate
import LeanVM.Protocol.Whir.Complete.Tables
import Mathlib.Tactic.LinearCombination

/-!
# The batching is complete

`Batch.prove` (`Spec/Aggregate.lean`) runs the transcript of `batch` (`Spec/Guest/Batching.lean`),
and the sumcheck of the bytecode's table against the table of the batched weight. A round's message
gives the inner product of the two tables folded at the challenge (`sumcheckRoundPolynomial_message`),
so after the rounds the claim is the product of their extensions at the challenges
(`proveRounds_run`). The weight's table has the inner product `batchedClaim` with the bytecode's
where the children's claims hold (`dot_weightTable`), and the extension `batchedBytecodeWeight`
(`multilinearEval_weightTable`). So `batch` accepts what `prove` sends (`batch_prove`).

`E` has characteristic two: `1 - x = 1 + x`.
-/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-! ## Inner products and folds of tables -/

theorem dot_cons_cons (a b : E) (u w : List E) : dot (a :: u) (b :: w) = a * b + dot u w := by
  change sumE (List.zipWith (· * ·) (a :: u) (b :: w)) = a * b + sumE (List.zipWith (· * ·) u w)
  rw [Whir.Complete.sumE_eq, Whir.Complete.sumE_eq, List.zipWith_cons_cons, List.sum_cons]

/-- The inner product is additive in the second table. -/
theorem dot_zipWith_add : ∀ {t a b : List E}, a.length = b.length →
    dot t (List.zipWith (· + ·) a b) = dot t a + dot t b
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], [], _ => by simp [dot]
  | x :: t, y :: a, z :: b, h => by
    rw [List.zipWith_cons_cons, dot_cons_cons, dot_cons_cons, dot_cons_cons,
      dot_zipWith_add (by simpa using h)]
    ring

theorem dot_map_mul (c : E) : ∀ t a : List E, dot t (a.map (c * ·)) = c * dot t a
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: t, y :: a => by
    rw [List.map_cons, dot_cons_cons, dot_cons_cons, dot_map_mul c t a]
    ring

theorem dot_replicate_zero : ∀ (t : List E) (n : ℕ), dot t (List.replicate n 0) = 0
  | [], _ => by simp [dot]
  | _ :: _, 0 => by simp [dot]
  | x :: t, n + 1 => by rw [List.replicate_succ, dot_cons_cons, dot_replicate_zero t n]; ring

theorem foldPairs_zipWith_add (r : E) : ∀ {a b : List E}, a.length = b.length →
    foldPairs r (List.zipWith (· + ·) a b) =
      List.zipWith (· + ·) (foldPairs r a) (foldPairs r b)
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | a₀ :: a₁ :: a, b₀ :: b₁ :: b, h => by
    simp only [List.zipWith_cons_cons, foldPairs, foldPairs_zipWith_add r
      (show a.length = b.length by simpa using h), List.cons.injEq, and_true]
    ring

theorem length_foldPairs_of_eq (r : E) : ∀ {a b : List E}, a.length = b.length →
    (foldPairs r a).length = (foldPairs r b).length
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | _ :: _ :: a, _ :: _ :: b, h => by
    simp only [foldPairs, List.length_cons, length_foldPairs_of_eq r
      (show a.length = b.length by simpa using h)]

theorem foldPairs_map_mul_left (r c : E) : ∀ t : List E,
    foldPairs r (t.map (c * ·)) = (foldPairs r t).map (c * ·)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [List.map_cons, foldPairs, foldPairs_map_mul_left r c t, List.cons.injEq, and_true]
    ring

theorem multilinearEval_zipWith_add : ∀ (p : List E) {a b : List E}, a.length = b.length →
    multilinearEval (List.zipWith (· + ·) a b) p = multilinearEval a p + multilinearEval b p
  | [], [], [], _ => by simp [multilinearEval]
  | [], _ :: _, _ :: _, _ => by simp [multilinearEval]
  | r :: p, a, b, h => by
    change multilinearEval (foldPairs r _) p = multilinearEval (foldPairs r a) p +
      multilinearEval (foldPairs r b) p
    rw [foldPairs_zipWith_add r h, multilinearEval_zipWith_add p (length_foldPairs_of_eq r h)]

theorem multilinearEval_map_mul_left (c : E) : ∀ p t : List E,
    multilinearEval (t.map (c * ·)) p = c * multilinearEval t p
  | [], [] => by simp [multilinearEval]
  | [], _ :: _ => by simp [multilinearEval]
  | r :: p, t => by
    change multilinearEval (foldPairs r _) p = c * multilinearEval (foldPairs r t) p
    rw [foldPairs_map_mul_left, multilinearEval_map_mul_left c p]

theorem foldPairs_replicate_zero (r : E) : ∀ n : ℕ,
    foldPairs r (List.replicate (2 * n) 0) = List.replicate n 0
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.replicate_succ, List.replicate_succ,
      foldPairs, foldPairs_replicate_zero r n, List.replicate_succ]
    simp

theorem multilinearEval_replicate_zero : ∀ p : List E,
    multilinearEval (List.replicate (2 ^ p.length) 0) p = 0
  | [] => rfl
  | r :: p => by
    change multilinearEval (foldPairs r _) p = 0
    rw [List.length_cons, pow_succ', foldPairs_replicate_zero, multilinearEval_replicate_zero p]

/-! ## The equality weights -/

/-- Each entry `x` as the two entries `x · (1 + a)` and `x · a`: a table with one more, lowest
coordinate, weighed by `eq(a, ·)`. -/
def spread (a : E) (t : List E) : List E := t.flatMap fun x ↦ [x * (1 + a), x * a]

theorem spread_cons (a x : E) (t : List E) :
    spread a (x :: t) = x * (1 + a) :: x * a :: spread a t := rfl

theorem spread_append (a : E) (s t : List E) : spread a (s ++ t) = spread a s ++ spread a t :=
  List.flatMap_append

theorem spread_map_mul (a c : E) : ∀ t : List E,
    spread a (t.map (· * c)) = (spread a t).map (· * c)
  | [] => rfl
  | x :: t => by
    simp only [List.map_cons, spread_cons, spread_map_mul a c t, List.cons.injEq, and_true]
    constructor <;> ring

theorem eqKernel_foldl_spread (a : E) : ∀ p t : List E,
    p.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) (spread a t) =
      spread a (p.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) t)
  | [], _ => rfl
  | r :: p, t => by
    rw [List.foldl_cons, List.foldl_cons, ← eqKernel_foldl_spread a p, spread_append,
      spread_map_mul, spread_map_mul]

/-- The equality weights with one more, lowest coordinate. -/
theorem eqKernel_cons (a : E) (p : List E) : eqKernel (a :: p) = spread a (eqKernel p) := by
  rw [eqKernel, eqKernel, ← eqKernel_foldl_spread, List.foldl_cons]
  simp [spread]

theorem length_eqKernel : ∀ p : List E, (eqKernel p).length = 2 ^ p.length
  | [] => rfl
  | a :: p => by
    have h : ∀ t : List E, (spread a t).length = 2 * t.length := fun t ↦ by
      induction t with
      | nil => rfl
      | cons x t ih => rw [spread_cons]; simp only [List.length_cons, ih]; ring
    rw [eqKernel_cons, h, length_eqKernel p, List.length_cons, pow_succ']

theorem dot_spread (a : E) : ∀ {t w : List E}, t.length = 2 * w.length →
    dot t (spread a w) = dot (foldPairs a t) w
  | [], [], _ => rfl
  | t₀ :: t₁ :: t, x :: w, h => by
    rw [spread_cons, dot_cons_cons, dot_cons_cons, foldPairs, dot_cons_cons,
      dot_spread a (show t.length = 2 * w.length by simp only [List.length_cons] at h; omega)]
    ring
  | [_], _ :: _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **A table's inner product with the equality weights of a point is its extension there.** -/
theorem dot_eqKernel : ∀ (p : List E) {t : List E}, t.length = 2 ^ p.length →
    dot t (eqKernel p) = multilinearEval t p
  | [], [x], _ => by simp [dot, eqKernel, multilinearEval]
  | [], [], h => by simp at h
  | [], _ :: _ :: _, h => by simp at h
  | a :: p, t, h => by
    have hf : (foldPairs a t).length = 2 ^ p.length := by
      have e := length_foldPairs_of_eq a
        (show t.length = (List.replicate (2 * 2 ^ p.length) (0 : E)).length by
          rw [List.length_replicate, h, List.length_cons, pow_succ'])
      rw [e, foldPairs_replicate_zero, List.length_replicate]
    rw [eqKernel_cons, dot_spread a (by rw [length_eqKernel, h, List.length_cons, pow_succ']),
      dot_eqKernel p hf]
    rfl

theorem foldPairs_spread (a r : E) : ∀ t : List E,
    foldPairs r (spread a t) = t.map ((1 + a + r) * ·)
  | [] => rfl
  | x :: t => by
    rw [spread_cons, foldPairs, foldPairs_spread a r t, List.map_cons]
    congr 1
    linear_combination x * a * r * Whir.Complete.two_eq_zero_E

/-- The extension of the equality weights of a point is the equality polynomial. -/
theorem multilinearEval_eqKernel : ∀ {p r : List E}, p.length = r.length →
    multilinearEval (eqKernel p) r = eqEval p r
  | [], [], _ => by simp [eqKernel, multilinearEval, eqEval]
  | a :: p, b :: r, h => by
    change multilinearEval (foldPairs b _) r = _
    rw [eqKernel_cons, foldPairs_spread, multilinearEval_map_mul_left,
      multilinearEval_eqKernel (by simpa using h), Whir.Complete.eqEval_cons]

/-! ## The batched weight's table -/

/-- One child's part of the weight's table (`proveWith`). -/
def childWeightTable (c : ChildClaims) (l : E × E) : List E :=
  List.zipWith (· + ·) ((eqKernel c.freshClaim.bytecodePoint).map (l.1 * ·))
    ((eqKernel c.carriedClaim.bytecodePoint).map (l.2 * ·))

/-- The weight's table (`proveWith`), from the table `t`. -/
def weightTableFrom (t : List E) (cs : List ChildClaims) (lambdas : List (E × E)) : List E :=
  (List.zipWith childWeightTable cs lambdas).foldl (List.zipWith (· + ·)) t

/-- Every child's two claims are at points of `n` coordinates. -/
abbrev PointsOfLength (n : ℕ) (cs : List ChildClaims) : Prop :=
  ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = n ∧ c.carriedClaim.bytecodePoint.length = n

theorem length_childWeightTable {n : ℕ} {c : ChildClaims} (l : E × E)
    (hc : c.freshClaim.bytecodePoint.length = n ∧ c.carriedClaim.bytecodePoint.length = n) :
    (childWeightTable c l).length = 2 ^ n := by
  simp [childWeightTable, length_eqKernel, hc.1, hc.2]

theorem length_weightTableFrom {n : ℕ} : ∀ {cs : List ChildClaims}, PointsOfLength n cs →
    ∀ (lambdas : List (E × E)) {t : List E}, t.length = 2 ^ n →
      (weightTableFrom t cs lambdas).length = 2 ^ n
  | [], _, _, _, ht => by simpa [weightTableFrom] using ht
  | _ :: _, _, [], _, ht => by simpa [weightTableFrom] using ht
  | c :: cs, hp, l :: lambdas, t, ht => by
    refine length_weightTableFrom (fun c' h ↦ hp c' (List.mem_cons_of_mem _ h)) lambdas
      (t := List.zipWith (· + ·) t (childWeightTable c l)) ?_
    rw [List.length_zipWith, ht, length_childWeightTable l (hp c List.mem_cons_self), min_self]

/-- **What is additive on tables, read off the weight's table child by child.** -/
theorem weightTableFrom_additive {n : ℕ} (L : List E → E)
    (hadd : ∀ {a b : List E}, a.length = b.length → L (List.zipWith (· + ·) a b) = L a + L b) :
    ∀ {cs : List ChildClaims}, PointsOfLength n cs →
      ∀ (lambdas : List (E × E)) {t : List E}, t.length = 2 ^ n →
        L (weightTableFrom t cs lambdas) =
          L t + (List.zipWith (fun c l ↦ L (childWeightTable c l)) cs lambdas).sum
  | [], _, _, _, _ => by simp [weightTableFrom]
  | _ :: _, _, [], _, _ => by simp [weightTableFrom]
  | c :: cs, hp, l :: lambdas, t, ht => by
    have hc := length_childWeightTable l (hp c List.mem_cons_self)
    have ih := weightTableFrom_additive L hadd (fun c' h ↦ hp c' (List.mem_cons_of_mem _ h))
      lambdas (t := List.zipWith (· + ·) t (childWeightTable c l))
      (by rw [List.length_zipWith, ht, hc, min_self])
    rw [List.zipWith_cons_cons, List.sum_cons, ← add_assoc, ← hadd (ht.trans hc.symm)]
    exact ih

/-- The weight's table of `n` variables. -/
def weightTable (n : ℕ) (cs : List ChildClaims) (lambdas : List (E × E)) : List E :=
  weightTableFrom (List.replicate (2 ^ n) 0) cs lambdas

theorem length_weightTable {n : ℕ} {cs : List ChildClaims} (hp : PointsOfLength n cs)
    (lambdas : List (E × E)) : (weightTable n cs lambdas).length = 2 ^ n :=
  length_weightTableFrom hp lambdas List.length_replicate

/-- **The weight's table extends to the batched weight.** -/
theorem multilinearEval_weightTable {n : ℕ} {cs : List ChildClaims} (hp : PointsOfLength n cs)
    (lambdas : List (E × E)) {r : List E} (hr : r.length = n) :
    multilinearEval (weightTable n cs lambdas) r = batchedBytecodeWeight cs lambdas r := by
  rw [weightTable, weightTableFrom_additive (multilinearEval · r)
    (multilinearEval_zipWith_add r) hp lambdas List.length_replicate, ← hr,
    multilinearEval_replicate_zero, zero_add, batchedBytecodeWeight, Whir.Complete.sumE_eq]
  congr 1
  simp only [← List.map_uncurry_zip_eq_zipWith]
  refine List.map_congr_left fun a ha ↦ ?_
  obtain ⟨c, l⟩ := a
  have hc := hp c (List.of_mem_zip ha).1
  simp only [Function.uncurry_apply_pair, childWeightTable]
  rw [multilinearEval_zipWith_add r (by simp [length_eqKernel, hc.1, hc.2]),
    multilinearEval_map_mul_left, multilinearEval_map_mul_left,
    multilinearEval_eqKernel (hc.1.trans hr.symm), multilinearEval_eqKernel (hc.2.trans hr.symm)]

/-- **Where the children's claims hold, the bytecode's inner product with the weight's table is
their batched claim.** -/
theorem dot_weightTable {n : ℕ} {bytecode : List K} (hb : bytecode.length = 2 ^ n)
    {cs : List ChildClaims} (hp : PointsOfLength n cs) (hold : ChildBytecodeClaimsHold bytecode cs)
    (lambdas : List (E × E)) :
    dot (bytecode.map ofK) (weightTable n cs lambdas) = batchedClaim cs lambdas := by
  rw [weightTable, weightTableFrom_additive (dot (bytecode.map ofK)) dot_zipWith_add hp lambdas
    List.length_replicate, dot_replicate_zero, zero_add, batchedClaim, Whir.Complete.sumE_eq]
  congr 1
  simp only [← List.map_uncurry_zip_eq_zipWith]
  refine List.map_congr_left fun a ha ↦ ?_
  obtain ⟨c, l⟩ := a
  have hm := (List.of_mem_zip ha).1
  have hc := hp c hm
  simp only [Function.uncurry_apply_pair, childWeightTable]
  rw [dot_zipWith_add (by simp [length_eqKernel, hc.1, hc.2]), dot_map_mul, dot_map_mul,
    dot_eqKernel _ (by rw [List.length_map, hb, hc.1]),
    dot_eqKernel _ (by rw [List.length_map, hb, hc.2]), (hold c hm).1.2, (hold c hm).2.2]

/-! ## The rounds -/

theorem sumcheckRoundPolynomial_message_go (r : E) : ∀ (k : ℕ) {u w : List E},
    u.length = 2 * k → w.length = 2 * k → ∀ (claim : E) (acc : E × E),
      sumcheckRoundPolynomial (claim + dot u w) (roundMessage.go u w acc) r =
        sumcheckRoundPolynomial claim acc r + dot (foldPairs r u) (foldPairs r w)
  | 0, [], [], _, _, claim, acc => by simp [roundMessage.go, foldPairs, dot]
  | 0, _ :: _, _, h, _, _, _ => by simp at h
  | 0, [], _ :: _, _, h, _, _ => by simp at h
  | k + 1, u₀ :: u₁ :: u, w₀ :: w₁ :: w, hu, hw, claim, (g1, gInf) => by
    have ih := sumcheckRoundPolynomial_message_go r k (u := u) (w := w)
      (by simp only [List.length_cons] at hu; omega) (by simp only [List.length_cons] at hw; omega)
      (claim + (u₀ * w₀ + u₁ * w₁)) (g1 + u₁ * w₁, gInf + (u₀ + u₁) * (w₀ + w₁))
    rw [dot_cons_cons, dot_cons_cons, roundMessage.go, foldPairs, foldPairs, dot_cons_cons,
      show claim + (u₀ * w₀ + (u₁ * w₁ + dot u w)) =
        claim + (u₀ * w₀ + u₁ * w₁) + dot u w by ring, ih]
    simp only [sumcheckRoundPolynomial]
    linear_combination (2 * r * u₁ * w₁ + u₁ * w₁) * Whir.Complete.two_eq_zero_E
  | _ + 1, [], _, h, _, _, _ => by simp at h
  | _ + 1, [_], _, h, _, _, _ => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ + 1, _ :: _ :: _, [], _, h, _, _ => by simp at h
  | _ + 1, _ :: _ :: _, [_], _, h, _, _ => by
    simp only [List.length_cons, List.length_nil] at h; omega

/-- **A round's message, from the claim that is the tables' inner product, gives at the challenge
the inner product of the folded tables.** -/
theorem sumcheckRoundPolynomial_message (r : E) {k : ℕ} {u w : List E} (hu : u.length = 2 * k)
    (hw : w.length = 2 * k) :
    sumcheckRoundPolynomial (dot u w) (roundMessage u w) r =
      dot (foldPairs r u) (foldPairs r w) := by
  have h := sumcheckRoundPolynomial_message_go r k hu hw 0 (0, 0)
  rw [zero_add] at h
  rw [roundMessage, h]
  simp [sumcheckRoundPolynomial]

theorem length_foldPairs_two_mul (r : E) {k : ℕ} {t : List E} (h : t.length = 2 * k) :
    (foldPairs r t).length = k := by
  rw [length_foldPairs_of_eq r (h.trans (List.length_replicate (a := (0 : E))).symm),
    foldPairs_replicate_zero, List.length_replicate]

/-- **The prover's rounds are the verifier's**: from the tables' inner product as the claim, the
verifier's rounds on the prover's messages draw the prover's challenges and end at the product of
the two extensions there, of which the prover sends the first. -/
theorem proveRounds_run : ∀ (n : ℕ) {u w : List E}, u.length = 2 ^ n → w.length = 2 ^ n →
    ∀ {sp : Sponge}, sp.ground = none →
      let P := (proveRounds (m := Id) keccakF1600 n u w).run sp
      P.1.1.length = n ∧ P.1.2.1.length = n ∧ P.1.2.2 = multilinearEval u P.1.2.1 ∧
        (rsRun P.1.1 (dot u w) sp).1 =
          (P.1.2.1, multilinearEval u P.1.2.1 * multilinearEval w P.1.2.1)
  | 0, [x], [y], _, _, sp, _ => by
    refine ⟨rfl, rfl, rfl, ?_⟩
    change (([] : List E), dot [x] [y]) = ([], x * y)
    simp [dot]
  | n + 1, u, w, hu, hw, sp, hg => by
    rw [pow_succ'] at hu hw
    set g := roundMessage u w with hgm
    set q := sq (obs (obs sp g.1) g.2) with hq
    have hs : q.1 = challengeOf q.2.state :=
      sq_fst (((obs_ground' _ _).trans (obs_ground' _ _)).trans hg)
    have ih := proveRounds_run n (length_foldPairs_two_mul q.1 hu)
      (length_foldPairs_two_mul q.1 hw) (sp := q.2) (squeezeI_ground _ _)
    set P := (proveRounds (m := Id) keccakF1600 n (foldPairs q.1 u) (foldPairs q.1 w)).run q.2
      with hP
    have hrun : (proveRounds (m := Id) keccakF1600 (n + 1) u w).run sp =
        ((g :: P.1.1, q.1 :: P.1.2.1, P.1.2.2), P.2) := rfl
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [hrun]
    refine ⟨by simp [h1], by simp [h2], h3, ?_⟩
    have hstep : rsStep (dot u w, sp) g = (dot (foldPairs q.1 u) (foldPairs q.1 w), q.2) := by
      rw [← sumcheckRoundPolynomial_message q.1 hu hw, ← hgm, hs]
      rfl
    simp only [rsRun, hstep]
    rw [h4, ← hs]
    rfl
  | 0, [], _, h, _, _, _ => by simp at h
  | 0, _ :: _ :: _, _, h, _, _, _ => by simp at h
  | 0, [_], [], _, h, _, _ => by simp at h
  | 0, [_], _ :: _ :: _, _, h, _, _ => by simp at h

/-! ## The prover, unfolded -/

/-- **`prove` on the sponge.** -/
theorem prove_eq (n : ℕ) (bytecode : List E) (cs : List ChildClaims) :
    prove n bytecode cs =
      let L := sqL cs.length (batchSponge cs)
      let P := (proveRounds (m := Id) keccakF1600 n bytecode (weightTable n cs L.1)).run L.2
      (⟨P.1.1, P.1.2.2⟩, ⟨P.1.2.1, P.1.2.2⟩) := by
  have hs : obsAll (obsAll ⟨batchSeed, [], none⟩ (childCountCells cs.length))
      (cs.flatMap childCells) = batchSponge cs := (obsAll_append _ _ _).symm
  change (proveWith.go (m := Id) keccakF1600 n bytecode cs).run' ⟨batchSeed, [], none⟩ = _
  rw [proveWith.go, StateT.run'_eq, StateT.run_bind, forIn_observe_run, id_bind, StateT.run_bind,
    forIn_children_run, id_bind]
  rw [show padToRate [gpow cs.length] = childCountCells cs.length from rfl, hs]
  rfl

/-! ## Completeness -/

/-- **The batching is complete**: for a bytecode of `2^n` words and at most `maxRecursions`
children whose claims on it hold, `batch` accepts the hints of its honest prover (`prove`) and
defers the prover's claim, which holds. -/
theorem batch_prove {n : ℕ} {bytecode : List K} (hb : bytecode.length = 2 ^ n)
    {cs : List ChildClaims} (hc : cs.length ≤ maxRecursions)
    (hold : ChildBytecodeClaimsHold bytecode cs) :
    batch n cs (prove n (bytecode.map ofK) cs).1 = some (prove n (bytecode.map ofK) cs).2 ∧
      (prove n (bytecode.map ofK) cs).2.Holds bytecode := by
  have hp : PointsOfLength n cs := fun c h ↦
    ⟨Nat.pow_right_injective le_rfl ((hold c h).1.1.trans hb),
      Nat.pow_right_injective le_rfl ((hold c h).2.1.trans hb)⟩
  have hu : (bytecode.map ofK).length = 2 ^ n := by rw [List.length_map, hb]
  rw [prove_eq]
  set L := sqL cs.length (batchSponge cs) with hL
  obtain ⟨h1, h2, h3, h4⟩ := proveRounds_run n hu (length_weightTable hp L.1) (sp := L.2)
    (squeezeI_ground _ _)
  rw [dot_weightTable hb hp hold, multilinearEval_weightTable hp L.1 h2] at h4
  refine ⟨batch_eq_some_iff.mpr ⟨⟨hc, h1, hp⟩, ?_⟩, by rw [h2, hb], h3.symm⟩
  rw [batch_eq]
  simp only [← hL, h4, h3, ite_true]

end
end LeanVM.Guest.Batch
