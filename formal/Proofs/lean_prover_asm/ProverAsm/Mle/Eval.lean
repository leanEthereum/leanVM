module

public import ProverAsm.Mle.Eq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The multilinear evaluations of `multilinear.rs`

Rust-shaped models of `interp`, `interp_k`, `fold_low_k`, `fold_ladder`, `packed_eq`, `mle_eval` and
`mle_eval_par` (`crates/prover/primitives/src/multilinear.rs`), and their proofs against the
specification's `mleA` and `mleK` (`Spec/Prover/Mle.lean`).

The specification folds a table one coordinate at a time; `fold_ladder` is that fold in place
(`foldLadder_eq`). The large evaluations factor the equality weights into a low table of
`MLE_LOW_VARS` coordinates and the rest: both are the sum of the entries against `eq(point, ·)`
(`mleA_eq_sum`), regrouped by rows (`factored_sum`). `mle_eval_par` reduces the rows by the pool,
modeled as a sequential loop (`mapReduce`); `mapReduceSched_eq` says any schedule of the pool gives
the same value. A table shorter than `2^|point|` is zero past its end (`mleEvalPar_eq`).

The product of `interp` is `mulE`. `mul_base`, `Weights8::new` and `dot_base(..).reduce()` are the
field library's models of
`gf2_64x3.rs` on the pinned tier (`FieldE.mulBase`, `FieldE.Weights8.new`, `FieldE.dotBaseYmm`), on
the elements' words; they compute `E`'s mixed products (`mulBase_eq`, `dotBase_eqTable`).
-/

namespace ProverAsm.Mle

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier Finset

@[expose] public section

/-! ## Arrays and the embedding of `K` -/

theorem getD_of_ge {α : Type} (t : Array α) (d : α) {i : Nat} (h : t.size ≤ i) : t.getD i d = d := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem ofK_zero : ofK 0 = 0 := by rw [ofK_def, E.zero_def]

theorem ofK_add (a b : K) : ofK (a + b) = ofK a + ofK b :=
  E.ext_c (by simp) (by simp) (by simp)

theorem getD_map_ofK (t : Array K) (i : Nat) : (t.map ofK).getD i 0 = ofK (t.getD i 0) := by
  by_cases h : i < t.size
  · rw [getD_of_lt _ _ (by simpa using h), getD_of_lt _ _ h, Array.getElem_map]
  · rw [getD_of_ge _ _ (by simpa using h), getD_of_ge _ _ (by omega), ofK_zero]

/-! ## The multilinear extension as a sum -/

theorem foldPairsA_size (r : E) (t : Array E) : (foldPairsA r t).size = t.size / 2 := by
  simp [foldPairsA]

theorem foldPairsA_getD (r : E) (t : Array E) {j : Nat} (hj : j < t.size / 2) :
    (foldPairsA r t).getD j 0 = t.getD (2 * j) 0 * (1 + r) + t.getD (2 * j + 1) 0 * r := by
  rw [foldPairsA, getD_ofFn _ _ hj, getD_of_lt _ _ (by omega), getD_of_lt _ _ (by omega)]

theorem mleA_cons (t : Array E) (r : E) (rs : List E) :
    mleA t (r :: rs) = mleA (foldPairsA r t) rs := rfl

/-- **The multilinear extension is the sum of the entries weighted by `eq(point, ·)`.** -/
theorem mleA_eq_sum (p : List E) : ∀ t : Array E, t.size = 2 ^ p.length →
    mleA t p = ∑ i ∈ range (2 ^ p.length), t.getD i 0 * eqWeight p i := by
  induction p with
  | nil => intro t _; simp [mleA, eqWeight]
  | cons r rs ih =>
    intro t ht
    rw [List.length_cons, pow_succ'] at ht
    have hsz : (foldPairsA r t).size = 2 ^ rs.length := by rw [foldPairsA_size, ht]; omega
    rw [mleA_cons, ih _ hsz, List.length_cons, pow_succ', sum_range_two_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [foldPairsA_getD r t (by omega)]
    have h0 : 2 * j % 2 = 0 := by omega
    have h1 : 2 * j / 2 = j := by omega
    have h2 : (2 * j + 1) % 2 = 1 := by omega
    have h3 : (2 * j + 1) / 2 = j := by omega
    simp only [eqWeight, h0, h1, h2, h3, Nat.zero_ne_one, ↓reduceIte]
    ring

/-- `mleK` as a sum. -/
theorem mleK_eq_sum (t : Array K) (p : List E) (ht : t.size = 2 ^ p.length) :
    mleK t p = ∑ i ∈ range (2 ^ p.length), ofK (t.getD i 0) * eqWeight p i := by
  rw [mleK, mleA_eq_sum p _ (by simpa using ht)]
  simp only [getD_map_ofK]

/-! ## The interpolations -/

/-- `F192::mul_base(t, k)`: the field library's model of `x86_64::mul_base_unreduced` and its
reduction. -/
def mulBase (t : E) (k : K) : E := (FieldE.mulBase (F192.ofE t) k.lane.toBitVec).toE

/-- **`mul_base` is the product by an element of `K`.** -/
theorem mulBase_eq (t : E) (k : K) : mulBase t k = t * ofK k := by
  rw [mulBase, FieldE.toE_mulBase_eq_mul, F192.toE_ofE, FieldE.kOf_lane]

/-- `interp(lo, hi, t) = lo + t·(lo + hi)`. -/
def interp (lo hi t : E) : E := lo + mulE t (lo + hi)

/-- `interp_k(lo, hi, t) = F192::from(lo) + t.mul_base(lo + hi)`. -/
def interpK (lo hi : K) (t : E) : E := ofK lo + mulBase t (lo + hi)

theorem interp_eq (lo hi t : E) : interp lo hi t = lo * (1 + t) + hi * t := by
  unfold interp; rw [mulE_eq]; ring

theorem interpK_eq (lo hi : K) (t : E) : interpK lo hi t = ofK lo * (1 + t) + ofK hi * t := by
  unfold interpK; rw [mulBase_eq, ofK_add]; ring

/-! ## `fold_low_k` and `fold_ladder` -/

/-- `fold_low_k(table, chi)`: entry `i < |table| / 2` is `interp_k(table[2i], table[2i + 1], chi)`. -/
def foldLowK (table : Array K) (chi : E) : Buf E :=
  fun i ↦ interpK (table.getD (2 * i) 0) (table.getD (2 * i + 1) 0) chi

/-- `fold_ladder`'s pass for coordinate `p` over its first `len` entries, in place, `i`
ascending: `cur[i] = interp(cur[2i], cur[2i + 1], p)`. -/
def ladderPass (p : E) (len : Nat) (cur : Buf E) : Buf E :=
  forRange len (fun i cur ↦ Function.update cur i (interp (cur (2 * i)) (cur (2 * i + 1)) p)) cur

/-- `fold_ladder(cur, point)`, `len = cur.len()`: per coordinate, `len /= 2` and a pass; then
`cur[0]`. -/
def foldLadder (cur : Buf E) (len : Nat) : List E → E
  | [] => cur 0
  | p :: ps => foldLadder (ladderPass p (len / 2) cur) (len / 2) ps

/-- The pass after its first `k` steps: entry `x < k` the pair's interpolation, the rest as it was. -/
theorem ladderPass_partial (p : E) (cur : Buf E) :
    ∀ k, forRange k (fun i cur ↦ Function.update cur i (interp (cur (2 * i)) (cur (2 * i + 1)) p))
      cur = fun x ↦ if x < k then interp (cur (2 * x)) (cur (2 * x + 1)) p else cur x := by
  intro k
  induction k with
  | zero => funext x; simp
  | succ k ih =>
    rw [forRange_succ, ih]
    funext x
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl | (subst_vars; rfl)

/-- The pass reads entries it has not yet written: entry `i < len` is the pair's interpolation. -/
theorem ladderPass_apply (p : E) (len : Nat) (cur : Buf E) {i : Nat} (hi : i < len) :
    ladderPass p len cur i = interp (cur (2 * i)) (cur (2 * i + 1)) p := by
  rw [ladderPass, ladderPass_partial]
  simp [hi]

/-- **`fold_ladder` is the specification's fold** of a table of `2^|point|` entries held in the
buffer's first entries. -/
theorem foldLadder_eq (ps : List E) :
    ∀ (cur : Buf E) (t : Array E), t.size = 2 ^ ps.length → (∀ i < t.size, cur i = t.getD i 0) →
      foldLadder cur t.size ps = mleA t ps := by
  induction ps with
  | nil =>
    intro cur t ht hcur
    rw [foldLadder, hcur 0 (by simp at ht; omega)]
    rfl
  | cons p ps ih =>
    intro cur t ht hcur
    rw [List.length_cons, pow_succ'] at ht
    rw [foldLadder, mleA_cons, ← foldPairsA_size p t]
    apply ih
    · rw [foldPairsA_size, ht]; omega
    · intro i hi
      rw [foldPairsA_size] at hi
      rw [ladderPass_apply p _ cur (by rw [foldPairsA_size]; exact hi), foldPairsA_getD p t hi,
        hcur _ (by omega), hcur _ (by omega), interp_eq]

/-! ## `mle_eval` -/

/-- `MLE_LOW_VARS`: the coordinates of the low `eq` table of an evaluation. -/
def mleLowVars : Nat := 10

/-- `PAR_THRESHOLD`: below this, `mle_eval_par` evaluates on the calling thread. -/
def parThreshold : Nat := 2 ^ 12

/-- `packed_eq(r)`: `eq_table(r).as_chunks::<8>().0.iter().map(Weights8::new)`. -/
def packedEq (threads : Nat) (r : List E) : List FieldE.Weights8 :=
  (List.range (2 ^ r.length / 8)).map fun c ↦
    FieldE.Weights8.new fun i ↦ F192.ofE ((eqTableM threads r).getD (8 * c + i.val) 0)

/-- `dot_base(w, k).reduce()` on the slice `k[0..8·|w|]`: `x86_64::dot_base_ymm` over `w` and
`k.as_chunks::<8>()`, reduced. -/
def dotBase (w : List FieldE.Weights8) (k : Nat → K) : E :=
  (FieldE.dotBaseYmm w ((List.range w.length).map fun c i ↦ (k (8 * c + i.val)).lane.toBitVec)).reduce.toE

/-- `mle_eval(table, point)`: below three coordinates the plain fold; otherwise, per row of
`2^L` entries (`L = min(|point|, MLE_LOW_VARS)`), its `dot_base` against the low `eq` table, then
`fold_ladder` of the rows over the remaining coordinates. -/
def mleEval (threads : Nat) (table : Array K) (point : List E) : E :=
  if point.length < 3 then
    match point with
    | [] => ofK (table.getD 0 0)
    | p0 :: rest => foldLadder (foldLowK table p0) (table.size / 2) rest
  else
    let lowVars := min point.length mleLowVars
    let low := packedEq threads (point.take lowVars)
    let rows : Buf E := fun h ↦
      dotBase low fun l ↦ table.getD (h * 2 ^ lowVars + l) 0
    foldLadder rows (table.size / 2 ^ lowVars) (point.drop lowVars)

private theorem zip_map_range {α β : Type} (f : Nat → α) (g : Nat → β) (n : Nat) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun c ↦ (f c, g c) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- **`dot_base` against the packed `eq` table is the entries' weighted sum**, for at least three
coordinates (a whole number of `Weights8`). -/
theorem dotBase_eqTable (threads : Nat) (r : List E) (hr : 3 ≤ r.length) (k : Nat → K) :
    dotBase (packedEq threads r) k = ∑ l ∈ range (2 ^ r.length), eqWeight r l * ofK (k l) := by
  have h8 : 2 ^ r.length / 8 * 8 = 2 ^ r.length :=
    Nat.div_mul_cancel (pow_dvd_pow 2 hr : 2 ^ 3 ∣ 2 ^ r.length)
  rw [dotBase, FieldE.toE_dotBase, packedEq, List.length_map, List.length_range, zip_map_range,
    List.map_map, sum_map_range]
  conv_rhs => rw [← h8]
  rw [sum_range_mul_blocks]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [mem_range] at hc
  simp only [Function.comp_apply, FieldE.dotTerm, FieldE.Weights8.get_new, F192.toE_ofE,
    FieldE.kOf_lane]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (eqTableM threads r).getD (8 * c + i) 0 *
    ofK (k (8 * c + i))) 8]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [eqTableM_eq, eqTable_getD _ (by omega), Nat.mul_comm c 8]

/-- **The rows' sum**: the weights of the high coordinates against the rows' `dot_base`s are the
weighted sum of the entries. -/
theorem factored_sum (threads : Nat) (t : Array K) (point : List E) {L : Nat}
    (hL : L ≤ point.length) (hL3 : 3 ≤ L) (H : Nat) :
    ∑ h ∈ range H, eqWeight (point.drop L) h *
        dotBase (packedEq threads (point.take L)) (fun l ↦ t.getD (h * 2 ^ L + l) 0) =
      ∑ i ∈ range (H * 2 ^ L), ofK (t.getD i 0) * eqWeight point i := by
  have hlen : (point.take L).length = L := by simp; omega
  rw [sum_range_mul_blocks]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hd := dotBase_eqTable threads (point.take L) (by rw [hlen]; exact hL3)
    (fun l ↦ t.getD (h * 2 ^ L + l) 0)
  rw [hlen] at hd
  rw [hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [mem_range] at hl
  have hdiv : (h * 2 ^ L + l) / 2 ^ L = h := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hl,
      Nat.zero_add]
  have hmod : (h * 2 ^ L + l) % 2 ^ L = l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  conv_rhs => rw [← List.take_append_drop L point, eqWeight_append, hlen, hdiv, hmod]
  ring

/-- **`mle_eval` is the specification's `mleK`.** -/
theorem mleEval_eq (threads : Nat) (table : Array K) (point : List E)
    (ht : table.size = 2 ^ point.length) : mleEval threads table point = mleK table point := by
  by_cases hn : point.length < 3
  · rw [mleEval.eq_def, ite_eq_left hn]
    cases point with
    | nil =>
      simp only [List.length_nil, pow_zero] at ht
      rw [mleK, mleA, List.foldl_nil, getD_map_ofK]
    | cons p0 rest =>
      rw [List.length_cons, pow_succ'] at ht
      have hsz : (foldPairsA p0 (table.map ofK)).size = 2 ^ rest.length := by
        rw [foldPairsA_size, Array.size_map, ht]; omega
      show foldLadder (foldLowK table p0) (table.size / 2) rest = mleA (foldPairsA p0 _) rest
      rw [show table.size / 2 = (foldPairsA p0 (table.map ofK)).size by
        rw [foldPairsA_size, Array.size_map]]
      refine foldLadder_eq rest _ _ hsz fun i hi ↦ ?_
      rw [foldPairsA_size, Array.size_map] at hi
      rw [foldPairsA_getD _ _ (by simpa using hi), getD_map_ofK, getD_map_ofK, foldLowK,
        interpK_eq]
  · rw [mleEval.eq_def, ite_eq_right hn]
    simp only []
    set L := min point.length mleLowVars with hLdef
    have hL : L ≤ point.length := min_le_left _ _
    have hL3 : 3 ≤ L := by rw [hLdef, mleLowVars]; omega
    have hdrop : (point.drop L).length = point.length - L := List.length_drop
    have hsplit : 2 ^ point.length = 2 ^ (point.length - L) * 2 ^ L := by
      rw [← pow_add]; congr 1; omega
    rw [show table.size / 2 ^ L = (Array.ofFn (n := 2 ^ (point.drop L).length) fun h ↦
        dotBase (packedEq threads (point.take L)) fun l ↦ table.getD (h * 2 ^ L + l) 0).size by
        rw [Array.size_ofFn, ht, hsplit, hdrop, Nat.mul_div_cancel _ (Nat.two_pow_pos L)]]
    rw [foldLadder_eq _ _ _ (by simp) (fun i hi ↦ by rw [getD_ofFn _ _ (by simpa using hi)]),
      mleA_eq_sum _ _ (by simp), mleK_eq_sum _ _ ht, hsplit, ← hdrop,
      ← factored_sum threads _ _ hL hL3]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [mem_range] at hh
    rw [getD_ofFn _ _ hh, mul_comm]

/-! ## `mle_eval_par` -/

/-- `mle_eval_par(table, point)` on a pool of `threads` workers, the pool's `map_reduce` over the
rows as a sequential loop: a full table below `PAR_THRESHOLD` by `mle_eval`, an empty one `0`,
otherwise row `h` weighted by the high `eq` table and its `dot_base` against the low one. -/
def mleEvalPar (threads : Nat) (table : Array K) (point : List E) : E :=
  if table.size = 2 ^ point.length ∧ table.size < parThreshold then mleEval threads table point
  else if table.size = 0 then 0
  else
    let lowVars := min point.length mleLowVars
    let low := packedEq threads (point.take lowVars)
    let high := eqTableM threads (point.drop lowVars)
    let eval := fun row ↦
      mulE (high.getD row 0) (dotBase low fun l ↦ table.getD (row * 2 ^ lowVars + l) 0)
    mapReduce (table.size / 2 ^ lowVars) 0 eval (· + ·)

/-- A table zero past its end, to `2^|point|` entries. -/
def padTable (table : Array K) (n : Nat) : Array K := Array.ofFn (n := 2 ^ n) fun i ↦ table.getD i 0

theorem mleK_padTable (table : Array K) (point : List E) :
    mleK (padTable table point.length) point =
      ∑ i ∈ range (2 ^ point.length), ofK (table.getD i 0) * eqWeight point i := by
  rw [mleK_eq_sum _ _ (by simp [padTable])]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [padTable, getD_ofFn _ _ hi]

/-- **`mle_eval_par` is the specification's `mleK`** of the table zero past its end, when the
table is no longer than `2^|point|` and is either full and small, empty, or a whole number of rows
of `2^min(|point|, MLE_LOW_VARS)` entries (the function's assertions). -/
theorem mleEvalPar_eq (threads : Nat) (table : Array K) (point : List E)
    (hle : table.size ≤ 2 ^ point.length)
    (hrows : table.size = 2 ^ point.length ∧ table.size < parThreshold ∨ table.size = 0 ∨
      2 ^ min point.length mleLowVars ∣ table.size) :
    mleEvalPar threads table point = mleK (padTable table point.length) point := by
  rw [mleK_padTable]
  by_cases hsmall : table.size = 2 ^ point.length ∧ table.size < parThreshold
  · rw [mleEvalPar, ite_eq_left hsmall, mleEval_eq _ _ _ hsmall.1, mleK_eq_sum _ _ hsmall.1]
  rw [mleEvalPar, ite_eq_right hsmall]
  by_cases hz : table.size = 0
  · rw [ite_eq_left hz]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [getD_of_ge _ _ (by omega), ofK_zero, zero_mul]
  rw [ite_eq_right hz]
  have hdvd : 2 ^ min point.length mleLowVars ∣ table.size := by
    rcases hrows with h | h | h
    · exact absurd h hsmall
    · exact absurd h hz
    · exact h
  simp only []
  set L := min point.length mleLowVars with hLdef
  have hL : L ≤ point.length := min_le_left _ _
  have hL3 : 3 ≤ L := by
    by_contra h3
    have hLlen : L = point.length := by rw [hLdef, mleLowVars] at *; omega
    have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdvd
    rw [hLlen] at hge
    have heq : table.size = 2 ^ point.length := le_antisymm hle hge
    exact hsmall ⟨heq, by rw [heq, parThreshold]; exact Nat.pow_lt_pow_right (by decide) (by omega)⟩
  have hdrop : (point.drop L).length = point.length - L := List.length_drop
  set H := table.size / 2 ^ L with hH
  have hHL : H * 2 ^ L = table.size := Nat.div_mul_cancel hdvd
  have hHle : H ≤ 2 ^ (point.drop L).length := by
    rw [hdrop]
    apply Nat.div_le_of_le_mul
    rw [← pow_add, show L + (point.length - L) = point.length by omega]
    exact hle
  rw [mapReduce, forRange_add_eq_sum, sum_range_of_zero _ hle (fun i hi ↦ by
    rw [getD_of_ge _ _ hi, ofK_zero, zero_mul]), ← hHL, ← factored_sum threads _ _ hL hL3]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [mem_range] at hh
  rw [mulE_eq, eqTableM_eq, eqTable_getD _ (by omega)]

/-- **`mle_eval_par` under any schedule of the pool**: whichever rows each worker claims, in
whatever order, the reduction is the sequential loop's. -/
theorem mleEvalPar_sched (eval : Nat → E) (H : Nat) (workers : List (List Nat))
    (h : workers.flatten.Perm (List.range H)) :
    mapReduceSched workers 0 eval (· + ·) = mapReduce H 0 eval (· + ·) :=
  mapReduceSched_eq eval H workers h

end

end ProverAsm.Mle
