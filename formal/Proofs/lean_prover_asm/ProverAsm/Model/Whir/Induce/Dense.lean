module

public import ProverAsm.Model.Whir.Induce.Subspace
public import ProverAsm.Model.Whir.Induce.Table
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The dense induction

`induce_basis(log_msg_cols, sks_vks, queries, weights)` (`crates/prover/pcs/src/whir_induce.rs`):
`basis[u] = Σ_i w_i·X_u(x_{q_i})` for `u < 2^m`, `m = log_msg_cols`, with `X_u` the tensor
over the bits of `u` split at `lo = m / 2`: per query the low tensor `low_i(jl)` over
`Ŵ_0 … Ŵ_{lo-1}` is stored transposed, `low[jl·padded + i]`, the queries padded to a multiple of
eight, and the high tensor `high_i(j)` over `Ŵ_lo … Ŵ_{m-1}` end to end, `high[i·2^(m-lo) + j]`
(`extend_tensor_k`). The weights scaled by the high tensor are packed by eights (`packed`, row `j`
of `padded / 8` packs), and output `j·2^lo + jl` is the mixed dot of row `j` of the packs with row
`jl` of `low` (`dot_base`).

`Weights8` and `dot_base` belong to the field library: here a pack is its eight values and the
mixed dot is the exact sum `Σ_i w_i·low_i` (its unreduced accumulation reduced once is that
library's contract). The two `parallel::chunks_mut` sites write disjoint rows (`packed`'s row `j`,
`basis`'s chunk `j` of `2^lo` outputs) from data they only read, so each is its row-major array.

`induceBasis_eq`: with `sks_vks = eval_sk_at_vks(m)`, the output is the specification's
`queryTableA m queries weights`.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover Finset

/-! ## The model -/

/-- `extend_tensor_k(out, s)`: push `1`, then per `x` of `s` the entries from the start on times
`x`, pushed. -/
def extendTensorK (out : Array K) (s : List K) : Array K :=
  let start := out.size
  s.foldl (fun o x ↦ (List.range' start (o.size - start)).foldl (fun o j ↦ o.push (o.getD j 0 * x)) o)
    (out.push 1)

/-- A pack of eight weights, `Weights8`. -/
abbrev Weights8 := Vector E 8

/-- `dot_base(w, low)`: `Σ_i w[i / 8][i mod 8]·low[i]` over the packs' entries. -/
def dotBase (w : Array Weights8) (low : Array K) : E :=
  (List.range (8 * w.size)).foldl (fun acc i ↦
    acc + (w.getD (i / 8) (Vector.replicate 8 0))[i % 8]'(Nat.mod_lt _ (by decide)) * ofK (low.getD i 0)) 0

/-- The queries' low and high tensors: per query `i` its normalized subspace values `sks`, the low
tensor of `sks[..lo]` written to `low[j·padded + i]`, the high tensor of `sks[lo..]` appended to
`high`. -/
def lowHigh (m : Nat) (sksVks : Array K) (queries : List Nat) (padded : Nat) : Array K × Array K :=
  (List.range queries.length).foldl (lowHighStep m sksVks queries padded)
    (Array.replicate (padded <<< (m / 2)) 0, #[])
where
  /-- Query `i`. -/
  lowHighStep (m : Nat) (sksVks : Array K) (queries : List Nat) (padded : Nat)
      (st : Array K × Array K) (i : Nat) : Array K × Array K :=
    let sks := normalizedSksAt (K.ofBits (queries.getD i 0)) sksVks (invertSks sksVks) m
    let tensor := extendTensorK #[] (sks.toList.take (m / 2))
    ((List.range tensor.size).foldl (fun low j ↦ low.set! (j * padded + i) (tensor.getD j 0)) st.1,
      extendTensorK st.2 (sks.toList.drop (m / 2)))

/-- `scaled(i)` at row `j` of the packs: `w_i·high[(i << k) | j]`, zero past the queries. -/
def scaledWeight (weights : List E) (high : Array K) (k i j : Nat) : E :=
  match weights[i]? with
  | some w => w * ofK (high.getD ((i <<< k) ||| j) 0)
  | none => 0

/-- `packed`: row `j < 2^k` of `groups` packs, pack `g` the scaled weights of the queries
`8g .. 8g + 8`. -/
def packWeights (weights : List E) (high : Array K) (k groups : Nat) : Array Weights8 :=
  Array.ofFn (n := groups <<< k) fun idx ↦
    Vector.ofFn fun t ↦ scaledWeight weights high k (8 * (idx.val % groups) + t.val) (idx.val / groups)

/-- `induce_basis(m, sks_vks, queries, weights)`: output `j·2^lo + jl` is the mixed dot of row `j`
of the packs with row `jl` of `low`. -/
def induceBasis (m : Nat) (sksVks : Array K) (queries : List Nat) (weights : List E) : Array E :=
  let lo := m / 2
  let padded := (queries.length + 7) / 8 * 8
  let st := lowHigh m sksVks queries padded
  let groups := padded / 8
  let packed := packWeights weights st.2 (m - lo) groups
  Array.ofFn (n := 2 ^ m) fun idx ↦
    let j := idx.val / 2 ^ lo
    let jl := idx.val % 2 ^ lo
    dotBase (packed.extract (j * groups) (j * groups + groups))
      (st.1.extract (jl * padded) (jl * padded + padded))

/-! ## Arrays and sums -/

theorem array_getD_toList {α : Type} (a : Array α) (i : Nat) (d : α) : a.toList.getD i d = a.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem getD_extract {α : Type} (a : Array α) (s n i : Nat) (d : α) (hi : i < n) (hs : s + n ≤ a.size) :
    (a.extract s (s + n)).getD i d = a.getD (s + i) d := by
  simp [Array.getD_eq_getD_getElem?, show i < min (s + n) a.size - s by omega,
    Array.getElem?_eq_getElem (show s + i < a.size by omega)]

theorem foldl_add_range (f : Nat → E) (n : Nat) (a : E) :
    (List.range n).foldl (fun acc i ↦ acc + f i) a = a + ∑ i ∈ range n, f i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; simp [add_assoc]

/-- A sum over the pairs of two lists of one length, by index. -/
theorem sum_zip_eq (g : E → Nat → E) : ∀ (ws : List E) (qs : List Nat), ws.length = qs.length →
    ((List.zip ws qs).map fun wq ↦ g wq.1 wq.2).sum =
      ∑ i ∈ range qs.length, g (ws.getD i 0) (qs.getD i 0)
  | [], [], _ => by simp
  | w :: ws, q :: qs, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zip_eq g ws qs (by simpa using h),
      List.length_cons, sum_range_succ', add_comm]
    simp
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-! ## The tensors -/

theorem extendTensorK_step (out v : Array K) (x : K) : ∀ k, k ≤ v.size →
    ((List.range' out.size k).foldl (fun o j ↦ o.push (o.getD j 0 * x)) (out ++ v)).toList =
      out.toList ++ v.toList ++ (v.toList.take k).map (· * x)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.toList_push,
      ← array_getD_toList, extendTensorK_step out v x k (by omega), Nat.one_mul]
    have hk' : k < v.toList.length := by simp; omega
    have hget : (out.toList ++ v.toList ++ (v.toList.take k).map (· * x)).getD (out.size + k) 0 =
        v.toList[k] := by
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by simp),
        List.getElem?_append_left (by simpa using hk')]
      simp [Array.getElem?_eq_getElem (show k < v.size by omega)]
    rw [hget, List.take_add_one, List.map_append, List.getElem?_eq_getElem hk']
    simp

/-- **`extend_tensor_k` appends the tensor product**. -/
theorem extendTensorK_eq (out : Array K) (s : List K) : extendTensorK out s = out ++ tensorA s := by
  suffices h : ∀ (s : List K) (v : Array K),
      s.foldl (fun o x ↦ (List.range' out.size (o.size - out.size)).foldl
        (fun o j ↦ o.push (o.getD j 0 * x)) o) (out ++ v) =
        out ++ s.foldl (fun v w ↦ v ++ v.map (· * w)) v by
    rw [extendTensorK, show out.push 1 = out ++ #[1] by simp, h s #[1]]
    rfl
  intro s
  induction s with
  | nil => intro v; rfl
  | cons x s ih =>
    intro v
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    apply Array.toList_inj.mp
    rw [show (out ++ v).size - out.size = v.size by simp, extendTensorK_step out v x v.size le_rfl]
    simp

theorem size_extendTensorK (out : Array K) (s : List K) :
    (extendTensorK out s).size = out.size + 2 ^ s.length := by
  rw [extendTensorK_eq, Array.size_append, (tensorA_spec s).1]

/-! ## The equivalence -/

theorem ofK_mul' (a b : K) : ofK (a * b) = ofK a * ofK b := by
  simp only [← algebraMap_apply_eq_ofK, map_mul]

theorem ofK_zero' : ofK 0 = 0 := by
  simp only [← algebraMap_apply_eq_ofK, map_zero]

/-- The high tensor of a query: `∏_{c < m - lo, j_c} Ŵ_{lo+c}(x_q)`. -/
def highK (lo m j q : Nat) : K := ∏ c ∈ range (m - lo), if j.testBit c then hatAt (lo + c) q else 1

/-- `X_u` split at `lo`: the low tensor at `u mod 2^lo` times the high one at `u / 2^lo`. -/
theorem novelK_split (lo m j jl q : Nat) (hlo : lo ≤ m) (hjl : jl < 2 ^ lo) :
    novelK m (2 ^ lo * j + jl) q = novelK lo jl q * highK lo m j q := by
  rw [novelK, show m = lo + (m - lo) by omega, prod_range_add, novelK, highK,
    show lo + (m - lo) - lo = m - lo by omega]
  congr 1
  · refine prod_congr rfl fun c hc ↦ ?_
    rw [Nat.testBit_two_pow_mul_add _ hjl, ite_of_pos (mem_range.mp hc)]
  · refine prod_congr rfl fun c _ ↦ ?_
    simp only [Nat.testBit_two_pow_mul_add _ hjl, show ¬ (lo + c < lo) by omega, ite_false,
      Nat.add_sub_cancel_left]

/-- The normalized values of a query, as a list. -/
theorem sks_toList (m q : Nat) (hm : m < 64) :
    (normalizedSksAt (K.ofBits q) (evalSkAtVks m) (invertSks (evalSkAtVks m)) m).toList =
      (List.range m).map fun c ↦ hatAt c q := by
  rw [normalizedSksAt_eq m m q hm (by omega), Array.toList_ofFn]
  apply List.ext_getElem <;> simp

theorem mul_add_inj {p j i jl i' : Nat} (hi : i < p) (hi' : i' < p) (h : j * p + i = jl * p + i') :
    j = jl ∧ i = i' := by
  have h1 := congrArg (· / p) h
  have h2 := congrArg (· % p) h
  simp only [Nat.mul_comm _ p, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hi,
    Nat.div_eq_of_lt hi', Nat.add_zero] at h1
  simp only [Nat.mul_comm _ p, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h2
  exact ⟨h1, h2⟩

theorem size_writeColumn (t low : Array K) (padded i : Nat) : ∀ T,
    ((List.range T).foldl (fun low j ↦ low.set! (j * padded + i) (t.getD j 0)) low).size = low.size
  | 0 => rfl
  | T + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, size_writeColumn t low padded i T]

theorem mul_add_lt {i k j X : Nat} (hi : i < k) (hj : j < X) : i * X + j < k * X := by
  have := Nat.mul_le_mul_right X (show i + 1 ≤ k by omega)
  rw [Nat.succ_mul] at this
  omega

/-- Writing a query's low tensor to column `i` of `low`. -/
theorem writeColumn_getD (t low : Array K) (padded i : Nat) (hi : i < padded) : ∀ (T : Nat)
    (jl i' : Nat), i' < padded → T * padded ≤ low.size →
    ((List.range T).foldl (fun low j ↦ low.set! (j * padded + i) (t.getD j 0)) low).getD
        (jl * padded + i') 0 =
      if i' = i ∧ jl < T then t.getD jl 0 else low.getD (jl * padded + i') 0
  | 0, jl, i', _, _ => by simp
  | T + 1, jl, i', hi', hs => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getD_setBang]
    have hsz := size_writeColumn t low padded i T
    by_cases he : T * padded + i = jl * padded + i'
    · obtain ⟨rfl, rfl⟩ := mul_add_inj hi hi' he
      rw [ite_of_pos ⟨rfl, by rw [hsz]; rw [Nat.succ_mul] at hs; omega⟩, ite_of_pos ⟨rfl, by omega⟩]
    · rw [ite_of_neg (fun h ↦ he h.1),
        writeColumn_getD t low padded i hi T jl i' hi' (le_trans (Nat.mul_le_mul_right _ (by omega)) hs)]
      by_cases hc : i' = i ∧ jl < T
      · rw [ite_of_pos hc, ite_of_pos ⟨hc.1, by omega⟩]
      · rw [ite_of_neg hc, ite_of_neg]
        rintro ⟨h1, h2⟩
        exact he (by rw [h1, show jl = T by omega])

/-- The low and high tensors of the first `k` queries. -/
theorem lowHigh_spec (m : Nat) (hm : m < 64) (queries : List Nat) (padded : Nat)
    (hp : queries.length ≤ padded) : ∀ k, k ≤ queries.length →
    let st := (List.range k).foldl (lowHigh.lowHighStep m (evalSkAtVks m) queries padded)
      (Array.replicate (padded <<< (m / 2)) 0, #[])
    st.1.size = padded * 2 ^ (m / 2) ∧
    (∀ jl < 2 ^ (m / 2), ∀ i < padded, st.1.getD (jl * padded + i) 0 =
      if i < k then novelK (m / 2) jl (queries.getD i 0) else 0) ∧
    st.2.size = k * 2 ^ (m - m / 2) ∧
    ∀ i < k, ∀ j < 2 ^ (m - m / 2), st.2.getD (i * 2 ^ (m - m / 2) + j) 0 =
      highK (m / 2) m j (queries.getD i 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [Nat.shiftLeft_eq], fun jl hjl i hi ↦ ?_, by simp, fun i hi ↦ absurd hi (by omega)⟩
    simp only [List.range_zero, List.foldl_nil, Array.getD_eq_getD_getElem?, Array.getElem?_replicate,
      Nat.not_lt_zero, ite_false]
    split <;> rfl
  | succ k ih =>
    intro hk
    obtain ⟨hs1, hl, hs2, hh⟩ := ih (by omega)
    simp only at hs1 hl hs2 hh ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range k).foldl (lowHigh.lowHighStep m (evalSkAtVks m) queries padded)
      (Array.replicate (padded <<< (m / 2)) 0, #[])
    set q := queries.getD k 0
    have hsks := sks_toList m q hm
    have hlo : (List.take (m / 2) ((List.range m).map fun c ↦ hatAt c q)) =
        (List.range (m / 2)).map fun c ↦ hatAt c q := by
      rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    have hhi : (List.drop (m / 2) ((List.range m).map fun c ↦ hatAt c q)) =
        (List.range (m - m / 2)).map fun c ↦ hatAt (m / 2 + c) q := by
      apply List.ext_getElem <;> simp
    have hT := tensorA_spec ((List.range (m / 2)).map fun c ↦ hatAt c q)
    have hH := tensorA_spec ((List.range (m - m / 2)).map fun c ↦ hatAt (m / 2 + c) q)
    simp only [List.length_map, List.length_range] at hT hH
    have hstep : lowHigh.lowHighStep m (evalSkAtVks m) queries padded st k =
        ((List.range (2 ^ (m / 2))).foldl (fun low j ↦ low.set! (j * padded + k)
          ((tensorA ((List.range (m / 2)).map fun c ↦ hatAt c q)).getD j 0)) st.1,
         st.2 ++ tensorA ((List.range (m - m / 2)).map fun c ↦ hatAt (m / 2 + c) q)) := by
      simp only [lowHigh.lowHighStep, ← hT.1]
      rw [hsks, hlo, hhi, extendTensorK_eq, extendTensorK_eq, Array.empty_append]
    rw [hstep]
    simp only [Array.size_append, hH.1]
    refine ⟨?_, fun jl hjl i hi ↦ ?_, by rw [hs2, Nat.add_mul, Nat.one_mul], fun i hi j hj ↦ ?_⟩
    · rw [size_writeColumn, hs1]
    · rw [writeColumn_getD _ _ padded k (by omega) _ jl i hi (by rw [hs1, Nat.mul_comm])]
      by_cases hik : i = k
      · subst hik
        rw [ite_of_pos ⟨rfl, hjl⟩, ite_of_pos (by omega), tensorA_hat_getD _ _ _ hjl]
      · rw [ite_of_neg (fun h ↦ hik h.1), hl jl hjl i hi]
        by_cases hik' : i < k
        · rw [ite_of_pos hik', ite_of_pos (by omega)]
        · rw [ite_of_neg hik', ite_of_neg (by omega)]
    · rw [Array.getD_eq_getD_getElem?]
      by_cases hik : i < k
      · rw [Array.getElem?_append_left (by rw [hs2]; exact mul_add_lt hik hj), ← Array.getD_eq_getD_getElem?,
          hh i hik j hj]
      · obtain rfl : i = k := by omega
        rw [Array.getElem?_append_right (by rw [hs2]; omega), hs2, Nat.add_sub_cancel_left,
          ← Array.getD_eq_getD_getElem?, hH.2 j hj, highK]
        refine prod_congr rfl fun c hc ↦ ?_
        simp [List.getD_eq_getElem?_getD, mem_range.mp hc, q]

theorem shiftLeft_or_eq (i j k : Nat) (hj : j < 2 ^ k) : (i <<< k) ||| j = i * 2 ^ k + j := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.mul_comm i (2 ^ k), Nat.testBit_two_pow_mul_add _ hj,
    Nat.testBit_two_pow_mul]
  by_cases hn : n < k
  · simp [hn, show ¬ k ≤ n by omega]
  · simp [hn, Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega) :
      2 ^ k ≤ 2 ^ n)), show k ≤ n by omega]

theorem dotBase_eq (w : Array Weights8) (low : Array K) :
    dotBase w low = ∑ i ∈ range (8 * w.size),
      (w.getD (i / 8) (Vector.replicate 8 0))[i % 8]'(Nat.mod_lt _ (by decide)) * ofK (low.getD i 0) := by
  rw [dotBase, foldl_add_range, zero_add]

theorem mul_add_lt' {jl X p : Nat} (h : jl < X) : jl * p + p ≤ p * X := by
  have := Nat.mul_le_mul_right p (show jl + 1 ≤ X by omega)
  rw [Nat.succ_mul] at this
  rw [Nat.mul_comm p]
  exact this

/-- Row `j` of the packs against a row of `low`: the scaled weights against the row, entry by
entry. -/
theorem dotBase_packed (groups k j : Nat) (hj : j < 2 ^ k) (weights : List E) (high low : Array K)
    (s padded : Nat) (hp : padded = 8 * groups) (hs : s + padded ≤ low.size) :
    dotBase ((packWeights weights high k groups).extract (j * groups) (j * groups + groups))
        (low.extract s (s + padded)) =
      ∑ i ∈ range padded, scaledWeight weights high k i j * ofK (low.getD (s + i) 0) := by
  subst hp
  have hsize : (packWeights weights high k groups).size = groups * 2 ^ k := by
    simp [packWeights, Nat.shiftLeft_eq]
  have hrow : j * groups + groups ≤ (packWeights weights high k groups).size := by
    rw [hsize, Nat.mul_comm groups]
    have := Nat.mul_le_mul_right groups (show j + 1 ≤ 2 ^ k by omega)
    rwa [Nat.succ_mul] at this
  have hext : ((packWeights weights high k groups).extract (j * groups) (j * groups + groups)).size =
      groups := by simp; omega
  rw [dotBase_eq, hext]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have hg : i / 8 < groups := by omega
  rw [getD_extract _ _ _ _ _ hg hrow, getD_extract _ _ _ _ _ hi' hs]
  congr 1
  have hidx : j * groups + i / 8 < (packWeights weights high k groups).size := by omega
  have hget : (packWeights weights high k groups).getD (j * groups + i / 8) (Vector.replicate 8 0) =
      Vector.ofFn fun t ↦ scaledWeight weights high k (8 * ((j * groups + i / 8) % groups) + t.val)
        ((j * groups + i / 8) / groups) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some]
    simp [packWeights]
  rw [hget, Vector.getElem_ofFn]
  have hmod : (j * groups + i / 8) % groups = i / 8 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
  have hdiv : (j * groups + i / 8) / groups = j := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, Nat.add_zero]
  rw [hmod, hdiv, Nat.div_add_mod]

/-- **The dense induction is the query table**: `induce_basis(m, eval_sk_at_vks(m), queries,
weights)` is `queryTableA m queries weights`, for `m < 64` and as many weights as queries. -/
theorem induceBasis_eq (m : Nat) (hm : m < 64) (queries : List Nat) (weights : List E)
    (hlen : weights.length = queries.length) :
    induceBasis m (evalSkAtVks m) queries weights = queryTableA m queries weights := by
  set n := queries.length with hn
  set lo := m / 2 with hlo_def
  set padded := (n + 7) / 8 * 8 with hpadded
  set groups := padded / 8 with hgroups
  have hpad : n ≤ padded := by omega
  have hpg : padded = 8 * groups := by omega
  have hlo : lo ≤ m := by omega
  obtain ⟨hs1, hl, hs2, hh⟩ := lowHigh_spec m hm queries padded hpad n le_rfl
  have hs1' : (lowHigh m (evalSkAtVks m) queries padded).1.size = padded * 2 ^ lo := hs1
  have hl' : ∀ jl < 2 ^ lo, ∀ i < padded, (lowHigh m (evalSkAtVks m) queries padded).1.getD
      (jl * padded + i) 0 = if i < n then novelK lo jl (queries.getD i 0) else 0 := hl
  have hh' : ∀ i < n, ∀ j < 2 ^ (m - lo), (lowHigh m (evalSkAtVks m) queries padded).2.getD
      (i * 2 ^ (m - lo) + j) 0 = highK lo m j (queries.getD i 0) := hh
  have hentry : ∀ u, u < 2 ^ m → (induceBasis m (evalSkAtVks m) queries weights).getD u 0 =
      (queryTableA m queries weights).getD u 0 := by
    intro u hu
    set j := u / 2 ^ lo with hj_def
    set jl := u % 2 ^ lo with hjl_def
    have hjl : jl < 2 ^ lo := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm2 : 2 ^ m = 2 ^ lo * 2 ^ (m - lo) := by rw [← pow_add]; congr 1; omega
    have hj : j < 2 ^ (m - lo) := by
      rw [hj_def, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hm2]; exact hu
    have hu' : u = 2 ^ lo * j + jl := (Nat.div_add_mod u (2 ^ lo)).symm
    rw [queryTableA_getD m queries weights u hu, sum_zip_eq (fun w q ↦ w * ofK (novelK m u q)) weights queries hlen]
    have hentry0 : (induceBasis m (evalSkAtVks m) queries weights).getD u 0 =
        dotBase ((packWeights weights (lowHigh m (evalSkAtVks m) queries padded).2 (m - lo) groups).extract
          (j * groups) (j * groups + groups))
          ((lowHigh m (evalSkAtVks m) queries padded).1.extract (jl * padded) (jl * padded + padded)) := by
      simp only [induceBasis, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hu, dite_true,
        Option.getD_some]
      rfl
    rw [hentry0, dotBase_packed groups (m - lo) j hj _ _ _ _ _ hpg (by rw [hs1']; exact mul_add_lt' hjl)]
    rw [← sum_range_add_sum_Ico _ hpad, sum_eq_zero (s := Ico n padded), add_zero]
    · refine sum_congr rfl fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      have hw : weights[i]? = some (weights.getD i 0) := by
        rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hl' jl hjl i (by omega), ite_of_pos hi', scaledWeight, hw]
      simp only
      rw [shiftLeft_or_eq _ _ _ hj, hh' i hi' j hj, mul_assoc, ← ofK_mul', mul_comm (highK _ _ _ _),
        ← novelK_split lo m j jl _ hlo hjl, ← hu']
    · intro i hi
      have hi' := mem_Ico.mp hi
      rw [hl' jl hjl i hi'.2, ite_of_neg (by omega), ofK_zero', mul_zero]
  apply Array.ext
  · simp [size_queryTableA, induceBasis]
  · intro u h1 h2
    have hu : u < 2 ^ m := by simpa [size_queryTableA] using h2
    have := hentry u hu
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this

end ProverAsm.Model.Whir.Induce

end
