module

public import Spec.Prover.Whir
public import Common.FieldLaws
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The query table, entry by entry

The specification's query table `queryTableA m queries weights` at entry `u < 2^m` is
`Σ_q w_q·X_u(x_q)`, `X_u(x_q) = ∏_{c < m, u_c} Ŵ_c(x_q)` (`novelK`): `queryTableA_getD`. Both
induction paths of the prover are proved equal to this form. Here sums are `Finset` sums and
lists' sums.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover Finset

/-- `X_u(x_q) = ∏_{c < m, u_c} Ŵ_c(x_q)`, the novel basis on `m` variables at the word `q`. -/
def novelK (m u q : Nat) : K := ∏ c ∈ range m, if u.testBit c then hatAt c q else 1

theorem tensorA_aux : ∀ (ws pre : List K) (v : Array K), v.size = 2 ^ pre.length →
    (∀ i < 2 ^ pre.length, v.getD i 0 =
      ∏ c ∈ range pre.length, if i.testBit c then pre.getD c 0 else 1) →
    (ws.foldl (fun v w ↦ v ++ v.map (· * w)) v).size = 2 ^ (pre ++ ws).length ∧
      ∀ i < 2 ^ (pre ++ ws).length, (ws.foldl (fun v w ↦ v ++ v.map (· * w)) v).getD i 0 =
        ∏ c ∈ range (pre ++ ws).length, if i.testBit c then (pre ++ ws).getD c 0 else 1
  | [], pre, v, hs, hv => by simp only [List.foldl_nil, List.append_nil]; exact ⟨hs, hv⟩
  | w :: ws, pre, v, hs, hv => by
    rw [List.foldl_cons, show pre ++ w :: ws = (pre ++ [w]) ++ ws by simp]
    refine tensorA_aux ws (pre ++ [w]) _ (by simp [hs, pow_succ, mul_two]) fun i hi ↦ ?_
    simp only [List.length_append, List.length_singleton] at hi ⊢
    rw [prod_range_succ]
    have hgetD : ∀ c ∈ range pre.length, (pre ++ [w]).getD c 0 = pre.getD c 0 := fun c hc ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (mem_range.mp hc)]
    rw [prod_congr rfl fun c hc ↦ by rw [hgetD c hc]]
    have hlast : (pre ++ [w]).getD pre.length 0 = w := by simp [List.getD_eq_getElem?_getD]
    rw [hlast]
    by_cases hlo : i < 2 ^ pre.length
    · rw [Nat.testBit_lt_two_pow hlo, Array.getD_eq_getD_getElem?, Array.getElem?_append_left
        (by rw [hs]; exact hlo), ← Array.getD_eq_getD_getElem?, hv i hlo]
      simp
    · have hi' : i - 2 ^ pre.length < 2 ^ pre.length := by rw [pow_succ] at hi; omega
      have hsplit : i = 2 ^ pre.length * 1 + (i - 2 ^ pre.length) := by omega
      have hbits : ∀ c < pre.length, i.testBit c = (i - 2 ^ pre.length).testBit c := by
        intro c hc
        conv_lhs => rw [hsplit]
        rw [Nat.testBit_two_pow_mul_add _ hi']
        simp [hc]
      have htop : i.testBit pre.length = true := by
        rw [hsplit, Nat.testBit_two_pow_mul_add _ hi']
        simp
      rw [htop, Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by rw [hs]; omega),
        Array.getElem?_map, hs]
      have hv' := hv _ hi'
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hs]; exact hi')] at hv'
      rw [Array.getElem?_eq_getElem (by rw [hs]; exact hi')]
      simp only [Option.map_some, Option.getD_some, ite_true]
      simp only [Option.getD_some] at hv'
      rw [hv']
      congr 1
      exact prod_congr rfl fun c hc ↦ by rw [hbits c (mem_range.mp hc)]

/-- The tensor product's entries: entry `i` is `∏_{c : i_c} w_c`. -/
theorem tensorA_spec (ws : List K) :
    (tensorA ws).size = 2 ^ ws.length ∧ ∀ i < 2 ^ ws.length,
      (tensorA ws).getD i 0 = ∏ c ∈ range ws.length, if i.testBit c then ws.getD c 0 else 1 := by
  have := tensorA_aux ws [] #[1] (by simp) fun i hi ↦ by
    obtain rfl : i = 0 := by simpa using hi
    simp
  simp only [List.nil_append] at this
  exact this

theorem tensorA_hat_getD (m q i : Nat) (hi : i < 2 ^ m) :
    (tensorA ((List.range m).map fun c ↦ hatAt c q)).getD i 0 = novelK m i q := by
  obtain ⟨_, hte⟩ := tensorA_spec ((List.range m).map fun c ↦ hatAt c q)
  simp only [List.length_map, List.length_range] at hte
  rw [hte i hi, novelK]
  refine prod_congr rfl fun c hc ↦ ?_
  have hc' := mem_range.mp hc
  simp [List.getD_eq_getElem?_getD, hc']

theorem queryTableA_aux (m : Nat) : ∀ (L : List (E × Nat)) (acc : Array E), acc.size = 2 ^ m →
    (L.foldl (fun acc wq ↦
        Array.zipWith (fun a b ↦ a + wq.1 * ofK b) acc
          (tensorA ((List.range m).map fun c ↦ hatAt c wq.2))) acc).size = 2 ^ m ∧
    ∀ i < 2 ^ m, (L.foldl (fun acc wq ↦
        Array.zipWith (fun a b ↦ a + wq.1 * ofK b) acc
          (tensorA ((List.range m).map fun c ↦ hatAt c wq.2))) acc).getD i 0 =
      acc.getD i 0 + (L.map fun wq ↦ wq.1 * ofK (novelK m i wq.2)).sum
  | [], acc, hs => by simpa using hs
  | wq :: L, acc, hs => by
    obtain ⟨ht, _⟩ := tensorA_spec ((List.range m).map fun c ↦ hatAt c wq.2)
    simp only [List.length_map, List.length_range] at ht
    have hsz : (Array.zipWith (fun a b ↦ a + wq.1 * ofK b) acc
        (tensorA ((List.range m).map fun c ↦ hatAt c wq.2))).size = 2 ^ m := by
      simp [hs, ht]
    obtain ⟨h1, h2⟩ := queryTableA_aux m L _ hsz
    refine ⟨h1, fun i hi ↦ ?_⟩
    rw [List.foldl_cons, h2 i hi, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    have hia : i < acc.size := by rw [hs]; exact hi
    have hit : i < (tensorA ((List.range m).map fun c ↦ hatAt c wq.2)).size := by rw [ht]; exact hi
    rw [← tensorA_hat_getD m wq.2 i hi]
    simp [hia, hit]

/-- **The query table's entry `u`**: `Σ_q w_q·X_u(x_q)`, over the pairs of `weights` and
`queries`. -/
theorem queryTableA_getD (m : Nat) (queries : List Nat) (weights : List E) (u : Nat)
    (hu : u < 2 ^ m) :
    (queryTableA m queries weights).getD u 0 =
      ((List.zip weights queries).map fun wq ↦ wq.1 * ofK (novelK m u wq.2)).sum := by
  rw [queryTableA, (queryTableA_aux m _ _ (by simp)).2 u hu]
  simp [hu]

theorem size_queryTableA (m : Nat) (queries : List Nat) (weights : List E) :
    (queryTableA m queries weights).size = 2 ^ m :=
  (queryTableA_aux m _ _ (by simp)).1

end ProverAsm.Model.Whir.Induce

end
