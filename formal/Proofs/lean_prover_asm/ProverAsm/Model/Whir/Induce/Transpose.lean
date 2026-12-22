module

public import ProverAsm.Model.Whir.Induce.Dense
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The transposed NTT, step by step

The sparse induction (`transpose_forward_ntt_sparse_ext`, `crates/prover/pcs/src/whir_induce.rs`)
applies `F^T`, the transpose of the forward NTT, to the queries' weights scattered on the domain.
Its step `s` acts on blocks of `2^(s+1)` positions: the transposed butterfly of the twiddle `t`
(`transpose_butterfly_ext`) maps the halves `(a, b)` to `(a + b, t·(a + b) + b)`, elementwise.

After the steps below `s`, position `p` holds `partialT L s p`: the sum, over the nonzeros `(q, w)`
of `L` in the block of `2^s` positions of `p`, of `w·X_u(x_q)`, `u = p mod 2^s` and `X_u` over
`Ŵ_0 … Ŵ_{s-1}`. A step keeps this form (`partialT_top`, `partialT_bot`): in a block `B` of
`2^(s+1)` positions `Ŵ_s(x_q)` is the block's twiddle `t = Ŵ_s(x_{B·2^(s+1)})` in the top half and
`t + 1` in the bottom half (`hatAt_block_pos`). A block without a nonzero holds zeros
(`partialT_eq_zero`), so a sparse step may skip it. Summed over the `2^R` replicas of the message
domain, step `κ`'s values are the query table (`sum_partialT`).
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover Finset

/-! ## The butterfly -/

/-- `transpose_butterfly_ext(t, top, bot)` on the halves `[lo, lo + half)` and
`[lo + half, lo + 2·half)` of `data`: `top += bot` at `t = 0`; else per pair `s = a + b`,
`top = s`, `bot = t·s + b` (`transpose_butterfly_lanes` on the elements' words, which is `t·s`
limb by limb). -/
def transposeButterflyExt (t : K) (data : Array E) (lo half : Nat) : Array E :=
  if t = 0 then
    (List.range half).foldl (fun d j ↦ d.set! (lo + j) (d.getD (lo + j) 0 + d.getD (lo + half + j) 0)) data
  else (List.range half).foldl (bfStep t lo half) data
where
  /-- Pair `j`: `s = a + b`, `top = s`, `bot = t·s + b`. -/
  bfStep (t : K) (lo half : Nat) (d : Array E) (j : Nat) : Array E :=
    let s := d.getD (lo + j) 0 + d.getD (lo + half + j) 0
    (d.set! (lo + j) s).set! (lo + half + j) (ofK t * s + d.getD (lo + half + j) 0)

theorem getD_setBang_E (a : Array E) (i n : Nat) (v : E) :
    (a.set! i v).getD n 0 = if i = n ∧ i < a.size then v else a.getD n 0 := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = n
  · subst h
    by_cases hi : i < a.size <;> simp [hi]
  · simp [h]

theorem size_foldl_E {α : Type} (f : Array E → α → Array E) (h : ∀ d a, (f d a).size = d.size) :
    ∀ (l : List α) (d : Array E), (l.foldl f d).size = d.size
  | [], _ => rfl
  | a :: l, d => by rw [List.foldl_cons, size_foldl_E f h l, h]

theorem size_transposeButterflyExt (t : K) (data : Array E) (lo half : Nat) :
    (transposeButterflyExt t data lo half).size = data.size := by
  unfold transposeButterflyExt
  split <;> exact size_foldl_E _ (fun d j ↦ by simp [transposeButterflyExt.bfStep]) _ _

/-- The butterfly's value at `p` after the pairs below `n`. -/
def bfAfter (t : K) (data : Array E) (lo half n p : Nat) : E :=
  if lo ≤ p ∧ p < lo + n then data.getD p 0 + data.getD (p + half) 0
  else if lo + half ≤ p ∧ p < lo + half + n then
    ofK t * (data.getD (p - half) 0 + data.getD p 0) + data.getD p 0
  else data.getD p 0

theorem transposeButterflyExt_loop (t : K) (data : Array E) (lo half : Nat)
    (hs : lo + 2 * half ≤ data.size) : ∀ n, n ≤ half → ∀ p,
    ((List.range n).foldl (transposeButterflyExt.bfStep t lo half) data).getD p 0 =
      bfAfter t data lo half n p
  | 0, _, p => by
    simp only [List.range_zero, List.foldl_nil, bfAfter, Nat.add_zero]
    split_ifs <;> first | omega | rfl
  | n + 1, hn, p => by
    have ih := transposeButterflyExt_loop t data lo half hs n (by omega)
    have hsz := size_foldl_E (transposeButterflyExt.bfStep t lo half)
      (fun d j ↦ by simp [transposeButterflyExt.bfStep]) (List.range n) data
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      transposeButterflyExt.bfStep]
    have h1 : bfAfter t data lo half n (lo + n) = data.getD (lo + n) 0 := by
      unfold bfAfter; rw [ite_of_neg (by omega), ite_of_neg (by omega)]
    have h2 : bfAfter t data lo half n (lo + half + n) = data.getD (lo + half + n) 0 := by
      unfold bfAfter; rw [ite_of_neg (by omega), ite_of_neg (by omega)]
    rw [getD_setBang_E, getD_setBang_E]
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsz, ih, h1, h2]
    by_cases hp1 : p = lo + half + n
    · subst hp1
      rw [ite_of_pos ⟨rfl, by omega⟩]
      unfold bfAfter
      rw [ite_of_neg (by omega), ite_of_pos (by omega), show lo + half + n - half = lo + n by omega]
    · rw [ite_of_neg (fun h ↦ hp1 h.1.symm)]
      by_cases hp0 : p = lo + n
      · subst hp0
        rw [ite_of_pos ⟨rfl, by omega⟩]
        unfold bfAfter
        rw [ite_of_pos (by omega), show lo + n + half = lo + half + n by omega]
      · rw [ite_of_neg (fun h ↦ hp0 h.1.symm)]
        unfold bfAfter
        split_ifs <;> first | omega | exact rfl
  
theorem setBang_getD_self (d : Array E) (b : Nat) : d.set! b (d.getD b 0) = d := by
  simp only [Array.set!_eq_setIfInBounds]
  by_cases h : b < d.size
  · apply Array.ext (by simp)
    intro j h1 h2
    rw [Array.getElem_setIfInBounds]
    split
    · subst_vars; simp
    · rfl
  · simp [Array.setIfInBounds, h]

/-- At `t = 0` the pair's step is `bfStep`'s: the bottom keeps its value. -/
theorem zeroStep_eq (lo half : Nat) (hh : 0 < half) : ∀ n, n ≤ half → ∀ data : Array E,
    (List.range n).foldl (fun d j ↦ d.set! (lo + j) (d.getD (lo + j) 0 + d.getD (lo + half + j) 0)) data =
      (List.range n).foldl (transposeButterflyExt.bfStep 0 lo half) data
  | 0, _, _ => rfl
  | n + 1, hn, data => by
    rw [List.range_succ, List.foldl_append, List.foldl_append, zeroStep_eq lo half hh n (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, transposeButterflyExt.bfStep, ofK_zero', zero_mul,
      zero_add]
    generalize (List.range n).foldl (transposeButterflyExt.bfStep 0 lo half) data = D
    set S := D.getD (lo + n) 0 + D.getD (lo + half + n) 0
    have key : (D.set! (lo + n) S).getD (lo + half + n) 0 = D.getD (lo + half + n) 0 := by
      rw [getD_setBang_E, ite_of_neg (fun h ↦ by omega)]
    rw [← key, setBang_getD_self]

/-- **The transposed butterfly, entry by entry**: the top half `a + b`, the bottom half
`t·(a + b) + b`, the rest unchanged, for halves inside the array. -/
theorem transposeButterflyExt_getD (t : K) (data : Array E) (lo half p : Nat)
    (hs : lo + 2 * half ≤ data.size) :
    (transposeButterflyExt t data lo half).getD p 0 = bfAfter t data lo half half p := by
  unfold transposeButterflyExt
  split
  · rename_i ht
    subst ht
    rcases Nat.eq_zero_or_pos half with hh | hh
    · subst hh
      simp only [List.range_zero, List.foldl_nil, bfAfter, Nat.add_zero]
      split_ifs <;> first | omega | exact rfl
    · rw [zeroStep_eq lo half hh half le_rfl, transposeButterflyExt_loop 0 data lo half hs half le_rfl p]
  · exact transposeButterflyExt_loop t data lo half hs half le_rfl p

/-! ## The partial transform -/

/-- `X_u(x_q)` times `w` if `q` is in the block of `2^s` positions of `p`, `u = p mod 2^s`. -/
def termT (s p : Nat) (qw : Nat × E) : E :=
  if qw.1 >>> s = p >>> s then qw.2 * ofK (novelK s (p % 2 ^ s) qw.1) else 0

/-- The values after the steps below `s`, at position `p`. -/
def partialT (L : List (Nat × E)) (s p : Nat) : E := (L.map (termT s p)).sum

theorem ofK_add' (a b : K) : ofK (a + b) = ofK a + ofK b := by
  simp only [← algebraMap_apply_eq_ofK, map_add]

theorem ofK_one' : ofK 1 = 1 := by
  simp only [← algebraMap_apply_eq_ofK, map_one]

theorem novelK_succ (s u q : Nat) :
    novelK (s + 1) u q = novelK s u q * if u.testBit s then hatAt s q else 1 := by
  rw [novelK, prod_range_succ, novelK]

theorem novelK_low (s u q : Nat) (hu : u < 2 ^ s) : novelK (s + 1) u q = novelK s u q := by
  rw [novelK_succ, Nat.testBit_lt_two_pow hu]; simp

theorem novelK_high (s u q : Nat) (hu : u < 2 ^ s) :
    novelK (s + 1) (2 ^ s + u) q = novelK s u q * hatAt s q := by
  have hsplit : 2 ^ s + u = 2 ^ s * 1 + u := by rw [Nat.mul_one]
  have hb : ∀ c < s, (2 ^ s + u).testBit c = u.testBit c := fun c hc ↦ by
    rw [hsplit, Nat.testBit_two_pow_mul_add _ hu, ite_of_pos hc]
  have htop : (2 ^ s + u).testBit s = true := by
    rw [hsplit, Nat.testBit_two_pow_mul_add _ hu, ite_of_neg (by omega), Nat.sub_self]
    rfl
  rw [novelK_succ, htop, ite_of_pos rfl, novelK, novelK]
  congr 1
  exact prod_congr rfl fun c hc ↦ by rw [hb c (mem_range.mp hc)]

theorem sum_map_mul_left' {α : Type} (l : List α) (f : α → E) (c : E) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, mul_add]

theorem div_mod_two_pow (a v s : Nat) (hv : v < 2 ^ s) :
    (a * 2 ^ s + v) >>> s = a ∧ (a * 2 ^ s + v) % 2 ^ s = v := by
  rw [Nat.shiftRight_eq_div_pow]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hv, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

/-- **A step keeps the form, termwise**: in block `B` of `2^(s+1)` positions, top `u < 2^s` and
bottom `2^s + u`, with the block's twiddle `t = Ŵ_s(x_{B·2^(s+1)})`. -/
theorem termT_step (s B u : Nat) (hs : s < 64) (hu : u < 2 ^ s) (qw : Nat × E) :
    termT (s + 1) (B * 2 ^ (s + 1) + u) qw =
        termT s (B * 2 ^ (s + 1) + u) qw + termT s (B * 2 ^ (s + 1) + 2 ^ s + u) qw ∧
      termT (s + 1) (B * 2 ^ (s + 1) + 2 ^ s + u) qw =
        ofK (hatAt s (B * 2 ^ (s + 1))) *
            (termT s (B * 2 ^ (s + 1) + u) qw + termT s (B * 2 ^ (s + 1) + 2 ^ s + u) qw) +
          termT s (B * 2 ^ (s + 1) + 2 ^ s + u) qw := by
  obtain ⟨q, w⟩ := qw
  have hP : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
  have hu1 : u < 2 ^ (s + 1) := by omega
  have hu2 : 2 ^ s + u < 2 ^ (s + 1) := by omega
  have e0 := div_mod_two_pow B u (s + 1) hu1
  have e1 := div_mod_two_pow B (2 ^ s + u) (s + 1) hu2
  have f0 := div_mod_two_pow (2 * B) u s hu
  have f1 := div_mod_two_pow (2 * B + 1) u s hu
  rw [show (2 * B) * 2 ^ s + u = B * 2 ^ (s + 1) + u by rw [hP]; ring] at f0
  rw [show (2 * B + 1) * 2 ^ s + u = B * 2 ^ (s + 1) + 2 ^ s + u by rw [hP]; ring] at f1
  rw [show B * 2 ^ (s + 1) + 2 ^ s + u = B * 2 ^ (s + 1) + (2 ^ s + u) by ring] at f1 ⊢
  -- `q` as `Q·2^s + v`.
  obtain ⟨Q, v, hv, rfl⟩ : ∃ Q v, v < 2 ^ s ∧ q = Q * 2 ^ s + v :=
    ⟨q / 2 ^ s, q % 2 ^ s, Nat.mod_lt _ (Nat.two_pow_pos s), (Nat.div_add_mod' q _).symm⟩
  have hq0 := (div_mod_two_pow Q v s hv).1
  have hq1 : (Q * 2 ^ s + v) >>> (s + 1) = Q / 2 := by
    rw [Nat.shiftRight_add, hq0, Nat.shiftRight_one]
  simp only [termT, e0.1, e0.2, e1.1, e1.2, f0.1, f0.2, f1.1, f1.2, hq0, hq1, novelK_low s u _ hu,
    novelK_high s u _ hu]
  by_cases hB : Q / 2 = B
  · -- `q` in the block: `Ŵ_s(x_q)` is `t` or `t + 1`.
    have hhat : hatAt s (Q * 2 ^ s + v) = hatAt s (B * 2 ^ (s + 1)) + if Q % 2 = 0 then 0 else 1 := by
      have hr : (Q % 2) * 2 ^ s + v < 2 ^ (s + 1) := by
        have := Nat.mod_lt Q (show 0 < 2 by decide)
        rw [hP]
        have : Q % 2 * 2 ^ s ≤ 1 * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
        omega
      have hqB : Q * 2 ^ s + v = B * 2 ^ (s + 1) + ((Q % 2) * 2 ^ s + v) := by
        rw [← hB, hP]
        conv_lhs => rw [← Nat.div_add_mod Q 2]
        ring
      rw [hqB, hatAt_block_pos s B _ hs hr]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one Q with h2 | h2
      · rw [ite_of_pos (by rw [h2]; simpa using hv), ite_of_pos h2]
      · rw [ite_of_neg (by rw [h2]; omega), ite_of_neg (by omega)]
    rw [ite_of_pos hB, ite_of_pos hB, hhat]
    rcases Nat.mod_two_eq_zero_or_one Q with h2 | h2
    · rw [ite_of_pos (show Q = 2 * B by omega), ite_of_neg (show ¬ Q = 2 * B + 1 by omega),
        ite_of_pos h2]
      refine ⟨by ring, ?_⟩
      rw [ofK_mul', ofK_add', ofK_zero']; ring
    · rw [ite_of_neg (show ¬ Q = 2 * B by omega), ite_of_pos (show Q = 2 * B + 1 by omega),
        ite_of_neg (by omega)]
      refine ⟨by ring, ?_⟩
      rw [ofK_mul', ofK_add', ofK_one']; ring
  · rw [ite_of_neg hB, ite_of_neg hB, ite_of_neg (show ¬ Q = 2 * B by omega),
      ite_of_neg (show ¬ Q = 2 * B + 1 by omega)]
    exact ⟨by ring, by ring⟩

/-- **A step keeps the form**: the top half of block `B` the sum of the halves, the bottom half
the twiddle times the sum plus the bottom. -/
theorem partialT_step (L : List (Nat × E)) (s B u : Nat) (hs : s < 64) (hu : u < 2 ^ s) :
    partialT L (s + 1) (B * 2 ^ (s + 1) + u) =
        partialT L s (B * 2 ^ (s + 1) + u) + partialT L s (B * 2 ^ (s + 1) + 2 ^ s + u) ∧
      partialT L (s + 1) (B * 2 ^ (s + 1) + 2 ^ s + u) =
        ofK (hatAt s (B * 2 ^ (s + 1))) *
            (partialT L s (B * 2 ^ (s + 1) + u) + partialT L s (B * 2 ^ (s + 1) + 2 ^ s + u)) +
          partialT L s (B * 2 ^ (s + 1) + 2 ^ s + u) := by
  simp only [partialT]
  constructor
  · rw [← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun qw _ ↦ (termT_step s B u hs hu qw).1)
  · rw [← List.sum_map_add, ← sum_map_mul_left', ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun qw _ ↦ (termT_step s B u hs hu qw).2)

/-- A block of `2^s` positions without a nonzero holds zero. -/
theorem partialT_eq_zero (L : List (Nat × E)) (s p : Nat) (h : ∀ qw ∈ L, qw.1 >>> s ≠ p >>> s) :
    partialT L s p = 0 := by
  rw [partialT, List.sum_eq_zero]
  intro x hx
  obtain ⟨qw, hqw, rfl⟩ := List.mem_map.mp hx
  rw [termT, ite_of_neg (h qw hqw)]

/-- Before the steps: the values at their positions. -/
theorem termT_zero (p : Nat) (qw : Nat × E) : termT 0 p qw = if qw.1 = p then qw.2 else 0 := by
  simp [termT, novelK, ofK_one']

theorem partialT_cons (qw : Nat × E) (L : List (Nat × E)) (s p : Nat) :
    partialT (qw :: L) s p = termT s p qw + partialT L s p := by
  simp [partialT]

/-- **The replicas summed**: step `κ`'s values at `u` in the `2^R` replicas add up to
`Σ w·X_u(x_q)`, for nonzeros inside the domain of `2^(κ+R)` positions. -/
theorem sum_partialT (L : List (Nat × E)) (κ R u : Nat) (hu : u < 2 ^ κ)
    (hL : ∀ qw ∈ L, qw.1 < 2 ^ (κ + R)) :
    ∑ r ∈ range (2 ^ R), partialT L κ (r * 2 ^ κ + u) =
      (L.map fun qw ↦ qw.2 * ofK (novelK κ u qw.1)).sum := by
  induction L with
  | nil => simp [partialT]
  | cons qw L ih =>
    simp only [partialT_cons, sum_add_distrib, List.map_cons, List.sum_cons]
    rw [ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)]
    congr 1
    have hq : qw.1 >>> κ < 2 ^ R := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos κ), ← pow_add,
        Nat.add_comm R]
      exact hL qw (List.mem_cons_self ..)
    have ht : ∀ r, termT κ (r * 2 ^ κ + u) qw =
        if qw.1 >>> κ = r then qw.2 * ofK (novelK κ u qw.1) else 0 := fun r ↦ by
      rw [termT, (div_mod_two_pow r u κ hu).1, (div_mod_two_pow r u κ hu).2]
    simp only [ht]
    rw [sum_ite_eq, ite_of_pos (mem_range.mpr hq)]

end ProverAsm.Model.Whir.Induce

end
