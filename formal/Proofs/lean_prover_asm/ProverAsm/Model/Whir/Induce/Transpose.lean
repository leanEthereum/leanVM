module

public import ProverAsm.Model.Whir.Induce.Dense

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

end ProverAsm.Model.Whir.Induce

end
