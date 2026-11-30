/-
  LeanVM.Protocol.Whir.Fast.Erasure

  Erasure interpolation through the additive transforms, and the decoder it gives.
-/

module

public import LeanVM.Protocol.Whir.Fast.Descent
public import LeanVM.Protocol.Whir.Fast.Derivative
public import LeanVM.Protocol.Whir.Fast.Locator
import Mathlib.LinearAlgebra.Lagrange
import LeanVM.ToMathlib.Array

/-!
# Erasure decoding

On `U_N` (`x_p = K.ofBits p`, `N < 64`), the polynomial `f` of degree below `|T|` through values
`w` on the columns `T` comes from transforms only. Let `L = ∏_{t ∈ T} (X − x_t)` (the product tree
on the `|T|` points, its `2^ℓ > |T|` coefficients evaluated on `U_N`: `locator`, `locVals`),
`π = ∏_{e ∉ T} (X − x_e)` the erasures' locator and `Z = π·L = ∏_p (X − x_p)` the subspace
polynomial `W_N`, whose derivative is a constant `z` (`W_N` is additive). Then
`G = f·π/z` has degree below `2^N`, the value `w/L'` on `T` (where `z = π·L'`) and `0` off `T`,
so it is the inverse transform of those values (`scaledVals`); at an erasure `e`,
`G'(e) = f(e)·π'(e)/z` and `z = π'(e)·L(e)`, so `f(e) = G'(e)·L(e)` (`limbInterp_eq`). The test
`x_p ∈ T` is `L(x_p) = 0`. Over `E`, limb by limb (`erasureInterp`, `interp_erasureInterp`).

Every function takes the tables `ht = hatTable` (the twiddles) and `dc = derivConsts` (the
derivative), built once by the caller. With them, decoding on subsets (`erasureDecWith ht dc`)
meets the descent's contract (`decSpec_erasureDecWith`): it is one-error decoding.
`descendTraceE` is the descent with this decoder, both tables built once.
-/

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Polynomial
open LeanVM.Prover (hatTable)

@[expose] public section

/-! ## One limb -/

/-- The values on `U_N` of `L = ∏_{t ∈ T} (X − x_t)` and of `L'`: the product tree on the `|T|`
points, `ℓ = ⌊log₂|T|⌋ + 1` levels, its `2^ℓ` coefficients evaluated on `U_N` (`N ≥ ℓ`; the first
`2^N` values otherwise). -/
def locVals (ht : Array (Array K)) (dc : Array K) (N : ℕ) (T : List ℕ) : Array K × Array K :=
  let ℓ := T.length.log2 + 1
  let loc := locator ht ℓ (T.map K.ofBits).toArray
  let c := Array.ofFn (n := 2 ^ ℓ) fun j ↦ loc.getD j 0
  (evalOn ht ℓ (N - ℓ) c, evalOn ht ℓ (N - ℓ) (novelDeriv dc ℓ c))

/-- The values on `U_N` of `G`: `w/L'` on the zeros of `L`, `0` off them. -/
def scaledVals (N : ℕ) (Lv dLv w : Array K) : Array K :=
  Array.ofFn (n := 2 ^ N) fun p ↦
    if Lv.getD p 0 = 0 then w.getD p 0 * (dLv.getD p 0)⁻¹ else 0

/-- **Erasure interpolation of one limb**: with `(Lv, dLv)` the locator's values (`locVals`), the
values on `U_N` of the polynomial through `w` on the zeros of `L`: `w` there, `G'·L` off them. -/
def limbInterp (ht : Array (Array K)) (dc : Array K) (N : ℕ) (Lv dLv w : Array K) : Array K :=
  let gd := evalOn ht N 0 (novelDeriv dc N (interp N (scaledVals N Lv dLv w)))
  Array.ofFn (n := 2 ^ N) fun p ↦
    let l := Lv.getD p 0
    if l = 0 then w.getD p 0 else gd.getD p 0 * l

theorem prod_range_getD (l : List K) :
    ∏ i ∈ Finset.range l.length, (X - C (l.getD i 0)) = (l.map fun a ↦ X - C a).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, ← ih, mul_comm]
    rfl

theorem X_sub_C_eq (a : K) : (X - C a : K[X]) = X + C a := by
  rw [sub_eq_add_neg, ← C_neg, CharTwo.neg_eq]

section

variable {N : ℕ}

/-- The locator's polynomial is `L`, on `2^N > |T|` coefficients. -/
theorem novelPoly_locVals {T : List ℕ} (hT : T.Nodup) (hN : N < 64) (hlen : T.length < 2 ^ N) :
    novelPoly (Array.ofFn (n := 2 ^ N) fun j ↦
      (locator hatTable N (T.map K.ofBits).toArray).getD j 0) =
      Lagrange.nodal T.toFinset K.ofBits := by
  have hloc : novelPoly (locator hatTable N (T.map K.ofBits).toArray) =
      Lagrange.nodal T.toFinset K.ofBits := by
    rw [novelPoly_locator hN (by simpa using hlen.le), Lagrange.nodal_eq, List.prod_toFinset _ hT,
      List.size_toArray]
    refine Eq.trans ?_ ((prod_range_getD (T.map K.ofBits)).trans (by rw [List.map_map]; rfl))
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
  rw [← hloc]
  refine novelPoly_congr fun j ↦ ?_
  rcases lt_or_ge j (2 ^ N) with hj | hj
  · rw [Array.getD_ofFn _ hj]
  · rw [getD_eq_zero_of_size_le (by simpa using hj)]
    refine (getD_eq_zero_of_degree_lt ((size_locator_le hN _).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_ hj).symm
    rw [hloc, Lagrange.degree_nodal, List.toFinset_card_of_nodup hT]
    exact_mod_cast hlen

/-- **Erasure interpolation of one limb is interpolation**: on distinct columns `T` of `U_N`,
`N < 64`, fewer than `2^N`, the values of a polynomial of degree below `|T|` through `w` on `T`. -/
theorem limbInterp_eq (hN : N < 64) {T : List ℕ} (hT : T.Nodup) (hTN : ∀ t ∈ T, t < 2 ^ N)
    (hlen : T.length < 2 ^ N) (w : Array K) :
    ∃ f : K[X], f.degree < T.length ∧ (∀ t ∈ T, f.eval (K.ofBits t) = w.getD t 0) ∧
      ∀ p < 2 ^ N, (limbInterp hatTable derivConsts N (locVals hatTable derivConsts N T).1
        (locVals hatTable derivConsts N T).2 w).getD p 0 = f.eval (K.ofBits p) := by
  classical
  have hN' : N ≤ 64 := hN.le
  set ℓ := T.length.log2 + 1 with hℓ
  have hℓT : T.length < 2 ^ ℓ := Nat.lt_log2_self
  have hℓ64 : ℓ < 64 := by
    rcases Nat.eq_zero_or_pos T.length with h0 | h0
    · simp [hℓ, h0]
    · have := (Nat.log2_lt h0.ne').mpr hlen
      omega
  have hℓN : ℓ + (N - ℓ) ≤ 64 := by omega
  have hpN : ∀ p < 2 ^ N, p < 2 ^ (ℓ + (N - ℓ)) := fun p hp ↦
    hp.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have h64 : ∀ p < 2 ^ N, p < 2 ^ 64 := fun p hp ↦
    hp.trans_le (Nat.pow_le_pow_right (by norm_num) hN')
  set s := T.toFinset with hs
  set D := Finset.range (2 ^ N)
  have hsD : s ⊆ D := fun t ht ↦ Finset.mem_range.mpr (hTN t (List.mem_toFinset.mp ht))
  have hinj : Set.InjOn K.ofBits (D : Set ℕ) := fun a ha b hb h ↦
    K.ofBits_injOn (h64 a (Finset.mem_range.mp ha)) (h64 b (Finset.mem_range.mp hb)) h
  have hinjs : Set.InjOn K.ofBits (s : Set ℕ) := hinj.mono (Finset.coe_subset.mpr hsD)
  have hcard : s.card = T.length := List.toFinset_card_of_nodup hT
  set f := Lagrange.interpolate s K.ofBits fun t ↦ w.getD t 0
  set Lp := Lagrange.nodal s K.ofBits
  set πp := Lagrange.nodal (D \ s) K.ofBits
  -- the locator's values
  have hc := novelPoly_locVals hT hℓ64 hℓT
  have hLv : ∀ p < 2 ^ N, (locVals hatTable derivConsts N T).1.getD p 0 =
      Lp.eval (K.ofBits p) := fun p hp ↦ by
    simp only [locVals]
    rw [← hℓ, evalOn_getD hℓN (by simp) (hpN p hp), hc]
  have hdLv : ∀ p < 2 ^ N, (locVals hatTable derivConsts N T).2.getD p 0 =
      (derivative Lp).eval (K.ofBits p) := fun p hp ↦ by
    simp only [locVals]
    rw [← hℓ, evalOn_getD hℓN (by rw [size_novelDeriv]) (hpN p hp),
      novelPoly_novelDeriv hℓ64.le (by simp), hc]
  -- `Z = π·L = W_N` has a constant derivative
  obtain ⟨z, hz⟩ : ∃ z, derivative (πp * Lp) = C z := by
    have hW : πp * Lp = vanishing N := by
      simp only [πp, Lp]
      rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_sdiff hsD, vanishing]
      exact Finset.prod_congr rfl fun v _ ↦ X_sub_C_eq _
    exact ⟨_, by rw [hW, derivative_vanishing]⟩
  have hzat : ∀ p, z = (derivative πp).eval (K.ofBits p) * Lp.eval (K.ofBits p) +
      πp.eval (K.ofBits p) * (derivative Lp).eval (K.ofBits p) := fun p ↦ by
    rw [← eval_C (a := z) (x := K.ofBits p), ← hz, derivative_mul, eval_add, eval_mul, eval_mul]
  -- the nodes
  have hnot : ∀ (S : Finset ℕ), S ⊆ D → ∀ p ∈ D, p ∉ S →
      (Lagrange.nodal S K.ofBits).eval (K.ofBits p) ≠ 0 := fun S hS p hp hpS ↦
    Lagrange.eval_nodal_not_at_node fun i hi h ↦ hpS (hinj hp (hS hi) h ▸ hi)
  have hder : ∀ (S : Finset ℕ), S ⊆ D → ∀ p ∈ S,
      (derivative (Lagrange.nodal S K.ofBits)).eval (K.ofBits p) ≠ 0 := fun S hS p hp ↦ by
    rw [Lagrange.eval_nodal_derivative_eval_node_eq hp]
    exact hnot _ ((Finset.erase_subset _ _).trans hS) p (hS hp) (Finset.notMem_erase _ _)
  have hDs : D \ s ⊆ D := Finset.sdiff_subset
  -- `G = f·π/z`
  set G := C z⁻¹ * (f * πp)
  have hfdeg : f.degree < s.card := Lagrange.degree_interpolate_lt _ hinjs
  have hGdeg : G.degree < (2 ^ N : ℕ) := by
    by_cases hf : f = 0
    · rw [show G = 0 by simp [G, hf], degree_zero]
      exact WithBot.bot_lt_coe _
    have hπ : πp.natDegree = 2 ^ N - s.card := by
      rw [Lagrange.natDegree_nodal, Finset.card_sdiff_of_subset hsD, Finset.card_range]
    have hfn : f.natDegree < s.card := (natDegree_lt_iff_degree_lt hf).mpr hfdeg
    have hs2 : s.card ≤ 2 ^ N := (Finset.card_le_card hsD).trans_eq (Finset.card_range _)
    have hG : (C z⁻¹ * (f * πp)).natDegree < 2 ^ N := by
      have := (natDegree_C_mul_le z⁻¹ (f * πp)).trans natDegree_mul_le
      omega
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hG)
  have hy : ∀ p < 2 ^ N, (scaledVals N (locVals hatTable derivConsts N T).1
      (locVals hatTable derivConsts N T).2 w).getD p 0 = G.eval (K.ofBits p) := fun p hp ↦ by
    have hpD : p ∈ D := Finset.mem_range.mpr hp
    rw [scaledVals, Array.getD_ofFn _ hp, hLv p hp, hdLv p hp]
    simp only [G, eval_mul, eval_C]
    by_cases hps : p ∈ s
    · rw [ite_eq_left (Lagrange.eval_nodal_at_node hps),
        Lagrange.eval_interpolate_at_node _ hinjs hps]
      have h1 : πp.eval (K.ofBits p) ≠ 0 := hnot _ hDs p hpD fun h ↦ (Finset.mem_sdiff.mp h).2 hps
      have h2 : (derivative Lp).eval (K.ofBits p) ≠ 0 := hder s hsD p hps
      rw [hzat p, Lagrange.eval_nodal_at_node hps, mul_zero, zero_add]
      field_simp
    · rw [ite_eq_right (hnot s hsD p hpD hps),
        Lagrange.eval_nodal_at_node (Finset.mem_sdiff.mpr ⟨hpD, hps⟩), mul_zero, mul_zero]
  have hg : novelPoly (interp N (scaledVals N (locVals hatTable derivConsts N T).1
      (locVals hatTable derivConsts N T).2 w)) = G :=
    novelPoly_interp hN' (by simp [scaledVals]) (by exact_mod_cast hGdeg) hy
  refine ⟨f, by rwa [hcard] at hfdeg, fun t ht ↦
    Lagrange.eval_interpolate_at_node _ hinjs (List.mem_toFinset.mpr ht), fun p hp ↦ ?_⟩
  have hpD : p ∈ D := Finset.mem_range.mpr hp
  rw [limbInterp, Array.getD_ofFn _ hp]
  dsimp only
  rw [hLv p hp]
  by_cases hps : p ∈ s
  · rw [ite_eq_left (Lagrange.eval_nodal_at_node hps),
      Lagrange.eval_interpolate_at_node _ hinjs hps]
  · have hpe : p ∈ D \ s := Finset.mem_sdiff.mpr ⟨hpD, hps⟩
    have h1 : Lp.eval (K.ofBits p) ≠ 0 := hnot s hsD p hpD hps
    have h2 : (derivative πp).eval (K.ofBits p) ≠ 0 := hder _ hDs p hpe
    rw [ite_eq_right h1, evalOn_getD hN' (by rw [size_novelDeriv]) hp,
      novelPoly_novelDeriv hN' (by rw [size_interp (by simp [scaledVals])]), hg]
    simp only [G]
    rw [derivative_C_mul, derivative_mul, eval_mul, eval_C, eval_add, eval_mul, eval_mul]
    rw [hzat p, Lagrange.eval_nodal_at_node hpe, mul_zero, zero_mul, add_zero, zero_add]
    field_simp

end

/-! ## Over `E` -/

/-- Limb `l` of lane `k` of the word, on `2^N` columns. -/
def laneLimb (N : ℕ) (QA : AV) (k : ℕ) (l : Fin 2) : Array K :=
  Array.ofFn (n := 2 ^ N) fun p ↦ ((QA.getD p #[]).getD k 0).limb l

/-- **Erasure interpolation** of the word's `2^(m+1)` lanes on the columns `T`: their values on
the `n = 2^N` columns, the locator's shared by the lanes. -/
def erasureInterp (ht : Array (Array K)) (dc : Array K) (n N m : ℕ) (QA : AV)
    (T : List (Fin n)) : AV :=
  let lv := locVals ht dc N (T.map (·.val))
  let lanes := Array.ofFn (n := 2 ^ (m + 1)) fun k ↦
    let a := limbInterp ht dc N lv.1 lv.2 (laneLimb N QA k 0)
    let b := limbInterp ht dc N lv.1 lv.2 (laneLimb N QA k 1)
    Array.ofFn (n := 2 ^ N) fun p ↦ E.ofLimbs (a.getD p 0) (b.getD p 0)
  Array.ofFn (n := n) fun x ↦ Array.ofFn (n := 2 ^ (m + 1)) fun k ↦ (lanes.getD k #[]).getD x 0

theorem eval_ofLimbs_poly (f g : K[X]) (x : K) :
    (f.map (algebraMap K E) + C y * g.map (algebraMap K E)).eval (ofK x) =
      E.ofLimbs (f.eval x) (g.eval x) := by
  rw [eval_add, eval_mul, eval_C, show ofK x = algebraMap K E x from rfl, eval_map, eval_map,
    eval₂_hom, eval₂_hom, ofLimbs_eq, mul_comm]
  rfl

theorem natDegree_le_of_degree_lt {f : K[X]} {d : ℕ} (h : f.degree < (d + 1 : ℕ)) :
    f.natDegree ≤ d := by
  by_cases hf : f = 0
  · simp [hf]
  · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hf).mpr h)

/-- **Erasure interpolation is an interpolator** on `d + 1 < 2^(κ+R)` columns, `κ + R < 64`. -/
theorem interp_erasureInterp {κ R : ℕ} (h : κ + R < 64) (d m : ℕ) (QA : AV)
    {T : List (Fin (2 ^ (κ + R)))} (hT : T.Nodup) (hlen : T.length = d + 1)
    (hd : d + 1 < 2 ^ (κ + R)) :
    Interp (domain κ R h.le) d m QA T
      (erasureInterp hatTable derivConsts (2 ^ (κ + R)) (κ + R) m QA T) := by
  have hK : ∀ (k : Fin (2 ^ (m + 1))) (l : Fin 2), ∃ f : K[X],
      f.degree < (T.map (·.val)).length ∧
      (∀ t ∈ T.map (·.val), f.eval (K.ofBits t) = (laneLimb (κ + R) QA k l).getD t 0) ∧
      ∀ p < 2 ^ (κ + R), (limbInterp hatTable derivConsts (κ + R)
        (locVals hatTable derivConsts (κ + R) (T.map (·.val))).1
        (locVals hatTable derivConsts (κ + R) (T.map (·.val))).2
        (laneLimb (κ + R) QA k l)).getD p 0 = f.eval (K.ofBits p) := fun k l ↦
    limbInterp_eq h (hT.map Fin.val_injective) (by simp)
      (by rw [List.length_map, hlen]; exact hd) _
  choose F hdeg hag hval using hK
  set Pk : Fin (2 ^ (m + 1)) → E[X] := fun k ↦
    (F k 0).map (algebraMap K E) + C y * (F k 1).map (algebraMap K E)
  have hlimb : ∀ k : Fin (2 ^ (m + 1)), ∀ x : Fin (2 ^ (κ + R)), ∀ l : Fin 2,
      (laneLimb (κ + R) QA k l).getD x 0 = ((QA.getD x #[]).getD k 0).limb l := fun k x l ↦ by
    rw [laneLimb, Array.getD_ofFn _ x.isLt]
  refine ⟨fun v ↦ Pk (bitsEquiv (m + 1) v), fun v ↦ ?_, fun v x hx ↦ ?_, ?_⟩
  · rw [List.length_map, hlen] at hdeg
    exact natDegree_add_le_of_degree_le
      ((natDegree_map_le).trans (natDegree_le_of_degree_lt (hdeg _ 0)))
      ((natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans
        (natDegree_le_of_degree_lt (hdeg _ 1))))
  · have hx' : (x : ℕ) ∈ T.map (·.val) := List.mem_map_of_mem hx
    rw [show domain κ R h.le x = ofK (K.ofBits x) from rfl, eval_ofLimbs_poly, hag _ 0 _ hx',
      hag _ 1 _ hx', hlimb, hlimb, ofLimbs_limb, qOf, rowsOf, bitsEquiv_val]
  · unfold toAV valsT erasureInterp
    refine congrArg Array.ofFn (funext fun x ↦ congrArg Array.ofFn (funext fun k ↦ ?_))
    dsimp only
    rw [Array.getD_ofFn _ k.isLt, Array.getD_ofFn _ x.isLt, Equiv.apply_symm_apply,
      show domain κ R h.le x = ofK (K.ofBits x) from rfl, eval_ofLimbs_poly, hval _ 0 _ x.isLt,
      hval _ 1 _ x.isLt]

/-! ## The decoder -/

/-- **Erasure decoding**: decoding on subsets with erasure interpolation, on `n = 2^N` columns,
with the tables `ht` and `dc`. -/
def erasureDecWith (ht : Array (Array K)) (dc : Array K) : Decoder := fun n d m QA cols ↦
  subsetDec (erasureInterp ht dc n n.log2 m QA) d m QA cols

/-- **Erasure decoding meets the descent's contract**: it is one-error decoding. -/
theorem decSpec_erasureDecWith {ht : Array (Array K)} {dc : Array K} (hht : ht = hatTable)
    (hdc : dc = derivConsts) : DecSpec (erasureDecWith ht dc) := by
  subst hht hdc
  intro κ R d m QA cols h _ hcols
  rw [erasureDecWith, Nat.log2_two_pow]
  exact subsetDec_eq_newtonDecC h.le _ d m QA hcols fun T hT hl h3 ↦
    interp_erasureInterp h d m QA hT hl (by omega)

/-- **The descent with erasure decoding**, both tables built once. -/
def descendTraceE (μ R : ℕ) (OAs : List AV) (tr : WhirTrace) (i : ℕ) : Option (ℕ × AV) :=
  let ht := hatTable
  let dc := derivConsts
  descTraceF (erasureDecWith ht dc) ht μ R OAs tr i

/-- **The descent with erasure decoding is the compiled one** at an admissible shape. -/
theorem descendTraceE_eq {μ R : ℕ} (h : Parameters.Whir.Admissible μ R) (OAs : List AV)
    (tr : WhirTrace) (i : ℕ) : descendTraceE μ R OAs tr i = descendTraceC μ R OAs tr i :=
  descTraceF_eq (decSpec_erasureDecWith rfl rfl) (Params.lvC_lt64 h) OAs tr i

end
end LeanVM.Protocol.Whir.Fast
