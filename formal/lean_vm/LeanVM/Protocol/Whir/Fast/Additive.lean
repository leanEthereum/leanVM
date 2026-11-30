/-
  LeanVM.Protocol.Whir.Fast.Additive

  `Ŵ_c` on a domain by additivity, from the table of `Ŵ_c(e_m)` built once.
-/

module

public import LeanVM.Protocol.Whir.Sound.DescentT
public import LeanVM.Protocol.Whir.Fast.NovelPoly
import LeanVM.ToMathlib.Array

/-!
# `Ŵ_c` on the domain by additivity

`Ŵ_c` is additive and `x_p = Σ_{b ∈ bits p} e_b`, so its values on the `2^N` points `x_p` come
from its row `Ŵ_c(e_b)` of `hatTable` by doubling, one addition a point (`spanArr`), where
`hatAt` reads `64` entries of `hatTable`, which the RAM cost model rebuilds on every call. The
table is an argument `ht`, built once by the caller. From it, besides the transform's twiddles
(`nttTwiddlesF`, `Fast.NovelPoly`): `Ŵ_c` on the domain (`hatDom`), the novel basis there
(`novelDom`), a polynomial of novel coefficients there (`polyDom`) and the step up a level
(`upAtF`), each what `hatAt` gives (`hatDom_getD`, `polyDom_getD`, `upAtF_eq`).
-/

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Whir.Sound Finset

@[expose] public section

/-! ## `Ŵ_c` on the domain -/

/-- `Ŵ_c(x_p)` for `p < 2^N`. -/
def hatDom (ht : Array (Array K)) (N c : ℕ) : Array K := spanArr (ht.getD c #[]) 0 N

theorem hatDom_getD {N : ℕ} (hN : N ≤ 64) (c : ℕ) {p : ℕ} (hp : p < 2 ^ N) :
    (hatDom hatTable N c).getD p 0 = hatAt c p := by
  rw [hatDom, spanArr_getD _ _ _ hp, hatAt_eq_sum, sum_bits_of_lt hp hN]
  simp only [zero_add]

/-! ## The novel basis and polynomials on the domain -/

/-- `X_c(x_p)` for `c < 2^t`, `p < 2^N`: `X_0 = 1`, `X_{2^t + c} = X_c·Ŵ_t`. -/
def novelDom (ht : Array (Array K)) (N : ℕ) : ℕ → Array (Array K)
  | 0 => #[Array.replicate (2 ^ N) 1]
  | t + 1 =>
    let T := novelDom ht N t
    let h := hatDom ht N t
    Array.ofFn (n := 2 ^ (t + 1)) fun c ↦
      if c.val < 2 ^ t then T.getD c #[] else
        let a := T.getD (c - 2 ^ t) #[]
        Array.ofFn (n := 2 ^ N) fun p ↦ a.getD p 0 * h.getD p 0

theorem novelDom_getD {N : ℕ} (hN : N ≤ 64) {p : ℕ} (hp : p < 2 ^ N) : ∀ t {c : ℕ}, c < 2 ^ t →
    ((novelDom hatTable N t).getD c #[]).getD p 0 =
      ∏ i ∈ range t, if c.testBit i then hatAt i p else 1
  | 0, c, hc => by
    obtain rfl : c = 0 := by simpa using hc
    simp [novelDom, Array.getD_eq_getD_getElem?, hp]
  | t + 1, c, hc => by
    rw [novelDom, Array.getD_ofFn _ hc, prod_range_succ]
    dsimp only
    by_cases h : c < 2 ^ t
    · rw [ite_eq_left h, novelDom_getD hN hp t h, Nat.testBit_lt_two_pow h,
        ite_eq_right Bool.false_ne_true, mul_one]
    · have hq : c - 2 ^ t < 2 ^ t := by rw [pow_succ] at hc; omega
      have hc' : c = 2 ^ t + (c - 2 ^ t) := by omega
      rw [ite_eq_right h, Array.getD_ofFn _ hp, novelDom_getD hN hp t hq, hatDom_getD hN _ hp, hc',
        Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hq, Nat.add_sub_cancel_left,
        Bool.not_false, ite_eq_left rfl]
      congr 1
      refine prod_congr rfl fun i hi ↦ ?_
      rw [Nat.testBit_two_pow_add_gt (mem_range.mp hi)]

/-- `X_c` reads the low `t` bits of `c` when `c < 2^t` or `t = 64`. -/
theorem novelAtH_eq_mod {t c : ℕ} (ht : t ≤ 64) (hc : c < 2 ^ t ∨ t = 64) (x : ℕ) :
    novelAtH c x = ∏ i ∈ range t, if (c % 2 ^ t).testBit i then hatAt i x else 1 := by
  rw [novelAtH, show 64 = t + (64 - t) by omega, prod_range_add]
  have h1 : ∏ j ∈ range (64 - t), (if c.testBit (t + j) then hatAt (t + j) x else 1) = 1 := by
    rcases hc with hc | rfl
    · refine prod_eq_one fun j _ ↦ ?_
      rw [Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
        ite_eq_right Bool.false_ne_true]
    · rfl
  rw [h1, mul_one]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [Nat.testBit_mod_two_pow, decide_eq_true (mem_range.mp hi), Bool.true_and]

/-- The index bits of `L` coefficients: `L ≤ 2^t`, or the `64` bits `X_c` reads. -/
def polyBits (L : ℕ) : ℕ := min 64 (L.log2 + 1)

/-- **The polynomial of novel coefficients `cs` on the `2^N` points** (`polyOfAtH`), the basis
from `novelDom`. -/
def polyDom (ht : Array (Array K)) (N : ℕ) (cs : List E) : Array E :=
  let t := polyBits cs.length
  let T := novelDom ht N t
  Array.ofFn (n := 2 ^ N) fun x ↦
    ((List.range cs.length).map fun c ↦
      let a := cs.getD c 0
      let v := ofK ((T.getD (c % 2 ^ t) #[]).getD x 0)
      a * v).sum

theorem polyDom_getD {N : ℕ} (hN : N ≤ 64) (cs : List E) {x : ℕ} (hx : x < 2 ^ N) :
    (polyDom hatTable N cs).getD x 0 = polyOfAtH cs x := by
  rw [polyDom, Array.getD_ofFn _ hx, polyOfAtH]
  dsimp only
  refine congrArg List.sum (List.map_congr_left fun c hc ↦ ?_)
  have ht : polyBits cs.length ≤ 64 := min_le_left _ _
  have hc' : c < 2 ^ polyBits cs.length ∨ polyBits cs.length = 64 := by
    unfold polyBits
    rcases le_total 64 (cs.length.log2 + 1) with h | h
    · exact .inr (min_eq_left h)
    · rw [min_eq_right h]
      exact .inl ((List.mem_range.mp hc).trans Nat.lt_log2_self)
  rw [novelDom_getD hN hx _ (Nat.mod_lt _ (by positivity)), novelAtH_eq_mod ht hc']

/-! ## The step up a level -/

/-- **The step up a level** (`upAtA`), `Ŵ` from the table `ht`. -/
def upAtF (ht : Array (Array K)) (κ κ' m R : ℕ) (VA' : AV) (high : List E) : AV :=
  let g := msgA κ κ' m VA'
  let tw := nttTwiddlesF ht (κ + R) κ
  let l0 := ntt tw κ R (g.map fun e ↦ e.limb 0)
  let l1 := ntt tw κ R (g.map fun e ↦ e.limb 1)
  let hv := hatDom ht (κ + R) κ
  let pv := polyDom ht (κ + R) high
  Array.ofFn fun x : Fin (2 ^ (κ + R)) ↦
    let lo := E.ofLimbs (l0.getD x 0) (l1.getD x 0)
    let t := ofK (hv.getD x 0) * pv.getD x 0
    #[lo + t]

theorem upAtF_eq {κ R : ℕ} (h : κ + R ≤ 64) (κ' m : ℕ) (VA' : AV) (high : List E) :
    upAtF hatTable κ κ' m R VA' high = upAtA κ κ' m R VA' high := by
  unfold upAtF upAtA
  rw [nttTwiddlesF_eq h (by omega)]
  dsimp only
  refine congrArg Array.ofFn (funext fun x ↦ ?_)
  rw [hatDom_getD h _ x.isLt, polyDom_getD h _ x.isLt]

end

end LeanVM.Protocol.Whir.Fast
