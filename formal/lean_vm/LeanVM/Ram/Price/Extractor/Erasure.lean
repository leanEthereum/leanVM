module

public import LeanVM.Ram.Price.Extractor.LocatorWht
public import LeanVM.Protocol.Whir.Fast.Erasure

/-!
# Price models: the erasure decoder

The models of `erasureDecWith ht dc` (`Protocol/Whir/Fast/{Erasure,Subsets}.lean`) on a word of
`2^(m+1)` lanes over `2^N` columns, decoded at degree `d` on an agreement set of `s` columns:
`numSubsets s d` subsets tried (`firstNear`), each cut out of the columns (`subsetAt`), its
`z = d + 1` columns interpolated (`erasureInterp`: the locator's values once, `locVals`, by the
Walsh–Hadamard transforms on the `2^N` columns, then two limbs a lane, `laneLimb`, `limbInterp`),
the candidate checked (`badCols`, `checkStage`).

`scaledVals` inverts `L'` only at the zeros of `L`, the subset's `z` columns: its model takes
that count (`limbInterp_eq`'s `L` vanishes exactly there).

* `limbInterpM_le`: a limb, `(5189·N + 4178)·2^N + 47312·z + N·(559·N + 51548) + 2953`;
* `locValsM_le`: the locator's values, `(5835·N + 55925)·2^N + 1348·N·z + 47450·N + 5231`
  (`locWhtM_le`, `LocatorWht.lean`: `O(N·2^N + N·z)`);
* **`erasureDecWithM_le`**: at most `erasureDecB N m (d + 1) s (numSubsets s d)`, i.e.
  `r·(2^(m+1)·(10378·N + 13051)·2^N + locValsB N (d + 1) + …)` for `r` subsets
  (`erasureDecB_mono`: at most `4` at the descent's thresholds, `numSubsets_le_four`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price
open LeanVM.Protocol.Whir.Fast (numSubsets)

@[expose] public section

/-! ## Models -/

/-- `scaledVals N Lv dLv w`: `2^N` tests, `z` of them an inverse and a product. -/
def scaledValsM (N z : ℕ) : ℕ :=
  ofFn (2 ^ N) (arrGet + word + case) + z * (2 * arrGet + call 1 + kInv + kmul) + body

/-- `limbInterp ht dc N Lv dLv w`: `G`'s values, its coefficients, their derivative, its values,
the limb's values. -/
def limbInterpM (N z : ℕ) : ℕ :=
  call 4 + scaledValsM N z + call 2 + interpM N + call 3 + novelDerivM N + call 4 + evalOnM N 0 +
    letIn + ofFn (2 ^ N) (2 * arrGet + letIn + word + case + kmul) + body

/-- `laneLimb N QA k l`: a lane's limb on the `2^N` columns (`E.limb` at a variable index through
the list of the two). -/
def laneLimbM (N : ℕ) : ℕ := ofFn (2 ^ N) (2 * arrGet + 2 * field + 2 * ctor 2 + loop 2 0) + body

/-- An entry of `locVals`'s first array: the indicator's entry, the product's off `T`. -/
def locE : ℕ := 2 * field + 2 * arrGet + case + body

/-- `locVals N T` on `z` columns: `locWht`, the values `0` on `T`. -/
def locValsM (N z : ℕ) : ℕ :=
  locWhtM N z + call 2 + word + closure 2 + ofFn (2 ^ N) locE + call 3 + field + ctor 2 + letIn +
    body

/-- A lane of `erasureInterp`: its two limbs (`Fin.ofNat`) interpolated, the values paired. -/
def interpLaneM (N z : ℕ) : ℕ :=
  2 * (2 * field + word + body + call 1 + call 4 + laneLimbM N + call 6 + limbInterpM N z) +
    2 * letIn + ofFn (2 ^ N) (2 * arrGet + ctor 2)

/-- `erasureInterp ht dc n N m QA T` on `z` columns: the locator's values once, the `2^(m+1)`
lanes, the word transposed. -/
def erasureInterpM (N m z : ℕ) : ℕ :=
  loop z 0 + call 5 + locValsM N z + 2 * letIn + ofFn (2 ^ (m + 1)) (interpLaneM N z) +
    ofFn (2 ^ N) (ofFn (2 ^ (m + 1)) (2 * arrGet)) + body

/-- `subsetAt cols c i` on `s` columns: `take`, `drop`, `++`, the length twice. -/
def subsetAtM (s : ℕ) : ℕ :=
  5 * loop s 0 + 6 * word + 2 * call 1 + 3 * call 2 + 2 * case + letIn + body

/-- `badCols m QA cols V` on `s` columns: every lane of a column compared. -/
def badColsM (m s : ℕ) : ℕ :=
  closure 4 + loop s (2 * arrOfList 0 + 2 * arrGet + 2 * letIn + 2 * word + 2 * call 2 +
    closure 3 + loop (2 ^ (m + 1)) 0 + loop (2 ^ (m + 1)) (2 * arrGet + eEq + 2 * case)) +
    call 2 + body

/-- `checkStage m QA cols V`. -/
def checkStageM (m s : ℕ) : ℕ :=
  call 5 + badColsM m s + loop s 0 + call 1 + word + 2 * case + ctor 1 + body

/-- A round of `firstNear`: the subset, its interpolation (a closure's call), the check, the next
round's call. -/
def nearE (N m s z : ℕ) : ℕ :=
  natCase + word + call 3 + subsetAtM s + lam + erasureInterpM N m z + call 7 + body + call 5 +
    checkStageM m s + call 8 + case + body

/-- `firstNear` over `r` subsets of `z` columns. -/
def firstNearM (N m s z : ℕ) : ℕ → ℕ
  | 0 => natCase + body
  | r + 1 => firstNearM N m s z r + nearE N m s z

/-- `subsetDec`: the length thrice, the count of subsets, `firstNear`. -/
def subsetDecM (N d m s : ℕ) : ℕ :=
  3 * loop s 0 + 8 * word + 3 * call 1 + call 2 + call 8 + 2 * case + 2 * body +
    firstNearM N m s (d + 1) (numSubsets s d)

/-- `erasureDecWith ht dc` on `2^N` columns: `n.log2`, the interpolator's closure,
`subsetDec`, its subsets of `d + 1` columns. -/
def erasureDecWithM (N d m s : ℕ) : ℕ :=
  loop 64 word + closure cap + call 6 + subsetDecM N d m s + body

/-! ## Bounds -/

theorem scaledValsM_eq (N z : ℕ) : scaledValsM N z = 556 * 2 ^ N + 47345 * z + 308 := by
  unfold scaledValsM
  price_norm
  ring

/-- **A limb's erasure interpolation** on `2^N` points through `z` of them. -/
theorem limbInterpM_le (N z : ℕ) : limbInterpM N z ≤
    (5189 * N + 4178) * 2 ^ N + 47345 * z + N * (559 * N + 51681) + 2953 := by
  have h1 := interpM_le N
  have h2 := novelDerivM_eq N
  have h3 := evalOnM_le N 0
  simp only [Nat.add_zero] at h3
  unfold limbInterpM
  rw [scaledValsM_eq]
  price_norm
  ring_nf at *
  omega

theorem laneLimbM_eq (N : ℕ) : laneLimbM N = 1783 * 2 ^ N + 308 := by
  unfold laneLimbM
  price_norm
  ring

/-- `evalOn`'s bound. -/
def evalOnB (m R : ℕ) : ℕ :=
  1837 * 2 ^ (m + R) + m * (1359 * 2 ^ (m + R) + 559 * (m + R) + 2495) + 1058

/-- The locator's values' bound. -/
def locValsB (N z : ℕ) : ℕ := (5835 * N + 55925) * 2 ^ N + 1348 * N * z + 47450 * N + 5231

/-- **The locator's values** on `2^N` points, of `z` points. -/
theorem locValsM_le (N z : ℕ) : locValsM N z ≤ locValsB N z := by
  have := locWhtM_le N z
  have := Nat.two_pow_pos N
  unfold locValsM locValsB locE
  price_norm
  ring_nf at *
  omega

theorem interpLaneM_le (N z : ℕ) : interpLaneM N z ≤
    (10378 * N + 12505) * 2 ^ N + 94690 * z + N * (1118 * N + 103362) + 7385 := by
  have := limbInterpM_le N z
  unfold interpLaneM
  rw [laneLimbM_eq]
  price_norm
  ring_nf at *
  omega

/-- `erasureInterp`'s bound. -/
def erasureInterpB (N m z : ℕ) : ℕ :=
  2 ^ (m + 1) * ((10378 * N + 13051) * 2 ^ N + 94690 * z + N * (1118 * N + 103362) + 7849) +
    locValsB N z + 747 * 2 ^ N + 439 * z + 945

/-- **Erasure interpolation** of `2^(m+1)` lanes on `2^N` points through `z` of them. -/
theorem erasureInterpM_le (N m z : ℕ) : erasureInterpM N m z ≤ erasureInterpB N m z := by
  have h1 := locValsM_le N z
  have h2 := Nat.mul_le_mul_left (2 ^ (m + 1)) (Nat.add_le_add_right (interpLaneM_le N z) 464)
  unfold erasureInterpM erasureInterpB
  price_norm
  ring_nf at *
  omega

/-- A round of `firstNear`'s bound, on `s` columns. -/
def nearB (N m s z : ℕ) : ℕ :=
  erasureInterpB N m z + s * (3937 + 1185 * 2 ^ (m + 1)) + 3700

theorem nearE_le (N m s z : ℕ) : nearE N m s z ≤ nearB N m s z := by
  have := erasureInterpM_le N m z
  unfold nearE nearB checkStageM badColsM subsetAtM
  price_norm
  ring_nf at *
  omega

theorem firstNearM_le (N m s z : ℕ) :
    ∀ r, firstNearM N m s z r ≤ r * nearB N m s z + 110
  | 0 => by simp only [firstNearM]; price_norm; omega
  | r + 1 => by
    have := firstNearM_le N m s z r
    have := nearE_le N m s z
    rw [firstNearM, Nat.succ_mul]
    omega

/-- The erasure decoder's bound: `r` subsets on `s` columns, `z = d + 1` interpolated. -/
def erasureDecB (N m z s r : ℕ) : ℕ := r * nearB N m s z + 1317 * s + 33500

/-- **The erasure decoder** on `2^N` columns, at degree `d`, on `s` columns. -/
theorem erasureDecWithM_le (N d m s : ℕ) :
    erasureDecWithM N d m s ≤ erasureDecB N m (d + 1) s (numSubsets s d) := by
  have := firstNearM_le N m s (d + 1) (numSubsets s d)
  unfold erasureDecWithM subsetDecM erasureDecB
  price_norm
  omega

theorem erasureDecB_mono {N m z s s' r r' : ℕ} (hs : s ≤ s') (hr : r ≤ r') :
    erasureDecB N m z s r ≤ erasureDecB N m z s' r' := by
  unfold erasureDecB nearB
  gcongr

/-! ## The models under the functions' names, for the link `f.price ≤ f.priceModel` -/

abbrev _root_.LeanVM.Protocol.Whir.Fast.scaledVals.priceModel := @scaledValsM
abbrev _root_.LeanVM.Protocol.Whir.Fast.limbInterp.priceModel := @limbInterpM
abbrev _root_.LeanVM.Protocol.Whir.Fast.locVals.priceModel := @locValsM
abbrev _root_.LeanVM.Protocol.Whir.Fast.erasureInterp.priceModel := @erasureInterpM
abbrev _root_.LeanVM.Protocol.Whir.Fast.subsetDec.priceModel := @subsetDecM
abbrev _root_.LeanVM.Protocol.Whir.Fast.erasureDecWith.priceModel := @erasureDecWithM

end

end LeanVM.Ram.Price.Ext
