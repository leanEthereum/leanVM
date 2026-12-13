module

public import LeanVM.Ram.Price.Extractor.LocatorWht
public import LeanVM.Protocol.Whir.Fast.Erasure

/-!
# Price models: the erasure decoder

The models of `erasureDecWith ht dc` (`Protocol/Whir/Fast/{Erasure,Window}.lean`) on a word of
`2^(m+1)` lanes over `2^N` columns, decoded at degree `d` on an agreement set of `s` columns:
decoding on the window (`windowDec`), its first `z = d + 1` columns interpolated
(`erasureInterp`: the locator's values once, `locVals`, by the Walsh-Hadamard transforms on the
`2^N` columns, then three limbs a lane, `laneLimb`, `limbInterp`), the candidate checked on every
column of the set (`agreeAll`).

`scaledVals` inverts `L'` only at the zeros of `L`, the window's `z` columns: its model takes
that count (`limbInterp_eq`'s `L` vanishes exactly there).

* `limbInterpM_le`: a limb, `(5189·N + 4178)·2^N + 47345·z + N·(559·N + 51681) + 2953`;
* `locValsM_le`: the locator's values, `O(N·2^N + N·z)` (`locWhtM_le`, `LocatorWht.lean`);
* **`erasureDecWithM_le`**: at most `erasureDecB N m (d + 1) s`, i.e.
  `2^(m+1)·(3·limb + …) + locValsB N (d + 1) + s·(… + 2^(m+1)·…)`.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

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
the list of the three). -/
def laneLimbM (N : ℕ) : ℕ := ofFn (2 ^ N) (2 * arrGet + 3 * field + 3 * ctor 2 + loop 3 0) + body

/-- An entry of `locVals`'s first array: the indicator's entry, the product's off `T`. -/
def locE : ℕ := 2 * field + 2 * arrGet + case + body

/-- `locVals N T` on `z` columns: `locWht`, the values `0` on `T`. -/
def locValsM (N z : ℕ) : ℕ :=
  locWhtM N z + call 2 + word + closure 2 + ofFn (2 ^ N) locE + call 3 + field + ctor 2 + letIn +
    body

/-- A lane of `erasureInterp`: its three limbs (`Fin.ofNat`) interpolated, the values put
together. -/
def interpLaneM (N z : ℕ) : ℕ :=
  3 * (2 * field + word + body + call 1 + call 4 + laneLimbM N + call 6 + limbInterpM N z) +
    3 * letIn + ofFn (2 ^ N) (3 * arrGet + ctor 3)

/-- `erasureInterp ht dc n N m QA T` on `z` columns: the locator's values once, the `2^(m+1)`
lanes, the word transposed. -/
def erasureInterpM (N m z : ℕ) : ℕ :=
  loop z 0 + call 5 + locValsM N z + 2 * letIn + ofFn (2 ^ (m + 1)) (interpLaneM N z) +
    ofFn (2 ^ N) (ofFn (2 ^ (m + 1)) (2 * arrGet + arrOfList 0 + ctor 3)) + body

/-- `agreeAll m QA cols V` on `s` columns: every lane of a column compared. -/
def agreeAllM (m s : ℕ) : ℕ :=
  closure 4 + loop s (2 * arrOfList 0 + 2 * arrGet + 2 * letIn + 2 * word + 2 * call 2 +
    closure 3 + loop (2 ^ (m + 1)) 0 + loop (2 ^ (m + 1)) (2 * arrGet + 2 * ctor 3 + eEq + 2 * letIn)) +
    call 2 + body

/-- `windowDec interp d m QA cols` on `s` columns, the interpolation's price apart: the length,
the window (`take`), the interpolator's call, the check. -/
def windowDecM (m s z : ℕ) : ℕ :=
  2 * loop s 0 + loop z 0 + 6 * word + 4 * call 2 + call 5 + apply 5 + agreeAllM m s + 3 * case +
    ctor 1 + 2 * letIn + body

/-- `erasureDecWith ht dc` on `2^N` columns: `n.log2`, the interpolator's closure, the window
decoder, its interpolation on `d + 1` columns. -/
def erasureDecWithM (N d m s : ℕ) : ℕ :=
  loop 64 word + closure cap + call 6 + windowDecM m s (d + 1) + erasureInterpM N m (d + 1) +
    call 7 + capture cap + body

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

theorem laneLimbM_eq (N : ℕ) : laneLimbM N = 2277 * 2 ^ N + 308 := by
  unfold laneLimbM
  price_norm
  ring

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
    (15567 * N + 20100) * 2 ^ N + 142035 * z + N * (1677 * N + 155043) + 12000 := by
  have := limbInterpM_le N z
  unfold interpLaneM
  rw [laneLimbM_eq]
  price_norm
  ring_nf at *
  omega

/-- `erasureInterp`'s bound. -/
def erasureInterpB (N m z : ℕ) : ℕ :=
  2 ^ (m + 1) * ((15567 * N + 21000) * 2 ^ N + 142035 * z + N * (1677 * N + 155043) + 12500) +
    locValsB N z + 747 * 2 ^ N + 439 * z + 945

/-- **Erasure interpolation** of `2^(m+1)` lanes on `2^N` points through `z` of them. -/
theorem erasureInterpM_le (N m z : ℕ) : erasureInterpM N m z ≤ erasureInterpB N m z := by
  have h1 := locValsM_le N z
  have h2 := Nat.mul_le_mul_left (2 ^ (m + 1)) (Nat.add_le_add_right (interpLaneM_le N z) 464)
  unfold erasureInterpM erasureInterpB
  price_norm
  ring_nf at *
  omega

/-- The erasure decoder's bound: the window decoder on `s` columns, `z = d + 1` interpolated. -/
def erasureDecB (N m z s : ℕ) : ℕ :=
  erasureInterpB N m z + s * (3000 + 1400 * 2 ^ (m + 1)) + 1000 * z + 40000

/-- **The erasure decoder** on `2^N` columns, at degree `d`, on `s` columns. -/
theorem erasureDecWithM_le (N d m s : ℕ) :
    erasureDecWithM N d m s ≤ erasureDecB N m (d + 1) s := by
  have := erasureInterpM_le N m (d + 1)
  unfold erasureDecWithM windowDecM agreeAllM erasureDecB
  price_norm
  ring_nf at *
  omega

theorem erasureDecB_mono {N m z s s' : ℕ} (hs : s ≤ s') :
    erasureDecB N m z s ≤ erasureDecB N m z s' := by
  unfold erasureDecB
  gcongr

/-! ## The models under the functions' names, for the link `f.price ≤ f.priceModel` -/

abbrev _root_.LeanVM.Protocol.Whir.Fast.scaledVals.priceModel := @scaledValsM
abbrev _root_.LeanVM.Protocol.Whir.Fast.limbInterp.priceModel := @limbInterpM
abbrev _root_.LeanVM.Protocol.Whir.Fast.locVals.priceModel := @locValsM
abbrev _root_.LeanVM.Protocol.Whir.Fast.erasureInterp.priceModel := @erasureInterpM
abbrev _root_.LeanVM.Protocol.Whir.Fast.windowDec.priceModel := @windowDecM
abbrev _root_.LeanVM.Protocol.Whir.Fast.erasureDecWith.priceModel := @erasureDecWithM

end

end LeanVM.Ram.Price.Ext
