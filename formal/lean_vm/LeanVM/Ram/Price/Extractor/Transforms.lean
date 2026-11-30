module

public import LeanVM.Ram.Price.Extractor.Kit
public import LeanVM.Protocol.Whir.Fast.Derivative
public import LeanVM.Protocol.Whir.Fast.Locator

/-!
# Price models: the transforms

The models (`Price/Extractor/Kit.lean`) of the novel-basis transforms the erasure decoder runs
(`Protocol/Whir/Fast/{NovelPoly,Derivative,Locator}.lean`), the tables `ht = hatTable` and
`dc = derivConsts` arguments built once by the caller:

* the tables, once: `hatTable` (`vanRow`, `hatRow`) and `derivConsts` (`vanRoots`,
  `prefixProd`), about `2^27` each (`hatTableM_eq`, `derivConstsM_eq`);
* the forward transform: the twiddles by additivity (`spanArr`, `nttTwiddlesF`), the stages
  (`nttStage`, `ntt`), `evalOn`;
* the inverse: `subspacePoly`, `novelTwiddles`, `novelInvStage`, `novelInv`, `interp`;
* `mulOn`, `novelDeriv`, the product tree (`locLeaves`, `locLevel`, `locTree`, `locator`).

The bounds, `N = m + R`:

* `evalOnM_le`: `evalOn m R ≤ 1837·2^N + m·(1359·2^N + 559·N + 2495) + 1058`;
* `interpM_le`: `interp m ≤ m·(2396·2^m + 49186) + 662`;
* `mulOnM_le`: `mulOn k ≤ 3146·2^k + k·(5114·2^k + 559·k + 53305) + 2742`;
* `novelDerivM_eq`: `novelDeriv m = (1434·m + 962)·2^m + 365`;
* `locatorM_le`: `locator` on `s` points with `L` levels at most `locatorB L s`, a sum over the
  levels: level `t` multiplies only the pairs whose right node holds a point, at most
  `s / 2^(t+1) + 1` products on `U_{t+2}`, so `O(L²·s + L·2^L)` in all (it was `O(L²·2^L)`).

Before the tables were hoisted, `hatAt` rebuilt `hatTable` for every twiddle (`hatAtM_eq`,
`2^27` a twiddle) and `novelDeriv` rebuilt `derivConsts` on every call.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

/-- The constructs' prices as numerals (`A = 3`), the loops in closed form. -/
macro "price_norm" : tactic => `(tactic| simp only [Price.word, Price.fetch, Price.put,
  Price.leaf, Price.ctor, Price.closure, Price.field, Price.letIn, Price.fields, Price.case,
  Price.call, Price.body, Price.capture, Price.apply, Price.arrSize, Price.arrGet,
  Price.arrOfList, Price.arrToList, Price.arrReplicate, Price.kMul, A, cap, lam, natCase, step,
  stop, kmul, kInv,
  testBit, get, eAdd, eMul, eEq, ofFn, loop, range, mapArr] at *)

@[expose] public section

/-! ## The tables, built once -/

/-- `vanRow c`: row `0` from the basis, each next a map of the previous. -/
def vanRowM : ℕ → ℕ
  | 0 => ofFn 64 (2 * word) + natCase + body
  | c + 1 => vanRowM c + call 1 + 2 * letIn + arrGet + mapArr 64 (2 * kmul + word) + natCase +
      body

/-- `hatRow c`: row `c`, its root inverted, the row scaled. -/
def hatRowM (c : ℕ) : ℕ := call 1 + vanRowM c + 2 * letIn + arrGet + kInv + mapArr 64 kmul + body

/-- `hatTable`: the `64` rows. -/
def hatTableM : ℕ := ofFnF 64 (fun c ↦ call 1 + hatRowM c) + body

/-- `hatAt c n`, which rebuilds the table: no longer called by the extractor. -/
def hatAtM : ℕ :=
  call 0 + hatTableM + arrGet + letIn + range 64 + loop 64 (testBit + case + word + arrGet) + body

/-- `vanRoots`: `W_l(e_l)`, row `l` rebuilt for each `l < 64`. -/
def vanRootsM : ℕ := ofFnF 64 (fun l ↦ call 1 + vanRowM l + arrGet) + body

/-- `prefixProd r l`. -/
def prefixProdM : ℕ → ℕ
  | 0 => natCase + body
  | l + 1 => prefixProdM l + call 2 + kmul + arrGet + natCase + body

/-- `derivConsts`: the roots, then `c_b` for `b < 64`. -/
def derivConstsM : ℕ :=
  call 0 + vanRootsM + letIn + ofFnF 64 (fun b ↦ call 2 + prefixProdM b + arrGet + kInv + kmul) +
    body

/-! ## The forward transform -/

/-- An entry of `spanArr`: the low half's entry, or the high half's plus the row's. -/
def spanE : ℕ := 5 * word + case + arrGet

/-- `spanArr row o N`: `2^j` sums at each `j ≤ N`. -/
def spanArrM : ℕ → ℕ
  | 0 => 2 * ctor 2 + arrOfList 1 + natCase + body
  | N + 1 => spanArrM N + call 3 + 2 * letIn + arrGet + 2 * word + ofFn (2 ^ (N + 1)) spanE +
      natCase + body

/-- `nttTwiddlesF ht N κ`: stage `i`'s twiddles span `2^(N-i-1)` points. -/
def nttTwiddlesFM (N κ : ℕ) : ℕ :=
  ofFnF κ (fun i ↦ arrGet + 3 * word + call 3 + spanArrM (N - (i + 1))) + body

/-- An entry of `nttStageAt`'s products: the block, its twiddle, the odd entry, the product. -/
def halfE : ℕ := 5 * word + letIn + 2 * arrGet + kmul

/-- An entry of `nttStageAt`'s output: the block and offsets, the even entry plus the product,
the odd half's sum. -/
def mainE : ℕ := 11 * word + 5 * letIn + 3 * arrGet + case

/-- `nttStage N i` (through `nttStageAt`): `2^(N-1)` products, `2^N` outputs. -/
def nttStageM (N : ℕ) : ℕ :=
  call 4 + 3 * word + 4 * word + ofFn (2 ^ (N - 1)) halfE + ofFn (2 ^ N) mainE + letIn + body

/-- `ntt.go`: the stages `i - 1, …, 0` on `2^N` positions, each reading its twiddles (`#[]` the
default) at `κ + R`. -/
def nttGoM (N : ℕ) : ℕ → ℕ
  | 0 => natCase + body
  | i + 1 => nttGoM N i + call 5 + word + arrOfList 0 + arrGet + call 4 + nttStageM N + natCase +
      body

/-- `ntt tws κ R`: the message repeated, then the stages. -/
def nttM (κ R : ℕ) : ℕ :=
  3 * word + ofFn (2 ^ (κ + R)) (2 * word + arrGet) + call 5 + nttGoM (κ + R) κ + body

/-- `evalOn ht m R`: the twiddles, the transform. -/
def evalOnM (m R : ℕ) : ℕ :=
  call 4 + nttTwiddlesFM (m + R) m + word + call 4 + nttM m R + body

/-! ## The inverse transform -/

/-- `prodRange f n` with `f v = a + x_v`. -/
def prodRangeM : ℕ → ℕ
  | 0 => natCase + body
  | n + 1 => prodRangeM n + call 2 + lam + 2 * word + kmul + natCase + body

/-- `subspacePoly i a`: `2^i` factors. -/
def subspacePolyM (i : ℕ) : ℕ := call 2 + 2 * word + closure cap + prodRangeM (2 ^ i) + body

/-- A twiddle of `novelTwiddles`: its point, `W_i` there, the normalization. -/
def twE (i : ℕ) : ℕ := call 2 + subspacePolyM i + 5 * word + kmul

/-- `novelTwiddles m i`: the normalization (`W_i(2^i)` and its inverse), `2^(m-i-1)` values of
`W_i`. -/
def novelTwiddlesM (m i : ℕ) : ℕ :=
  call 2 + subspacePolyM i + call 1 + kInv + letIn + 5 * word + ofFn (2 ^ (m - (i + 1))) (twE i) +
    body

/-- An entry of `novelInvStage`: its twiddle, its bit, the dearer branch. -/
def invE : ℕ := 7 * word + 4 * arrGet + letIn + testBit + case + kmul

/-- `novelInvStage m i`: the twiddles, the `2^m` butterflies. -/
def novelInvStageM (m i : ℕ) : ℕ :=
  call 2 + novelTwiddlesM m i + letIn + word + ofFn (2 ^ m) invE + body

/-- `novelInv κ`: the stages `0, …, κ - 1` by `foldl` over `List.range κ`. -/
def novelInvM (κ : ℕ) : ℕ :=
  range κ + loopF κ (fun i ↦ call 3 + novelInvStageM κ i) + call 4 + body

/-- `interp m`. -/
def interpM (m : ℕ) : ℕ := call 2 + novelInvM m + body

/-! ## Products, the derivative, the product tree -/

/-- `mulOn ht k a b`: the twiddles, two forward transforms, the products, the inverse. -/
def mulOnM (k : ℕ) : ℕ :=
  call 4 + nttTwiddlesFM k k + 2 * (call 5 + nttM k 0) + word +
    ofFn (2 ^ k) (2 * arrGet + kmul) + call 2 + interpM k + 3 * letIn + body

/-- An entry of `novelDeriv`'s inner `foldl`: the bit, the dearer branch. -/
def derivE : ℕ := testBit + 2 * case + 3 * word + 2 * arrGet + kmul

/-- `novelDeriv dc m h`: `2^m` sums of at most `m` products. -/
def novelDerivM (m : ℕ) : ℕ := call 3 + ofFn (2 ^ m) (range m + loop m derivE) + body

/-- A leaf: `#[a_i, 1]` or `#[1]`. -/
def leafE : ℕ := word + case + arrGet + 2 * ctor 2 + arrOfList 2

/-- `locLeaves L pts`: `2^L` leaves. -/
def locLeavesM (L : ℕ) : ℕ := word + ofFn (2 ^ L) leafE + body

/-- A pair's product on `U_{t+2}`: its indices, the right node (`#[]` the default), `mulOn`. -/
def pairE (t : ℕ) : ℕ := 3 * word + arrOfList 0 + arrGet + call 4 + mulOnM (t + 2)

/-- `locLevel ht s t ps` on `p` nodes of a tree on `s` points: per pair its left node and the
test, and where the right node holds a point, its product on `U_{t+2}`. -/
def locLevelM (s t p : ℕ) : ℕ :=
  arrSize + word + ofFnF (p / 2) (fun i ↦ 6 * word + arrOfList 0 + arrGet + letIn + case +
    if (2 * i + 1) * 2 ^ t < s then pairE t else 0) + body

/-- `locTree ht L pts t` on `s` points: level `t` has `2^(L-t)` nodes (`LevelInv`). -/
def locTreeM (L s : ℕ) : ℕ → ℕ
  | 0 => call 2 + locLeavesM L + natCase + body
  | t + 1 => locTreeM L s t + 2 * call 4 + arrSize + locLevelM s t (2 ^ (L - t)) + natCase + body

/-- `locator ht L pts` on `s` points: the tree's root. -/
def locatorM (L s : ℕ) : ℕ := call 4 + locTreeM L s L + arrOfList 0 + arrGet + body

/-! ## The tables' prices -/

theorem hatTableM_eq : hatTableM = 131188084 := by decide

theorem derivConstsM_eq : derivConstsM = 129137545 := by decide

/-- `hatAt`'s price, the table rebuilt: about `2^27` a call. -/
theorem hatAtM_eq : hatAtM = 131259465 := by decide

/-! ## The forward transform -/

theorem spanArrM_le : ∀ N, spanArrM N ≤ 1288 * 2 ^ N + 559 * N + 243
  | 0 => by simp only [spanArrM]; price_norm; omega
  | N + 1 => by
    have := spanArrM_le N
    rw [spanArrM, Nat.pow_succ]
    unfold spanE
    price_norm
    omega

theorem nttTwiddlesFM_le {N κ : ℕ} (h : κ ≤ N) :
    nttTwiddlesFM N κ ≤ 1288 * 2 ^ N + κ * (559 * N + 871) + 308 := by
  have hs := sumTo_mono (n := κ)
    (f := fun i ↦ arrGet + 3 * word + call 3 + spanArrM (N - (i + 1)) + step)
    (g := fun i ↦ 2 ^ (N - (i + 1)) * 1288 + (559 * N + 846)) fun i _ ↦ by
      have := spanArrM_le (N - (i + 1))
      have : N - (i + 1) ≤ N := Nat.sub_le _ _
      price_norm
      omega
  have e : sumTo (fun i ↦ 2 ^ (N - (i + 1)) * 1288 + (559 * N + 846)) κ =
      sumTo (fun i ↦ 2 ^ (N - (i + 1))) κ * 1288 + κ * (559 * N + 846) := by
    rw [sumTo_add, sumTo_mul, sumTo_const]
  have := hs.trans_eq e
  have := Nat.mul_le_mul_right 1288 (sumTo_pow_le h)
  unfold nttTwiddlesFM ofFnF loopF
  price_norm
  nlinarith

theorem two_pow_pred (N : ℕ) : 2 * 2 ^ (N - 1) ≤ 2 ^ N + 1 := by
  cases N with
  | zero => simp
  | succ N => rw [Nat.add_sub_cancel, Nat.pow_succ]; omega

theorem nttStageM_le (N : ℕ) : nttStageM N ≤ 1359 * 2 ^ N + 1267 := by
  have := two_pow_pred N
  unfold nttStageM halfE mainE
  price_norm
  omega

theorem nttGoM_eq (N : ℕ) : ∀ κ, nttGoM N κ = κ * (nttStageM N + 357) + 110
  | 0 => by simp only [nttGoM]; price_norm; omega
  | κ + 1 => by
    rw [nttGoM, nttGoM_eq N κ]
    price_norm
    ring

theorem nttM_le (κ R : ℕ) :
    nttM κ R ≤ 549 * 2 ^ (κ + R) + 565 + κ * (1359 * 2 ^ (κ + R) + 1624) := by
  have h := Nat.mul_le_mul_left κ (Nat.add_le_add_right (nttStageM_le (κ + R)) 357)
  unfold nttM
  rw [nttGoM_eq]
  price_norm
  nlinarith

/-- **The forward transform** of `2^m` coefficients on `2^N` points, `N = m + R`. -/
theorem evalOnM_le (m R : ℕ) : evalOnM m R ≤
    1837 * 2 ^ (m + R) + m * (1359 * 2 ^ (m + R) + 559 * (m + R) + 2495) + 1058 := by
  have h1 := nttTwiddlesFM_le (N := m + R) (κ := m) (by omega)
  have h2 := nttM_le m R
  unfold evalOnM
  price_norm
  nlinarith

/-! ## The inverse transform -/

theorem subspacePolyM_eq (i : ℕ) : subspacePolyM i = 636 * 2 ^ i + 340 := by
  have h : ∀ n, prodRangeM n = 636 * n + 110 := by
    intro n
    induction n with
    | zero => simp only [prodRangeM]; price_norm
    | succ n ih =>
      rw [prodRangeM, ih]
      price_norm
      ring
  unfold subspacePolyM
  rw [h]
  price_norm
  ring

theorem novelTwiddlesM_le {m i : ℕ} (hi : i < m) : novelTwiddlesM m i ≤ 1223 * 2 ^ m + 47864 := by
  have hm : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hyz : 2 ^ (m - (i + 1)) * 2 ^ i = 2 ^ (m - 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hz : 2 ^ i ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hy : 2 ^ (m - (i + 1)) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right two_pos (by omega)
  unfold novelTwiddlesM twE
  rw [subspacePolyM_eq]
  price_norm
  nlinarith

theorem novelInvStageM_le {m i : ℕ} (hi : i < m) :
    novelInvStageM m i ≤ 2396 * 2 ^ m + 48251 := by
  have := novelTwiddlesM_le hi
  unfold novelInvStageM invE
  price_norm
  omega

theorem novelInvM_le (κ : ℕ) : novelInvM κ ≤ κ * (2396 * 2 ^ κ + 49186) + 592 := by
  have h := loopF_le (n := κ) (f := fun i ↦ call 3 + novelInvStageM κ i)
    (c := 2396 * 2 ^ κ + 48251 + 57) fun i hi ↦ by
      have := novelInvStageM_le hi
      price_norm
      omega
  unfold novelInvM
  price_norm
  nlinarith

/-- **The inverse transform** on `2^m` points, its twiddles' subspace polynomials included. -/
theorem interpM_le (m : ℕ) : interpM m ≤ m * (2396 * 2 ^ m + 49186) + 662 := by
  have := novelInvM_le m
  unfold interpM
  price_norm
  omega

/-! ## Products, the derivative, the product tree -/

/-- `mulOn`'s bound. -/
def mulOnB (k : ℕ) : ℕ := 3146 * 2 ^ k + k * (5114 * 2 ^ k + 559 * k + 53305) + 2742

/-- **A product through the transform** on `2^k` points. -/
theorem mulOnM_le (k : ℕ) :
    mulOnM k ≤ mulOnB k := by
  have h1 := nttTwiddlesFM_le (N := k) (κ := k) le_rfl
  have h2 := nttM_le k 0
  have h3 := interpM_le k
  simp only [Nat.add_zero] at h2
  unfold mulOnM mulOnB
  price_norm
  nlinarith

/-- **The derivative** of `2^m` coefficients: at most `m` products a coefficient. -/
theorem novelDerivM_eq (m : ℕ) : novelDerivM m = (1434 * m + 962) * 2 ^ m + 365 := by
  unfold novelDerivM derivE
  price_norm
  ring

theorem locTreeM_zero (L s : ℕ) : locTreeM L s 0 = 714 * 2 ^ L + 485 := by
  simp only [locTreeM, locLeavesM, leafE]
  price_norm
  ring

/-- The pairs `i < n` whose right node holds a point: at most `s / 2^(t+1) + 1`. -/
theorem sumTo_ite_le (s t M : ℕ) : ∀ n,
    sumTo (fun i ↦ if (2 * i + 1) * 2 ^ t < s then M else 0) n ≤ min n (s / 2 ^ (t + 1) + 1) * M
  | 0 => by simp [sumTo]
  | n + 1 => by
    have ih := sumTo_ite_le s t M n
    simp only [sumTo]
    split_ifs with h
    · have h2 : n * 2 ^ (t + 1) < s :=
        calc n * 2 ^ (t + 1) = 2 * n * 2 ^ t := by ring
          _ ≤ (2 * n + 1) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
          _ < s := h
      have : n < s / 2 ^ (t + 1) + 1 := by
        have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (t + 1))).mpr h2.le
        omega
      rw [Nat.min_eq_left (by omega : n ≤ _)] at ih
      rw [Nat.min_eq_left (by omega : n + 1 ≤ _), Nat.succ_mul]
      omega
    · have := Nat.mul_le_mul_right M
        (min_le_min_right (s / 2 ^ (t + 1) + 1) (Nat.le_add_right n 1))
      omega

/-- Level `t`'s bound, `p` nodes, `s` points. -/
def locLevelB (s t p : ℕ) : ℕ :=
  p / 2 * 712 +
    (s / 2 ^ (t + 1) + 1) * (3 * word + arrOfList 0 + arrGet + call 4 + mulOnB (t + 2)) + 345

theorem locLevelM_le (s t p : ℕ) : locLevelM s t p ≤ locLevelB s t p := by
  have hs := sumTo_ite_le s t (pairE t) (p / 2)
  have hm : mulOnM (t + 2) ≤ mulOnB (t + 2) := mulOnM_le (t + 2)
  have hsum : sumTo (fun i ↦ 6 * word + arrOfList 0 + arrGet + letIn + case +
      (if (2 * i + 1) * 2 ^ t < s then pairE t else 0) + step) (p / 2) =
      p / 2 * (6 * word + arrOfList 0 + arrGet + letIn + case + step) +
        sumTo (fun i ↦ if (2 * i + 1) * 2 ^ t < s then pairE t else 0) (p / 2) := by
    rw [← sumTo_const (6 * word + arrOfList 0 + arrGet + letIn + case + step) (p / 2),
      ← sumTo_add]
    exact congrArg (sumTo · _) (funext fun i ↦ by omega)
  have hmin := Nat.mul_le_mul_right (pairE t) (Nat.min_le_right (p / 2) (s / 2 ^ (t + 1) + 1))
  have hM := Nat.mul_le_mul_left (s / 2 ^ (t + 1) + 1)
    (Nat.add_le_add_left hm (3 * word + arrOfList 0 + arrGet + call 4))
  unfold locLevelM locLevelB ofFnF loopF pairE at *
  rw [hsum]
  price_norm
  omega

/-- The tree's bound to level `t`. -/
def locTreeB (L s : ℕ) : ℕ → ℕ
  | 0 => 714 * 2 ^ L + 485
  | t + 1 => locTreeB L s t + locLevelB s t (2 ^ (L - t)) + 263

theorem locTreeM_le (L s : ℕ) : ∀ t, locTreeM L s t ≤ locTreeB L s t
  | 0 => (locTreeM_zero L s).le
  | t + 1 => by
    have := locTreeM_le L s t
    have := locLevelM_le s t (2 ^ (L - t))
    simp only [locTreeM, locTreeB]
    price_norm
    omega

/-- The locator's bound: `L` levels on `s` points. -/
def locatorB (L s : ℕ) : ℕ := locTreeB L s L + 169

/-- **The locator** of `s` points by the product tree of `L` levels. -/
theorem locatorM_le (L s : ℕ) : locatorM L s ≤ locatorB L s := by
  have := locTreeM_le L s L
  unfold locatorM locatorB
  price_norm
  omega

/-! ## The models under the functions' names, for the link `f.price ≤ f.priceModel` -/

abbrev _root_.LeanVM.Prover.vanRow.priceModel := @vanRowM
abbrev _root_.LeanVM.Prover.hatTable.priceModel := @hatTableM
abbrev _root_.LeanVM.Protocol.Whir.Fast.derivConsts.priceModel := @derivConstsM
abbrev _root_.LeanVM.Protocol.Whir.Fast.spanArr.priceModel := @spanArrM
abbrev _root_.LeanVM.Protocol.Whir.Fast.nttTwiddlesF.priceModel := @nttTwiddlesFM
abbrev _root_.LeanVM.Prover.ntt.priceModel := @nttM
abbrev _root_.LeanVM.Protocol.Whir.Fast.evalOn.priceModel := @evalOnM
abbrev _root_.LeanVM.Extraction.novelInv.priceModel := @novelInvM
abbrev _root_.LeanVM.Protocol.Whir.Fast.interp.priceModel := @interpM
abbrev _root_.LeanVM.Protocol.Whir.Fast.mulOn.priceModel := @mulOnM
abbrev _root_.LeanVM.Protocol.Whir.Fast.novelDeriv.priceModel := @novelDerivM
abbrev _root_.LeanVM.Protocol.Whir.Fast.locator.priceModel := @locatorM

end

end LeanVM.Ram.Price.Ext
