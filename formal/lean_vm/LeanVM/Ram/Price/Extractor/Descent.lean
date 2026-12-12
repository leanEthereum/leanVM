module

public import LeanVM.Ram.Price.Extractor.Erasure
public import LeanVM.Protocol.Whir.Fast.Additive

/-!
# Price models: the descent

The models of the fast descent (`Protocol/Whir/Fast/{Additive,Descent,Erasure}.lean`, across
levels `descTraceFM`): the tables built once (`hatTable`, `derivConsts`), then per level the
prefix folds (`foldStep`, `foldsRev`), per round the agreement set (`agreeF`) and the erasure
decoder, and the step up (`msgA`, `novelInvE`, `upAtF`, with `Ŵ` by additivity: `hatDom`,
`novelDom`, `polyDom`).

A model reads the trace's shape only: the rounds' count, the final polynomial's length, and
`wd i`, the width of the rows of level `i`'s word (`2^ℓ_i`). The decoder is an argument; its
model `pd N d m` bounds it on `2^N` columns at degree `d` and `2^(m+1)` lanes, whatever the
agreement set the descent passes: `pdE` for `erasureDecWith` (`erasureDecWithM_le_pdE`).

**`descTraceFM_le`**: on a trace of the shape's levels (`Shaped`), the levels' closed-form bounds
(`levelB`); on the deployed table (every admissible shape, `μ ≤ 30`, `R ≤ 4`) they and the tables
are within `1740000·μ·2^μ`, by a check at each entry (`descentPriceOK_all`).
Level `0` dominates, the decoder's rounds (`descRevB`) nearly all of it, the lanes'
interpolations most of them.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Fast (polyBits)
open LeanVM.Protocol.Whir.Params (certsOf)

@[expose] public section

/-! ## `Ŵ` on the domain -/

/-- `hatDom ht N c`: row `c` (`#[]` the default), its span. -/
def hatDomM (N : ℕ) : ℕ := arrOfList 0 + arrGet + call 3 + spanArrM N + body

/-- `novelDom ht N t`: level `t + 1` copies `2^t` arrays and builds `2^t` products. -/
def novelDomM (N : ℕ) : ℕ → ℕ
  | 0 => arrReplicate (2 ^ N) + 2 * word + ctor 2 + arrOfList 1 + natCase + body
  | t + 1 => novelDomM N t + 2 * call 3 + hatDomM N + 2 * letIn +
      ofFn (2 ^ (t + 1)) (2 * word + case + arrGet) +
      2 ^ t * (3 * word + arrGet + letIn + ofFn (2 ^ N) (2 * arrGet + kmul)) + 2 * word + natCase +
      body

/-- A point of `polyDom`: the length, `L` coefficients, each read off the list, times the basis'
value. -/
def polyE (L : ℕ) : ℕ :=
  loop L 0 + range L +
    loop L (loop L 0 + 2 * word + 2 * arrGet + 2 * ctor 3 + arrOfList 0 + eMul + 2 * letIn) +
    loop L eAdd

/-- `polyDom ht N cs` with `L` coefficients. -/
def polyDomM (N L : ℕ) : ℕ :=
  loop L 0 + word + loop 64 word + 2 * word + 2 * letIn + call 3 + novelDomM N (polyBits L) +
    ofFn (2 ^ N) (polyE L) + body

/-! ## Folds and agreement -/

/-- An output of `foldCA`: two entries read, `f + α (f + g)`, its product made once per limb of the
sum. -/
def foldE : ℕ := 9600

/-- `foldCA α o` with `h` outputs. -/
def foldCAM (h : ℕ) : ℕ := arrSize + 2 * word + closure 2 + call 3 + ofFn h foldE + body

/-- `foldStep n r QA` on rows folding to `h` entries. -/
def foldStepM (n h : ℕ) : ℕ := ofFn n (arrGet + call 3 + word + ctor 2 + foldCAM h) + body

/-- `foldsRev n OA rrev` on rows of `w` entries, `k` rounds: the fold of `P_j` has at most
`(w / 2^j + 2) / 2` outputs. -/
def foldsRevM (n w : ℕ) : ℕ → ℕ
  | 0 => ofFn n arrGet + 2 * ctor 2 + case + body
  | k + 1 => foldsRevM n w k + 2 * case + fields 2 + call 3 + arrOfList 0 + 2 * letIn + call 3 +
      foldStepM n ((w / 2 ^ k + 2) / 2) + ctor 2 + body

/-- `agreeF n m VA P`: every column's `2^m` lanes compared. -/
def agreeFM (n m : ℕ) : ℕ :=
  closure 4 + loop n 0 + loop n (2 * arrOfList 0 + 2 * arrGet + 2 * letIn + 2 * word +
    2 * call 2 + closure 3 + loop (2 ^ m) 0 + loop (2 ^ m) (2 * arrGet + 2 * ctor 3 + eEq + 2 * letIn)) +
    2 * call 2 + body

/-- `descRevF dec n d A ℓ Ps m VA` with `k + 1` folds in `Ps`: per round the agreement set, the
list's length, the threshold, the decoder (`pd m`, applied as a closure), the bind. -/
def descRevFM (pd : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 2 * case + 2 * fields 2 + ctor 2 + ctor 1 + body
  | k + 1, m => descRevFM pd n k (m + 1) + 4 * case + 2 * fields 2 + call 4 + agreeFM n m + letIn +
      loop (k + 1) 0 + loop n 0 + 2 * call 1 + 5 * word + apply 5 + pd m + ctor 2 + call 8 +
      fields 1 + case + body

/-! ## The step up -/

/-- `novelInvE κ y`: the three limbs inverted. -/
def novelInvEM (κ : ℕ) : ℕ :=
  3 * (call 2 + mapArr (2 ^ κ) field + call 2 + novelInvM κ) + 3 * letIn +
    ofFn (2 ^ κ) (3 * arrGet + ctor 3) + body

/-- `msgA κ κ' m VA'`: `2^m` lanes' low parts, interleaved. -/
def msgAM (κ κ' m : ℕ) : ℕ :=
  ofFn (2 ^ m) (call 2 + ofFn (2 ^ κ') (2 * arrGet + word) + call 2 + novelInvEM κ') + letIn +
    ofFn (2 ^ κ) (4 * word + 2 * arrGet) + body

/-- A point of `upAtF`: the message's three limbs put together, a one-lane row. -/
def upE : ℕ := 3 * arrGet + ctor 3 + ctor 2 + arrOfList 1

/-- `upAtF ht κ κ' m R VA'`: the message, the twiddles, three limbs' transforms, the rows. -/
def upAtFM (κ κ' m R : ℕ) : ℕ :=
  call 5 + msgAM κ κ' m + call 3 + nttTwiddlesFM (κ + R) κ +
    3 * (call 2 + mapArr (2 ^ κ) field + call 5 + nttM κ R) + 5 * letIn +
    ofFn (2 ^ (κ + R)) upE + body

/-! ## Across levels -/

/-- `lvC μ R i`, a level's shape from its certificate and the ladder's folds. -/
def lvCM : ℕ := 300000

/-- A level's shape `(κ, R, ℓ, A)` and its degree. -/
abbrev κOf (μ R i : ℕ) : ℕ := (lvC μ R i).1
abbrev ROf (μ R i : ℕ) : ℕ := (lvC μ R i).2.1
abbrev ℓOf (μ R i : ℕ) : ℕ := (lvC μ R i).2.2.1
abbrev NOf (μ R i : ℕ) : ℕ := κOf μ R i + ROf μ R i
abbrev dOf (μ R i : ℕ) : ℕ := 2 ^ κOf μ R i - 1

/-- The descent across levels from level `i`, every round decoded (`descTraceFL` with every round
known), the decoder's model `pd`, level `i`'s rows `wd i` wide. -/
def descTraceFM (pd : ℕ → ℕ → ℕ → ℕ) (μ R : ℕ) (wd : ℕ → ℕ) : WhirTrace → ℕ → ℕ
  | .final rounds folded, i =>
    lvCM + 4 * letIn + 6 * word + 12 * field + arrOfList 0 + 2 * call 3 + call 2 +
      polyDomM (NOf μ R i) folded.length + loop rounds.length 0 + loop (i + 1) 0 + call 3 +
      foldsRevM (2 ^ NOf μ R i) (wd i) rounds.length +
      ofFn (2 ^ NOf μ R i) (arrGet + 2 * ctor 2 + arrOfList 1) + 6 * word + call 8 +
      descRevFM (pd (NOf μ R i) (dOf μ R i)) (2 ^ NOf μ R i) rounds.length 0 + body
  | .mid rounds rest, i =>
    descTraceFM pd μ R wd rest (i + 1) + call 6 + 2 * lvCM + 4 * letIn + 13 * word + 3 * case +
      14 * field + arrOfList 0 + call 2 + call 3 + call 7 +
      call 6 + upAtFM (κOf μ R i) (κOf μ R (i + 1)) (ℓOf μ R (i + 1)) (ROf μ R i) +
      loop rounds.length 0 + loop (i + 1) 0 + call 3 +
      foldsRevM (2 ^ NOf μ R i) (wd i) rounds.length +
      6 * word + call 8 + descRevFM (pd (NOf μ R i) (dOf μ R i)) (2 ^ NOf μ R i) rounds.length 0 +
      closure cap + lam + body

/-- The erasure decoder's model on `2^N` columns: the window decoder on at most `2^N` columns,
the locator's values by the transforms. -/
def pdE (N d m : ℕ) : ℕ :=
  erasureDecB N m (d + 1) (2 ^ N) + apply 5 + capture cap

/-- **The decoder's model bounds it** on at most `2^N` columns. -/
theorem erasureDecWithM_le_pdE {N d m s : ℕ} (hs : s ≤ 2 ^ N) :
    erasureDecWithM N d m s ≤ pdE N d m := by
  have := (erasureDecWithM_le N d m s).trans (erasureDecB_mono hs)
  unfold pdE
  omega

/-! ## Closed forms -/

theorem hatDomM_le (N : ℕ) : hatDomM N ≤ 1288 * 2 ^ N + 559 * N + 400 := by
  have := spanArrM_le N
  unfold hatDomM
  price_norm
  omega

theorem novelDomM_le (N : ℕ) : ∀ t,
    novelDomM N t ≤ 2 ^ N * (1288 * t + 760 * 2 ^ t + 11) + 1558 * 2 ^ t + t * (559 * N + 975) + 287
  | 0 => by simp only [novelDomM]; price_norm; omega
  | t + 1 => by
    have := novelDomM_le N t
    have := hatDomM_le N
    rw [novelDomM, Nat.pow_succ]
    price_norm
    ring_nf at *
    omega

/-- `polyDom`'s bound at `t = polyBits L`. -/
def polyDomB (N L t : ℕ) : ℕ :=
  2 ^ N * (1288 * t + 760 * 2 ^ t + L * (439 * L + 5000) + 1700) + 1558 * 2 ^ t +
    t * (559 * N + 975) + 439 * L + 32152

theorem polyDomM_le (N L : ℕ) : polyDomM N L ≤ polyDomB N L (polyBits L) := by
  have := novelDomM_le N (polyBits L)
  unfold polyDomM polyDomB polyE
  price_norm
  ring_nf at *
  omega

theorem polyBits_le {L : ℕ} (hL : L ≤ 64) : polyBits L ≤ 7 := by
  unfold polyBits
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · simp
  · have := (Nat.log2_lt (Nat.pos_iff_ne_zero.mp hpos)).mpr (show L < 2 ^ 7 by omega)
    omega

theorem polyDomB_mono {N L L' t t' : ℕ} (hL : L ≤ L') (ht : t ≤ t') :
    polyDomB N L t ≤ polyDomB N L' t' := by
  unfold polyDomB
  have := Nat.pow_le_pow_right two_pos ht
  gcongr

theorem foldStepM_eq (n h : ℕ) : foldStepM n h = n * (10064 * h + 1089) + 308 := by
  unfold foldStepM foldCAM foldE
  price_norm
  ring

theorem foldsRevM_le (n w : ℕ) : ∀ K,
    foldsRevM n w K + n * 10064 * (w / 2 ^ K) ≤ n * (10064 * w + 11153 * K + 505) + 624 * K + 411
  | 0 => by
    simp only [foldsRevM, pow_zero, Nat.div_one]
    price_norm
    ring_nf at *
    omega
  | K + 1 => by
    have ih := foldsRevM_le n w K
    have e : (w / 2 ^ K + 2) / 2 = w / 2 ^ (K + 1) + 1 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have h2 : 2 * (w / 2 ^ (K + 1)) ≤ w / 2 ^ K := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have h3 := Nat.mul_le_mul_left (n * 10064) h2
    rw [foldsRevM, foldStepM_eq, e]
    price_norm
    ring_nf at *
    omega

/-- `descRevF`'s bound over `k` rounds from `m` lanes. -/
def descRevB (pd : ℕ → ℕ) (n k m : ℕ) : ℕ :=
  sumTo (fun j ↦ agreeFM n (m + j) + pd (m + j)) k + k * (439 * n + 439 * k + 1700) + 193

theorem descRevFM_le (pd : ℕ → ℕ) (n : ℕ) : ∀ k m, descRevFM pd n k m ≤ descRevB pd n k m
  | 0, m => by simp only [descRevFM, descRevB, sumTo]; price_norm; omega
  | k + 1, m => by
    have ih := descRevFM_le pd n k (m + 1)
    have e : sumTo (fun j ↦ agreeFM n (m + 1 + j) + pd (m + 1 + j)) k + agreeFM n m + pd m =
        sumTo (fun j ↦ agreeFM n (m + j) + pd (m + j)) (k + 1) := by
      have hf : (fun j ↦ agreeFM n (m + (j + 1)) + pd (m + (j + 1))) =
          fun j ↦ agreeFM n (m + 1 + j) + pd (m + 1 + j) :=
        funext fun j ↦ by rw [show m + (j + 1) = m + 1 + j by omega]
      simp only [sumTo_succ', Nat.add_zero, hf]
      omega
    unfold descRevB at ih ⊢
    rw [descRevFM, ← e]
    price_norm
    ring_nf at *
    omega

theorem novelInvEM_le (κ : ℕ) :
    novelInvEM κ ≤ 2600 * 2 ^ κ + κ * (7188 * 2 ^ κ + 147558) + 3600 := by
  have := novelInvM_le κ
  unfold novelInvEM
  price_norm
  ring_nf at *
  omega

/-- `msgA`'s bound. -/
def msgAB (κ κ' m : ℕ) : ℕ :=
  2 ^ m * (3200 * 2 ^ κ' + κ' * (7188 * 2 ^ κ' + 147558) + 4500) + 634 * 2 ^ κ + 603

theorem msgAM_le (κ κ' m : ℕ) : msgAM κ κ' m ≤ msgAB κ κ' m := by
  have := Nat.mul_le_mul_left (2 ^ m) (novelInvEM_le κ')
  unfold msgAM msgAB
  price_norm
  ring_nf at *
  omega

/-- `upAtF`'s bound. -/
def upAtFB (κ κ' m R : ℕ) : ℕ :=
  msgAB κ κ' m + 3700 * 2 ^ (κ + R) + 2000 * 2 ^ κ +
    κ * (4077 * 2 ^ (κ + R) + 559 * (κ + R) + 5800) + 6000

theorem upAtFM_le (κ κ' m R : ℕ) : upAtFM κ κ' m R ≤ upAtFB κ κ' m R := by
  have h1 := msgAM_le κ κ' m
  have h2 := nttTwiddlesFM_le (N := κ + R) (κ := κ) (by omega)
  have h3 := nttM_le κ R
  unfold upAtFM upAtFB upE mapArr
  price_norm
  ring_nf at *
  omega

/-- `foldsRev`'s bound. -/
def foldsRevB (n w K : ℕ) : ℕ := n * (10064 * w + 11153 * K + 505) + 624 * K + 411

theorem foldsRevB_mono {n w w' K K' : ℕ} (hw : w ≤ w') (hK : K ≤ K') :
    foldsRevB n w K ≤ foldsRevB n w' K' := by
  unfold foldsRevB
  gcongr

theorem sumTo_le_of_le {f : ℕ → ℕ} {k k' : ℕ} (h : k ≤ k') : sumTo f k ≤ sumTo f k' := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem descRevB_mono (pd : ℕ → ℕ) (n : ℕ) {k k' : ℕ} (h : k ≤ k') (m : ℕ) :
    descRevB pd n k m ≤ descRevB pd n k' m := by
  unfold descRevB
  have := sumTo_le_of_le (f := fun j ↦ agreeFM n (m + j) + pd (m + j)) h
  gcongr

/-! ## The levels -/

/-- The trace has the shape's levels from `i` on: each level's rounds at most `ℓ_i`, its final
polynomial at most `64` coefficients, its rows at most `2^ℓ_i` wide. -/
def Shaped (μ R : ℕ) (wd : ℕ → ℕ) : WhirTrace → ℕ → Prop
  | .final rounds folded, i => i < (certsOf μ R).length ∧ rounds.length ≤ ℓOf μ R i ∧
      folded.length ≤ 64 ∧ wd i ≤ 2 ^ ℓOf μ R i
  | .mid rounds rest, i => i < (certsOf μ R).length ∧ rounds.length ≤ ℓOf μ R i ∧
      wd i ≤ 2 ^ ℓOf μ R i ∧ Shaped μ R wd rest (i + 1)

/-- **Level `i`'s bound**: the step up, the final polynomial, the folds, the rounds. -/
def levelB (μ R i : ℕ) : ℕ :=
  2 * lvCM + upAtFB (κOf μ R i) (κOf μ R (i + 1)) (ℓOf μ R (i + 1)) (ROf μ R i) +
    polyDomB (NOf μ R i) 64 7 + loop (ℓOf μ R i) 0 + loop (i + 1) 0 +
    foldsRevB (2 ^ NOf μ R i) (2 ^ ℓOf μ R i) (ℓOf μ R i) + 638 * 2 ^ NOf μ R i +
    descRevB (pdE (NOf μ R i) (dOf μ R i)) (2 ^ NOf μ R i) (ℓOf μ R i) 0 + 2700

theorem descTraceFM_le {μ R : ℕ} {wd : ℕ → ℕ} : ∀ (tr : WhirTrace) (i : ℕ), Shaped μ R wd tr i →
    descTraceFM pdE μ R wd tr i + sumTo (levelB μ R) i ≤
      sumTo (levelB μ R) (certsOf μ R).length
  | .final rounds folded, i, ⟨hi, hk, hL, hw⟩ => by
    have h1 := (polyDomM_le (NOf μ R i) folded.length).trans
      (polyDomB_mono (t' := 7) hL (polyBits_le hL))
    have h2 := loop_mono (c := 0) hk le_rfl
    have h3 := (foldsRevM_le (2 ^ NOf μ R i) (wd i) rounds.length).trans'
      (Nat.le_add_right _ _) |>.trans (foldsRevB_mono hw hk)
    have h4 := (descRevFM_le (pdE (NOf μ R i) (dOf μ R i)) (2 ^ NOf μ R i) rounds.length 0).trans
      (descRevB_mono _ _ hk 0)
    have hX : descTraceFM pdE μ R wd (.final rounds folded) i ≤ levelB μ R i := by
      simp only [descTraceFM]
      unfold levelB
      price_norm
      omega
    have h5 := sumTo_le_of_le (f := levelB μ R) (show i + 1 ≤ _ from hi)
    have h6 : sumTo (levelB μ R) (i + 1) = sumTo (levelB μ R) i + levelB μ R i := rfl
    omega
  | .mid rounds rest, i, ⟨_, hk, hw, hr⟩ => by
    have ih := descTraceFM_le rest (i + 1) hr
    have h1 := upAtFM_le (κOf μ R i) (κOf μ R (i + 1)) (ℓOf μ R (i + 1)) (ROf μ R i)
    have h2 := loop_mono (c := 0) hk le_rfl
    have h3 := (foldsRevM_le (2 ^ NOf μ R i) (wd i) rounds.length).trans'
      (Nat.le_add_right _ _) |>.trans (foldsRevB_mono hw hk)
    have h4 := (descRevFM_le (pdE (NOf μ R i) (dOf μ R i)) (2 ^ NOf μ R i) rounds.length 0).trans
      (descRevB_mono _ _ hk 0)
    have hX : descTraceFM pdE μ R wd (.mid rounds rest) i ≤
        descTraceFM pdE μ R wd rest (i + 1) + levelB μ R i := by
      simp only [descTraceFM]
      unfold levelB
      price_norm
      omega
    have h6 : sumTo (levelB μ R) (i + 1) = sumTo (levelB μ R) i + levelB μ R i := rfl
    omega

/-! ## Over the deployed table -/

/-- **The descent's check at a shape**: the tables and the levels' bounds within
`1740000·μ·2^μ`. -/
def descentPriceOK (μ R : ℕ) : Bool :=
  decide (131188084 + 129137545 + 2000 + sumTo (levelB μ R) (certsOf μ R).length ≤
    1740000 * μ * 2 ^ μ)

/-- **Every admissible shape passes.** -/
theorem descentPriceOK_all : ∀ μ < Parameters.Whir.maxLogStack + 1, ∀ R < 5,
    Parameters.Whir.Admissible μ R → descentPriceOK μ R = true := by
  decide +kernel

/-! ## The stack -/

/-- A lane of `stackA` on `2^k` rows: the lane's column, its first limb, the inverse transform. -/
def stackLaneM (k : ℕ) : ℕ :=
  2 * closure cap + word + ofFn (2 ^ k) (arrOfList 0 + 2 * arrGet + ctor 2) + mapArr (2 ^ k) field +
    2 * call 2 + novelInvM k + call 3 + body

/-- `stackA μ VA`: the `2^6` lanes' inverse transforms, the stack's `2^μ` entries. -/
def stackLanesM (μ : ℕ) : ℕ :=
  3 * word + ofFn (2 ^ 6) (stackLaneM (μ - 6)) +
    ofFn (2 ^ μ) (4 * word + arrOfList 0 + 2 * arrGet) + 2 * letIn + body

/-- **The stack's price**: `O(μ·2^μ)`. -/
theorem stackLanesM_le {μ : ℕ} (h : 16 ≤ μ) : stackLanesM μ ≤ 2500 * μ * 2 ^ μ := by
  obtain ⟨k, rfl⟩ : ∃ k, μ = k + 6 := ⟨μ - 6, by omega⟩
  have hk : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have := novelInvM_le k
  have e : 2 ^ (k + 6) = 64 * 2 ^ k := by rw [Nat.pow_add]; ring
  unfold stackLanesM stackLaneM
  rw [e, Nat.add_sub_cancel]
  price_norm
  nlinarith

/-! ## The models under the functions' names, for the link `f.price ≤ f.priceModel` -/

abbrev _root_.LeanVM.Protocol.Whir.Fast.polyDom.priceModel := @polyDomM
abbrev _root_.LeanVM.Protocol.Whir.Fast.foldsRev.priceModel := @foldsRevM
abbrev _root_.LeanVM.Protocol.Whir.Fast.agreeF.priceModel := @agreeFM
abbrev _root_.LeanVM.Protocol.Whir.Fast.descRevF.priceModel := @descRevFM
abbrev _root_.LeanVM.Protocol.Whir.Fast.upAtF.priceModel := @upAtFM

end

end LeanVM.Ram.Price.Ext
