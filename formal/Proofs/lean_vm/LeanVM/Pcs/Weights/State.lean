module

public import LeanVM.Pcs.Weights.Denote
public import LeanVM.Pcs.Ladder
public import LeanVM.Protocol.Whir.Sound.Sumcheck
import LeanVM.Protocol.Whir.Sound.Weights
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.List
import Mathlib.Algebra.CharP.Two

/-!
# The weight that the verifier's state denotes

The verifier of leanPCS keeps its weight as a `WhirState`: glued claims on the main cells, a list
on the cells after them, and a function of the next `α` for the queries of the last code switch.
This file says which weight table that state stands for, and proves the linear identities of a
level for all data, honest or not.

## The layout

* The message of a level with `ℓ` folds and `d` main variables has the entry of lane `u` in row
  `row` at `Level.messageIndex u row = row 2^ℓ + u`. Its first `2^(ℓ + d)` entries are the main
  cells, entry `t` at the cube point `boolPoint (ℓ + d) t`, lane bits lowest. Entry
  `2^(ℓ + d) + k` is carried cell `k = h 2^ℓ + u`, aux cell `h` of lane `u`.
* A lane has its cells in the weight order `[f | r | s | v]`: `Level.laneWeight W u c` is the
  weight of cell `c` of lane `u` under the weight `W` of the message, zero on the seed and mask
  cells.
* The folded lane `F` is one lane in the weight order, and the next message is `F ++ r_ood`.

## The denotation

* `WhirState.mainWeightAt s x` is the weight of the glued claims at the point `x` of the variables
  left, the value the base case computes (`foldl_glued_eq_mainWeightAt`).
* `WhirState.denote s level t` is the weight of entry `t` of the message of `level`, for a state
  before the rounds of `level` (`WhirState.Before`). On a carried cell it adds `auxWeight` and
  `auxQueryWeight` at the cube point of the cell's lane (`WhirState.auxQueryAt`).
* `WhirState.denoteFolded s level c` is the weight of cell `c` of `F`, for a state after the
  rounds of `level` (`WhirState.After`).

## The identities

* `inputState`, `roundsState`, `switchState` are the states of `verifyWhir`, `sumcheckRounds` and
  `codeSwitch` (`verifyWhir_eq`, `sumcheckRounds_eq`, `codeSwitch_eq`), and they keep the
  invariants (`inputState_before`, `roundsState_after`, `switchState_before`).
* `denote_inputState`, `sum_denote_inputState`: level `0` starts with `Σ_j ε^j eq(point_j, ·)`.
* `denoteFolded_roundsState`: after the rounds the state denotes `ε` times the weight folded at
  `α`, plus `sl_U(α, m)` on the mask cells (ZOOK eq. (12)).
* `denote_switchState`: after a code switch, entry `t` of `F ++ r_ood` weighs
  `W'[t] + λ eq(oodPoint, t) + λ² Σ_q λ^q X_j(x_q)` on `F`, with `j` the coefficient index of
  cell `t`, and `λ β` on the pad. `sum_denote_switchState` is the same on a message:
  `⟨W_(i+1), F ++ r_ood⟩ = ⟨W', F⟩ + λ (⟨eq(oodPoint, ·), F⟩ + ⟨β, r_ood⟩) + λ² Σ_q λ^q P_F(x_q)`.
* `mainWeightAt_eq_multilinearEval`: at the base case the glued claims at `α ++ tail` are the
  multilinear extension at `tail` of the weight on the main cells of `F`, and
  `sum_denoteFolded_mul` splits the weight against `answer` as the base case does.

The glued claims are multiaffine (`WhirState.GluedOK`), so their weight at `α ++ x` is the
combination of its values at the cube points of `α` (`isMultiaffine_eq_sum_eqKernel`,
`WhirState.mainWeightAt_append`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile Finset
open LeanVM.Protocol.Whir.Sound (IsMultiaffine)

/-! ## The levels of a code switch -/

/-- The mask of a level has an even number of cells, at most six: `p_0 = 6` and `p_i = 2`. -/
def Level.MaskOK (level : Level) : Prop := level.maskLen % 2 = 0 ∧ level.maskLen ≤ 6

/-- **What a code switch from `level` to `next` needs of the two levels**: the folds of `next`
leave `d_(i+1) = d_i - ℓ_(i+1)` variables, the carried cells and the pad fill the aux rows of
`next`, and the main cells of `F` have room for the seed and mask coefficients and for the carried
cells. -/
structure Level.Switch (level next : Level) : Prop where
  mainVars_eq : next.fold + next.mainVars = level.mainVars
  carried_eq : level.seedMaskAuxLen + level.padLen = next.auxLen * 2 ^ next.fold
  seedMaskLen_lt : level.seedMaskLen < 2 ^ level.mainVars
  carried_le : level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars

/-- Consecutive levels of a valid shape make a code switch. -/
theorem LadderFacts.switch {shape : Shape} {levels : List Level} (h : LadderFacts shape levels)
    {i : ℕ} {level next : Level} (hlevel : levels[i]? = some level)
    (hnext : levels[i + 1]? = some next) : level.Switch next := by
  have hpair : (level, next) ∈ levels.zip levels.tail :=
    List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr
      ⟨hlevel, by rw [List.getElem?_tail]; exact hnext⟩⟩
  have hlt : i + 1 < levels.length := (List.getElem?_eq_some_iff.mp hnext).1
  have hdrop : level ∈ levels.dropLast := List.mem_iff_getElem?.mpr ⟨i, by
    rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by omega)]
    exact hlevel⟩
  obtain ⟨hmain, hcarried⟩ := h.chain _ hpair
  obtain ⟨-, hseed, hfit⟩ := h.before_last _ hdrop
  exact ⟨by rw [← hmain]; exact Nat.add_comm _ _, hcarried, hseed, hfit⟩

/-- Every level of a valid shape has a mask of six or two cells. -/
theorem LadderFacts.maskOK {shape : Shape} {levels : List Level} (h : LadderFacts shape levels)
    {level : Level} (hlevel : level ∈ levels) : level.MaskOK := by
  unfold Level.MaskOK
  cases levels with
  | nil => simp at hlevel
  | cons first rest =>
    rcases List.mem_cons.mp hlevel with rfl | hrest
    · have := (h.first level (by simp)).2.2.1
      omega
    · have := (h.rest level hrest).2
      omega

/-! ## The weight of a lane -/

/-- **The weight of cell `c` of lane `u`**, in the weight order, under the weight `W` of the
level's message: the main cells from the rows below `2^(d_i)`, zero on the seed and mask cells,
the aux cells from the rows after. -/
def Level.laneWeight (level : Level) (W : ℕ → E) (u c : ℕ) : E :=
  if c < 2 ^ level.mainVars then W (level.messageIndex u c)
  else if c < 2 ^ level.mainVars + level.seedMaskLen then 0
  else W (level.messageIndex u (c - level.seedMaskLen))

/-- **The mask weight on the cells of a lane**: `maskWeight` with the sum `sum` on the mask cells,
zero on the others. With `sum = Σ_b u_b` it is `sl_U(u, m)` of lane `u`, and with `sum = Σ_b α_b`
it is `sl_U(α, m)` on `F`. -/
def Level.maskCell (level : Level) (sum : E) (c : ℕ) : E :=
  if 2 ^ level.mainVars + level.seedLen ≤ c then
    (maskWeight level.maskLen sum).getD (c - (2 ^ level.mainVars + level.seedLen)) 0
  else 0

/-- The mask weight on `F` is the combination of the mask weights of the lanes. -/
theorem Level.sum_eqKernel_mul_maskCell (level : Level) (hmask : level.MaskOK) (alphas : List E)
    (c : ℕ) :
    ∑ u ∈ range (2 ^ alphas.length), (eqKernel alphas).getD u 0 *
        level.maskCell (sumE (selectorPoint u alphas.length)) c =
      level.maskCell (sumE alphas) c := by
  unfold Level.maskCell
  split
  · exact sum_eqKernel_mul_maskWeight _ _ _ hmask.2
  · simp

/-! ## Multiaffine weights -/

/-- A weight that agrees with a multiaffine weight on the points of `n` coordinates is
multiaffine. -/
theorem isMultiaffine_congr {n : ℕ} {Φ Ψ : List E → E} (hΨ : IsMultiaffine n Ψ)
    (h : ∀ l : List E, l.length = n → Φ l = Ψ l) : IsMultiaffine n Φ := by
  intro l hl k hk X
  rw [h _ (by rw [List.length_set]; exact hl), h _ (by rw [List.length_set]; exact hl),
    h _ (by rw [List.length_set]; exact hl)]
  exact hΨ l hl k hk X

/-- Binding a suffix keeps a weight multiaffine. -/
theorem isMultiaffine_append_right {m n : ℕ} {Φ : List E → E} (hΦ : IsMultiaffine (m + n) Φ)
    (suffix : List E) (hsuffix : suffix.length = n) : IsMultiaffine m fun l ↦ Φ (l ++ suffix) := by
  intro l hl k hk X
  have h := hΦ (l ++ suffix) (by rw [List.length_append, hl, hsuffix]) k (by omega) X
  rwa [List.set_append_left _ _ (by omega), List.set_append_left _ _ (by omega),
    List.set_append_left _ _ (by omega)] at h

/-- A sum of multiaffine weights over a list is multiaffine. -/
theorem isMultiaffine_list_sum {α : Type} {n : ℕ} (l : List α) (F : α → List E → E)
    (hF : ∀ a ∈ l, IsMultiaffine n (F a)) :
    IsMultiaffine n fun x ↦ (l.map fun a ↦ F a x).sum := by
  induction l with
  | nil => exact IsMultiaffine.zero
  | cons a l ih =>
    exact (hF a List.mem_cons_self).add (ih fun b hb ↦ hF b (List.mem_cons_of_mem _ hb))

/-- A weighted sum of multiaffine weights over the queries is multiaffine. -/
theorem isMultiaffine_weightedSum {α : Type} {n : ℕ} (weights : List E) (items : List α)
    (F : α → List E → E) (hF : ∀ item ∈ items, IsMultiaffine n (F item)) :
    IsMultiaffine n fun l ↦ weightedSum weights items fun item ↦ F item l :=
  isMultiaffine_list_sum (List.zip weights items) (fun pair l ↦ pair.1 * F pair.2 l)
    fun pair hpair ↦ (hF pair.2 (List.of_mem_zip (a := pair.1) (b := pair.2) hpair).2).const_mul _

/-- **A multiaffine weight at `α ++ x`** is the combination of its values at the cube points of
the coordinates of `α`, with the coefficients `eq(α, u)`. -/
theorem isMultiaffine_eq_sum_eqKernel : ∀ (alphas : List E) {n : ℕ} {Φ : List E → E},
    IsMultiaffine (alphas.length + n) Φ → ∀ x : List E, x.length = n →
    Φ (alphas ++ x) = ∑ u ∈ range (2 ^ alphas.length),
      (eqKernel alphas).getD u 0 * Φ (boolPoint alphas.length u ++ x)
  | [], n, Φ, _, x, _ => by simp [eqKernel]
  | alpha :: alphas, n, Φ, hΦ, x, hx => by
    have hΦ' : IsMultiaffine (alphas.length + n + 1) Φ := by
      rw [List.length_cons, Nat.add_right_comm] at hΦ
      exact hΦ
    have hΦ'' : IsMultiaffine (1 + (alphas.length + n)) Φ := by
      rw [Nat.add_comm]
      exact hΦ'
    have hbit : ∀ bit : E, Φ (bit :: (alphas ++ x)) = ∑ u ∈ range (2 ^ alphas.length),
        (eqKernel alphas).getD u 0 * Φ (bit :: (boolPoint alphas.length u ++ x)) := fun bit ↦
      isMultiaffine_eq_sum_eqKernel alphas (Φ := fun l ↦ Φ ([bit] ++ l)) (hΦ''.append [bit] rfl)
        x hx
    rw [List.cons_append, hΦ'.head (alphas ++ x) (by rw [List.length_append, hx]) alpha, hbit,
      hbit, List.length_cons, pow_succ, mul_comm (2 ^ alphas.length) 2, Finset.sum_range_two_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' := Finset.mem_range.mp hu
    rw [getD_eqKernel_cons_two_mul alpha alphas hu',
      getD_eqKernel_cons_two_mul_add_one alpha alphas hu', Complete.boolPoint_two_mul,
      Complete.boolPoint_two_mul_add_one, List.cons_append, List.cons_append,
      CharTwo.sub_eq_add]
    ring

/-! ## The denotation of a state -/

/-- **The weight of the glued claims** at the point `x` of the variables left: each claim reads
the fold challenges since its `foldStart`, then `x`. -/
def WhirState.mainWeightAt (s : WhirState) (x : List E) : E :=
  (s.glued.map fun glued ↦
    glued.scalar * glued.weightAt ((s.alphas ++ x).drop glued.foldStart)).sum

/-- The weight the base case computes from the glued claims is `mainWeightAt` at the tail. -/
theorem foldl_glued_eq_mainWeightAt (s : WhirState) (tail : List E) :
    s.glued.foldl (fun weight glued ↦
      weight + glued.scalar * glued.weightAt ((s.alphas ++ tail).drop glued.foldStart)) 0 =
      s.mainWeightAt tail := by
  rw [WhirState.mainWeightAt, List.foldl_add_eq_add_sum_map, zero_add]

/-- **Entry `h` of the weight of the queries of the last code switch, at lane `u`**:
`auxQueryWeight` at the cube point of `u`, on aux cell `h`, and zero if there was no code
switch. -/
def WhirState.auxQueryAt (s : WhirState) (fold u h : ℕ) : E :=
  match s.auxQueryWeight with
  | some weight => (weight (boolPoint fold u) (eqKernel (boolPoint fold u))).getD h 0
  | none => 0

/-- **The weight on the message of `level` that a state denotes before the rounds of `level`**.
Entry `t < 2^(ℓ_i + d_i)` is a main cell and weighs the glued claims at its cube point. Entry
`2^(ℓ_i + d_i) + k` is carried cell `k = h 2^(ℓ_i) + u`, aux cell `h` of lane `u`: it weighs
`auxWeight[k]`, plus entry `h` of `auxQueryWeight` at the cube point of `u` (`auxQueryAt`). -/
def WhirState.denote (s : WhirState) (level : Level) (t : ℕ) : E :=
  if t < 2 ^ (level.fold + level.mainVars) then
    s.mainWeightAt (boolPoint (level.fold + level.mainVars) t)
  else
    let k := t - 2 ^ (level.fold + level.mainVars)
    s.auxWeight.getD k 0 + s.auxQueryAt level.fold (k % 2 ^ level.fold) (k / 2 ^ level.fold)

/-- **The weight on the folded lane `F` that a state denotes after the rounds of `level`**: cell
`c < 2^(d_i)` weighs the glued claims at its cube point, and cell `2^(d_i) + k` weighs
`auxWeight[k]`. -/
def WhirState.denoteFolded (s : WhirState) (level : Level) (c : ℕ) : E :=
  if c < 2 ^ level.mainVars then s.mainWeightAt (boolPoint level.mainVars c)
  else s.auxWeight.getD (c - 2 ^ level.mainVars) 0

/-- Every glued claim was glued no later than now, and its weight is multiaffine in the variables
left when it was glued, `n` the number of variables of the committed polynomial. -/
def WhirState.GluedOK (n : ℕ) (s : WhirState) : Prop :=
  ∀ glued ∈ s.glued, glued.foldStart ≤ s.alphas.length ∧
    IsMultiaffine (n - glued.foldStart) glued.weightAt

/-- **A state before the rounds of `level`**, on `n` variables: the glued claims are multiaffine,
`ℓ_i + d_i` variables are left, `auxWeight` covers the aux cells, and `auxQueryWeight` at `α` is
the combination of its values at the lanes with the coefficients `eq(α, u)`. -/
structure WhirState.Before (n : ℕ) (level : Level) (s : WhirState) : Prop where
  glued : s.GluedOK n
  vars : s.alphas.length + (level.fold + level.mainVars) = n
  length_auxWeight : s.auxWeight.length = level.auxLen * 2 ^ level.fold
  length_auxQuery : ∀ weight, s.auxQueryWeight = some weight → ∀ alphas : List E,
    alphas.length = level.fold → (weight alphas (eqKernel alphas)).length = level.auxLen
  auxQuery_fold : ∀ weight, s.auxQueryWeight = some weight → ∀ alphas : List E,
    alphas.length = level.fold → ∀ h < level.auxLen,
      (weight alphas (eqKernel alphas)).getD h 0 = ∑ u ∈ range (2 ^ level.fold),
        (eqKernel alphas).getD u 0 * s.auxQueryAt level.fold u h

/-- **A state after the rounds of `level`**, on `n` variables: the glued claims are multiaffine,
`d_i` variables are left, and `auxWeight` covers the cells `[r̄ | s̄ | v̄]` of `F`. -/
structure WhirState.After (n : ℕ) (level : Level) (s : WhirState) : Prop where
  glued : s.GluedOK n
  vars : s.alphas.length + level.mainVars = n
  length_auxWeight : s.auxWeight.length = level.seedMaskAuxLen
  auxQuery : s.auxQueryWeight = none

/-- A glued claim reads the fold challenges since its `foldStart`, then the point. -/
private theorem isMultiaffine_glued {n : ℕ} {s : WhirState} (hs : s.GluedOK n)
    (hle : s.alphas.length ≤ n) {glued : GluedClaim} (hglued : glued ∈ s.glued) :
    (∀ x : List E, glued.weightAt ((s.alphas ++ x).drop glued.foldStart) =
      glued.weightAt (s.alphas.drop glued.foldStart ++ x)) ∧
    IsMultiaffine (n - s.alphas.length)
      fun x ↦ glued.weightAt (s.alphas.drop glued.foldStart ++ x) := by
  obtain ⟨hstart, hweight⟩ := hs glued hglued
  refine ⟨fun x ↦ by rw [List.drop_append_of_le_length hstart], ?_⟩
  refine IsMultiaffine.append (m := (s.alphas.drop glued.foldStart).length) ?_ _ rfl
  rw [List.length_drop, show s.alphas.length - glued.foldStart + (n - s.alphas.length) =
    n - glued.foldStart by omega]
  exact hweight

/-- The weight of the glued claims is multiaffine in the variables left. -/
theorem WhirState.isMultiaffine_mainWeightAt {n : ℕ} {s : WhirState} (hs : s.GluedOK n)
    (hle : s.alphas.length ≤ n) : IsMultiaffine (n - s.alphas.length) s.mainWeightAt := by
  refine isMultiaffine_congr (isMultiaffine_list_sum s.glued
    (fun glued x ↦ glued.scalar * glued.weightAt (s.alphas.drop glued.foldStart ++ x))
    fun glued hglued ↦ (isMultiaffine_glued hs hle hglued).2.const_mul _) fun x _ ↦ ?_
  refine congrArg List.sum (List.map_congr_left fun glued hglued ↦ ?_)
  rw [(isMultiaffine_glued hs hle hglued).1]

/-- **The weight of the glued claims at `α ++ x`** is the combination of its values at the cube
points of the coordinates of `α`, with the coefficients `eq(α, u)`. -/
theorem WhirState.mainWeightAt_append {n : ℕ} {s : WhirState} (hs : s.GluedOK n)
    (alphas x : List E) (hn : s.alphas.length + (alphas.length + x.length) = n) :
    s.mainWeightAt (alphas ++ x) = ∑ u ∈ range (2 ^ alphas.length),
      (eqKernel alphas).getD u 0 * s.mainWeightAt (boolPoint alphas.length u ++ x) :=
  isMultiaffine_eq_sum_eqKernel alphas
    (by rw [show alphas.length + x.length = n - s.alphas.length by omega]
        exact s.isMultiaffine_mainWeightAt hs (by omega)) x rfl

/-- The weight of a main cell of the message: the glued claims at its cube point. -/
theorem WhirState.denote_main (s : WhirState) (level : Level) {t : ℕ}
    (ht : t < 2 ^ (level.fold + level.mainVars)) :
    s.denote level t = s.mainWeightAt (boolPoint (level.fold + level.mainVars) t) := by
  rw [WhirState.denote, ite_eq_left ht]

/-- The weight of carried cell `k` of the message: `auxWeight[k]`, plus the weight of the queries
on aux cell `k / 2^ℓ` of lane `k mod 2^ℓ`. -/
theorem WhirState.denote_carried (s : WhirState) (level : Level) (k : ℕ) :
    s.denote level (2 ^ (level.fold + level.mainVars) + k) =
      s.auxWeight.getD k 0 + s.auxQueryAt level.fold (k % 2 ^ level.fold) (k / 2 ^ level.fold) := by
  rw [WhirState.denote, ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

/-- The weight of a main cell of `F`: the glued claims at its cube point. -/
theorem WhirState.denoteFolded_main (s : WhirState) (level : Level) {c : ℕ}
    (hc : c < 2 ^ level.mainVars) :
    s.denoteFolded level c = s.mainWeightAt (boolPoint level.mainVars c) := by
  rw [WhirState.denoteFolded, ite_eq_left hc]

/-- The weight of cell `2^(d_i) + k` of `F`: `auxWeight[k]`. -/
theorem WhirState.denoteFolded_carried (s : WhirState) (level : Level) (k : ℕ) :
    s.denoteFolded level (2 ^ level.mainVars + k) = s.auxWeight.getD k 0 := by
  rw [WhirState.denoteFolded, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-! ## Level `0` -/

/-- **The state of level `0`** at its batching challenge `ε`: the claims `(point, value)` batched
by the powers of `ε`, each glued with the weight `eq(point, ·)` on the words. -/
def inputState (claims : List (List E × E)) (epsilon : E) : WhirState :=
  let scalars := powers epsilon claims.length
  { claim := dot scalars (claims.map (·.2))
    alphas := []
    glued := List.zipWith (fun scalar (point, _) ↦ ⟨scalar, 0, eqEval point⟩) scalars claims
    auxWeight := []
    auxQueryWeight := none }

/-- `verifyWhir` runs the levels from `inputState`. -/
theorem verifyWhir_eq (levels : List Level) (claims : List (List E × E)) :
    verifyWhir levels claims = whirLevels 0 levels (inputState claims) := rfl

/-- A property of every `zipWith` of two lists holds of its entries. -/
private theorem forall_mem_zipWith {α β γ : Type} (G : α → β → γ) (P : γ → Prop) :
    ∀ (l₁ : List α) (l₂ : List β), (∀ a, ∀ b ∈ l₂, P (G a b)) → ∀ c ∈ List.zipWith G l₁ l₂, P c
  | [], _, _, c, hc => by simp at hc
  | _ :: _, [], _, c, hc => by simp at hc
  | a :: l₁, b :: l₂, h, c, hc => by
    rw [List.zipWith_cons_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact h a b List.mem_cons_self
    · exact forall_mem_zipWith G P l₁ l₂ (fun a b hb ↦ h a b (List.mem_cons_of_mem _ hb)) c hc

/-- The sum of a function over a `zipWith` of the weights and the items is a weighted sum. -/
private theorem sum_map_zipWith {α β : Type} (G : E → α → β) (H : β → E) (F : α → E) :
    ∀ (weights : List E) (items : List α),
      (∀ weight, ∀ item ∈ items, H (G weight item) = weight * F item) →
      ((List.zipWith G weights items).map H).sum = weightedSum weights items F
  | [], _, _ => by simp [weightedSum]
  | _ :: _, [], _ => by simp [weightedSum]
  | weight :: weights, item :: items, h => by
    rw [List.zipWith_cons_cons, List.map_cons, List.sum_cons, h weight item List.mem_cons_self,
      sum_map_zipWith G H F weights items fun w i hi ↦ h w i (List.mem_cons_of_mem _ hi)]
    rfl

/-- The state of level `0` is a state before its rounds. -/
theorem inputState_before {n : ℕ} {level : Level} (claims : List (List E × E)) (epsilon : E)
    (hclaims : ∀ claim ∈ claims, claim.1.length = n) (hvars : level.fold + level.mainVars = n)
    (haux : level.auxLen = 0) : (inputState claims epsilon).Before n level := by
  refine ⟨?_, by rw [hvars]; exact Nat.zero_add n, by rw [haux, Nat.zero_mul]; rfl, nofun, nofun⟩
  refine forall_mem_zipWith _ _ _ _ fun scalar claim hclaim ↦ ⟨le_rfl, ?_⟩
  rw [← hclaims claim hclaim]
  exact Sound.isMultiaffine_eqEval claim.1

/-- **The weight of level `0`**: word `t` weighs `Σ_j ε^j eq(point_j, t)`. -/
theorem denote_inputState {n : ℕ} {level : Level} (claims : List (List E × E)) (epsilon : E)
    (hclaims : ∀ claim ∈ claims, claim.1.length = n) (hvars : level.fold + level.mainVars = n)
    (t : ℕ) :
    (inputState claims epsilon).denote level t =
      if t < 2 ^ n then
        weightedSum (powers epsilon claims.length) claims fun claim ↦ (eqKernel claim.1).getD t 0
      else 0 := by
  by_cases ht : t < 2 ^ n
  · rw [ite_eq_left ht, WhirState.denote_main _ _ (by rw [hvars]; exact ht), hvars]
    refine sum_map_zipWith _ _ _ _ _ fun scalar claim hclaim ↦ ?_
    rw [Complete.getD_eqKernel _ _ (by rw [hclaims claim hclaim]; exact ht), hclaims claim hclaim,
      Complete.eqEval_comm]
    rfl
  · rw [ite_eq_right ht, WhirState.denote, ite_eq_right (by rw [hvars]; exact ht)]
    simp [inputState, WhirState.auxQueryAt]

/-- **The weight of level `0` against the words** is the batch of the values of their
multilinear extension at the points of the claims. -/
theorem sum_denote_inputState {n : ℕ} {level : Level} (claims : List (List E × E)) (epsilon : E)
    (hclaims : ∀ claim ∈ claims, claim.1.length = n) (hvars : level.fold + level.mainVars = n)
    (words : List E) (hwords : words.length = 2 ^ n) :
    ∑ t ∈ range (2 ^ n), (inputState claims epsilon).denote level t * words.getD t 0 =
      weightedSum (powers epsilon claims.length) claims fun claim ↦
        multilinearEval words claim.1 := by
  have hterm : ∀ t ∈ range (2 ^ n), (inputState claims epsilon).denote level t * words.getD t 0 =
      weightedSum (powers epsilon claims.length) claims fun claim ↦
        (eqKernel claim.1).getD t 0 * words.getD t 0 := fun t ht ↦ by
    rw [denote_inputState claims epsilon hclaims hvars, ite_eq_left (Finset.mem_range.mp ht),
      weightedSum_mul_right]
  rw [Finset.sum_congr rfl hterm, ← weightedSum_sum]
  refine weightedSum_congr _ _ fun claim hclaim ↦ ?_
  rw [Complete.multilinearEval_eq_sum n words claim.1 hwords (hclaims claim hclaim)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Complete.getD_eqKernel _ _ (by rw [hclaims claim hclaim]; exact Finset.mem_range.mp ht),
    hclaims claim hclaim, mul_comm]

/-- The claim of level `0` is the batch of the values of the claims. -/
theorem claim_inputState (claims : List (List E × E)) (epsilon : E) :
    (inputState claims epsilon).claim =
      weightedSum (powers epsilon claims.length) claims fun claim ↦ claim.2 :=
  dot_map_eq_weightedSum _ _ _

/-! ## The rounds -/

/-- **The weight of the queries of the last code switch on the aux cells, folded at `α`**, and
zero if there was no code switch. -/
def WhirState.foldedQueryWeight (s : WhirState) (level : Level) (alphas : List E) : List E :=
  match s.auxQueryWeight with
  | some auxQueryWeight => auxQueryWeight alphas (eqKernel alphas)
  | none => List.replicate level.auxLen 0

/-- The folded weight of the queries covers the aux cells, and its entry `h` is the combination of
the entries of the lanes with the coefficients `eq(α, u)`. -/
private theorem foldedQueryWeight_spec {n : ℕ} {level : Level} {s : WhirState}
    (hs : s.Before n level) {alphas : List E} (halphas : alphas.length = level.fold) :
    (s.foldedQueryWeight level alphas).length = level.auxLen ∧ ∀ h < level.auxLen,
      (s.foldedQueryWeight level alphas).getD h 0 = ∑ u ∈ range (2 ^ level.fold),
        (eqKernel alphas).getD u 0 * s.auxQueryAt level.fold u h := by
  unfold WhirState.foldedQueryWeight
  rcases hquery : s.auxQueryWeight with _ | weight
  · refine ⟨List.length_replicate .., fun h hh ↦ ?_⟩
    have hzero : ∀ u h, s.auxQueryAt level.fold u h = 0 := fun u h ↦ by
      rw [WhirState.auxQueryAt, hquery]
    simp [hzero, hh]
  · exact ⟨hs.length_auxQuery weight hquery alphas halphas,
      hs.auxQuery_fold weight hquery alphas halphas⟩

/-- **The state after the rounds of `level`** from the state `s` before them, with the batching
challenge `ε`, the fold challenges `α` and the claim that the sumcheck leaves. -/
def roundsState (level : Level) (s : WhirState) (epsilon : E) (alphas : List E) (claim : E) :
    WhirState :=
  let lanes := 2 ^ level.fold
  let eqs := eqKernel alphas
  let carried := (List.range level.auxLen).map fun h ↦
    dot eqs ((s.auxWeight.drop (h * lanes)).take lanes)
  let aux := List.zipWith (· + ·) carried (s.foldedQueryWeight level alphas)
  { claim := claim
    alphas := s.alphas ++ alphas
    glued := s.glued.map fun glued ↦ { glued with scalar := epsilon * glued.scalar }
    auxWeight := List.replicate level.seedLen 0 ++ maskWeight level.maskLen (sumE alphas) ++
      aux.map (epsilon * ·)
    auxQueryWeight := none }

/-- `sumcheckRounds` returns `eqKernel α` and `roundsState`. -/
theorem sumcheckRounds_eq (level : Level) (stateOf : E → WhirState) :
    sumcheckRounds level stateOf = (do
      let maskSum ← VerifierProgram.readScalar
      let epsilon ← VerifierProgram.sampleChallenge
      let (alphas, claim) ← sumcheck (maskSum + epsilon * (stateOf epsilon).claim) 3
        (List.replicate level.fold none)
      return (eqKernel alphas, roundsState level (stateOf epsilon) epsilon alphas claim)) := rfl

/-- The rounds take a state before them to a state after them. -/
theorem roundsState_after {n : ℕ} {level : Level} {s : WhirState} (hs : s.Before n level)
    (hmask : level.MaskOK) (epsilon : E) {alphas : List E} (halphas : alphas.length = level.fold)
    (claim : E) : (roundsState level s epsilon alphas claim).After n level := by
  refine ⟨fun glued hglued ↦ ?_, ?_, ?_, rfl⟩
  · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hglued
    obtain ⟨hstart, hweight⟩ := hs.glued old hold
    exact ⟨le_trans hstart (by simp [roundsState]), hweight⟩
  · have := hs.vars
    simp only [roundsState, List.length_append]
    omega
  · have hquery := (foldedQueryWeight_spec hs halphas).1
    have hmaskLen := length_maskWeight level.maskLen (sumE alphas) hmask.2
    have := hmask.1
    simp only [roundsState, List.length_append, List.length_replicate, List.length_map,
      List.length_zipWith, List.length_range, hquery, hmaskLen, Level.seedMaskAuxLen,
      Level.seedMaskLen]
    omega

/-- The weight of the glued claims after the rounds: `ε` times the weight before, at `α`. -/
theorem mainWeightAt_roundsState (level : Level) (s : WhirState) (epsilon : E) (alphas : List E)
    (claim : E) (x : List E) :
    (roundsState level s epsilon alphas claim).mainWeightAt x =
      epsilon * s.mainWeightAt (alphas ++ x) := by
  change ((s.glued.map fun glued ↦ { glued with scalar := epsilon * glued.scalar }).map
    fun glued ↦
      glued.scalar * glued.weightAt (((s.alphas ++ alphas) ++ x).drop glued.foldStart)).sum =
    epsilon * (s.glued.map fun glued ↦
      glued.scalar * glued.weightAt ((s.alphas ++ (alphas ++ x)).drop glued.foldStart)).sum
  rw [List.map_map, ← List.sum_map_mul_left, List.append_assoc]
  exact congrArg List.sum (List.map_congr_left fun glued _ ↦ mul_assoc _ _ _)

/-- The lane weight of a main cell. -/
theorem Level.laneWeight_main (level : Level) (W : ℕ → E) (u : ℕ) {c : ℕ}
    (hc : c < 2 ^ level.mainVars) : level.laneWeight W u c = W (c * 2 ^ level.fold + u) := by
  rw [Level.laneWeight, ite_eq_left hc, Level.messageIndex]

/-- The lane weight of a seed or mask cell is zero. -/
theorem Level.laneWeight_seedMask (level : Level) (W : ℕ → E) (u : ℕ) {j : ℕ}
    (hj : j < level.seedMaskLen) : level.laneWeight W u (2 ^ level.mainVars + j) = 0 := by
  rw [Level.laneWeight, ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The lane weight of aux cell `h` of lane `u`: the weight of carried cell `h 2^ℓ + u`. -/
theorem Level.laneWeight_aux (level : Level) (W : ℕ → E) (u h : ℕ) :
    level.laneWeight W u (2 ^ level.mainVars + level.seedMaskLen + h) =
      W (2 ^ (level.fold + level.mainVars) + (h * 2 ^ level.fold + u)) := by
  have hrow : 2 ^ level.mainVars + level.seedMaskLen + h - level.seedMaskLen =
      2 ^ level.mainVars + h := by
    have := Nat.two_pow_pos level.mainVars
    omega
  rw [Level.laneWeight, ite_eq_right (by omega), ite_eq_right (by omega), Level.messageIndex,
    hrow, pow_add]
  congr 1
  ring

/-- The lane weights read the weight of the message on its entries only. -/
theorem Level.laneWeight_congr (level : Level) {W W' : ℕ → E}
    (h : ∀ t < (2 ^ level.mainVars + level.auxLen) * 2 ^ level.fold, W t = W' t) {u c : ℕ}
    (hu : u < 2 ^ level.fold) (hc : c < level.laneLen) :
    level.laneWeight W u c = level.laneWeight W' u c := by
  have hlen : level.laneLen = 2 ^ level.mainVars + level.seedMaskLen + level.auxLen :=
    (Nat.add_assoc _ _ _).symm
  have hpos := Nat.two_pow_pos level.mainVars
  have hentry : ∀ row < 2 ^ level.mainVars + level.auxLen,
      W (level.messageIndex u row) = W' (level.messageIndex u row) := fun row hrow ↦ by
    refine h _ (lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hrow)))
    rw [Level.messageIndex, Nat.succ_mul]
    omega
  unfold Level.laneWeight
  split_ifs
  · exact hentry _ (by omega)
  · rfl
  · exact hentry _ (by omega)

/-- **The weight after the rounds** (ZOOK eq. (12)): cell `c` of `F` weighs `ε` times the weights
of cell `c` of the lanes combined with the coefficients `eq(α, u)`, plus the mask weight
`sl_U(α, m)`. -/
theorem denoteFolded_roundsState {n : ℕ} {level : Level} {s : WhirState} (hs : s.Before n level)
    (hmask : level.MaskOK) (epsilon : E) {alphas : List E} (halphas : alphas.length = level.fold)
    (claim : E) {c : ℕ} (hc : c < level.laneLen) :
    (roundsState level s epsilon alphas claim).denoteFolded level c =
      epsilon * ∑ u ∈ range (2 ^ level.fold),
        (eqKernel alphas).getD u 0 * level.laneWeight (s.denote level) u c +
      level.maskCell (sumE alphas) c := by
  have hpos : 0 < 2 ^ level.fold := by positivity
  have hmaskLen : (maskWeight level.maskLen (sumE alphas)).length = level.maskLen := by
    rw [length_maskWeight _ _ hmask.2]
    have := hmask.1
    omega
  by_cases hmain : c < 2 ^ level.mainVars
  · -- A main cell: the glued claims at `α`, then the cube point of the cell.
    rw [WhirState.denoteFolded_main _ _ hmain, mainWeightAt_roundsState,
      s.mainWeightAt_append hs.glued alphas _ (by
        rw [Complete.length_boolPoint, halphas]; exact hs.vars), halphas,
      Level.maskCell, ite_eq_right (by unfold Level.seedLen; omega), add_zero]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' := Finset.mem_range.mp hu
    have hcell : c * 2 ^ level.fold + u < 2 ^ (level.fold + level.mainVars) := by
      rw [pow_add, Nat.add_comm, Nat.mul_comm c]
      exact Complete.add_mul_lt hu' hmain
    rw [level.laneWeight_main _ u hmain, s.denote_main level hcell,
      show c * 2 ^ level.fold + u = u + 2 ^ level.fold * c by ring,
      Complete.boolPoint_add _ _ _ _ hu']
  · obtain ⟨j, rfl⟩ : ∃ j, c = 2 ^ level.mainVars + j := ⟨c - 2 ^ level.mainVars, by omega⟩
    have hj : j < level.seedLen + level.maskLen + level.auxLen := by
      unfold Level.laneLen Level.seedMaskAuxLen Level.seedMaskLen at hc
      omega
    rw [WhirState.denoteFolded_carried]
    change (List.replicate level.seedLen 0 ++ maskWeight level.maskLen (sumE alphas) ++
      (List.zipWith (· + ·) ((List.range level.auxLen).map fun h ↦
        dot (eqKernel alphas) ((s.auxWeight.drop (h * 2 ^ level.fold)).take (2 ^ level.fold)))
        (s.foldedQueryWeight level alphas)).map (epsilon * ·)).getD j 0 = _
    by_cases hseedMask : j < level.seedMaskLen
    · -- A seed or mask cell: no lane weight, and the mask weight on a mask cell.
      have hzero : ∀ u ∈ range (2 ^ level.fold), (eqKernel alphas).getD u 0 *
          level.laneWeight (s.denote level) u (2 ^ level.mainVars + j) = 0 := fun u _ ↦ by
        rw [level.laneWeight_seedMask _ u hseedMask, mul_zero]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero, zero_add, Level.maskCell,
        List.getD_append _ _ _ _ (by
          rw [List.length_append, List.length_replicate, hmaskLen]; exact hseedMask)]
      by_cases hseed : j < level.seedLen
      · rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; exact hseed),
          ite_eq_right (by omega)]
        simp [hseed]
      · rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega),
          List.length_replicate, ite_eq_left (by omega)]
        congr 1
        omega
    · -- An aux cell: the carried weight and the weight of the queries, both folded.
      obtain ⟨h, rfl⟩ : ∃ h, j = level.seedMaskLen + h := ⟨j - level.seedMaskLen, by omega⟩
      have hh : h < level.auxLen := by
        unfold Level.seedMaskLen at hj
        omega
      obtain ⟨hqueryLen, hquery⟩ := foldedQueryWeight_spec hs halphas
      have hblock : ((s.auxWeight.drop (h * 2 ^ level.fold)).take (2 ^ level.fold)).length =
          2 ^ level.fold := by
        have hrow : h * 2 ^ level.fold + 2 ^ level.fold ≤ level.auxLen * 2 ^ level.fold := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hh
        rw [List.length_take, List.length_drop, hs.length_auxWeight]
        omega
      have hcarried : dot (eqKernel alphas)
          ((s.auxWeight.drop (h * 2 ^ level.fold)).take (2 ^ level.fold)) =
          ∑ u ∈ range (2 ^ level.fold),
            (eqKernel alphas).getD u 0 * s.auxWeight.getD (h * 2 ^ level.fold + u) 0 := by
        rw [Complete.dot_eq_sum _ _ (by rw [eqKernel_length, halphas, hblock]), eqKernel_length,
          halphas]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        congr 1
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Finset.mem_range.mp hu),
          List.getElem?_drop, ← List.getD_eq_getElem?_getD]
      have hmaskZero : level.maskCell (sumE alphas)
          (2 ^ level.mainVars + (level.seedMaskLen + h)) = 0 := by
        rw [Level.maskCell, ite_eq_left (by unfold Level.seedMaskLen; omega)]
        exact List.getD_eq_default _ _ (by rw [hmaskLen]; unfold Level.seedMaskLen; omega)
      rw [hmaskZero, add_zero, List.getD_append_right _ _ _ _ (by
          rw [List.length_append, List.length_replicate, hmaskLen]
          unfold Level.seedMaskLen
          omega),
        List.length_append, List.length_replicate, hmaskLen,
        show level.seedMaskLen + h - (level.seedLen + level.maskLen) = h by
          unfold Level.seedMaskLen; omega,
        getD_map_mul_left, getD_zipWith_add _ _ (by simpa using hh) (by rw [hqueryLen]; exact hh),
        getD_map_range _ hh, hcarried, hquery h hh, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' := Finset.mem_range.mp hu
      have hmod : (h * 2 ^ level.fold + u) % 2 ^ level.fold = u := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu']
      have hdiv : (h * 2 ^ level.fold + u) / 2 ^ level.fold = h := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hu', Nat.zero_add]
      rw [← Nat.add_assoc, level.laneWeight_aux, s.denote_carried, hmod, hdiv, mul_add]

/-- **The weight after the rounds as the fold of the lane weights with their masks**: the weight
`ε W_u + sl_U(u, m)` of lane `u`, combined with the coefficients `eq(α, u)`. -/
theorem denoteFolded_roundsState_eq_fold {n : ℕ} {level : Level} {s : WhirState}
    (hs : s.Before n level) (hmask : level.MaskOK) (epsilon : E) {alphas : List E}
    (halphas : alphas.length = level.fold) (claim : E) {c : ℕ} (hc : c < level.laneLen) :
    (roundsState level s epsilon alphas claim).denoteFolded level c =
      ∑ u ∈ range (2 ^ level.fold), (eqKernel alphas).getD u 0 *
        (epsilon * level.laneWeight (s.denote level) u c +
          level.maskCell (sumE (selectorPoint u level.fold)) c) := by
  rw [denoteFolded_roundsState hs hmask epsilon halphas claim hc,
    ← level.sum_eqKernel_mul_maskCell hmask alphas c, halphas, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-! ## The code switch -/

/-- **The state after the code switch of `level`** from the state `s` after its rounds, with the
out-of-domain point, the pad weights `β`, the batching challenge `λ`, the queried leaves and the
new claim. -/
def switchState (level : Level) (s : WhirState) (oodPoint betas : List E) (lam : E)
    (queries : List ℕ) (claim : E) : WhirState :=
  let queryWeights := powers lam queries.length
  let whats := queries.map (subspaceAtLeaf level)
  let oodWeight := fun point ↦
    eqEval oodPoint (point ++ List.replicate (level.logLaneLen - level.mainVars) 0)
  { s with
    claim := claim
    glued := s.glued ++ [⟨lam, s.alphas.length, oodWeight⟩,
      ⟨lam * lam, s.alphas.length, inducedWeight level.seedMaskLen whats queryWeights⟩]
    auxWeight := List.zipWith (· + ·) s.auxWeight (carriedOodWeight level oodPoint lam) ++
      betas.map (lam * ·)
    auxQueryWeight := some fun alphas eqs ↦
      (inducedAuxWeight level whats queryWeights alphas eqs).map (lam * lam * ·) }

/-- `codeSwitch` returns `switchState` with the claim
`μ' + λ oodValue + λ² Σ_q λ^q P_F(x_q)`, and `β`. -/
theorem codeSwitch_eq (index : ℕ) (level next : Level) (eqs : List E) (s : WhirState) :
    codeSwitch index level next eqs s = (do
      VerifierProgram.readCommitment next.logDomain (3 * 2 ^ next.fold) (3 * 2 ^ next.fold)
      let oodPoint ← VerifierProgram.sampleChallenges level.logLaneLen
      let betas ← VerifierProgram.sampleChallenges level.padLen
      let oodValue ← VerifierProgram.readScalar
      VerifierProgram.grindProofOfWork Whir.queryGrindingBits
      let queries ← sampleQueries level.logDomain level.queries
      let lam ← VerifierProgram.sampleChallenge
      let leaves ← VerifierProgram.queryOpenings index queries
      let lanesOf : List K → List E := fun leaf ↦ if index = 0 then leaf.map ofK else extRow leaf
      let batched := sumE (List.zipWith (fun leaf queryWeight ↦
        queryWeight * dot eqs (lanesOf leaf)) leaves (powers lam queries.length))
      return (switchState level s oodPoint betas lam queries
        (s.claim + lam * oodValue + lam * lam * batched), betas)) := rfl

/-- `inducedWeight` is multiaffine in the point. -/
theorem isMultiaffine_inducedWeight (start d : ℕ) (whats : List (List K)) (queryWeights : List E)
    (hstart : start < 2 ^ d) (hwhats : ∀ what ∈ whats, d < what.length) :
    IsMultiaffine d (inducedWeight start whats queryWeights) := by
  refine isMultiaffine_congr (Ψ := fun point ↦ weightedSum queryWeights whats fun what ↦
    ∑ e ∈ range (2 ^ d), ofK (basisAt what (start + e)) * eqEval (boolPoint d e) point) ?_
    fun point hpoint ↦ ?_
  · refine isMultiaffine_weightedSum _ _ (fun what point ↦ ∑ e ∈ range (2 ^ d),
      ofK (basisAt what (start + e)) * eqEval (boolPoint d e) point) fun what _ ↦ ?_
    refine IsMultiaffine.sum _ _ fun e _ ↦ ?_
    have h := Sound.isMultiaffine_eqEval (boolPoint d e)
    rw [Complete.length_boolPoint] at h
    exact h.const_mul _
  · rw [inducedWeight_eq_sum start whats queryWeights point (by rw [hpoint]; exact hstart)
      (by rw [hpoint]; exact hwhats)]
    refine weightedSum_congr _ _ fun what _ ↦ ?_
    rw [hpoint]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Complete.getD_eqKernel _ _ (by rw [hpoint]; exact Finset.mem_range.mp he), hpoint,
      mul_comm]

/-- Every queried leaf has a value `What_b` for each `b ≤ d_i`. -/
private theorem mainVars_lt_length_what (level : Level) (queries : List ℕ) :
    ∀ what ∈ queries.map (subspaceAtLeaf level), level.mainVars < what.length := by
  intro what hwhat
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hwhat
  rw [level.length_subspaceAtLeaf]
  exact level.mainVars_lt_logLaneLen

/-- The weight of the glued claims after a code switch: the weight before, plus `λ` times the
out-of-domain weight and `λ²` times the weight of the queries. -/
theorem mainWeightAt_switchState (level : Level) (s : WhirState) (oodPoint betas : List E)
    (lam : E) (queries : List ℕ) (claim : E) (x : List E) :
    (switchState level s oodPoint betas lam queries claim).mainWeightAt x =
      s.mainWeightAt x +
        lam * eqEval oodPoint (x ++ List.replicate (level.logLaneLen - level.mainVars) 0) +
        lam * lam * inducedWeight level.seedMaskLen (queries.map (subspaceAtLeaf level))
          (powers lam queries.length) x := by
  change ((s.glued ++ ([⟨lam, s.alphas.length, fun point ↦
      eqEval oodPoint (point ++ List.replicate (level.logLaneLen - level.mainVars) 0)⟩,
    ⟨lam * lam, s.alphas.length, inducedWeight level.seedMaskLen
      (queries.map (subspaceAtLeaf level)) (powers lam queries.length)⟩] : List GluedClaim)).map
    fun glued ↦ glued.scalar * glued.weightAt ((s.alphas ++ x).drop glued.foldStart)).sum = _
  rw [List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.drop_left, add_zero]
  exact (add_assoc _ _ _).symm

/-- **The weight of the queries of a code switch on aux cell `h` of lane `u` of the next level**:
`λ² Σ_q λ^q B_k(x_q)` for the carried cell `k = h 2^(ℓ_(i+1)) + u`. -/
theorem auxQueryAt_switchState {level next : Level} (hswitch : level.Switch next) (s : WhirState)
    (oodPoint betas : List E) (lam : E) (queries : List ℕ) (claim : E) {u h : ℕ}
    (hu : u < 2 ^ next.fold) (hh : h < next.auxLen) :
    (switchState level s oodPoint betas lam queries claim).auxQueryAt next.fold u h =
      lam * lam * weightedSum (powers lam queries.length) (queries.map (subspaceAtLeaf level))
        fun what ↦ ofK (level.cellBasis what (2 ^ level.mainVars + (h * 2 ^ next.fold + u))) := by
  have hrow : h < (level.seedMaskAuxLen + level.padLen) / 2 ^ next.fold := by
    rw [hswitch.carried_eq, Nat.mul_div_cancel _ (by positivity)]
    exact hh
  change ((inducedAuxWeight level (queries.map (subspaceAtLeaf level)) (powers lam queries.length)
    (boolPoint next.fold u) (eqKernel (boolPoint next.fold u))).map (lam * lam * ·)).getD h 0 = _
  rw [getD_map_mul_left, getD_inducedAuxWeight_boolPoint level _ _ hu hrow hswitch.carried_le
    (by have := hswitch.mainVars_eq; omega) (mainVars_lt_length_what level queries)]

/-- A code switch takes a state after the rounds of `level` to a state before the rounds of
`next`. -/
theorem switchState_before {n : ℕ} {level next : Level} {s : WhirState} (hs : s.After n level)
    (hswitch : level.Switch next) {oodPoint betas : List E}
    (hood : oodPoint.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (lam : E)
    (queries : List ℕ) (claim : E) :
    (switchState level s oodPoint betas lam queries claim).Before n next := by
  have hwhats := mainVars_lt_length_what level queries
  have hvars : n - s.alphas.length = level.mainVars := by
    have := hs.vars
    omega
  have hfit : level.seedMaskAuxLen ≤ 2 ^ level.mainVars :=
    le_trans (Nat.le_add_right _ _) hswitch.carried_le
  have hrow : ∀ alphas : List E, alphas.length = next.fold →
      (level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length = next.auxLen := fun alphas h ↦ by
    rw [h, hswitch.carried_eq, Nat.mul_div_cancel _ (by positivity)]
  refine ⟨fun glued hglued ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hglued with hold | hnew
    · exact hs.glued glued hold
    · rcases List.mem_cons.mp hnew with rfl | hnew
      · refine ⟨le_rfl, ?_⟩
        change IsMultiaffine (n - s.alphas.length) fun point ↦
          eqEval oodPoint (point ++ List.replicate (level.logLaneLen - level.mainVars) 0)
        rw [hvars]
        refine isMultiaffine_append_right ?_ _ (List.length_replicate ..)
        rw [Nat.add_sub_cancel' level.mainVars_lt_logLaneLen.le, ← hood]
        exact Sound.isMultiaffine_eqEval oodPoint
      · obtain rfl := List.mem_singleton.mp hnew
        refine ⟨le_rfl, ?_⟩
        change IsMultiaffine (n - s.alphas.length) (inducedWeight level.seedMaskLen
          (queries.map (subspaceAtLeaf level)) (powers lam queries.length))
        rw [hvars]
        exact isMultiaffine_inducedWeight _ _ _ _ hswitch.seedMaskLen_lt hwhats
  · change s.alphas.length + (next.fold + next.mainVars) = n
    rw [hswitch.mainVars_eq]
    exact hs.vars
  · change (List.zipWith (· + ·) s.auxWeight (carriedOodWeight level oodPoint lam) ++
      betas.map (lam * ·)).length = _
    rw [List.length_append, List.length_zipWith, hs.length_auxWeight,
      length_carriedOodWeight level oodPoint lam hood hfit, List.length_map, hbetas, min_self,
      hswitch.carried_eq]
  · intro weight hweight alphas halphas
    obtain rfl := Option.some.inj hweight
    change ((inducedAuxWeight level (queries.map (subspaceAtLeaf level))
      (powers lam queries.length) alphas (eqKernel alphas)).map (lam * lam * ·)).length = _
    rw [List.length_map, length_inducedAuxWeight, hrow alphas halphas]
  · intro weight hweight alphas halphas h hh
    obtain rfl := Option.some.inj hweight
    change ((inducedAuxWeight level (queries.map (subspaceAtLeaf level))
      (powers lam queries.length) alphas (eqKernel alphas)).map (lam * lam * ·)).getD h 0 = _
    have hterm : ∀ u ∈ range (2 ^ next.fold), (eqKernel alphas).getD u 0 *
        (switchState level s oodPoint betas lam queries claim).auxQueryAt next.fold u h =
        lam * lam * weightedSum (powers lam queries.length) (queries.map (subspaceAtLeaf level))
          fun what ↦ (eqKernel alphas).getD u 0 *
            ofK (level.cellBasis what (2 ^ level.mainVars + (h * 2 ^ next.fold + u))) :=
      fun u hu ↦ by
        rw [auxQueryAt_switchState hswitch s oodPoint betas lam queries claim
          (Finset.mem_range.mp hu) hh, weightedSum_mul_left]
        ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← weightedSum_sum, getD_map_mul_left,
      getD_inducedAuxWeight level _ _ alphas (by rw [hrow alphas halphas]; exact hh)
        hswitch.carried_le (by have := hswitch.mainVars_eq; omega) hwhats, halphas]

/-- **The weight after a code switch**, on the next message `F ++ r_ood`: cell `t` of `F` weighs
`W'[t] + λ eq(oodPoint, t) + λ² Σ_q λ^q X_j(K(x_q))`, with `j` the coefficient index of cell `t`,
and pad cell `t - laneLen` weighs `λ β`. -/
theorem denote_switchState {n : ℕ} {level next : Level} {s : WhirState} (hs : s.After n level)
    (hswitch : level.Switch next) {oodPoint : List E} (hood : oodPoint.length = level.logLaneLen)
    (betas : List E) (lam : E) (queries : List ℕ) (claim : E) {t : ℕ}
    (ht : t < level.laneLen + level.padLen) :
    (switchState level s oodPoint betas lam queries claim).denote next t =
      if t < level.laneLen then
        s.denoteFolded level t + lam * (eqKernel oodPoint).getD t 0 +
          lam * lam * weightedSum (powers lam queries.length) (queries.map (subspaceAtLeaf level))
            fun what ↦ ofK (basisAt what (level.coefficientIndex t))
      else lam * betas.getD (t - level.laneLen) 0 := by
  have hwhats := mainVars_lt_length_what level queries
  have hvars := hswitch.mainVars_eq
  have hlen : level.laneLen = 2 ^ level.mainVars + level.seedMaskAuxLen := rfl
  have hpos : 0 < 2 ^ next.fold := by positivity
  have hfit : level.seedMaskAuxLen ≤ 2 ^ level.mainVars :=
    le_trans (Nat.le_add_right _ _) hswitch.carried_le
  by_cases hmain : t < 2 ^ level.mainVars
  · -- A main cell: the two glued claims of the code switch at its cube point.
    rw [ite_eq_left (lt_trans hmain level.two_pow_mainVars_lt_laneLen),
      WhirState.denote_main _ _ (by rw [hvars]; exact hmain), hvars,
      s.denoteFolded_main level hmain, mainWeightAt_switchState, ← hood,
      eqEval_boolPoint_append_replicate oodPoint hmain
        (by rw [hood]; exact level.mainVars_lt_logLaneLen.le),
      inducedWeight_boolPoint _ _ _ hmain hswitch.seedMaskLen_lt hwhats, Level.coefficientIndex,
      ite_eq_left hmain]
  · obtain ⟨k, rfl⟩ : ∃ k, t = 2 ^ level.mainVars + k := ⟨t - 2 ^ level.mainVars, by omega⟩
    have hk : k < level.seedMaskAuxLen + level.padLen := by omega
    have hdenote := (switchState level s oodPoint betas lam queries claim).denote_carried next k
    rw [hvars] at hdenote
    rw [hdenote, auxQueryAt_switchState hswitch s oodPoint betas lam queries claim
      (Nat.mod_lt _ hpos) (by
        rw [Nat.div_lt_iff_lt_mul hpos, ← hswitch.carried_eq]
        exact hk), Nat.div_add_mod']
    change (List.zipWith (· + ·) s.auxWeight (carriedOodWeight level oodPoint lam) ++
      betas.map (lam * ·)).getD k 0 + _ = _
    have hcarriedLen : (List.zipWith (· + ·) s.auxWeight
        (carriedOodWeight level oodPoint lam)).length = level.seedMaskAuxLen := by
      rw [List.length_zipWith, hs.length_auxWeight,
        length_carriedOodWeight level oodPoint lam hood hfit, min_self]
    by_cases hcarried : k < level.seedMaskAuxLen
    · -- A cell of `F` after the main cells.
      have hlane : 2 ^ level.mainVars + k < level.laneLen := by omega
      rw [ite_eq_left hlane, List.getD_append _ _ _ _ (by rw [hcarriedLen]; exact hcarried),
        getD_zipWith_add _ _ (by rw [hs.length_auxWeight]; exact hcarried)
          (by rw [length_carriedOodWeight level oodPoint lam hood hfit]; exact hcarried),
        getD_carriedOodWeight level oodPoint lam hcarried hood hfit, s.denoteFolded_carried]
      simp only [Level.cellBasis, hlane, ite_true]
    · -- A pad cell: `λ β`, and no weight of the queries.
      have hlane : ¬2 ^ level.mainVars + k < level.laneLen := by omega
      rw [ite_eq_right hlane, List.getD_append_right _ _ _ _ (by rw [hcarriedLen]; omega),
        hcarriedLen, getD_map_mul_left]
      simp only [Level.cellBasis, hlane, ite_false, ofK_zero, weightedSum_zero, mul_zero, add_zero]
      congr 2
      omega

/-- **The weight after a code switch against a message** `F ++ r_ood`:
`⟨W_(i+1), F ++ r_ood⟩ = ⟨W', F⟩ + λ (⟨eq(oodPoint, ·), F⟩ + ⟨β, r_ood⟩) + λ² Σ_q λ^q P_F(x_q)`,
with `P_F(x_q)` the lane polynomial of `F` at leaf `x_q`. -/
theorem sum_denote_switchState {n : ℕ} {level next : Level} {s : WhirState} (hs : s.After n level)
    (hswitch : level.Switch next) {oodPoint betas : List E}
    (hood : oodPoint.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (lam : E)
    (queries : List ℕ) (claim : E) {F pad : List E} (hF : F.length = level.laneLen)
    (hpad : pad.length = level.padLen) :
    ∑ t ∈ range (level.laneLen + level.padLen),
        (switchState level s oodPoint betas lam queries claim).denote next t *
          (F ++ pad).getD t 0 =
      ∑ c ∈ range level.laneLen, s.denoteFolded level c * F.getD c 0 +
        lam * (dot (eqKernel oodPoint) F + dot betas pad) +
        lam * lam * weightedSum (powers lam queries.length) queries fun x ↦
          novelEval (toCoefficientOrder level F) (subspaceAtLeaf level x) := by
  have hlane : ∀ t ∈ range level.laneLen,
      (switchState level s oodPoint betas lam queries claim).denote next t * (F ++ pad).getD t 0 =
        s.denoteFolded level t * F.getD t 0 + lam * ((eqKernel oodPoint).getD t 0 * F.getD t 0) +
          lam * lam * weightedSum (powers lam queries.length) (queries.map (subspaceAtLeaf level))
            fun what ↦ F.getD t 0 * ofK (basisAt what (level.coefficientIndex t)) := fun t ht ↦ by
    have ht' := Finset.mem_range.mp ht
    rw [denote_switchState hs hswitch hood betas lam queries claim (by omega), ite_eq_left ht',
      List.getD_append _ _ _ _ (by rw [hF]; exact ht'), weightedSum_mul_left]
    ring
  have hpadCell : ∀ j ∈ range level.padLen,
      (switchState level s oodPoint betas lam queries claim).denote next (level.laneLen + j) *
        (F ++ pad).getD (level.laneLen + j) 0 = lam * (betas.getD j 0 * pad.getD j 0) :=
    fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      rw [denote_switchState hs hswitch hood betas lam queries claim (by omega),
        ite_eq_right (by omega), Nat.add_sub_cancel_left,
        List.getD_append_right _ _ _ _ (by rw [hF]; omega), hF, Nat.add_sub_cancel_left, mul_assoc]
  have hqueries : weightedSum (powers lam queries.length) queries (fun x ↦
      novelEval (toCoefficientOrder level F) (subspaceAtLeaf level x)) =
      weightedSum (powers lam queries.length) (queries.map (subspaceAtLeaf level)) fun what ↦
        ∑ t ∈ range level.laneLen, F.getD t 0 * ofK (basisAt what (level.coefficientIndex t)) := by
    rw [weightedSum_map]
    refine weightedSum_congr _ _ fun x _ ↦ ?_
    exact novelEval_toCoefficientOrder level F _ hF
      (by rw [level.length_subspaceAtLeaf]; exact level.laneLen_le)
  rw [Finset.sum_range_add, Finset.sum_congr rfl hlane, Finset.sum_congr rfl hpadCell,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← weightedSum_sum, hqueries, dot_eq_sum_min (eqKernel oodPoint) F,
    eqKernel_length, hood, hF, min_eq_right level.laneLen_le,
    Complete.dot_eq_sum betas pad (by rw [hbetas, hpad]), hbetas]
  ring

/-- **The claim after a code switch is the weight against the next message**, whenever the claim
after the rounds is `⟨W', F⟩`, the out-of-domain value is `⟨eq(oodPoint, ·), F⟩ + ⟨β, r_ood⟩`
and each opened leaf folds to `P_F(x_q)`. -/
theorem claim_switchState {n : ℕ} {level next : Level} {s : WhirState} (hs : s.After n level)
    (hswitch : level.Switch next) {oodPoint betas : List E}
    (hood : oodPoint.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (lam : E)
    (queries : List ℕ) {F pad : List E} (hF : F.length = level.laneLen)
    (hpad : pad.length = level.padLen) {oodValue batched : E}
    (hclaim : s.claim = ∑ c ∈ range level.laneLen, s.denoteFolded level c * F.getD c 0)
    (hoodValue : oodValue = dot (eqKernel oodPoint) F + dot betas pad)
    (hbatched : batched = weightedSum (powers lam queries.length) queries fun x ↦
      novelEval (toCoefficientOrder level F) (subspaceAtLeaf level x)) :
    (switchState level s oodPoint betas lam queries
        (s.claim + lam * oodValue + lam * lam * batched)).claim =
      ∑ t ∈ range (level.laneLen + level.padLen),
        (switchState level s oodPoint betas lam queries
          (s.claim + lam * oodValue + lam * lam * batched)).denote next t *
          (F ++ pad).getD t 0 := by
  rw [sum_denote_switchState hs hswitch hood hbetas lam queries _ hF hpad, ← hclaim, ← hoodValue,
    ← hbatched]
  rfl

/-! ## The base case -/

/-- **The terminal identity**: the glued claims at `α ++ tail` are the multilinear extension at
`tail` of the weight on the main cells of `F`. -/
theorem mainWeightAt_eq_multilinearEval {n : ℕ} {level : Level} {s : WhirState}
    (hs : s.After n level) {tail : List E} (htail : tail.length = level.mainVars) :
    s.mainWeightAt tail =
      multilinearEval ((List.range (2 ^ level.mainVars)).map (s.denoteFolded level)) tail := by
  have h := s.mainWeightAt_append hs.glued tail []
    (by rw [List.length_nil, Nat.add_zero, htail]; exact hs.vars)
  rw [List.append_nil] at h
  rw [h, Complete.multilinearEval_eq_sum level.mainVars _ tail (by simp) htail, htail]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.mp hu
  rw [getD_map_range _ hu', s.denoteFolded_main level hu', List.append_nil,
    Complete.getD_eqKernel _ _ (by rw [htail]; exact hu'), htail, mul_comm]

/-- **The weight against a lane in the weight order**, as the base case splits it: the main cells
against the weight on the main cells, and the cells after them against `auxWeight`. -/
theorem sum_denoteFolded_mul {n : ℕ} {level : Level} {s : WhirState} (hs : s.After n level)
    {answer : List E} (hanswer : answer.length = level.laneLen) :
    ∑ c ∈ range level.laneLen, s.denoteFolded level c * answer.getD c 0 =
      dot ((List.range (2 ^ level.mainVars)).map (s.denoteFolded level))
          (answer.take (2 ^ level.mainVars)) +
        dot s.auxWeight (answer.drop (2 ^ level.mainVars)) := by
  have hlen : level.laneLen = 2 ^ level.mainVars + level.seedMaskAuxLen := rfl
  have hmain : dot ((List.range (2 ^ level.mainVars)).map (s.denoteFolded level))
      (answer.take (2 ^ level.mainVars)) =
      ∑ c ∈ range (2 ^ level.mainVars), s.denoteFolded level c * answer.getD c 0 := by
    rw [Complete.dot_eq_sum _ _ (by
      rw [List.length_map, List.length_range, List.length_take, hanswer, hlen]; omega),
      List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc' := Finset.mem_range.mp hc
    rw [getD_map_range _ hc']
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hc', ← List.getD_eq_getElem?_getD]
  have hcarried : dot s.auxWeight (answer.drop (2 ^ level.mainVars)) =
      ∑ k ∈ range level.seedMaskAuxLen,
        s.denoteFolded level (2 ^ level.mainVars + k) * answer.getD (2 ^ level.mainVars + k) 0 := by
    rw [Complete.dot_eq_sum _ _ (by
      rw [hs.length_auxWeight, List.length_drop, hanswer, hlen]; omega), hs.length_auxWeight]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [s.denoteFolded_carried]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  rw [hmain, hcarried, hlen, Finset.sum_range_add]

end LeanPcs

end
