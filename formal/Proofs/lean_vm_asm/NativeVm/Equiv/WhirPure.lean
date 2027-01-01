module

public import NativeVm.Model.Whir
public import NativeVm.Equiv.Folds
public import NativeVm.Equiv.LayoutSpec
public import NativeVm.Equiv.Transcript
public import Spec.Verifier.Whir
import Mathlib.Data.Nat.Bitwise

/-!
# The stacked opening's pure steps, the model against the statement

* A query position is a word: `queryBits_toNat` reads `queryBits` as the statement's
  `(eToNat c >>> shift) % 2^depth` for `depth ≤ 64`, and a position `q` is the statement's
  `K.ofBits q.toNat = K.ofLane q` (`ofBits_toNat`).
* The rows and folds: `toList_map_extRow`, `toList_map_foldLanes`, `toE_foldRow`.
* The subspace polynomials: `toList_map_subspaceRoots`; `subspaceTable μ` is the statement's
  `(subspaceRoots μ).map fun r ↦ (r, r⁻¹)` (`toList_map_subspaceTable`), so `subspaceAtTable` on
  it, computed once per level, is `subspaceAt μ` at every position (`toList_map_subspaceAtTable`,
  `toList_map_subspaceAt`); `toList_map_novelBasis`, `toE_novelEval`, `toE_inducedWeight`.
* The weights as data: `GluedClaimW.toSpec` expands a slot into the statement's two claims,
  `BasisW.Rel` relates the basis to its function, and `WhirStateW.Rel` relates the loop states.
-/

@[expose] public section

namespace NativeVm.Equiv

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

/-! ## Words as numbers and lanes -/

theorem testBit_word (w : UInt64) {i : ℕ} (hi : 64 ≤ i) : w.toNat.testBit i = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by omega) hi))

private theorem queryPair_testBit (lo hi : UInt64) {s i : ℕ} (hs : s < 64) (hi' : i < 64) :
    (queryPair lo hi s).toNat.testBit i =
      if s + i < 64 then lo.toNat.testBit (s + i) else hi.toNat.testBit (s + i - 64) := by
  by_cases h0 : s = 0
  · subst s
    simp [queryPair, hi']
  simp only [queryPair, h0, ite_false, UInt64.toNat_or, Nat.testBit_or,
    UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have hr : s.toUInt64.toNat % 64 = s := by simp; omega
  have hl : (64 - s).toUInt64.toNat % 64 = 64 - s := by simp; omega
  rw [hr, hl]
  by_cases h : s + i < 64
  · have hh : ¬ i ≥ 64 - s := by omega
    simp [hi', h, hh]
  · have hh : i ≥ 64 - s := by omega
    simp [hi', h, hh, testBit_word lo (by omega : 64 ≤ s + i)]
    congr 1
    omega

private theorem eToNat_testBit (c : EW) (i : ℕ) :
    (Verifier.eToNat c.toE).testBit i =
      if i < 64 then c.c0.toNat.testBit i
      else if i < 128 then c.c1.toNat.testBit (i - 64)
      else c.c2.toNat.testBit (i - 128) := by
  have h : Verifier.eToNat c.toE =
      2 ^ 64 * (2 ^ 64 * c.c2.toNat + c.c1.toNat) + c.c0.toNat := by
    change c.c0.toNat + 2 ^ 64 * c.c1.toNat + 2 ^ 128 * c.c2.toNat = _
    omega
  rw [h, Nat.testBit_two_pow_mul_add _ c.c0.toNat_lt]
  by_cases hi : i < 64
  · simp [hi]
  simp only [hi, ite_false, Nat.testBit_two_pow_mul_add _ c.c1.toNat_lt]
  have h₁ : i - 64 < 64 ↔ i < 128 := by omega
  simp only [h₁, show i - 64 - 64 = i - 128 by omega]

/-- The shifted 64-bit window of a challenge's 192-bit integer, before the mask. -/
theorem queryWindow_toNat (c : EW) (shift : ℕ) :
    (if shift < 64 then queryPair c.c0 c.c1 shift
      else if shift < 128 then queryPair c.c1 c.c2 (shift - 64)
      else if shift < 192 then c.c2 >>> (shift - 128).toUInt64
      else 0).toNat = (Verifier.eToNat c.toE >>> shift) % 2 ^ 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, eToNat_testBit]
  by_cases hi : i < 64
  swap
  · simp only [hi, decide_false, Bool.false_and]
    exact testBit_word _ (by omega)
  simp only [hi, decide_true, Bool.true_and]
  by_cases h₀ : shift < 64
  · rw [ite_eq_left h₀, queryPair_testBit _ _ h₀ hi,
      ite_eq_left (show shift + i < 128 by omega)]
  simp only [h₀, ite_false, ite_eq_right (show ¬ shift + i < 64 by omega)]
  by_cases h₁ : shift < 128
  · rw [ite_eq_left h₁, queryPair_testBit _ _ (by omega : shift - 64 < 64) hi]
    simp only [show shift - 64 + i = shift + i - 64 by omega,
      show shift + i - 64 < 64 ↔ shift + i < 128 by omega,
      show shift + i - 64 - 64 = shift + i - 128 by omega]
  simp only [h₁, ite_false, ite_eq_right (show ¬ shift + i < 128 by omega)]
  by_cases h₂ : shift < 192
  · have hr : (shift - 128).toUInt64.toNat % 64 = shift - 128 := by simp; omega
    rw [ite_eq_left h₂, UInt64.toNat_shiftRight, Nat.testBit_shiftRight, hr,
      show shift - 128 + i = shift + i - 128 by omega]
  simp [h₂, testBit_word c.c2 (by omega : 64 ≤ shift + i - 128)]

/-- **`queryBits`** is the statement's position, `depth ≤ 64`. -/
theorem queryBits_toNat (c : EW) (shift : ℕ) {depth : ℕ} (hd : depth ≤ 64) :
    (queryBits c shift depth).toNat = (Verifier.eToNat c.toE >>> shift) % 2 ^ depth := by
  unfold queryBits
  by_cases h : 64 ≤ depth
  · simp only [h, ite_true]
    rw [queryWindow_toNat]
    have : depth = 64 := by omega
    subst this; rfl
  · simp only [h, ite_false]
    rw [UInt64.toNat_and, queryWindow_toNat]
    have hm : ((1 : UInt64) <<< depth.toUInt64 - 1).toNat = 2 ^ depth - 1 := by
      have h1 : ((1 : UInt64) <<< depth.toUInt64).toNat = 2 ^ depth := by
        rw [UInt64.toNat_shiftLeft, UInt64.toNat_one,
          show depth.toUInt64.toNat % 64 = depth by simp; omega, Nat.one_shiftLeft]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      rw [UInt64.toNat_sub_of_le _ _
        (UInt64.le_iff_toNat_le.mpr (by rw [h1]; exact Nat.one_le_two_pow)), h1]
      rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd]
    exact Nat.pow_dvd_pow 2 (by omega)

theorem ofBits_toNat (q : UInt64) : K.ofBits q.toNat = K.ofLane q := by
  simp [K.ofBits]

theorem Array.getD_eq_toList_getD {α : Type} (a : Array α) (i : ℕ) (d : α) :
    a.getD i d = a.toList.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem toList_extract_end {α : Type} (a : Array α) (k : ℕ) :
    (a.extract k a.size).toList = a.toList.drop k := by
  rw [Array.toList_extract, List.extract_eq_take_drop,
    List.take_of_length_le (l := List.drop _ _) (by simp)]

theorem toList_extract_zero {α : Type} (a : Array α) (k : ℕ) :
    (a.extract 0 k).toList = a.toList.take k := by
  rw [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]

/-! ## Rows and folds -/

private theorem extRow_aux : ∀ l : List UInt64,
    (List.range (l.length / 3)).map (fun i ↦
      (⟨l.getD (3 * i) 0, l.getD (3 * i + 1) 0, l.getD (3 * i + 2) 0⟩ : EW).toE) =
      Verifier.extRow (l.map K.ofLane)
  | [] => rfl
  | [_] => by simp [Verifier.extRow]
  | [_, _] => by simp [Verifier.extRow]
  | a :: b :: c :: l => by
    rw [show (a :: b :: c :: l).length / 3 = l.length / 3 + 1 by simp; omega,
      List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, List.map_cons, List.map_cons,
      Verifier.extRow, ← extRow_aux l]
    refine congrArg₂ _ rfl (List.map_congr_left fun i _ ↦ ?_)
    simp only [Function.comp_apply, show 3 * (i + 1) = 3 * i + 1 + 1 + 1 by omega,
      List.getD_cons_succ]

theorem toList_map_extRow (row : Array UInt64) :
    (Model.extRow row).toList.map EW.toE = Verifier.extRow (row.toList.map K.ofLane) := by
  rw [← extRow_aux, Model.extRow, Array.toList_map, Array.toList_range, List.map_map,
    ← Array.length_toList]
  simp only [Function.comp_def, Array.getD_eq_toList_getD]

private theorem foldLanes_aux (alpha : EW) : ∀ l : List EW,
    (List.range (l.length / 2)).map (fun i ↦
      (l.getD (2 * i) 0 + alpha * (l.getD (2 * i) 0 + l.getD (2 * i + 1) 0)).toE) =
      Verifier.foldPairs alpha.toE (l.map EW.toE)
  | [] => rfl
  | [_] => by simp [Verifier.foldPairs]
  | a :: b :: l => by
    rw [show (a :: b :: l).length / 2 = l.length / 2 + 1 by simp; omega, List.range_succ_eq_map,
      List.map_cons, List.map_map, List.map_cons, List.map_cons, Verifier.foldPairs,
      ← foldLanes_aux alpha l]
    refine congrArg₂ _ ?_ (List.map_congr_left fun i _ ↦ ?_)
    · simp only [List.getD_cons_zero, List.getD_cons_succ, mul_zero, EW.toE_add, EW.toE_mul]
      ring
    · simp only [Function.comp_apply, show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
        List.getD_cons_succ]

theorem toList_map_foldLanes (alpha : EW) (values : Array EW) :
    (Model.foldLanes alpha values).toList.map EW.toE =
      Verifier.foldPairs alpha.toE (values.toList.map EW.toE) := by
  rw [← foldLanes_aux, Model.foldLanes, Array.toList_map, Array.toList_range, List.map_map,
    ← Array.length_toList]
  simp only [Function.comp_def, Array.getD_eq_toList_getD]

theorem toE_foldRow (values alphas : Array EW) :
    (Model.foldRow values alphas).toE =
      Verifier.foldRow (values.toList.map EW.toE) (alphas.toList.map EW.toE) := by
  unfold Model.foldRow Verifier.foldRow Verifier.multilinearEval
  rw [← Array.foldl_toList, getD_map EW.toE, EW.toE_zero,
    foldl_hom (fun v : Array EW ↦ v.toList.map EW.toE) EW.toE
      (g := fun values alpha ↦ Verifier.foldPairs alpha values)
      (fun a b ↦ toList_map_foldLanes b a)]
  generalize List.foldl _ _ _ = l
  cases l <;> rfl

theorem toList_map_lanes (index : ℕ) {fold : ℕ} (hfold : index = 0 → fold = Whir.initialFold)
    (row : Array UInt64) :
    (lanesOf index row).toList.map EW.toE =
      Verifier.lanesOf index fold (row.toList.map K.ofLane) := by
  unfold lanesOf Verifier.lanesOf
  split
  · rename_i h
    simp [hfold h, Function.comp_def]
  · exact toList_map_extRow row

/-! ## The subspace polynomials -/

theorem subspaceRootsAux_nil : ∀ (n : ℕ) (last : K), Verifier.subspaceRootsAux n last [] = []
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem subspaceRoots_fold
    {step : Array UInt64 × UInt64 × Array UInt64 → ℕ → Array UInt64 × UInt64 × Array UInt64}
    (hnil : ∀ roots last layer x, (layer.map fun v ↦ ksquare v ^^^ kmul last v).toList = [] →
      step (roots, last, layer) x = (roots, last, #[]))
    (hcons : ∀ roots last layer x root rest,
      (layer.map fun v ↦ ksquare v ^^^ kmul last v).toList = root :: rest →
      step (roots, last, layer) x = (roots.push root, root, rest.toArray)) :
    ∀ (l : List ℕ) (roots : Array UInt64) (last : UInt64) (layer : Array UInt64),
    (l.foldl step (roots, last, layer)).1.toList.map K.ofLane =
      roots.toList.map K.ofLane ++
        Verifier.subspaceRootsAux l.length (K.ofLane last) (layer.toList.map K.ofLane)
  | [], roots, _, _ => by simp [Verifier.subspaceRootsAux]
  | x :: l, roots, last, layer => by
    rw [List.foldl_cons, List.length_cons, Verifier.subspaceRootsAux]
    have hmap : (layer.toList.map K.ofLane).map (fun v ↦ v * v + K.ofLane last * v) =
        (layer.map fun v ↦ ksquare v ^^^ kmul last v).toList.map K.ofLane := by
      simp [Function.comp_def, K_ofLane_xor, K_ofLane_kmul, K_ofLane_ksquare]
    rw [hmap]
    cases h : (layer.map fun v ↦ ksquare v ^^^ kmul last v).toList with
    | nil =>
      rw [hnil roots last layer x h, subspaceRoots_fold hnil hcons l roots last #[]]
      simp [subspaceRootsAux_nil]
    | cons root rest =>
      rw [hcons roots last layer x root rest h, subspaceRoots_fold hnil hcons l]
      simp

theorem toList_map_subspaceRoots (logN : ℕ) :
    (Model.subspaceRoots logN).toList.map K.ofLane = Verifier.subspaceRoots logN := by
  unfold Model.subspaceRoots Verifier.subspaceRoots
  dsimp only
  rw [subspaceRoots_fold (fun _ _ _ _ h ↦ by simp only [h]) (fun _ _ _ _ _ _ h ↦ by simp only [h]),
    List.length_range]
  simp only [Array.toList_map, Array.toList_range, List.map_map, Function.comp_def]
  exact congrArg₂ _ rfl rfl

theorem toList_map_subspaceTable (mu : ℕ) :
    (Model.subspaceTable mu).toList.map (fun p ↦ (K.ofLane p.1, K.ofLane p.2)) =
      (Verifier.subspaceRoots mu).map fun root ↦ (root, root⁻¹) := by
  rw [← toList_map_subspaceRoots, Model.subspaceTable, Array.toList_map, List.map_map,
    List.map_map]
  simp [Function.comp_def, K_ofLane_kinv]

theorem subspaceAt_fold : ∀ (l : List (UInt64 × UInt64)) (out : Array UInt64) (w : UInt64),
    (l.foldl (fun (acc : Array UInt64 × UInt64) (root, inverse) ↦
      (acc.1.push (kmul acc.2 inverse), ksquare acc.2 ^^^ kmul root acc.2)) (out, w)).1.toList.map
        K.ofLane =
      out.toList.map K.ofLane ++
        Verifier.subspaceAtAux (l.map fun p ↦ (K.ofLane p.1, K.ofLane p.2)) (K.ofLane w)
  | [], out, _ => by simp [Verifier.subspaceAtAux]
  | (root, inverse) :: l, out, w => by
    rw [List.foldl_cons, List.map_cons, Verifier.subspaceAtAux, subspaceAt_fold l]
    simp [K_ofLane_xor, K_ofLane_kmul, K_ofLane_ksquare]

theorem toList_map_subspaceAtTable (table : Array (UInt64 × UInt64)) (x : UInt64) :
    (Model.subspaceAtTable table x).toList.map K.ofLane =
      Verifier.subspaceAtAux (table.toList.map fun p ↦ (K.ofLane p.1, K.ofLane p.2)) (K.ofLane x) := by
  unfold Model.subspaceAtTable
  rw [← Array.foldl_toList, subspaceAt_fold]
  rfl

/-- **`subspaceAt` from the level's table** is the statement's, rebuilt per call. -/
theorem toList_map_subspaceAt (mu : ℕ) (x : UInt64) :
    (Model.subspaceAt mu x).toList.map K.ofLane = Verifier.subspaceAt mu (K.ofLane x) := by
  rw [Model.subspaceAt, toList_map_subspaceAtTable, toList_map_subspaceTable]
  rfl

theorem toList_map_novelBasis (what : Array UInt64) (count : ℕ) :
    (Model.novelBasis what count).toList.map K.ofLane =
      Verifier.novelBasis (what.toList.map K.ofLane) count := by
  unfold Model.novelBasis Verifier.novelBasis
  rw [toList_extract_zero, List.map_take, ← Array.foldl_toList,
    foldl_hom (fun v : Array UInt64 ↦ v.toList.map K.ofLane) K.ofLane
      (g := fun basis value ↦ if count ≤ basis.length then basis else basis ++ basis.map (· * value))
      (fun a b ↦ by split <;> simp_all [Function.comp_def, K_ofLane_kmul])]
  rfl

theorem toE_novelEval (coefficients : Array EW) (what : Array UInt64) :
    (Model.novelEval coefficients what).toE =
      Verifier.novelEval (coefficients.toList.map EW.toE) (what.toList.map K.ofLane) := by
  unfold Model.novelEval Verifier.novelEval
  rw [toE_sumE, Array.toList_zipWith, List.map_zipWith, List.length_map, Array.length_toList,
    ← toList_map_novelBasis, List.zipWith_map]
  simp [EW.toE_scale, mul_comm]

/-! ## Batching and induced weights -/

private theorem foldPowers_eq {α : Type} (base : E) (f : E → α → E)
    (items : List α) (total power : E) :
    (items.foldl (fun (acc : E × E) item ↦ (acc.1 + f acc.2 item, acc.2 * base))
      (total, power)).1 =
      (List.zipWith f (Verifier.powersFrom power base items.length) items).foldl (· + ·) total := by
  induction items generalizing total power with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, Verifier.powersFrom, List.zipWith_cons_cons]
    exact ih _ _

private theorem toE_sumWithPowers {α β : Type} (lambda : EW) (items : Array α)
    (map : α → β) (term : EW → α → EW) (term' : E → β → E)
    (hterm : ∀ w a, (term w a).toE = term' w.toE (map a)) :
    (sumWithPowers lambda items term).toE =
      Verifier.sumE (List.zipWith term' (Verifier.powers lambda.toE items.size)
        (items.toList.map map)) := by
  unfold sumWithPowers Verifier.sumE Verifier.powers
  rw [← Array.foldl_toList]
  have h := foldl_hom (fun p : EW × EW ↦ (p.1.toE, p.2.toE)) map
    (f := fun (acc : EW × EW) item ↦ (acc.1 + term acc.2 item, acc.2 * lambda))
    (g := fun (acc : E × E) item ↦ (acc.1 + term' acc.2 item, acc.2 * lambda.toE))
    (fun a b ↦ by simp only [EW.toE_add, EW.toE_mul, hterm]) items.toList (0, 1)
  simpa only [EW.toE_zero, EW.toE_one, foldPowers_eq, List.length_map, Array.length_toList] using
    congrArg Prod.fst h

private theorem foldl_zip_contributions {α : Type} (f : E → α → E)
    (weights : List E) (items : List α) (total : E) :
    (List.zip weights items).foldl (fun t (w, a) ↦ t + f w a) total =
      (List.zipWith f weights items).foldl (· + ·) total := by
  induction weights generalizing items total with
  | nil => rfl
  | cons w ws ih =>
    cases items with
    | nil => rfl
    | cons a as => exact ih as (total + f w a)

theorem toE_inducedWeight (mu : ℕ) (queries : Array UInt64) (lambda : EW) (point : Array EW) :
    (Model.inducedWeight mu queries lambda point).toE =
      Verifier.inducedWeight mu (queries.toList.map UInt64.toNat)
        (Verifier.powers lambda.toE queries.size) (point.toList.map EW.toE) := by
  unfold Model.inducedWeight Verifier.inducedWeight
  let term (weight : E) (query : ℕ) :=
    (List.zip (point.toList.map EW.toE) (Verifier.subspaceAt mu (K.ofBits query))).foldl
      (fun product (challenge, value) ↦ product * (1 + challenge * ofK (1 + value))) weight
  change _ = (List.zip _ _).foldl (fun total (weight, query) ↦ total + term weight query) 0
  rw [foldl_zip_contributions]
  refine toE_sumWithPowers lambda queries UInt64.toNat _ term fun weight query ↦ ?_
  dsimp only [term]
  rw [ofBits_toNat, ← toList_map_subspaceAt, Model.subspaceAt, ← Array.foldl_toList,
    Array.toList_zip, List.zip_map,
    foldl_hom EW.toE (Prod.map EW.toE K.ofLane)
      (g := fun product (challenge, value) ↦ product * (1 + challenge * ofK (1 + value)))]
  intro product ⟨challenge, value⟩
  simp [EW.toE_scale, K_ofLane_xor, K_ofLane_one, mul_comm]

/-- The non-final level batches its folded rows in query order. -/
theorem toE_batchedOf (index : ℕ) {fold : ℕ} (hfold : index = 0 → fold = Whir.initialFold)
    (alphas : Array EW) (words : Array (Array UInt64)) (lambda : EW) :
    (batchedOf index alphas words lambda).toE =
      Verifier.sumE (List.zipWith
        (fun row w ↦ w * Verifier.foldRow (Verifier.lanesOf index fold row) (alphas.toList.map EW.toE))
        (words.toList.map (·.toList.map K.ofLane)) (Verifier.powers lambda.toE words.size)) := by
  rw [batchedOf, List.zipWith_comm]
  exact toE_sumWithPowers lambda words (·.toList.map K.ofLane) _ _
    fun w row ↦ by rw [EW.toE_mul, toE_foldRow, toList_map_lanes index hfold]

/-! ## The weights as data -/

/-- Expand one level's slot into its two claims in transcript order. -/
def _root_.NativeVm.Model.GluedClaimW.toSpec (g : GluedClaimW) : List Verifier.GluedClaim :=
  let lam := g.lambda.toE
  [⟨lam, g.foldStart, Verifier.eqEval (g.p.toList.map EW.toE)⟩,
   ⟨lam * lam, g.foldStart, Verifier.inducedWeight g.p.size (g.queries.toList.map UInt64.toNat)
     (Verifier.powers lam g.queries.size)⟩]

/-- `evaluateBasis` as data evaluates as the statement's function at every point of words. -/
def _root_.NativeVm.Model.BasisW.Rel (b : BasisW) (f : List E → E) : Prop :=
  ∀ x : Array EW, (b.eval x).toE = f (x.toList.map EW.toE)

theorem _root_.NativeVm.Model.BasisW.rel_mk {scales : Array EW} {claims : Array StackClaimW} {scales' : List E}
    {claims' : List Verifier.StackClaim} (hs : scales.toList.map EW.toE = scales')
    (hc : List.Forall₂ StackClaimW.Rel claims.toList claims') :
    BasisW.Rel ⟨scales, claims⟩ fun point ↦ Verifier.dot scales' (claims'.map fun c ↦ c.1 point) := by
  intro x
  rw [BasisW.eval, toE_dot, hs, Array.toList_map, List.map_map]
  congr 1
  generalize claims.toList = l at hc ⊢
  induction hc with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ _ (h.1 x) ih

/-- The level loop's state is the statement's. -/
structure _root_.NativeVm.Model.WhirStateW.Rel (s : WhirStateW) (s' : Verifier.WhirState) : Prop where
  claim : s.claim.toE = s'.claim
  alphas : s.alphas.toList.map EW.toE = s'.alphas
  glued : s.glued.toList.flatMap GluedClaimW.toSpec = s'.glued

end NativeVm.Equiv
