module

public import Zkvm.Cost.Price.Extractor.LinkKit
import Zkvm.Facts.LayoutBound
import Zkvm.Facts.Layout
public import Zkvm.Verifier.Cost
import Iop.ToMathlib.List
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Compiled prices within bounds: the decoders

The compiled prices of the sizes' decoder (`decSizesLC`, its check from the bytecode's length,
`sizesOfN_le`, which the decoder calls too), the body's skeleton (`skBodyLC`) and the body's decoder
(`decBodyLC`) within constants, on the shapes the sizes' check admits (`LayOK`,
`layOK_of_sizesOfN`).
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price Cost.Ram.Auto
open Cost.Ram.Lang
open Cost.Ram.Lang (PrimitiveOperation)
open Cost.Machine
open Cost.Machine (Op limbs)

@[expose] public section

/-! ## Generic -/

/-- The atoms the decoders' bounds read. -/
theorem dec_atoms : Cost.Ram.Price.field = 18 ∧ ctor 0 = 13 ∧ ctor 3 = 49 ∧ ctor 4 = 61 ∧ Cost.Ram.Price.closure 0 = 20 ∧
    Cost.Ram.Price.closure 1 = 32 ∧ Cost.Ram.Price.closure 2 = 44 ∧ call 0 = 21 ∧ call 4 = 69 ∧ call 5 = 81 ∧ call 7 = 105 ∧
    capture 0 = 0 ∧ capture 1 = 17 ∧ capture 2 = 34 ∧ apply 0 = 51 ∧ Cost.Ram.Price.fields 0 = 0 ∧ arrGet = 41 ∧
    nth 0 = 688 ∧ capture 4 = 68 ∧ Cost.Ram.Price.closure 4 = 68 := by
  and_intros <;> rfl

/-- `bitLength n`, `n < 2^64`. -/
theorem bitLength_le {n : ℕ} (hn : n < 2 ^ 64) :
    Cost.Ram.Auto.Common.bitLength.c0.price n ≤ 12000 := by
  have := op_eq0_le_word hn
  have := log2Rec_le 64 n le_rfl hn
  have := op_le_word (o := .add) ((Nat.log2_le_self n).trans_lt hn) (b := 1) (by decide)
  rw [Cost.Ram.Auto.Common.bitLength.c0.price_eq]
  split <;> kit_omega [dec_atoms]

/-- `grindingBits n`, `n < 2^64`. -/
theorem grindingBits_le {n : ℕ} (hn : n < 2 ^ 64) :
    Cost.Ram.Auto.Common.Grinding.grindingBits.c0.price n ≤ 12000 := by
  have := op_lt_le_word (a := 1) hn
  have := log2Rec_le 64 (n - 1) le_rfl (by omega)
  have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
  have := op_le_word (o := .add) ((Nat.log2_le_self (n - 1)).trans_lt (by omega : n - 1 < 2 ^ 64))
    (b := 1) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := 128)
    (b := Common.Grinding.securityBits) (by decide) (by decide)
  rw [Cost.Ram.Auto.Common.Grinding.grindingBits.c0.price_eq]
  by_cases h1 : n ≤ 1
  · have := op_le_word (o := .truncatedSubtract) (a := 0)
      (b := 128 - Common.Grinding.securityBits) (by decide) (by decide)
    simp only [h1, ↓reduceIte]
    kit_omega [dec_atoms]
  · have := op_le_word (o := .truncatedSubtract) (a := (n - 1).log2 + 1)
      (b := 128 - Common.Grinding.securityBits)
      (by have := Nat.log2_le_self (n - 1); omega) (by decide)
    simp only [h1, ↓reduceIte]
    kit_omega [dec_atoms]

open _root_.LeanVM.Protocol.EndToEnd.Sound Cost.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound in
/-- A grind's skeleton. -/
theorem skGrind_le {b : ℕ} (hb : b < 2 ^ 64) : skGrind.c0.price b ≤ 140 := by
  have := op_eq0_le_word hb
  rw [skGrind.c0.price_eq]
  split <;> kit_omega [dec_atoms]

open _root_.LeanVM.Protocol.EndToEnd.Sound Cost.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound in
theorem skGrind_length (b : ℕ) : (skGrind b).length ≤ 1 := by
  unfold skGrind; split <;> simp

open _root_.LeanVM.Protocol.EndToEnd.Sound Cost.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound in
theorem skRound_length (c : ℕ) (e : Bool) : (skRound c e).length ≤ c + 2 := by
  have := skGrind_length (Common.Grinding.grindingBits (c - 1))
  have := skGrind_length (Common.Grinding.grindingBits (c - 1 + 1))
  cases e <;> simp only [skRound, List.length_append, List.length_cons, List.length_replicate] <;>
    omega

open _root_.LeanVM.Protocol.EndToEnd.Sound Cost.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound in
theorem skSum_length (c : ℕ) : ∀ eqs : List Bool, (skSum c eqs).length ≤ eqs.length * (c + 3)
  | [] => by simp [skSum]
  | e :: eqs => by
    have ih := skSum_length c eqs
    have := skRound_length c e
    simp only [skSum, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    rw [Nat.succ_mul]
    omega

open _root_.LeanVM.Protocol.EndToEnd.Sound Cost.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound in
/-- A sumcheck round's skeleton, `c ≤ 5` coefficients. -/
theorem skRound_le {c : ℕ} (hc : c ≤ 5) (e : Bool) : skRound.c0.price c e ≤ 17000 := by
  have := grindingBits_le (n := c - 1) (by omega)
  have := grindingBits_le (n := c - 1 + 1) (by omega)
  have := skGrind_le (b := Common.Grinding.grindingBits (c - 1)) (by
    unfold Common.Grinding.grindingBits; have := Nat.log2_le_self (c - 1 - 1)
    split <;> omega)
  have := skGrind_le (b := Common.Grinding.grindingBits (c - 1 + 1)) (by
    unfold Common.Grinding.grindingBits; have := Nat.log2_le_self (c - 1 + 1 - 1)
    split <;> omega)
  have := replicate_le_closed Op.read (n := c - 2) (by omega)
  have := replicate_le_closed Op.read (n := c - 1) (by omega)
  have := op_le_word (o := .truncatedSubtract) (a := c) (b := 2) (by omega) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := c) (b := 1) (by omega) (by decide)
  have := op_le_word (o := .add) (a := c - 1) (b := 1) (by omega) (by decide)
  have := skGrind_length (Common.Grinding.grindingBits (c - 1))
  rw [skRound.c0.price_eq]
  cases e <;> simp only [Closed.append_eq, List.length_cons, List.length_replicate] <;>
    kit_omega [dec_atoms]

open _root_.LeanVM.Protocol.EndToEnd.Sound Cost.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound in
/-- A sumcheck's skeleton, `c ≤ 5` coefficients a round. -/
theorem skSum_le {c : ℕ} (hc : c ≤ 5) (eqs : List Bool) :
    skSum.c0.price c eqs ≤ 27000 * eqs.length + 1000 := by
  have hm := map_le (fun b ↦ skRound c b ++ [Op.sample])
    (fun b ↦ skSum.c0.lam0.price c b + capture 1) (c := 21000) eqs fun b _ ↦ by
      have := skRound_le hc b
      have := skRound_length c b
      rw [skSum.c0.lam0.price_eq, Closed.append_eq]
      kit_omega [dec_atoms]
  have hf := flatten_le (eqs.map fun b ↦ skRound c b ++ [Op.sample])
  have hl : (eqs.map fun b ↦ skRound c b ++ [Op.sample]).flatten.length ≤ eqs.length * 8 := by
    have h1 := skSum_length c eqs
    have := Nat.mul_le_mul_left eqs.length (show c + 3 ≤ 8 by omega)
    unfold skSum at h1
    rw [List.flatMap_def] at h1
    omega
  rw [List.length_map, loop_eq, loop_eq, show stop = 249 from rfl] at hf
  rw [loop_eq] at hm
  rw [skSum.c0.price_eq]
  kit_omega [dec_atoms]

/-- A merge, each comparison within `c` and a closure. -/
theorem mergeList_le {α : Type} (le : α → α → Bool) (pa : α → α → ℕ) {c : ℕ} :
    ∀ (a b : List α), (∀ x ∈ a, ∀ y ∈ b, pa x y ≤ c + capture cap) →
      Cost.Ram.Auto.Cost.Ram.Lang.InitLib.mergeList.c0.price a b le pa ≤ (a.length + b.length) * (c + 510) + 200
  | [], b, _ => by
    rw [Cost.Ram.Auto.Cost.Ram.Lang.InitLib.mergeList.c0.price_eq]; simp only []; kit_omega [dec_atoms]
  | x :: a, [], _ => by
    rw [Cost.Ram.Auto.Cost.Ram.Lang.InitLib.mergeList.c0.price_eq]; simp only [List.length_cons]
    rw [Nat.add_mul]; kit_omega [dec_atoms]
  | x :: a, y :: b, h => by
    have hxy := h x List.mem_cons_self y List.mem_cons_self
    rw [Cost.Ram.Auto.Cost.Ram.Lang.InitLib.mergeList.c0.price_eq]
    simp only [List.length_cons, show a.length + (b.length + 1) < a.length + 1 + (b.length + 1)
      by omega, show a.length + 1 + b.length < a.length + 1 + (b.length + 1) by omega,
      ↓reduceIte]
    split
    · have := mergeList_le le pa a (y :: b) fun x' hx' y' hy' ↦
        h x' (List.mem_cons_of_mem _ hx') y' hy'
      simp only [List.length_cons] at this
      have e : (a.length + 1 + (b.length + 1)) * (c + 510) =
          (a.length + (b.length + 1)) * (c + 510) + (c + 510) := by ring
      kit_omega [dec_atoms]
    · have := mergeList_le le pa (x :: a) b fun x' hx' y' hy' ↦
        h x' hx' y' (List.mem_cons_of_mem _ hy')
      simp only [List.length_cons] at this
      have e : (a.length + 1 + (b.length + 1)) * (c + 510) =
          (a.length + 1 + b.length) * (c + 510) + (c + 510) := by ring
      kit_omega [dec_atoms]
termination_by a b => a.length + b.length

theorem mem_mergeSortList {α : Type} {le : α → α → Bool} {l : List α} {x : α}
    (h : x ∈ Cost.Ram.Lang.InitLib.mergeSortList l le) : x ∈ l := by
  rw [← Cost.Ram.Lang.InitLib.mergeSort_eq_mergeSortList] at h
  exact (List.mergeSort_perm l le).mem_iff.mp h

theorem length_mergeSortList {α : Type} (le : α → α → Bool) (l : List α) :
    (Cost.Ram.Lang.InitLib.mergeSortList l le).length = l.length := by
  rw [← Cost.Ram.Lang.InitLib.mergeSort_eq_mergeSortList]
  exact (List.mergeSort_perm l le).length_eq

/-- Merge sort on at most `2^k` elements, each comparison within `c` and a closure: `k` rounds of
merges. -/
theorem mergeSortList_le {α : Type} (le : α → α → Bool) (pa : α → α → ℕ) {c : ℕ} :
    ∀ (k : ℕ) (l : List α), l.length ≤ 2 ^ k → l.length < 2 ^ 63 →
      (∀ x ∈ l, ∀ y ∈ l, pa x y ≤ c + capture cap) →
      Cost.Ram.Auto.Cost.Ram.Lang.InitLib.mergeSortList.c0.price l le pa ≤
        l.length * (k * (c + 7000) + 3000) + 3000
  | _, [], _, _, _ => by
    rw [Cost.Ram.Auto.Cost.Ram.Lang.InitLib.mergeSortList.c0.price_eq]; simp only []; kit_omega [dec_atoms]
  | _, [x], _, _, _ => by
    rw [Cost.Ram.Auto.Cost.Ram.Lang.InitLib.mergeSortList.c0.price_eq]; simp only []; kit_omega [dec_atoms]
  | 0, x :: y :: xs, hk, _, _ => by simp at hk
  | k + 1, x :: y :: xs, hk, h64, hm => by
    have hn : (x :: y :: xs).length = xs.length + 2 := rfl
    rw [hn] at hk h64
    have hkk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have ht : ((x :: y :: xs).take ((xs.length + 2 + 1) / 2)).length =
        (xs.length + 2 + 1) / 2 := by rw [List.length_take, hn]; omega
    have hd : ((x :: y :: xs).drop ((xs.length + 2 + 1) / 2)).length =
        xs.length + 2 - (xs.length + 2 + 1) / 2 := by rw [List.length_drop, hn]
    have ih₁ := mergeSortList_le le pa k ((x :: y :: xs).take ((xs.length + 2 + 1) / 2))
      (by omega) (by omega)
      fun x hx y hy ↦ hm x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy)
    have ih₂ := mergeSortList_le le pa k ((x :: y :: xs).drop ((xs.length + 2 + 1) / 2))
      (by omega) (by omega)
      fun x hx y hy ↦ hm x (List.mem_of_mem_drop hx) y (List.mem_of_mem_drop hy)
    have hmg := mergeList_le le pa
      (Cost.Ram.Lang.InitLib.mergeSortList ((x :: y :: xs).take ((xs.length + 2 + 1) / 2)) le)
      (Cost.Ram.Lang.InitLib.mergeSortList ((x :: y :: xs).drop ((xs.length + 2 + 1) / 2)) le)
      fun x hx y hy ↦ hm x (List.mem_of_mem_take (mem_mergeSortList hx)) y
          (List.mem_of_mem_drop (mem_mergeSortList hy))
    rw [length_mergeSortList, length_mergeSortList, ht, hd] at hmg
    rw [ht] at ih₁
    rw [hd] at ih₂
    have := length_le xs (by omega)
    have := take_le ((xs.length + 2 + 1) / 2) (x :: y :: xs) (by omega)
    have := drop_le ((xs.length + 2 + 1) / 2) (x :: y :: xs) (by omega)
    have := op_le_word (o := .add) (a := xs.length) (b := 2) (by omega) (by decide)
    have := op_le_word (o := .add) (a := xs.length + 2) (b := 1) (by omega) (by decide)
    have := op_le_word (o := .divide) (a := xs.length + 2 + 1) (b := 2) (by omega) (by decide)
    rw [Cost.Ram.Auto.Cost.Ram.Lang.InitLib.mergeSortList.c0.price_eq]
    simp only [ht, hd, hn, show (xs.length + 2 + 1) / 2 < xs.length + 2 by omega,
      show xs.length + 2 - (xs.length + 2 + 1) / 2 < xs.length + 2 by omega, ↓reduceIte]
    rw [loop_eq] at *
    have hmle : (xs.length + 2 + 1) / 2 ≤ xs.length + 2 := by omega
    generalize (xs.length + 2 + 1) / 2 = m at *
    have e₁ : m * (k * (c + 7000) + 3000) + (xs.length + 2 - m) * (k * (c + 7000) + 3000) =
        (xs.length + 2) * (k * (c + 7000) + 3000) := by
      rw [← Nat.add_mul]; congr 1; omega
    have e₂ : (xs.length + 2) * ((k + 1) * (c + 7000) + 3000) =
        (xs.length + 2) * (k * (c + 7000) + 3000) + (xs.length + 2) * (c + 7000) := by ring
    have e₃ : (m + (xs.length + 2 - m)) * (c + 510) = (xs.length + 2) * (c + 510) := by
      congr 1; omega
    have e₄ : (xs.length + 2) * (c + 7000) = (xs.length + 2) * (c + 510) +
        (xs.length + 2) * 6490 := by ring
    rw [e₃] at hmg
    kit_omega [dec_atoms]

theorem getD_le_of_le {l : List ℕ} {B : ℕ} (h : ∀ s ∈ l, s ≤ B) (i : ℕ) : l.getD i 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : l[i]? with _ | s
  · simp
  · exact h s (List.mem_of_getElem? hi)

theorem sum_pow_le {l : List ℕ} {B : ℕ} (h : ∀ s ∈ l, s ≤ B) :
    (l.map (2 ^ ·)).sum ≤ l.length * 2 ^ B := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (h s List.mem_cons_self)
    have := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_mul]; omega

/-- `stackOffsets` on at most `128` blocks of at most `2^40`: two merge sorts, two placements. -/
theorem stackOffsets_le {sizes : List ℕ} (hn : sizes.length ≤ 128) (hs : ∀ s ∈ sizes, s ≤ 40) :
    LeanVM.Protocol.Verifier.stackOffsets.c0.price sizes ≤
      sizes.length * (27000 * sizes.length + 160000) + 30000 := by
  have hsz := getD_le_of_le hs
  have h40 : ∀ i, 2 ^ sizes.getD i 0 ≤ 2 ^ 40 := fun i ↦
    Nat.pow_le_pow_right (by decide) (hsz i)
  have hlen := length_le sizes (by omega)
  have hrange := rangeLoop_le sizes.length [] (by omega)
  have hrep := replicate_le (0 : ℕ) sizes.length (by omega)
  -- the comparisons
  have hcmp : ∀ x ∈ List.range sizes.length, ∀ y ∈ List.range sizes.length,
      LeanVM.Protocol.Verifier.stackOffsets.c0.lam0.price sizes x y + capture 1 ≤
        (4 * nth sizes.length + 406) + capture cap := by
    intro x hx y hy
    rw [List.mem_range] at hx hy
    have := (getD_le sizes (i := x) (by omega) 0).trans (nth_mono (i' := sizes.length) hx.le)
    have := (getD_le sizes (i := y) (by omega) 0).trans (nth_mono (i' := sizes.length) hy.le)
    have := op_le_word (o := .lessThan) (a := sizes.getD y 0) (b := sizes.getD x 0)
      (by have := hsz y; omega) (by have := hsz x; omega)
    have := op_le_word (o := .equal) (a := sizes.getD x 0) (b := sizes.getD y 0)
      (by have := hsz x; omega) (by have := hsz y; omega)
    have := op_le_word (o := .lessThan) (a := y) (b := x) (by omega) (by omega)
    rw [LeanVM.Protocol.Verifier.stackOffsets.c0.lam0.price_eq]
    split
    · kit_omega [dec_atoms]
    · split <;> kit_omega [dec_atoms]
  set le : ℕ → ℕ → Bool := fun i j ↦ decide (sizes.getD j 0 < sizes.getD i 0) ||
    decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j) with hle
  have hsort := mergeSortList_le le _ 7 (List.range sizes.length)
    (by rw [List.length_range]; omega) (by rw [List.length_range]; omega) hcmp
  rw [List.length_range] at hsort
  -- the placements
  have hfold : ∀ order : List ℕ, order.length = sizes.length → (∀ i ∈ order, i < sizes.length) →
      Cost.Ram.Library.listFoldl.price
        (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0))
        (fun acc i ↦ LeanVM.Protocol.Verifier.stackOffsets.c0.lam1.price sizes acc i +
          capture 1) (List.replicate sizes.length 0, 0) order ≤
        loop sizes.length (loop sizes.length 0 + nth sizes.length + 300) := by
    intro order hord hmem
    refine (foldl_le_inv _ _ (fun j (a : List ℕ × ℕ) ↦ a.1.length = sizes.length ∧
      a.2 ≤ j * 2 ^ 40) order _ 0 (by simp) fun j a x hj hx ⟨ha1, ha2⟩ ↦ ⟨⟨?_, ?_⟩, ?_⟩).trans
      (by rw [hord])
    · simp [ha1]
    · have := h40 x; rw [Nat.add_mul]; omega
    · have hx' := hmem x hx
      have := (set_le a.2 a.1 x (by omega)).trans (loop_mono (n' := sizes.length) ha1.le le_rfl)
      have := (getD_le sizes (i := x) (by omega) 0).trans (nth_mono (i' := sizes.length) hx'.le)
      have := op_shl_one_le_word (k := sizes.getD x 0) (by have := hsz x; omega)
      have hj' : j ≤ 128 := by rw [hord] at hj; omega
      have := Nat.mul_le_mul_right (2 ^ 40) hj'
      have := op_le_word (o := .add) (a := a.2) (b := 2 ^ sizes.getD x 0) (by omega)
        (by have := h40 x; omega)
      rw [LeanVM.Protocol.Verifier.stackOffsets.c0.lam1.price_eq]
      kit_omega [dec_atoms]
  have hord : ((List.range sizes.length).mergeSort le).length = sizes.length := by
    rw [(List.mergeSort_perm _ _).length_eq, List.length_range]
  have hmem : ∀ i ∈ (List.range sizes.length).mergeSort le, i < sizes.length := fun i hi ↦
    List.mem_range.mp ((List.mergeSort_perm _ _).mem_iff.mp hi)
  have hf := hfold _ hord hmem
  have htot := Protocol.Verifier.placed_snd (fun i ↦ sizes.getD i 0)
    ((List.range sizes.length).mergeSort le)
    (List.replicate sizes.length 0, 0)
  have hsum : (((List.range sizes.length).mergeSort le).map (2 ^ sizes.getD · 0)).sum ≤
      sizes.length * 2 ^ 40 := by
    rw [((List.mergeSort_perm _ _).map _).sum_eq]
    have := sum_pow_le (l := (List.range sizes.length).map (sizes.getD · 0)) (by
      intro x hx; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact hsz i)
    simpa [List.map_map, Function.comp_def] using this
  rw [LeanVM.Protocol.Verifier.stackOffsets.c0.price_eq]
  simp only [← hle] at *
  have hv : (List.foldl (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0))
      (List.replicate sizes.length 0, 0) ((List.range sizes.length).mergeSort le)).2 <
      2 ^ 48 := by
    rw [htot]
    have := Nat.mul_le_mul_right (2 ^ 40) hn
    omega
  have := op_le_word (o := .truncatedSubtract) (b := 1) (by omega) (by decide) (a := (List.foldl
    (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0))
      (List.replicate sizes.length 0, 0) ((List.range sizes.length).mergeSort le)).2)
  have := bitLength_le (n := (List.foldl
    (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0))
      (List.replicate sizes.length 0, 0) ((List.range sizes.length).mergeSort le)).2 - 1)
    (by omega)
  generalize Cost.Ram.Auto.Cost.Ram.Lang.InitLib.mergeSortList.c0.price (List.range sizes.length) le
    (fun i j ↦ LeanVM.Protocol.Verifier.stackOffsets.c0.lam0.price sizes i j + capture 1) = S
    at *
  generalize Cost.Ram.Library.listFoldl.price _ _ _ _ = F at *
  generalize sizes.length = n at *
  rw [nth_eq, loop_eq, loop_eq, show step = 439 from rfl, show stop = 249 from rfl] at *
  ring_nf at hsort hf ⊢
  generalize n ^ 2 = N2 at *
  kit_omega [dec_atoms]

/-- `List.zipWith f xs ys`, each element of `xs` within `c` and a closure. -/
theorem zipWith_le_mem {α β γ : Type} (f : α → β → γ) (pf : α → β → ℕ) {c : ℕ} :
    ∀ (xs : List α) (ys : List β), (∀ x ∈ xs, ∀ y, pf x y ≤ c + capture cap) →
      Cost.Ram.Library.listZipWith.price f pf xs ys ≤ loop xs.length c
  | [], _, _ => by
    rw [Cost.Ram.Library.listZipWith.price_eq]; simp only [loop]; kit_omega [dec_atoms]
  | x :: xs, [], _ => by
    rw [Cost.Ram.Library.listZipWith.price_eq]; simp only [List.length_cons, loop]
    kit_omega [dec_atoms]
  | x :: xs, y :: ys, h => by
    have ih := zipWith_le_mem f pf xs ys fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have hx := h x List.mem_cons_self y
    rw [Cost.Ram.Library.listZipWith.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega [dec_atoms]

/-! ## The skeletons' leaves -/

section Leaves

open _root_.LeanVM.Protocol.EndToEnd.Sound Cost.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound
  _root_.LeanVM.Protocol.Verifier Cost.Ram.Auto.LeanVM.Protocol.Verifier Cost.Ram.Auto.Pcs.Verifier
  _root_.Pcs.Verifier LeanVM.Parameters Cost.Ram.Auto.Pcs.Parameters _root_.Pcs.Parameters

/-- The simp set turning appends' and replicas' prices and lengths into arithmetic. -/
macro "len_simp" : tactic => `(tactic| simp only [Closed.append_eq, List.length_append,
  List.length_replicate, List.length_cons, List.length_nil, List.cons_append, List.nil_append])

/-- The out-of-domain sample's skeleton. -/
theorem skOod_le {μ : ℕ} (hμ : μ ≤ 64) : skOod.c0.price μ ≤ 6000 + 600 * μ := by
  have := skGrind_le (b := Whir.oodGrindingBits) (by decide)
  have := skGrind_length Whir.oodGrindingBits
  have := replicate_le_closed Op.sample (n := μ) (by omega)
  rw [skOod.c0.price_eq]
  len_simp
  kit_omega [dec_atoms]

theorem skOod_length (μ : ℕ) : (skOod μ).length ≤ μ + 2 := by
  have := skGrind_length Whir.oodGrindingBits
  simp only [skOod]; len_simp; omega

/-- Ring switching's skeleton. -/
theorem skRing_le : skRing.c0.price ≤ 20000 := by
  have := skGrind_le (b := Whir.batchGrindingBits) (by decide)
  have := skGrind_length Whir.batchGrindingBits
  have := replicate_le_closed Op.sample (n := 2 * ringMapWidth) (by decide)
  have := op_le_word (o := .multiply) (a := 2) (b := ringMapWidth) (by decide) (by decide)
  rw [skRing.c0.price_eq]
  len_simp
  have : ringMapWidth = 8 := rfl
  kit_omega [dec_atoms]

theorem skRing_length : skRing.length ≤ 17 := by
  have := skGrind_length Whir.batchGrindingBits
  simp only [skRing]; len_simp; have : ringMapWidth = 8 := rfl; omega

/-- The bytecode's share's skeleton. -/
theorem skBytecodeShare_le : skBytecodeShare.c0.price ≤ 120000 := by
  have := replicate_le_closed false (n := busBits) (by decide)
  have := skSum_le (c := 3) (by decide) (List.replicate busBits false)
  have := skSum_length 3 (List.replicate busBits false)
  rw [skBytecodeShare.c0.price_eq]
  len_simp
  simp only [List.length_replicate] at *
  have : busBits = 4 := rfl
  kit_omega [dec_atoms]

theorem skBytecodeShare_length : skBytecodeShare.length ≤ 26 := by
  have := skSum_length 3 (List.replicate busBits false)
  simp only [skBytecodeShare]; len_simp
  simp only [List.length_replicate] at *
  have : busBits = 4 := rfl
  omega

/-- A fold round's skeleton. -/
theorem skFoldRound_le : skFoldRound.c0.price ≤ 6000 := by
  have := skGrind_le (b := Whir.foldGrindingBits) (by decide)
  have := skGrind_length Whir.foldGrindingBits
  have := replicate_le_closed Op.read (n := 4) (by decide)
  rw [skFoldRound.c0.price_eq]
  len_simp
  generalize (skGrind Whir.foldGrindingBits).length = g at *
  kit_omega [dec_atoms]

theorem skFoldRound_length : skFoldRound.length ≤ 7 := by
  have := skGrind_length Whir.foldGrindingBits
  simp only [skFoldRound]; len_simp; omega

theorem skFoldRounds_length : ∀ k, (skFoldRounds k).length ≤ 7 * k
  | 0 => by simp [skFoldRounds]
  | k + 1 => by
    have := skFoldRounds_length k
    have := skFoldRound_length
    simp only [skFoldRounds, List.length_append]
    omega

/-- `k` fold rounds' skeleton. -/
theorem skFoldRounds_le : ∀ k : ℕ, k < 2 ^ 64 → skFoldRounds.c0.price k ≤ 7500 * k + 100
  | 0, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [skFoldRounds.c0.price_eq]
    simp only [Nat.rec_zero]
    kit_omega [dec_atoms]
  | k + 1, hk => by
    have ih := skFoldRounds_le k (by omega)
    have := op_eq0_le_word hk
    have := op_le_word (o := .truncatedSubtract) hk (b := 1) (by decide)
    have := skFoldRound_le
    have := skFoldRound_length
    rw [skFoldRounds.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, Closed.append_eq]
    kit_omega [dec_atoms]

theorem sqSamples_le_fuel (d : ℕ) : ∀ f r : ℕ, sqSamples d f r ≤ f
  | 0, _ => le_rfl
  | f + 1, r => by
    have := sqSamples_le_fuel d f (r - min (128 / d) r)
    simp only [sqSamples]
    split <;> omega

/-- The query samples' count, `f` rounds of fuel. -/
theorem sqSamples_le {d : ℕ} (hd : d < 2 ^ 64) :
    ∀ f r : ℕ, f < 2 ^ 64 → r < 2 ^ 64 → sqSamples.c0.price d f r ≤ 400 * f + 200
  | 0, r, _, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [sqSamples.c0.price_eq]
    simp only [Nat.rec_zero]
    kit_omega [dec_atoms]
  | f + 1, r, hf, hr => by
    have ih := sqSamples_le hd f (r - min (128 / d) r) (by omega) ((Nat.sub_le _ _).trans_lt hr)
    have := op_eq0_le_word hf
    have := op_le_word (o := .truncatedSubtract) hf (b := 1) (by decide)
    have := op_eq0_le_word hr
    have := op_le_word (o := .divide) (a := 128) (b := d) (by decide) hd
    have := op_le_word (o := .lessThan) hr (b := 128 / d)
      ((Nat.div_le_self 128 d).trans_lt (by decide))
    have := op_le_word (o := .truncatedSubtract) hr (b := min (128 / d) r) (by omega)
    have := op_le_word (o := .add) (a := 1) (b := sqSamples d f (r - min (128 / d) r))
      (by decide) (by have := sqSamples_le_fuel d f (r - min (128 / d) r); omega)
    rw [sqSamples.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    split
    · kit_omega [dec_atoms]
    · split <;> kit_omega [dec_atoms]

/-- A level's tail with a next level, on small shapes. -/
theorem skMidTail_le {logN index A : ℕ} {level next : Whir.Level} (hN : logN ≤ 64) (hA : A ≤ 64)
    (hf : level.fold ≤ 8) (hf' : next.fold ≤ 8) (hr : level.logInvRate ≤ 64)
    (hr' : next.logInvRate ≤ 64) (hq : level.queries ≤ 256) :
    skMidTail.c0.price logN index A level next ≤ 700000 := by
  have := op_le_word (o := .truncatedSubtract) (a := logN) (b := A) (by omega) (by omega)
  have := op_le_word (o := .truncatedSubtract) (a := logN - A) (b := next.fold) (by omega)
    (by omega)
  have := op_le_word (o := .add) (a := logN - A - next.fold) (b := next.logInvRate) (by omega)
    (by omega)
  have := op_shl_one_le_word (k := next.fold) (by omega)
  have h2 : 2 ^ next.fold ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hf'
  have := op_le_word (o := .multiply) (a := 2) (b := 2 ^ next.fold) (by decide) (by omega)
  have := replicate_le_closed Op.read (n := level.fold) (by omega)
  have := replicate_le_closed Op.sample (n := logN - A) (by omega)
  have := skGrind_le (b := Whir.oodGrindingBits) (by decide)
  have := skGrind_le (b := Whir.queryGrindingBits) (by decide)
  have := skGrind_length Whir.oodGrindingBits
  have := skGrind_length Whir.queryGrindingBits
  have := op_le_word (o := .add) (a := logN - A) (b := level.logInvRate) (by omega) (by omega)
  have := sqSamples_le (d := logN - A + level.logInvRate) (by omega) level.queries
    level.queries (by omega) (by omega)
  have hs := sqSamples_le_fuel (logN - A + level.logInvRate) level.queries level.queries
  have := replicate_le_closed Op.sample
    (n := sqSamples (logN - A + level.logInvRate) level.queries level.queries) (by omega)
  rw [skMidTail.c0.price_eq]
  len_simp
  generalize (skGrind Whir.oodGrindingBits).length = g₁ at *
  generalize (skGrind Whir.queryGrindingBits).length = g₂ at *
  generalize sqSamples (logN - A + level.logInvRate) level.queries level.queries = q at *
  kit_omega [dec_atoms]

theorem skMidTail_length {logN index A : ℕ} {level next : Whir.Level} (hN : logN ≤ 64)
    (hf : level.fold ≤ 8) (hq : level.queries ≤ 256) :
    (skMidTail logN index A level next).length ≤ 340 := by
  have := skGrind_length Whir.oodGrindingBits
  have := skGrind_length Whir.queryGrindingBits
  have := sqSamples_le_fuel (logN - A + level.logInvRate) level.queries level.queries
  simp only [skMidTail]; len_simp; omega

/-- The levels' shapes the bounds read: small folds, rates and query counts. -/
def LevelsSmall (levels : List Whir.Level) : Prop :=
  ∀ l ∈ levels, l.fold ≤ 8 ∧ l.logInvRate ≤ 64 ∧ l.queries ≤ 256

theorem LevelsSmall.tail {l : Whir.Level} {ls : List Whir.Level} (h : LevelsSmall (l :: ls)) :
    LevelsSmall ls := fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

theorem skLevels_length {logN : ℕ} (hN : logN ≤ 64) : ∀ (index A : ℕ)
    (levels : List Whir.Level),
    LevelsSmall levels → logN - (A + (levels.map (·.fold)).sum) ≤ 5 →
      (skLevels logN index A levels).length ≤ 400 * levels.length
  | _, _, [], _, _ => by simp [skLevels]
  | _, A, [l], h, hr => by
    have := skFoldRounds_length l.fold
    have := (h l List.mem_cons_self).1
    have h5 : 2 ^ (logN - (A + l.fold)) ≤ 2 ^ 5 :=
      Nat.pow_le_pow_right (by decide) (by simpa using hr)
    simp only [skLevels, List.length_append, List.length_replicate, List.length_singleton]
    omega
  | index, A, l :: n :: rest, h, hr => by
    have := skFoldRounds_length l.fold
    have hl := h l List.mem_cons_self
    have := skMidTail_length (index := index) (A := A + l.fold) (next := n) hN hl.1 hl.2.2
    have ih := skLevels_length hN (index + 1) (A + l.fold) (n :: rest) h.tail (by
      simp only [List.map_cons, List.sum_cons] at hr ⊢; omega)
    simp only [skLevels, List.length_append, List.length_cons] at ih ⊢
    omega

/-- The levels' skeleton, on small shapes ending at a residual of at most `2^5`. -/
theorem skLevels_le {logN : ℕ} (hN : logN ≤ 64) : ∀ (index A : ℕ)
    (levels : List Whir.Level),
    LevelsSmall levels → index + levels.length ≤ 64 → A + (levels.map (·.fold)).sum ≤ 64 →
      logN - (A + (levels.map (·.fold)).sum) ≤ 5 →
      skLevels.c0.price logN index A levels ≤ 900000 * levels.length + 100000
  | _, _, [], _, _, _, _ => by rw [skLevels.c0.price_eq]; simp only []; kit_omega [dec_atoms]
  | _, A, [l], h, _, hA, hr => by
    have hl := h l List.mem_cons_self
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hA hr
    have h5 : 2 ^ (logN - (A + l.fold)) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hr
    have := skFoldRounds_le l.fold (by omega)
    have := skFoldRounds_length l.fold
    have := op_le_word (o := .add) (a := A) (b := l.fold) (by omega) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := logN) (b := A + l.fold) (by omega)
      (by omega)
    have := op_shl_one_le_word (k := logN - (A + l.fold)) (by omega)
    have := op_le_word (o := .add) (a := 2 ^ (logN - (A + l.fold))) (b := l.fold) (by omega)
      (by omega)
    have := replicate_le_closed Op.read (n := 2 ^ (logN - (A + l.fold)) + l.fold) (by omega)
    rw [skLevels.c0.price_eq]
    simp only [Closed.append_eq, List.length_cons, List.length_nil]
    generalize 2 ^ (logN - (A + l.fold)) = t at *
    kit_omega [dec_atoms]
  | index, A, l :: n :: rest, h, hI, hA, hr => by
    have hl := h l List.mem_cons_self
    have hn := h n (by simp)
    simp only [List.length_cons] at hI
    have ih := skLevels_le hN (index + 1) (A + l.fold) (n :: rest) h.tail (by
      simp only [List.length_cons]; omega) (by
      simp only [List.map_cons, List.sum_cons] at hA ⊢; omega) (by
      simp only [List.map_cons, List.sum_cons] at hr ⊢; omega)
    simp only [List.map_cons, List.sum_cons] at hA hr
    have := skFoldRounds_le l.fold (by omega)
    have := skFoldRounds_length l.fold
    have := op_le_word (o := .add) (a := A) (b := l.fold) (by omega) (by omega)
    have := op_le_word (o := .add) (a := index) (b := 1) (by omega) (by omega)
    have := skMidTail_le (logN := logN) (index := index) (A := A + l.fold) (level := l)
      (next := n) hN (by omega) hl.1 hn.1 hl.2.1 hn.2.1 hl.2.2
    have := skMidTail_length (index := index) (A := A + l.fold) (next := n) hN hl.1 hl.2.2
    rw [skLevels.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Closed.append_eq,
      List.length_append] at ih ⊢
    kit_omega [dec_atoms]

/-! ## The WHIR ladder -/

/-- The deployed ladder's shapes, as a check: at most six levels, small folds, rates and query
counts, a residual of at most `2^5`. -/
def decLadderOK (μ ρ : ℕ) : Bool :=
  decide ((Whir.ladderShape μ ρ).length ≤ 6) &&
    decide (((Whir.queryTable.getD (ρ - 1) []).getD (μ - 16) []).length ≤ 6) &&
    match Whir.ladder μ ρ with
    | some cfg => decide (cfg.length ≤ 6 ∧ 1 ≤ cfg.length ∧
        (cfg.all fun l ↦ decide (l.fold ≤ 8 ∧ l.logInvRate ≤ 64 ∧ l.queries ≤ 256)) = true ∧
        (cfg.map (·.fold)).sum ≤ μ ∧ μ - (cfg.map (·.fold)).sum ≤ 5)
    | none => false

theorem decLadderOK_all :
    (List.range 15).all (fun i ↦ (List.range 4).all fun r ↦ decLadderOK (16 + i) (r + 1)) =
      true := by
  decide +kernel

/-- The ladder's shapes at every admissible stack and rate. -/
theorem ladder_facts {μ ρ : ℕ} (h : Whir.Admissible μ ρ) :
    (Whir.ladderShape μ ρ).length ≤ 6 ∧
      ((Whir.queryTable.getD (ρ - 1) []).getD (μ - 16) []).length ≤ 6 ∧
      ∃ cfg, Whir.ladder μ ρ = some cfg ∧ cfg.length ≤ 6 ∧ 1 ≤ cfg.length ∧ LevelsSmall cfg ∧
        (cfg.map (·.fold)).sum ≤ μ ∧ μ - (cfg.map (·.fold)).sum ≤ 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hok : decLadderOK μ ρ = true := by
    have := decLadderOK_all
    simp only [List.all_eq_true, List.mem_range] at this
    have := this (μ - 16) (by unfold Whir.maxLogStack Whir.minLogStack at *; omega) (ρ - 1)
      (by omega)
    rwa [show 16 + (μ - 16) = μ by unfold Whir.minLogStack at h1; omega,
      show ρ - 1 + 1 = ρ by omega] at this
  unfold decLadderOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hs, hq⟩, hc⟩ := hok
  refine ⟨hs, hq, ?_⟩
  split at hc
  · next cfg hcfg =>
    simp only [decide_eq_true_eq, List.all_eq_true] at hc
    exact ⟨cfg, hcfg, hc.1, hc.2.1, fun l hl ↦ hc.2.2.1 l hl, hc.2.2.2⟩
  · exact absurd hc (by simp)

/-- A level's commitment height. -/
theorem levelHeight_le (m : ℕ) {l : Whir.Level} (hm : m < 2 ^ 64) (hf : l.fold ≤ 8)
    (hr : l.logInvRate ≤ 64) : levelHeight.c0.price m l ≤ 200 := by
  have := op_le_word (o := .truncatedSubtract) (a := m) (b := l.fold) hm (by omega)
  have := op_le_word (o := .add) (a := m - l.fold) (b := l.logInvRate) (by omega) (by omega)
  rw [levelHeight.c0.price_eq]
  kit_omega [dec_atoms]

/-- `levelsFrom`'s recursion, `f` rounds of fuel. -/
theorem levelsFrom_le : ∀ (f rem pf pr red : ℕ), rem ≤ 64 → pf ≤ 8 → red ≤ 8 →
    pr + 8 * f ≤ 2 ^ 32 → Whir.levelsFrom.c0.price f rem pf pr red ≤ 600 * f + 200
  | 0, rem, pf, pr, red, _, _, _, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [Whir.levelsFrom.c0.price_eq]
    simp only [Nat.rec_zero]
    kit_omega [dec_atoms]
  | f + 1, rem, pf, pr, red, hrem, hpf, hred, hpr => by
    have ih := levelsFrom_le f (rem - min Whir.subsequentFold rem) (min Whir.subsequentFold rem)
      (pr + pf - red) Whir.subsequentReduction (by omega)
      (by unfold Whir.subsequentFold; omega) (by decide) (by omega)
    have := op_eq0_le_word (a := f + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := f + 1) (b := 1) (by omega) (by decide)
    have := op_le_word (o := .lessThan) (a := Whir.residualMaxLog) (b := rem) (by decide)
      (by omega)
    have := op_le_word (o := .add) (a := pr) (b := pf) (by omega) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := pr + pf) (b := red) (by omega) (by omega)
    have := op_le_word (o := .lessThan) (a := rem) (b := Whir.subsequentFold) (by omega)
      (by decide)
    have := op_le_word (o := .truncatedSubtract) (a := rem) (b := min Whir.subsequentFold rem)
      (by omega) (by omega)
    rw [Whir.levelsFrom.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    split
    · kit_omega [dec_atoms]
    · split <;> kit_omega [dec_atoms]

/-- The ladder's shape. -/
theorem ladderShape_le {μ ρ : ℕ} (hμ : μ ≤ 30) (hρ : ρ ≤ 4) :
    Whir.ladderShape.c0.price μ ρ ≤ 20000 := by
  have := op_le_word (o := .truncatedSubtract) (a := μ) (b := Whir.initialFold) (by omega)
    (by decide)
  have := levelsFrom_le μ (μ - Whir.initialFold) Whir.initialFold ρ Whir.initialReduction
    (by omega) (by decide) (by decide) (by omega)
  rw [Whir.ladderShape.c0.price_eq]
  kit_omega [dec_atoms]

/-- The ladder, at an admissible stack and rate. -/
theorem ladder_le {μ ρ : ℕ} (h : Whir.Admissible μ ρ) : Whir.ladder.c0.price μ ρ ≤ 80000 := by
  obtain ⟨hs, hq, -⟩ := ladder_facts h
  have h' := h
  obtain ⟨h1, h2, h3, h4⟩ := h'
  unfold Whir.minLogStack at h1
  unfold Whir.maxLogStack at h2
  have hqt : Whir.queryTable.c0.price ≤ 20000 := by decide +kernel
  have := ladderShape_le (μ := μ) (ρ := ρ) (by omega) (by omega)
  have := op_le_word (o := .lessThan) (a := μ) (b := Whir.minLogStack) (by omega) (by decide)
  have := op_le_word (o := .lessThan) (a := Whir.maxLogStack) (b := μ) (by decide) (by omega)
  have := op_le_word (o := .lessThan) (a := ρ) (b := 1) (by omega) (by decide)
  have := op_le_word (o := .lessThan) (a := 4) (b := ρ) (by decide) (by omega)
  have := op_le_word (o := .truncatedSubtract) (a := ρ) (b := 1) (by omega) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := μ) (b := Whir.minLogStack) (by omega)
    (by decide)
  have := (getD_le Whir.queryTable (i := ρ - 1) (by omega) []).trans (nth_mono (i' := 3) (by omega))
  have := (getD_le (Whir.queryTable.getD (ρ - 1) []) (i := μ - Whir.minLogStack) (by omega)
    []).trans (nth_mono (i' := 14) (by unfold Whir.minLogStack; omega))
  have := (length_le (Whir.ladderShape μ ρ) (by omega)).trans (loop_mono (n' := 6) hs le_rfl)
  have := (length_le ((Whir.queryTable.getD (ρ - 1) []).getD (μ - 16) []) (by omega)).trans
    (loop_mono (n' := 6) hq le_rfl)
  have := op_le_word (o := .equal) (a := (Whir.ladderShape μ ρ).length)
    (b := ((Whir.queryTable.getD (ρ - 1) []).getD (μ - Whir.minLogStack) []).length)
    (by omega) (by unfold Whir.minLogStack; omega)
  have := (zipWith_le (fun g q ↦ ({ fold := g.1, logInvRate := g.2, queries := q } : Whir.Level))
    (fun g q ↦ Whir.ladder.c0.lam0.price g q + capture 0) (c := 0) (Whir.ladderShape μ ρ)
    ((Whir.queryTable.getD (ρ - 1) []).getD (μ - Whir.minLogStack) []) fun g q ↦ by
      rw [Whir.ladder.c0.lam0.price_eq]; kit_omega [dec_atoms]).trans
    (loop_mono (n' := 6) hs le_rfl)
  rw [Whir.ladder.c0.price_eq]
  simp only [show Whir.minLogStack ≤ μ by unfold Whir.minLogStack; omega,
    show μ ≤ Whir.maxLogStack by unfold Whir.maxLogStack; omega, show 1 ≤ ρ by omega,
    show Whir.Admissible μ ρ from h, ↓reduceIte, nth_eq, loop_eq] at *
  simp only [show Whir.minLogStack = 16 from rfl] at *
  split <;> kit_omega [dec_atoms]

/-- The stack's commitment's skeleton. -/
theorem skCommitStack_le {μ ρ : ℕ} (h : Whir.Admissible μ ρ) (lanes : ℕ) :
    skCommitStack.c0.price μ ρ lanes ≤ 81000 := by
  obtain ⟨-, -, cfg, hcfg, -, -, hsm, -, -⟩ := ladder_facts h
  have := ladder_le h
  have hμ : μ ≤ 30 := h.2.1
  rw [skCommitStack.c0.price_eq, hcfg]
  rcases cfg with _ | ⟨l, rest⟩
  · simp only []; kit_omega [dec_atoms]
  · have hl := hsm l List.mem_cons_self
    have := op_shl_one_le_word (k := l.fold) (by omega)
    have := levelHeight_le μ (l := l) (by omega) hl.1 hl.2.1
    simp only []
    kit_omega [dec_atoms]

theorem skCommitStack_length (μ ρ lanes : ℕ) : (skCommitStack μ ρ lanes).length ≤ 1 := by
  unfold skCommitStack; split <;> simp

/-- The opening's skeleton. -/
theorem skWhir_le {μ ρ : ℕ} (h : Whir.Admissible μ ρ) : skWhir.c0.price μ ρ ≤ 5600000 := by
  obtain ⟨-, -, cfg, hcfg, hlen, -, hsm, hsum, hres⟩ := ladder_facts h
  have := ladder_le h
  have hμ : μ ≤ 30 := h.2.1
  have := skLevels_le (logN := μ) (by omega) 0 0 cfg hsm (by omega) (by omega) (by omega)
  rw [skWhir.c0.price_eq, hcfg]
  simp only []
  kit_omega [dec_atoms]

theorem skWhir_length {μ ρ : ℕ} (h : Whir.Admissible μ ρ) : (skWhir μ ρ).length ≤ 2400 := by
  obtain ⟨-, -, cfg, hcfg, hlen, -, hsm, hsum, hres⟩ := ladder_facts h
  have := skLevels_length (logN := μ) (by have := h.2.1; unfold Whir.maxLogStack at this; omega)
    0 0 cfg hsm (by omega)
  rw [skWhir, hcfg]
  simp only []
  omega

/-! ## The bus -/

theorem grindingBits_le_self (n : ℕ) : Common.Grinding.grindingBits n ≤ n := by
  unfold Common.Grinding.grindingBits
  have := Nat.log2_le_self (n - 1)
  split <;> omega

theorem skGkrStep_length (st : ℕ) (last : Bool) (L : ℕ) :
    (skGkrStep st last L).length ≤ L * (2 ^ st + 4) + 3 * 2 ^ st + st + 3 := by
  have := skGrind_length (Common.Grinding.grindingBits (nTrees - 1))
  have := skGrind_length (Common.Grinding.grindingBits (if last then 2 * st else st))
  have := skSum_length (2 ^ st + 1) (List.replicate L true)
  rw [show 2 ^ st + 1 + 3 = 2 ^ st + 4 by omega] at this
  simp only [skGkrStep]; len_simp; simp only [List.length_replicate] at *
  omega

/-- A GKR step's skeleton, `1` or `2` levels from a point of `L ≤ 64` coordinates. -/
theorem skGkrStep_le {st : ℕ} (hs : st ≤ 2) (last : Bool) {L : ℕ} (hL : L ≤ 64) :
    skGkrStep.c0.price st last L ≤ 40000 * L + 70000 := by
  have h4 : 2 ^ st ≤ 4 := (Nat.pow_le_pow_right (by decide) hs).trans_eq (by norm_num)
  have := op_le_word (o := .truncatedSubtract) (a := nTrees) (b := 1) (by decide) (by decide)
  have := grindingBits_le (n := nTrees - 1) (by decide)
  have := skGrind_le (b := Common.Grinding.grindingBits (nTrees - 1))
    ((grindingBits_le_self _).trans_lt (by decide))
  have := skGrind_length (Common.Grinding.grindingBits (nTrees - 1))
  have := op_shl_one_le_word (k := st) (by omega)
  have := op_le_word (o := .add) (a := 2 ^ st) (b := 1) (by omega) (by decide)
  have := replicate_le_closed true (n := L) (by omega)
  have := skSum_le (c := 2 ^ st + 1) (by omega) (List.replicate L true)
  have := skSum_length (2 ^ st + 1) (List.replicate L true)
  have := replicate_le_closed Op.read (n := 2 ^ st) (by omega)
  have := replicate_le_closed Op.sample (n := st) (by omega)
  have := op_le_word (o := .multiply) (a := 2) (b := st) (by decide) (by omega)
  have := grindingBits_le (n := 2 * st) (by omega)
  have := skGrind_le (b := Common.Grinding.grindingBits (2 * st))
    ((grindingBits_le_self _).trans_lt (by omega))
  have := skGrind_length (Common.Grinding.grindingBits (2 * st))
  have := grindingBits_le (n := st) (by omega)
  have := skGrind_le (b := Common.Grinding.grindingBits st)
    ((grindingBits_le_self _).trans_lt (by omega))
  have := skGrind_length (Common.Grinding.grindingBits st)
  rw [skGkrStep.c0.price_eq]
  len_simp
  simp only [List.length_replicate] at *
  generalize (skGrind (Common.Grinding.grindingBits (nTrees - 1))).length = g₁ at *
  generalize (skSum (2 ^ st + 1) (List.replicate L true)).length = g₃ at *
  generalize 2 ^ st = t at *
  have : L * (t + 1 + 3) ≤ L * 8 := Nat.mul_le_mul_left L (by omega)
  cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> kit_omega [dec_atoms]

theorem skGkrStep_length_le {st : ℕ} (hs : st ≤ 2) (last : Bool) {L : ℕ} (hL : L ≤ 64) :
    (skGkrStep st last L).length ≤ 529 := by
  have h4 : 2 ^ st ≤ 4 := (Nat.pow_le_pow_right (by decide) hs).trans_eq (by norm_num)
  have := skGkrStep_length st last L
  have := Nat.mul_le_mul hL (show 2 ^ st + 4 ≤ 8 by omega)
  omega

theorem skGkrLayers_length : ∀ (n L : ℕ), L + n ≤ 64 → (skGkrLayers n L).length ≤ 529 * n
  | 0, _, _ => by simp [skGkrLayers]
  | 1, L, h => by
    have := skGkrStep_length_le (st := 1) (by decide) true (L := L) (by omega)
    simp only [skGkrLayers]; omega
  | n + 2, L, h => by
    simp only [skGkrLayers]
    split
    · have := skGkrStep_length_le (st := 1) (by decide) false (L := L) (by omega)
      have := skGkrLayers_length (n + 1) (1 + L) (by omega)
      simp only [List.length_append]; omega
    · have := skGkrStep_length_le (st := 2) (by decide) (decide (n = 0)) (L := L) (by omega)
      have := skGkrLayers_length n (2 + L) (by omega)
      simp only [List.length_append]; omega

/-- The GKR walk's skeleton over `n` levels from a point of `L` coordinates, `L + n ≤ 64`. -/
theorem skGkrLayers_le : ∀ (n L : ℕ), L + n ≤ 64 →
    skGkrLayers.c0.price n L ≤ 2800000 * n + 200
  | 0, _, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [skGkrLayers.c0.price_eq]; simp only [Nat.rec_zero]; kit_omega [dec_atoms]
  | 1, L, h => by
    have := op_eq0_le_word (a := 1) (by decide)
    have := op_eq0_le_word (a := 0) (by decide)
    have := op_le_word (o := .truncatedSubtract) (a := 1) (b := 1) (by decide) (by decide)
    have := skGkrStep_le (st := 1) (by decide) true (L := L) (by omega)
    rw [skGkrLayers.c0.price_eq]; simp only [Nat.rec_zero, Nat.rec_one]; kit_omega [dec_atoms]
  | n + 2, L, h => by
    have := op_eq0_le_word (a := n + 2) (by omega)
    have := op_eq0_le_word (a := n + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := n + 2) (b := 1) (by omega) (by decide)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by decide)
    have := op_le_word (o := .modulo) (a := n) (b := 2) (by omega) (by decide)
    have := op_le_word (o := .equal) (a := n % 2) (b := 1) (by omega) (by decide)
    have := op_le_word (o := .add) (a := n) (b := 1) (by omega) (by decide)
    have := op_le_word (o := .add) (a := 1) (b := L) (by decide) (by omega)
    have := op_le_word (o := .add) (a := 2) (b := L) (by decide) (by omega)
    have := op_eq0_le_word (a := n) (by omega)
    have := skGkrStep_le (st := 1) (by decide) false (L := L) (by omega)
    have := skGkrStep_le (st := 2) (by decide) (decide (n = 0)) (L := L) (by omega)
    have := skGkrStep_length_le (st := 1) (by decide) false (L := L) (by omega)
    have := skGkrStep_length_le (st := 2) (by decide) (decide (n = 0)) (L := L) (by omega)
    have := skGkrLayers_le (n + 1) (1 + L) (by omega)
    have := skGkrLayers_le n (2 + L) (by omega)
    rw [skGkrLayers.c0.price_eq]
    simp only [Closed.append_eq, show n + 1 < n + 2 by omega,
      show n < n + 2 by omega, ↓reduceIte]
    split <;> kit_omega [dec_atoms]

theorem log2Ceil_le_pow {v k : ℕ} (h : v ≤ 2 ^ k) : Common.log2Ceil v ≤ k := by
  unfold Common.log2Ceil Common.bitLength
  split
  · exact Nat.zero_le _
  · rename_i hv
    have := (Nat.log2_lt hv).mpr (by omega : v - 1 < 2 ^ k)
    omega

open LeanVM.Extraction.AgreementSet in
/-- The push side's block sizes. -/
def pushSizes (lm lb : ℕ) (heights : List ℕ) : List ℕ :=
  [0, lm, lb] ++ (heights.zip pushCountsL).flatMap fun x ↦ List.replicate x.2 x.1

open LeanVM.Extraction.AgreementSet in
theorem pushSizes_le {lm lb : ℕ} {heights : List ℕ} (hm : lm ≤ 30) (hb : lb ≤ 30)
    (hh : ∀ h ∈ heights, h ≤ 30) : ∀ s ∈ pushSizes lm lb heights, s ≤ 30 := by
  intro s hs
  simp only [pushSizes, List.cons_append, List.mem_cons, List.nil_append, List.mem_flatMap,
    List.mem_replicate] at hs
  rcases hs with rfl | rfl | rfl | ⟨x, hx, -, rfl⟩
  · omega
  · exact hm
  · exact hb
  · exact hh _ (List.of_mem_zip hx).1

open LeanVM.Extraction.AgreementSet in
theorem pushSizes_length {lm lb : ℕ} {heights : List ℕ} (h : heights.length = 6) :
    (pushSizes lm lb heights).length = 58 := by
  match heights, h with
  | [a, b, c, d, e, f], _ => simp [pushSizes, pushCountsL]

open LeanVM.Extraction.AgreementSet in
/-- The push side's depth, at most `36`. -/
theorem pushDepthL_le {lm lb : ℕ} {heights : List ℕ} (hm : lm ≤ 30) (hb : lb ≤ 30)
    (hh : ∀ h ∈ heights, h ≤ 30) (hl : heights.length = 6) : pushDepthL lm lb heights ≤ 36 := by
  have hs := pushSizes_le hm hb hh
  have hsum : ((pushSizes lm lb heights).map (2 ^ ·)).sum ≤ 58 * 2 ^ 30 := by
    rw [← pushSizes_length (lm := lm) (lb := lb) hl]
    exact sum_pow_le hs
  unfold pushDepthL
  rw [Protocol.Verifier.stackOffsets_snd]
  exact log2Ceil_le_pow (hsum.trans (by norm_num))

open LeanVM.Extraction.AgreementSet in
/-- The push side's depth's computation. -/
theorem pushDepthL_price_le {lm lb : ℕ} {heights : List ℕ} (hm : lm ≤ 30) (hb : lb ≤ 30)
    (hh : ∀ h ∈ heights, h ≤ 30) (hl : heights.length = 6) :
    pushDepthL.c0.price lm lb heights ≤ 101000000 := by
  have hs := pushSizes_le hm hb hh
  have hlen := pushSizes_length (lm := lm) (lb := lb) hl
  have hso := stackOffsets_le (sizes := pushSizes lm lb heights) (by omega) fun s h ↦ by
    have := hs s h; omega
  rw [hlen] at hso
  have hpc : pushCountsL.c0.price ≤ 300 := by rw [pushCountsL.c0.price_eq]; kit_omega [dec_atoms]
  have hzip := zipWith_le Prod.mk (fun fst snd ↦ pushDepthL.c0.lam1.price fst snd + capture 0)
    (c := 0) heights pushCountsL fun a b ↦ by
      rw [pushDepthL.c0.lam1.price_eq]; kit_omega [dec_atoms]
  have hz : ∀ x ∈ heights.zip pushCountsL, x.2 ≤ 32 := by
    intro x hx
    have := (List.of_mem_zip hx).2
    simp [pushCountsL] at this
    omega
  have hmap := map_le (fun x : ℕ × ℕ ↦ List.replicate x.2 x.1)
    (fun x ↦ pushDepthL.c0.lam0.price x + capture 0) (c := 15000) (heights.zip pushCountsL)
    fun x hx ↦ by
      have := replicate_le_closed x.1 (n := x.2) (by have := hz x hx; omega)
      have := hz x hx
      rw [pushDepthL.c0.lam0.price_eq]; kit_omega [dec_atoms]
  have hzl : (heights.zip pushCountsL).length = 6 := by simp [hl, pushCountsL]
  have hflat := flatten_le ((heights.zip pushCountsL).map fun x ↦ List.replicate x.2 x.1)
  have hfl :
      ((heights.zip pushCountsL).map fun x ↦ List.replicate x.2 x.1).flatten.length = 55 := by
    have := hlen
    simp only [pushSizes, List.length_append, List.flatMap_def] at this
    simp at this ⊢
    omega
  rw [hfl, List.length_map, hzl] at hflat
  rw [hzl] at hmap
  rw [hl] at hzip
  rw [pushDepthL.c0.price_eq]
  simp only [Closed.append_eq, List.length_cons, List.length_nil]
  simp only [pushSizes] at hso
  simp only [show stop = 249 from rfl, loop_eq] at hflat hzip hmap
  kit_omega [dec_atoms]

theorem skBus_length {d : ℕ} (hd : d ≤ 36) : (skBus d).length ≤ 19100 := by
  have := skGrind_length (busGrindingBits d)
  have := skGkrLayers_length d 0 (by omega)
  have := skBytecodeShare_length
  simp only [skBus]; len_simp
  have : busBits = 4 := rfl
  simp only [this]; omega

/-- The bus phase's skeleton at a depth of at most `36`. -/
theorem skBus_le {d : ℕ} (hd : d ≤ 36) : skBus.c0.price d ≤ 130000000 := by
  have hp : 2 ^ d ≤ 2 ^ 36 := Nat.pow_le_pow_right (by decide) hd
  have := op_shl_one_le_word (k := d) (by omega)
  have := grindingBits_le (n := 2 ^ d) (by omega)
  have := skGrind_le (b := busGrindingBits d) ((grindingBits_le_self _).trans_lt (by omega))
  have := skGrind_length (busGrindingBits d)
  have := op_shl_one_le_word (k := busBits) (by decide)
  have := replicate_le_closed Op.sample (n := 2 ^ busBits) (by decide)
  have := skGkrLayers_le d 0 (by omega)
  have := skGkrLayers_length d 0 (by omega)
  have := replicate_le_closed Op.read (n := 2) (by decide)
  have := skBytecodeShare_le
  have := skBytecodeShare_length
  rw [skBus.c0.price_eq]
  len_simp
  generalize (skGrind (busGrindingBits d)).length = g at *
  generalize (skGkrLayers d 0).length = L at *
  have : busBits = 4 := rfl
  simp only [this] at *
  kit_omega [dec_atoms]

/-! ## The tables and the Keccak reduction -/

theorem keccak_consts : keccakSegmentBits = 1 ∧ keccakDepth = 12 ∧
    keccakSegments = 2 ∧ kBits = 64 ∧ qkeccakSlotBits = 6 ∧ productBits = 47 ∧
    keccakLocalBits = 11 ∧ embedBits = 24 := by
  decide

theorem skLayer_length (P : ℕ) : (skLayer P).length ≤ 6 * P + 131 := by
  obtain ⟨-, -, -, -, -, h7, h8, -⟩ := keccak_consts
  have := skGrind_length (Common.Grinding.grindingBits (productBits - 1))
  have := skGrind_length (Common.Grinding.grindingBits 2)
  have := skSum_length 3 (List.replicate P true)
  have := skSum_length 4 (List.replicate keccakLocalBits false)
  simp only [skLayer]; len_simp
  simp only [List.length_replicate, h7, h8] at *
  omega

/-- A Keccak layer's skeleton at a point of `P ≤ 64` coordinates. -/
theorem skLayer_le {P : ℕ} (hP : P ≤ 64) : skLayer.c0.price P ≤ 27000 * P + 800000 := by
  obtain ⟨-, -, -, -, -, h7, h8, h9⟩ := keccak_consts
  have hpb : productBits.c0.price ≤ 100 := by
    have := op_le_word (o := .multiply) (a := 2) (b := embedBits) (by decide) (by decide)
    have := op_le_word (o := .truncatedSubtract) (a := 2 * embedBits) (b := 1) (by decide)
      (by decide)
    rw [productBits.c0.price_eq]; kit_omega [dec_atoms]
  have := replicate_le_closed Op.read (n := productBits) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := productBits) (b := 1) (by decide) (by decide)
  have := grindingBits_le (n := productBits - 1) (by decide)
  have := skGrind_le (b := Common.Grinding.grindingBits (productBits - 1))
    ((grindingBits_le_self _).trans_lt (by decide))
  have := replicate_le_closed true (n := P) (by omega)
  have := skSum_le (c := 3) (by decide) (List.replicate P true)
  have := skSum_length 3 (List.replicate P true)
  have := replicate_le_closed false (n := keccakLocalBits) (by decide)
  have := skSum_le (c := 4) (by decide) (List.replicate keccakLocalBits false)
  have := skSum_length 4 (List.replicate keccakLocalBits false)
  have := replicate_le_closed Op.read (n := 3) (by decide)
  have := grindingBits_le (n := 2) (by decide)
  have := skGrind_le (b := Common.Grinding.grindingBits 2)
    ((grindingBits_le_self _).trans_lt (by decide))
  have := skGrind_length (Common.Grinding.grindingBits (productBits - 1))
  have := skGrind_length (Common.Grinding.grindingBits 2)
  rw [skLayer.c0.price_eq]
  len_simp
  simp only [List.length_replicate, h7, h8] at *
  generalize (skGrind (Common.Grinding.grindingBits (47 - 1))).length = g₁ at *
  generalize (skGrind (Common.Grinding.grindingBits 2)).length = g₂ at *
  generalize (skSum 3 (List.replicate P true)).length = s₁ at *
  generalize (skSum 4 (List.replicate 11 false)).length = s₂ at *
  kit_omega [dec_atoms]

theorem skKeccak_length {L : ℕ} (hL : L ≤ 64) : (skKeccak L).length ≤ 7000 := by
  obtain ⟨h1, h3, -, h5, h6, -, -, -⟩ := keccak_consts
  have := skGrind_length (Common.Grinding.grindingBits keccakSegmentBits)
  have := skGrind_length (Common.Grinding.grindingBits 2)
  have := skLayer_length (L - 4 + keccakSegmentBits)
  have := skSum_length 3 (List.replicate (L + qkeccakSlotBits) false)
  have hfl : ((List.range keccakDepth).flatMap fun _ ↦ skLayer (L - 4 + keccakSegmentBits)).length
      = 12 * (skLayer (L - 4 + keccakSegmentBits)).length := by
    simp [List.length_flatMap, h3]; omega
  simp only [skKeccak, skReduction]; len_simp
  rw [hfl]
  simp only [List.length_replicate, h1, h5, h6, show keccakWordBits = 7 from rfl] at *
  omega

/-- The Keccak reduction's skeleton at an instance point of `L ≤ 64` coordinates. -/
theorem skReduction_le {L : ℕ} (hL : L ≤ 64) : skReduction.c0.price L ≤ 40000000 := by
  obtain ⟨h1, h3, -, h5, h6, -, -, -⟩ := keccak_consts
  have hdiv := op_le_word (o := .divide) (a := 24) (b := keccakDepth) (by decide) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := keccakSegments) (b := 1) (by decide)
    (by decide)
  have := bitLength_le (n := keccakSegments - 1) (by decide)
  have := grindingBits_le (n := keccakSegmentBits) (by decide)
  have := skGrind_le (b := Common.Grinding.grindingBits keccakSegmentBits)
    ((grindingBits_le_self _).trans_lt (by decide))
  have := skGrind_length (Common.Grinding.grindingBits keccakSegmentBits)
  have := replicate_le_closed Op.sample (n := keccakSegmentBits) (by decide)
  have := rangeLoop_le keccakDepth [] (by decide)
  have hlay := skLayer_le (P := L - 4 + keccakSegmentBits) (by omega)
  have hlen := skLayer_length (L - 4 + keccakSegmentBits)
  have hmap := map_le (fun _ ↦ skLayer (L - 4 + keccakSegmentBits))
    (fun x ↦ skReduction.c0.lam0.price L x + capture 1) (c := 2500000) (List.range keccakDepth)
    fun x _ ↦ by
      have := op_le_word (o := .truncatedSubtract) (a := L) (b := 4) (by omega) (by decide)
      have := op_le_word (o := .divide) (a := 24) (b := keccakDepth) (by decide) (by decide)
      have := op_le_word (o := .truncatedSubtract) (a := keccakSegments) (b := 1) (by decide)
        (by decide)
      have := bitLength_le (n := keccakSegments - 1) (by decide)
      rw [skReduction.c0.lam0.price_eq]
      rw [h1] at hlay ⊢
      have := op_le_word (o := .add) (a := L - 4) (b := 1) (by omega) (by decide)
      kit_omega [dec_atoms]
  have hfl :
      ((List.range keccakDepth).map fun _ ↦ skLayer (L - 4 + keccakSegmentBits)).flatten.length
      = 12 * (skLayer (L - 4 + keccakSegmentBits)).length := by
    simp [h3]; omega
  have hflat :=
    flatten_le ((List.range keccakDepth).map fun _ ↦ skLayer (L - 4 + keccakSegmentBits))
  rw [hfl, List.length_map, List.length_range] at hflat
  rw [List.length_range] at hmap
  have := grindingBits_le (n := 2) (by decide)
  have := skGrind_le (b := Common.Grinding.grindingBits 2)
    ((grindingBits_le_self _).trans_lt (by decide))
  have := skGrind_length (Common.Grinding.grindingBits 2)
  have := op_le_word (o := .add) (a := L) (b := qkeccakSlotBits) (by omega) (by decide)
  have := replicate_le_closed false (n := L + qkeccakSlotBits) (by omega)
  have := skSum_le (c := 3) (by decide) (List.replicate (L + qkeccakSlotBits) false)
  have := skSum_length 3 (List.replicate (L + qkeccakSlotBits) false)
  have := replicate_le_closed Op.read (n := kBits) (by decide)
  have := op_le_word (o := .multiply) (a := 25) (b := keccakSegments) (by decide) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := 25 * keccakSegments) (b := 1) (by decide)
    (by decide)
  have := bitLength_le (n := 25 * keccakSegments - 1) (by decide)
  have hfl' : ((List.range keccakDepth).flatMap fun _ ↦ skLayer (L - 4 + keccakSegmentBits)).length
      = 12 * (skLayer (L - 4 + keccakSegmentBits)).length := by
    simp [List.length_flatMap, h3]; omega
  rw [skReduction.c0.price_eq]
  len_simp
  rw [hfl']
  simp only [List.length_replicate, h1, h3, h5, h6, loop_eq, show stop = 249 from rfl] at *
  generalize (skGrind (Common.Grinding.grindingBits 1)).length = g at *
  generalize (skGrind (Common.Grinding.grindingBits 2)).length = g₂ at *
  generalize (skLayer (L - 4 + 1)).length = y at *
  generalize (skSum 3 (List.replicate (L + 6) false)).length = s₁ at *
  kit_omega [dec_atoms]

open LeanVM.Extraction.AgreementSet in
theorem skTablePhaseL_length {heights : List ℕ} (hh : ∀ h ∈ heights, h ≤ 30) :
    (skTablePhaseL heights).length ≤ 431 := by
  have hM := List.foldl_max_le _ heights 0 (Nat.zero_le _) hh
  have := skGrind_length (Common.Grinding.grindingBits (2 + nTrees - 1))
  have := skSum_length 4 (List.replicate (heights.foldl max 0) false)
  have : (skTablesL (min heights.length 6)).length ≤ 189 := by
    unfold skTablesL
    rw [List.length_flatMap]
    have : ∀ k,
        ((tableWidthsL.take k).map fun w ↦ (List.replicate w Op.read).length).sum ≤ 189 := by
      intro k
      simp only [List.length_replicate, List.map_id']
      have := (List.take_sublist k tableWidthsL).sum_le_sum (fun _ _ ↦ Nat.zero_le _)
      exact this.trans (by decide)
    exact this _
  simp only [skTablePhaseL]; len_simp
  simp only [List.length_replicate] at *
  have : heights.foldl max 0 * (4 + 3) ≤ 30 * 7 := Nat.mul_le_mul_right 7 hM
  omega

open LeanVM.Extraction.AgreementSet in
/-- The table phase's skeleton, six tables of height at most `2^30`. -/
theorem skTablePhaseL_le {heights : List ℕ} (hh : ∀ h ∈ heights, h ≤ 30)
    (hl : heights.length = 6) :
    LeanVM.Extraction.AgreementSet.skTablePhaseL.c0.price heights ≤ 2000000 := by
  have hM := List.foldl_max_le _ heights 0 (Nat.zero_le _) hh
  have := op_le_word (o := .add) (a := 2) (b := nTrees) (by decide) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := 2 + nTrees) (b := 1) (by decide) (by decide)
  have := grindingBits_le (n := 2 + nTrees - 1) (by decide)
  have := skGrind_le (b := Common.Grinding.grindingBits (2 + nTrees - 1))
    ((grindingBits_le_self _).trans_lt (by decide))
  have := skGrind_length (Common.Grinding.grindingBits (2 + nTrees - 1))
  have hf := foldl_le max (fun a a_1 ↦ LeanVM.Extraction.AgreementSet.skTablePhaseL.c0.lam0.price a a_1 +
    capture 0) (c := 0) 0 heights fun a x hx ↦ by
      have := op_lt_le_word_left (a := x) (b := a) (by have := hh x hx; omega)
      rw [LeanVM.Extraction.AgreementSet.skTablePhaseL.c0.lam0.price_eq]
      split <;> kit_omega [dec_atoms]
  have := replicate_le_closed false (n := heights.foldl max 0) (by omega)
  have := skSum_le (c := 4) (by decide) (List.replicate (heights.foldl max 0) false)
  have := skSum_length 4 (List.replicate (heights.foldl max 0) false)
  have hlen := length_le heights (by omega)
  have := op_le_word (o := .lessThan) (a := 6) (b := heights.length) (by decide) (by omega)
  have htw : LeanVM.Extraction.AgreementSet.tableWidthsL.c0.price ≤ 300 := by
    rw [LeanVM.Extraction.AgreementSet.tableWidthsL.c0.price_eq]; kit_omega [dec_atoms]
  have := take_le (min heights.length 6) tableWidthsL (by omega)
  have htake : tableWidthsL.take (min 6 6) = tableWidthsL := rfl
  have hmap := map_le (fun w ↦ List.replicate w Op.read)
    (fun w ↦ LeanVM.Extraction.AgreementSet.skTablePhaseL.c0.lam1.price w + capture 0) (c := 69000)
    tableWidthsL fun w hw ↦ by
      have : w ≤ 128 := by simp [tableWidthsL] at hw; omega
      have := replicate_le_closed Op.read (n := w) (by omega)
      rw [LeanVM.Extraction.AgreementSet.skTablePhaseL.c0.lam1.price_eq]; kit_omega [dec_atoms]
  have hflat := flatten_le (tableWidthsL.map fun w ↦ List.replicate w Op.read)
  have hfl : (tableWidthsL.map fun w ↦ List.replicate w Op.read).flatten.length = 189 := by
    simp only [tableWidthsL, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.length_append, List.length_replicate, List.length_nil]
  rw [hfl, List.length_map, show tableWidthsL.length = 6 from rfl] at hflat
  rw [show tableWidthsL.length = 6 from rfl] at hmap
  rw [LeanVM.Extraction.AgreementSet.skTablePhaseL.c0.price_eq]
  simp only [hl] at *
  simp only [htake] at *
  len_simp
  simp only [List.length_replicate, loop_eq, show stop = 249 from rfl] at *
  generalize (skGrind (Common.Grinding.grindingBits (2 + nTrees - 1))).length = g at *
  generalize heights.foldl max 0 = M at *
  generalize (skSum 4 (List.replicate M false)).length = s₁ at *
  have : M * (4 + 3) ≤ 30 * 7 := Nat.mul_le_mul_right 7 hM
  split <;> kit_omega [dec_atoms]

theorem kLen_le {heights : List ℕ} (hh : ∀ h ∈ heights, h ≤ 30) : kLen heights ≤ 30 :=
  (min_le_right _ _).trans (List.foldl_max_le _ heights 0 (Nat.zero_le _) hh)

/-- The `KECCAK` table's point's length. -/
theorem kLen_price_le {heights : List ℕ} (hh : ∀ h ∈ heights, h ≤ 30)
    (hl : heights.length = 6) : kLen.c0.price heights ≤ 10000 := by
  have hM := List.foldl_max_le _ heights 0 (Nat.zero_le _) hh
  have hg := getD_le_of_le hh opKeccak
  have := (getD_le heights (i := opKeccak) (by decide) 0).trans
    (nth_mono (i' := 5) (by decide))
  have hf := foldl_le max (fun a a_1 ↦ LeanVM.Extraction.AgreementSet.skTablePhaseL.c0.lam0.price a a_1 +
    capture 0) (c := 0) 0 heights fun a x hx ↦ by
      have := op_lt_le_word_left (a := x) (b := a) (by have := hh x hx; omega)
      rw [LeanVM.Extraction.AgreementSet.skTablePhaseL.c0.lam0.price_eq]
      split <;> kit_omega [dec_atoms]
  have := op_le_word (o := .lessThan) (a := heights.foldl max 0) (b := heights.getD opKeccak 0)
    (by omega) (by omega)
  rw [hl, loop_eq] at hf
  rw [kLen.c0.price_eq]
  simp only [nth_eq, show step = 439 from rfl, show stop = 249 from rfl] at *
  split <;> kit_omega [dec_atoms]

end Leaves

/-! ## The admitted shapes -/

/-- The shapes the sizes' check admits: a stack of `2^16` to `2^30`, a rate exponent of `1` to
`4`, a memory, a program and six tables of at most `2^30`, at most `64` committed lanes. -/
structure LayOK (lay : LeanVM.Extraction.Fast.LayoutLite) (ρ : ℕ) : Prop where
  adm : Pcs.Parameters.Whir.Admissible lay.stackLog ρ
  mem : lay.logMemory ≤ 30
  code : lay.logBytecode ≤ 30
  len : lay.tableLogHeights.length = 6
  heights : ∀ h ∈ lay.tableLogHeights, h ≤ 30
  lanes : lay.stackLanes ≤ 64

/-- **The sizes' check admits only `LayOK` shapes.** -/
theorem layOK_of_sizesOfN {n : ℕ} {ann : List Common.Parameters.E}
    {lay : LeanVM.Extraction.Fast.LayoutLite} {ρ : ℕ}
    (hd : LeanVM.Extraction.AgreementSet.sizesOfN n ann = some (lay, ρ)) : LayOK lay ρ := by
  unfold LeanVM.Extraction.AgreementSet.sizesOfN at hd
  dsimp only at hd
  split_ifs at hd with h1 h2
  obtain ⟨lay', hb, hd⟩ := Option.bind_eq_some_iff.mp hd
  split_ifs at hd with h3
  cases hd
  unfold LeanVM.Extraction.Fast.layoutOfLength at hb
  split at hb
  · exact absurd hb (by simp)
  · split_ifs at hb with hc
    cases hb
    obtain ⟨-, -, hm, hrows, hlb, hlen⟩ := hc
    refine ⟨⟨h3.1, h3.2, h2.1, h2.2⟩, hm, hlb, ?_, ?_,
      (LeanVM.Protocol.Verifier.placementsOf_lanes_le _).trans (by decide)⟩
    · simp only [List.length_zipWith, hlen]
      rfl
    · intro x hx
      rw [← List.map_uncurry_zip_eq_zipWith, List.mem_map] at hx
      obtain ⟨⟨r, f⟩, hrf, rfl⟩ := hx
      have hr : r ≤ 2 ^ 30 := by
        have := List.all_eq_true.mp hrows r (List.of_mem_zip hrf).1
        simpa using this
      have hf : f ≤ 30 :=
        (show ∀ f ∈ LeanVM.Protocol.Verifier.tableLogFloors, f ≤ 30 by decide) f
          (List.of_mem_zip hrf).2
      exact max_le (log2Ceil_le_pow hr) hf

theorem layOK_of_decSizesL {bc : List Common.Parameters.K}
    {h : List LeanVM.Protocol.EndToEnd.Sound.EvP}
    {lay : LeanVM.Extraction.Fast.LayoutLite} {ρ : ℕ}
    (hd : LeanVM.Extraction.AgreementSet.decSizesL bc h = some (lay, ρ)) : LayOK lay ρ := by
  obtain ⟨ann, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  exact layOK_of_sizesOfN hd

/-! ## The body's skeleton -/

section Body

open _root_.LeanVM.Protocol.EndToEnd.Sound Cost.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound
  _root_.LeanVM.Protocol.Verifier Cost.Ram.Auto.LeanVM.Protocol.Verifier _root_.Pcs.Verifier
  LeanVM.Parameters _root_.Pcs.Parameters
open LeanVM.Extraction.AgreementSet LeanVM.Extraction.Fast

/-- The body's skeleton's parts' prices and lengths, on an admitted shape. -/
theorem body_parts {lay : LayoutLite} {ρ : ℕ} (h : LayOK lay ρ) :
    skCommitStack.c0.price lay.stackLog ρ lay.stackLanes ≤ 81000 ∧
      skOod.c0.price lay.stackLog ≤ 24000 ∧
      LeanVM.Extraction.AgreementSet.pushDepthL.c0.price lay.logMemory lay.logBytecode
        lay.tableLogHeights ≤ 101000000 ∧
      skBus.c0.price (pushDepthL lay.logMemory lay.logBytecode lay.tableLogHeights) ≤
        130000000 ∧
      LeanVM.Extraction.AgreementSet.skTablePhaseL.c0.price lay.tableLogHeights ≤ 2000000 ∧
      kLen.c0.price lay.tableLogHeights ≤ 10000 ∧
      List.replicate.c0.price keccakWordBits Op.sample +
        skReduction.c0.price (kLen lay.tableLogHeights) ≤ 41000000 ∧
      skRing.c0.price ≤ 20000 ∧ skWhir.c0.price lay.stackLog ρ ≤ 5600000 ∧
      (skCommitStack lay.stackLog ρ lay.stackLanes).length ≤ 1 ∧
      (skOod lay.stackLog).length ≤ 32 ∧
      (skBus (pushDepthL lay.logMemory lay.logBytecode lay.tableLogHeights)).length ≤ 19100 ∧
      (skTablePhaseL lay.tableLogHeights).length ≤ 431 ∧
      (skKeccak (kLen lay.tableLogHeights)).length ≤ 7000 ∧ skRing.length ≤ 17 ∧
      (skWhir lay.stackLog ρ).length ≤ 2400 := by
  have hμ : lay.stackLog ≤ 30 := h.adm.2.1
  have hd := pushDepthL_le h.mem h.code h.heights h.len
  have hk := kLen_le h.heights
  have := skOod_le (μ := lay.stackLog) (by omega)
  have := skOod_length lay.stackLog
  exact ⟨skCommitStack_le h.adm _, by omega, pushDepthL_price_le h.mem h.code h.heights h.len,
    skBus_le hd, skTablePhaseL_le h.heights h.len, kLen_price_le h.heights h.len,
    by have := replicate_le_closed Op.sample (n := keccakWordBits) (by decide)
       have := skReduction_le (L := kLen lay.tableLogHeights) (by omega)
       simp only [show keccakWordBits = 7 from rfl] at *
       omega, skRing_le, skWhir_le h.adm, skCommitStack_length _ _ _, by omega,
    skBus_length hd, skTablePhaseL_length h.heights, skKeccak_length (by omega), skRing_length,
    skWhir_length h.adm⟩

/-- **The body's skeleton's length.** -/
theorem skBodyL_length_le {lay : LayoutLite} {ρ : ℕ} (h : LayOK lay ρ) :
    (skBodyL lay ρ).length ≤ 2 ^ 15 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩ := body_parts h
  simp only [skBodyL]; len_simp
  omega

/-- **The body's skeleton, built**: within `2^28.3`. -/
theorem skBodyL_price_le {lay : LayoutLite} {ρ : ℕ} (h : LayOK lay ρ) :
    LeanVM.Ram.Extractor.skBodyLC.price lay ρ ≤ 321000000 := by
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩ := body_parts h
  rw [LeanVM.Ram.Extractor.skBodyLC.price_eq]
  have : keccakWordBits = 7 := rfl
  len_simp
  kit_omega [dec_atoms]

/-- The body's skeleton before the opening's trace, built. -/
theorem skBodyHeadL_price_le {lay : LayoutLite} {ρ : ℕ} (h : LayOK lay ρ) :
    skBodyHeadL.c0.price lay ρ ≤ 321000000 := by
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, -, l₁, l₂, l₃, l₄, l₅, l₆, -⟩ := body_parts h
  rw [skBodyHeadL.c0.price_eq]
  have : keccakWordBits = 7 := rfl
  len_simp
  kit_omega [dec_atoms]

theorem skBodyHeadL_length_le {lay : LayoutLite} {ρ : ℕ} (h : LayOK lay ρ) :
    (skBodyHeadL lay ρ).length ≤ 2 ^ 15 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, l₁, l₂, l₃, l₄, l₅, l₆, -⟩ := body_parts h
  simp only [skBodyHeadL]; len_simp
  omega

/-! ### The commitments -/

/-- The skeletons' operations. -/
local notation "SOp" => LeanVM.Protocol.EndToEnd.Sound.Op

@[simp] theorem cs_read (l : List SOp) : commitShapes (.read :: l) = commitShapes l := rfl
@[simp] theorem cs_sample (l : List SOp) : commitShapes (.sample :: l) = commitShapes l := rfl
@[simp] theorem cs_grind (b : ℕ) (l : List SOp) : commitShapes (.grind b :: l) = commitShapes l :=
  rfl
@[simp] theorem cs_query (i d c : ℕ) (l : List SOp) :
    commitShapes (.query i d c :: l) = commitShapes l := rfl
@[simp] theorem cs_commit (h w r : ℕ) (l : List SOp) :
    commitShapes (.commit h w r :: l) = (h, w) :: commitShapes l := rfl
@[simp] theorem cs_nil : commitShapes [] = [] := rfl

@[simp] theorem cs_append :
    ∀ (a b : List SOp), commitShapes (a ++ b) = commitShapes a ++ commitShapes b
  | [], _ => rfl
  | x :: a, b => by cases x <;> simp [cs_append a b]

theorem cs_replicate {o : SOp} (ho : ∀ h w r, o ≠ .commit h w r) : ∀ n : ℕ,
    commitShapes (List.replicate n o) = []
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ]
    cases o <;> first | exact absurd rfl (ho _ _ _) | simp [cs_replicate ho n]

theorem cs_flatMap {α : Type} {f : α → List SOp} : ∀ (l : List α), (∀ x, commitShapes (f x) = []) →
    commitShapes (l.flatMap f) = []
  | [], _ => rfl
  | x :: l, h => by simp [List.flatMap_cons, h x, cs_flatMap l h]

@[simp] theorem cs_rep_read (n : ℕ) :
    commitShapes (List.replicate n LeanVM.Protocol.EndToEnd.Sound.Op.read) = [] :=
  cs_replicate (fun _ _ _ h ↦ by cases h) n
@[simp] theorem cs_rep_sample (n : ℕ) :
    commitShapes (List.replicate n LeanVM.Protocol.EndToEnd.Sound.Op.sample) = [] :=
  cs_replicate (fun _ _ _ h ↦ by cases h) n
@[simp] theorem cs_skGrind (b : ℕ) : commitShapes (skGrind b) = [] := by
  unfold skGrind; split <;> rfl
@[simp] theorem cs_skSum (c : ℕ) (eqs : List Bool) : commitShapes (skSum c eqs) = [] :=
  cs_flatMap eqs fun b ↦ by cases b <;> simp [skRound]
@[simp] theorem cs_skGkrStep (s : ℕ) (b : Bool) (L : ℕ) : commitShapes (skGkrStep s b L) = [] := by
  simp [skGkrStep]

theorem cs_skGkrLayers : ∀ (n L : ℕ), commitShapes (skGkrLayers n L) = []
  | 0, _ => rfl
  | 1, L => by simp [skGkrLayers]
  | n + 2, L => by
    simp only [skGkrLayers]
    split <;> simp [cs_skGkrLayers (n + 1), cs_skGkrLayers n]

@[simp] theorem cs_skLayer (P : ℕ) : commitShapes (skLayer P) = [] := by simp [skLayer]

theorem cs_skMidTail (N i A : ℕ) (l n : Whir.Level) :
    (commitShapes (skMidTail N i A l n)).length = 1 := by
  simp [skMidTail]

theorem cs_skFoldRounds : ∀ k, commitShapes (skFoldRounds k) = []
  | 0 => rfl
  | k + 1 => by simp [skFoldRounds, skFoldRound, cs_skFoldRounds k]

theorem cs_skLevels (N : ℕ) : ∀ (i A : ℕ) (levels : List Whir.Level),
    (commitShapes (skLevels N i A levels)).length ≤ levels.length
  | _, _, [] => by simp [skLevels]
  | _, A, [l] => by simp [skLevels, cs_skFoldRounds]
  | i, A, l :: n :: rest => by
    have h₁ := cs_skLevels N (i + 1) (A + l.fold) (n :: rest)
    have h₂ := cs_skMidTail N i (A + l.fold) l n
    simp only [skLevels, cs_append, cs_skFoldRounds, List.length_append, List.length_cons,
      List.nil_append] at h₁ h₂ ⊢
    omega

/-- **The body's skeleton commits at most seven times**: the stack, and each level but the
last. -/
theorem commitShapes_skBodyL_le {lay : LayoutLite} {ρ : ℕ} (h : LayOK lay ρ) :
    (commitShapes (skBodyL lay ρ)).length ≤ 64 := by
  obtain ⟨-, -, cfg, hcfg, hlen, -⟩ := ladder_facts h.adm
  have hw : (commitShapes (skWhir lay.stackLog ρ)).length ≤ 6 := by
    rw [skWhir, hcfg]; exact (cs_skLevels _ _ _ _).trans hlen
  have hc : (commitShapes (skCommitStack lay.stackLog ρ lay.stackLanes)).length ≤ 1 := by
    unfold skCommitStack; split <;> simp
  have hf {α : Type} (l : List α) (f : α → List SOp) (hf : ∀ x, commitShapes (f x) = []) :
      commitShapes (l.flatMap f) = [] := cs_flatMap l hf
  simp only [skBodyL, skOod, skBus, skBytecodeShare, skTablePhaseL, skTablesL, skKeccak,
    skReduction, skRing, cs_append, List.length_append] at hw hc ⊢
  simp [cs_skGkrLayers, hf, cs_rep_read, cs_rep_sample]
  omega

/-! ### The openings -/

@[simp] theorem qs_append :
    ∀ (a b : List SOp), queryShapes (a ++ b) = queryShapes a ++ queryShapes b
  | [], _ => rfl
  | x :: a, b => by cases x <;> simp [qs_append a b]

theorem qs_replicate {o : SOp} (ho : ∀ i d c, o ≠ .query i d c) : ∀ n : ℕ,
    queryShapes (List.replicate n o) = []
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ]
    cases o <;> first | exact absurd rfl (ho _ _ _) | simp [qs_replicate ho n]

theorem qs_flatMap {α : Type} {f : α → List SOp} : ∀ (l : List α), (∀ x, queryShapes (f x) = []) →
    queryShapes (l.flatMap f) = []
  | [], _ => rfl
  | x :: l, h => by simp [List.flatMap_cons, h x, qs_flatMap l h]

@[simp] theorem qs_rep_read (n : ℕ) :
    queryShapes (List.replicate n LeanVM.Protocol.EndToEnd.Sound.Op.read) = [] :=
  qs_replicate (fun _ _ _ h ↦ by cases h) n
@[simp] theorem qs_rep_sample (n : ℕ) :
    queryShapes (List.replicate n LeanVM.Protocol.EndToEnd.Sound.Op.sample) = [] :=
  qs_replicate (fun _ _ _ h ↦ by cases h) n
@[simp] theorem qs_skGrind (b : ℕ) : queryShapes (skGrind b) = [] := by
  unfold skGrind; split <;> rfl
@[simp] theorem qs_skSum (c : ℕ) (eqs : List Bool) : queryShapes (skSum c eqs) = [] :=
  qs_flatMap eqs fun b ↦ by cases b <;> simp [skRound]
@[simp] theorem qs_skGkrStep (s : ℕ) (b : Bool) (L : ℕ) : queryShapes (skGkrStep s b L) = [] := by
  simp [skGkrStep]

theorem qs_skGkrLayers : ∀ (n L : ℕ), queryShapes (skGkrLayers n L) = []
  | 0, _ => rfl
  | 1, L => by simp [skGkrLayers]
  | n + 2, L => by
    simp only [skGkrLayers]
    split <;> simp [qs_skGkrLayers (n + 1), qs_skGkrLayers n]

@[simp] theorem qs_skLayer (P : ℕ) : queryShapes (skLayer P) = [] := by simp [skLayer]

theorem qs_skMidTail (N i A : ℕ) (l n : Whir.Level) :
    queryShapes (skMidTail N i A l n) = [(i, N - A + l.logInvRate, l.queries)] := by
  simp [skMidTail]

theorem qs_skFoldRounds : ∀ k, queryShapes (skFoldRounds k) = []
  | 0 => rfl
  | k + 1 => by simp [skFoldRounds, skFoldRound, qs_skFoldRounds k]

/-- **The levels' openings**: one a level but the last, of the level's root, at its depth and
count. -/
theorem qs_skLevels (N : ℕ) : ∀ (i A : ℕ) (levels : List Whir.Level), LevelsSmall levels →
    queryDepthsLE (N - A) levels = true →
    (queryShapes (skLevels N i A levels)).length ≤ levels.length ∧
      ∀ q ∈ queryShapes (skLevels N i A levels),
        q.1 < i + levels.length ∧ q.2.1 ≤ 64 ∧ q.2.2 ≤ 256
  | _, _, [], _, _ => by simp [skLevels]
  | _, A, [l], _, _ => by simp [skLevels, qs_skFoldRounds]
  | i, A, l :: n :: rest, hs, hd => by
    rw [queryDepthsLE] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨-, hd64⟩, hd⟩ := hd
    obtain ⟨h₁, h₂⟩ := qs_skLevels N (i + 1) (A + l.fold) (n :: rest) hs.tail (by
      rw [Nat.sub_add_eq]; exact hd)
    simp only [skLevels, qs_append, qs_skFoldRounds, qs_skMidTail, List.nil_append,
      List.cons_append, List.length_cons, List.mem_cons] at h₁ h₂ ⊢
    refine ⟨by omega, fun q hq ↦ ?_⟩
    rcases hq with rfl | hq
    · exact ⟨by omega, by rw [Nat.sub_add_eq]; exact hd64, (hs l List.mem_cons_self).2.2⟩
    · have := h₂ q hq
      omega

/-- **The body's openings**: at most six, each of one of the first roots, at most `256`
positions of at most `64` bits. -/
theorem queryShapes_skBodyL {lay : LayoutLite} {ρ : ℕ} (h : LayOK lay ρ) :
    (queryShapes (skBodyL lay ρ)).length ≤ 6 ∧
      ∀ q ∈ queryShapes (skBodyL lay ρ), q.1 ≤ 64 ∧ q.2.1 ≤ 64 ∧ q.2.2 ≤ 256 := by
  obtain ⟨-, -, cfg, hcfg, hlen, -, hsm, -, -⟩ := ladder_facts h.adm
  obtain ⟨hl, hq⟩ := qs_skLevels lay.stackLog 0 0 cfg hsm
    (ladder_cost lay.stackLog ρ cfg hcfg).2.2.1
  have hc : queryShapes (skCommitStack lay.stackLog ρ lay.stackLanes) = [] := by
    unfold skCommitStack; split <;> simp
  have hf {α : Type} (l : List α) (f : α → List SOp) (hf : ∀ x, queryShapes (f x) = []) :
      queryShapes (l.flatMap f) = [] := qs_flatMap l hf
  have he : queryShapes (skBodyL lay ρ) = queryShapes (skLevels lay.stackLog 0 0 cfg) := by
    simp only [skBodyL, skOod, skBus, skBytecodeShare, skTablePhaseL, skTablesL, skKeccak,
      skReduction, skRing, qs_append, hc, skWhir, hcfg]
    simp [qs_skGkrLayers, hf, qs_rep_read, qs_rep_sample]
  rw [he]
  exact ⟨hl.trans hlen, fun q hq' ↦ by have := hq q hq'; omega⟩

/-! ### The commitments' rows -/

/-- No commitment in a skeleton without a commitment's shape. -/
theorem not_commit_mem {sk : List SOp} (h0 : commitShapes sk = []) {h w r : ℕ} :
    (.commit h w r : SOp) ∉ sk := fun hm ↦ by
  have := mem_commitShapes_of_mem hm
  rw [h0] at this
  cases this

/-- A deeper level's commitment carries its whole rows. -/
theorem commit_row_skLevels (N : ℕ) : ∀ (i A : ℕ) (levels : List Whir.Level) {h w r : ℕ},
    (.commit h w r : SOp) ∈ skLevels N i A levels → r = w
  | _, _, [], _, _, _, hm => by simp [skLevels] at hm
  | _, A, [l], _, _, _, hm => by
    simp only [skLevels, List.mem_append] at hm
    rcases hm with hm | hm
    · exact absurd hm (not_commit_mem (cs_skFoldRounds _))
    · exact absurd hm (not_commit_mem (cs_rep_read _))
  | i, A, l :: n :: rest, h, w, r, hm => by
    simp only [skLevels, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact absurd hm (not_commit_mem (cs_skFoldRounds _))
    · simp only [skMidTail, List.mem_append, List.mem_cons, List.mem_replicate,
        List.not_mem_nil, or_false] at hm
      rcases hm with ((((((hm | hm) | hm) | hm) | hm) | hm) | hm) | hm
      · cases hm; rfl
      · exact absurd hm.2 (by simp)
      · exact absurd hm (not_commit_mem (cs_skGrind _))
      · exact absurd hm.2 (by simp)
      · exact absurd hm (by simp)
      · exact absurd hm (not_commit_mem (cs_skGrind _))
      · exact absurd hm.2 (by simp)
      · rcases hm with hm | hm <;> exact absurd hm (by simp)
    · exact commit_row_skLevels N (i + 1) (A + l.fold) (n :: rest) hm

/-- **The body's commitments' rows**: the stack's lanes, or the whole width. -/
theorem commit_row_skBodyL {lay : LayoutLite} {ρ : ℕ} {h w r : ℕ}
    (hm : (.commit h w r : SOp) ∈ skBodyL lay ρ) : r = lay.stackLanes ∨ r = w := by
  have hf {α : Type} (l : List α) (f : α → List SOp) (hf : ∀ x, commitShapes (f x) = []) :
      commitShapes (l.flatMap f) = [] := cs_flatMap l hf
  simp only [skBodyL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (((hm | hm) | hm) | hm) | hm
  · left
    unfold skCommitStack at hm
    split at hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm
      rfl
    · cases hm
  · exact absurd hm (not_commit_mem (by simp [skOod]))
  · rcases hm with ((hm | hm) | hm) | hm
    · exact absurd hm (not_commit_mem (by simp [skBus, skBytecodeShare, cs_skGkrLayers]))
    · exact absurd hm (not_commit_mem (by simp [skTablePhaseL, skTablesL, hf]))
    · cases hm
    · exact absurd hm (not_commit_mem (by simp [skKeccak, skReduction, hf]))
  · exact absurd hm (not_commit_mem (by simp [skRing]))
  · rcases hm with hm | hm
    · cases hm
    · right
      unfold skWhir at hm
      split at hm
      · exact commit_row_skLevels _ _ _ _ hm
      · cases hm

/-! ## The body's decoder -/

/-- A fold round's challenges. -/
theorem decRoundP_le (h : List EvP) : decRoundP.c0.price h ≤ 30000 := by
  have := skGrind_le (b := Whir.foldGrindingBits) (by decide)
  have hg := skGrind_length Whir.foldGrindingBits
  have := (length_le (skGrind Whir.foldGrindingBits) (by omega)).trans
    (loop_mono (n' := 1) hg le_rfl)
  have := op_le_word (o := .add) (a := 4) (b := (skGrind Whir.foldGrindingBits).length)
    (by decide) (by omega)
  have := (drop_le (4 + (skGrind Whir.foldGrindingBits).length) h (by omega)).trans
    (loop_mono (n' := 5) (by omega) le_rfl)
  have hb₁ := optionBind_le
    (h.drop (4 + (skGrind Whir.foldGrindingBits).length)).head? (fun p : EvP ↦ p.2)
    (fun p ↦ decRoundP.c0.lam0.lam1.price p + capture 0) (c := 100) fun p ↦ by
      rw [decRoundP.c0.lam0.lam1.price_eq]; kit_omega [dec_atoms]
  have hb₂ := optionBind_le ((h.drop (4 + (skGrind Whir.foldGrindingBits).length)).head?.bind
      fun p : EvP ↦ p.2)
    (fun alpha ↦ (((h.drop (4 + (skGrind Whir.foldGrindingBits).length)).drop 1).head?.bind
      fun p : EvP ↦ p.2).map fun beta ↦ ({ alpha := alpha, beta := beta } : FoldRound))
    (fun alpha ↦ decRoundP.c0.lam0.price (h.drop (4 + (skGrind Whir.foldGrindingBits).length))
      alpha + capture 1) (c := 8000) fun alpha ↦ by
      have := drop_le 1 (h.drop (4 + (skGrind Whir.foldGrindingBits).length)) (by decide)
      have := optionBind_le (((h.drop (4 + (skGrind Whir.foldGrindingBits).length)).drop 1).head?)
        (fun p : EvP ↦ p.2) (fun p ↦ decRoundP.c0.lam0.lam1.price p + capture 0) (c := 100)
        fun p ↦ by rw [decRoundP.c0.lam0.lam1.price_eq]; kit_omega [dec_atoms]
      have := optionMap_le (fun beta ↦ ({ alpha := alpha, beta := beta } : FoldRound))
        (fun beta ↦ decRoundP.c0.lam0.lam0.price alpha beta + capture 1) (c := 100)
        (((h.drop (4 + (skGrind Whir.foldGrindingBits).length)).drop 1).head?.bind
          fun p : EvP ↦ p.2) fun beta ↦ by
            rw [decRoundP.c0.lam0.lam0.price_eq]; kit_omega [dec_atoms]
      rw [decRoundP.c0.lam0.price_eq]
      simp only [loop_eq, show step = 439 from rfl] at *
      generalize List.drop 1 (List.drop (4 + (skGrind Whir.foldGrindingBits).length) h) = t at *
      cases t <;> simp only [] <;> kit_omega [dec_atoms]
  rw [decRoundP.c0.price_eq]
  simp only [loop_eq, show step = 439 from rfl] at *
  generalize List.drop (4 + (skGrind Whir.foldGrindingBits).length) h = t at *
  cases t <;> simp only [] <;> kit_omega [dec_atoms]

/-- `n ≤ 8` fold rounds' challenges. -/
theorem decRoundsP_le :
    ∀ (n : ℕ) (h : List EvP), n ≤ 8 → decRoundsP.c0.price n h ≤ 200000 * n + 200
  | 0, h, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [decRoundsP.c0.price_eq]; simp only [Nat.rec_zero]; kit_omega [dec_atoms]
  | n + 1, h, hn => by
    have := op_eq0_le_word (a := n + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by decide)
    have := skFoldRound_le
    have hl := skFoldRound_length
    have := (length_le skFoldRound (by omega)).trans (loop_mono (n' := 7) hl le_rfl)
    have := (take_le skFoldRound.length h (by omega)).trans (loop_mono (n' := 7) hl le_rfl)
    have := (drop_le skFoldRound.length h (by omega)).trans (loop_mono (n' := 7) hl le_rfl)
    have := decRoundP_le (h.take skFoldRound.length)
    have := skFoldRounds_le n (by omega)
    have hl' := skFoldRounds_length n
    have := (length_le (skFoldRounds n) (by omega)).trans (loop_mono (n' := 56) (by omega) le_rfl)
    have := (take_le (skFoldRounds n).length (h.drop skFoldRound.length) (by omega)).trans
      (loop_mono (n' := 56) (by omega) le_rfl)
    have ih := decRoundsP_le n ((h.drop skFoldRound.length).take (skFoldRounds n).length) (by omega)
    rw [decRoundsP.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, loop_eq] at *
    generalize decRoundP (h.take skFoldRound.length) = r at *
    cases r with
    | none => simp only []; kit_omega [dec_atoms]
    | some v =>
      have := optionMap_le (fun rs ↦ v :: rs) (fun rs ↦ decRoundsP.c0.lam0.price v rs + capture 1)
        (c := 100) (decRoundsP n ((h.drop skFoldRound.length).take (skFoldRounds n).length))
        fun rs ↦ by rw [decRoundsP.c0.lam0.price_eq]; kit_omega [dec_atoms]
      simp only []
      kit_omega [dec_atoms]

/-- Reading `k` scalars of a history (`mapM` of the first components). -/
theorem readScalars_le (l : List EvP) {k : ℕ} (hk : l.length ≤ k) :
    List.mapM.loop.c0.price (fun p : EvP ↦ p.1)
      (fun p ↦ LeanVM.Ram.Extractor.decSizesLC.lam1.price p + capture 0) l [] ≤
      2 * loop k 0 := by
  have := mapMLoop_le (fun p : EvP ↦ p.1)
    (fun p ↦ LeanVM.Ram.Extractor.decSizesLC.lam1.price p + capture 0) (c := 0) l [] fun p _ ↦ by
      rw [LeanVM.Ram.Extractor.decSizesLC.lam1.price_eq]; kit_omega [dec_atoms]
  have := loop_mono (c := 0) (c' := 0) hk le_rfl
  simp only [List.length_nil, Nat.add_zero] at *
  omega

/-- A level's high part, `fold ≤ 8`. -/
theorem decHighP_le {fold : ℕ} (hf : fold ≤ 8) (h : List EvP) :
    decHighP.c0.price fold h ≤ 20000 := by
  have := drop_le 1 h (by decide)
  have := (take_le fold (h.drop 1) (by omega)).trans (loop_mono (n' := 8) hf le_rfl)
  have := readScalars_le ((h.drop 1).take fold) (k := 8) (by simp; omega)
  rw [decHighP.c0.price_eq]
  simp only [loop_eq] at *
  kit_omega [dec_atoms]

/-- The cut levels' trace, on small shapes ending at a residual of at most `2^5`. -/
theorem decLevelsP_le {logN : ℕ} (hN : logN ≤ 64) : ∀ (index A : ℕ)
    (levels : List Whir.Level) (h : List EvP), LevelsSmall levels →
      index + levels.length ≤ 64 → levels.length ≤ 6 →
      A + (levels.map (·.fold)).sum ≤ 64 → logN - (A + (levels.map (·.fold)).sum) ≤ 5 →
      decLevelsP.c0.price logN index A levels h ≤ 11000000 * levels.length + 3000000
  | _, _, [], _, _, _, _, _, _ => by
    rw [decLevelsP.c0.price_eq]; simp only []; kit_omega [dec_atoms]
  | _, A, [l], h, hs, _, _, hA, hr => by
    have hl := hs l List.mem_cons_self
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hA hr
    have h5 : 2 ^ (logN - (A + l.fold)) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hr
    have := skFoldRounds_le l.fold (by omega)
    have hfl := skFoldRounds_length l.fold
    have := (length_le (skFoldRounds l.fold) (by omega)).trans
      (loop_mono (n' := 56) (by omega) le_rfl)
    have := (take_le (skFoldRounds l.fold).length h (by omega)).trans
      (loop_mono (n' := 56) (by omega) le_rfl)
    have := decRoundsP_le l.fold (h.take (skFoldRounds l.fold).length) hl.1
    have hb := optionBind_le (decRoundsP l.fold (h.take (skFoldRounds l.fold).length))
      (fun rounds ↦ (((h.drop (skFoldRounds l.fold).length).take
        (2 ^ (logN - (A + l.fold)) + l.fold)).mapM (fun p : EvP ↦ p.1)).map
          (Pcs.Whir.Sound.WhirTrace.final rounds))
      (fun rounds ↦ decLevelsP.c0.lam0.price l logN A h rounds + capture 4) (c := 300000)
      fun rounds ↦ by
        have := op_le_word (o := .add) (a := A) (b := l.fold) (by omega) (by omega)
        have := op_le_word (o := .truncatedSubtract) (a := logN) (b := A + l.fold) (by omega)
          (by omega)
        have := op_shl_one_le_word (k := logN - (A + l.fold)) (by omega)
        have := op_le_word (o := .add) (a := 2 ^ (logN - (A + l.fold))) (b := l.fold)
          (by omega) (by omega)
        have := (drop_le (skFoldRounds l.fold).length h (by omega)).trans
          (loop_mono (n' := 56) (by omega) le_rfl)
        have := (take_le (2 ^ (logN - (A + l.fold)) + l.fold)
          (h.drop (skFoldRounds l.fold).length) (by omega)).trans
          (loop_mono (n' := 40) (by omega) le_rfl)
        have := readScalars_le ((h.drop (skFoldRounds l.fold).length).take
          (2 ^ (logN - (A + l.fold)) + l.fold)) (k := 40) (by simp; omega)
        have := optionMap_le (Pcs.Whir.Sound.WhirTrace.final rounds)
          (fun folded ↦ decLevelsP.c0.lam0.lam0.price rounds folded + capture 1) (c := 100)
          (((h.drop (skFoldRounds l.fold).length).take
            (2 ^ (logN - (A + l.fold)) + l.fold)).mapM (fun p : EvP ↦ p.1))
          fun folded ↦ by rw [decLevelsP.c0.lam0.lam0.price_eq]; kit_omega [dec_atoms]
        rw [decLevelsP.c0.lam0.price_eq]
        simp only [loop_eq] at *
        kit_omega [dec_atoms]
    rw [decLevelsP.c0.price_eq]
    simp only [loop_eq] at *
    kit_omega [dec_atoms]
  | index, A, l :: n :: rest, h, hs, hI, hlen, hA, hr => by
    have hl := hs l List.mem_cons_self
    have hn := hs n (by simp)
    simp only [List.length_cons] at hI
    have := op_le_word (o := .add) (a := index) (b := 1) (by omega) (by omega)
    have ih := decLevelsP_le hN (index + 1) (A + l.fold) (n :: rest)
      ((((h.drop (skFoldRounds l.fold).length).drop
        (skMidTail logN index (A + l.fold) l n).length).take
        (skLevels logN (index + 1) (A + l.fold) (n :: rest)).length)) hs.tail
      (by simp only [List.length_cons]; omega) (by simp at hlen ⊢; omega)
      (by simp only [List.map_cons, List.sum_cons] at hA ⊢; omega)
      (by simp only [List.map_cons, List.sum_cons] at hr ⊢; omega)
    have hsl := skLevels_le hN (index + 1) (A + l.fold) (n :: rest) hs.tail
      (by simp only [List.length_cons]; omega)
      (by simp only [List.map_cons, List.sum_cons] at hA ⊢; omega)
      (by simp only [List.map_cons, List.sum_cons] at hr ⊢; omega)
    have hsll := skLevels_length hN (index + 1) (A + l.fold) (n :: rest) hs.tail
      (by simp only [List.map_cons, List.sum_cons] at hr ⊢; omega)
    simp only [List.length_cons] at hlen ih hsl hsll
    simp only [List.map_cons, List.sum_cons] at hA hr
    have := skFoldRounds_le l.fold (by omega)
    have hfl := skFoldRounds_length l.fold
    have := (length_le (skFoldRounds l.fold) (by omega)).trans
      (loop_mono (n' := 56) (by omega) le_rfl)
    have := (take_le (skFoldRounds l.fold).length h (by omega)).trans
      (loop_mono (n' := 56) (by omega) le_rfl)
    have := (drop_le (skFoldRounds l.fold).length h (by omega)).trans
      (loop_mono (n' := 56) (by omega) le_rfl)
    have := decRoundsP_le l.fold (h.take (skFoldRounds l.fold).length) hl.1
    have := op_le_word (o := .add) (a := A) (b := l.fold) (by omega) (by omega)
    have := skMidTail_le (logN := logN) (index := index) (A := A + l.fold) (level := l)
      (next := n) hN (by omega) hl.1 hn.1 hl.2.1 hn.2.1 hl.2.2
    have hml := skMidTail_length (index := index) (A := A + l.fold) (next := n) hN hl.1 hl.2.2
    have := (length_le (skMidTail logN index (A + l.fold) l n) (by omega)).trans
      (loop_mono (n' := 340) hml le_rfl)
    have := (take_le (skMidTail logN index (A + l.fold) l n).length
      (h.drop (skFoldRounds l.fold).length) (by omega)).trans (loop_mono (n' := 340) hml le_rfl)
    have := (drop_le (skMidTail logN index (A + l.fold) l n).length
      (h.drop (skFoldRounds l.fold).length) (by omega)).trans (loop_mono (n' := 340) hml le_rfl)
    have := decHighP_le hl.1 ((h.drop (skFoldRounds l.fold).length).take
      (skMidTail logN index (A + l.fold) l n).length)
    have hL : (skLevels logN (index + 1) (A + l.fold) (n :: rest)).length ≤ 2000 := by omega
    have := (length_le (skLevels logN (index + 1) (A + l.fold) (n :: rest)) (by omega)).trans
      (loop_mono (n' := 2000) hL le_rfl)
    have := (take_le (skLevels logN (index + 1) (A + l.fold) (n :: rest)).length
      ((h.drop (skFoldRounds l.fold).length).drop (skMidTail logN index (A + l.fold) l n).length)
      (by omega)).trans (loop_mono (n' := 2000) hL le_rfl)
    rw [decLevelsP.c0.price_eq]
    simp only [List.length_cons, show rest.length + 1 < rest.length + 1 + 1 by omega,
      ↓reduceIte, loop_eq] at *
    generalize decRoundsP l.fold (h.take (skFoldRounds l.fold).length) = r at *
    cases r with
    | none => simp only []; kit_omega [dec_atoms]
    | some rounds =>
      simp only []
      generalize decHighP l.fold ((h.drop (skFoldRounds l.fold).length).take
        (skMidTail logN index (A + l.fold) l n).length) = hi at *
      cases hi with
      | none => simp only []; kit_omega [dec_atoms]
      | some high =>
        have := optionMap_le (fun tr ↦ Pcs.Whir.Sound.WhirTrace.mid rounds high tr)
          (fun tr ↦ decLevelsP.c0.lam1.price high rounds tr + capture 2) (c := 200)
          (decLevelsP logN (index + 1) (A + l.fold) (n :: rest)
            (((h.drop (skFoldRounds l.fold).length).drop
              (skMidTail logN index (A + l.fold) l n).length).take
              (skLevels logN (index + 1) (A + l.fold) (n :: rest)).length))
          fun tr ↦ by rw [decLevelsP.c0.lam1.price_eq]; kit_omega [dec_atoms]
        simp only []
        kit_omega [dec_atoms]

/-- The cut opening's trace, at an admissible stack and rate. -/
theorem decWhirCutP_le {μ ρ : ℕ} (hadm : Whir.Admissible μ ρ) (h : List EvP) :
    decWhirCutP.c0.price μ ρ h ≤ 70000000 := by
  obtain ⟨-, -, cfg, hcfg, hlen, -, hsm, hsum, hres⟩ := ladder_facts hadm
  have hμ : μ ≤ 30 := hadm.2.1
  have := ladder_le hadm
  have := decLevelsP_le (logN := μ) (by omega) 0 0 cfg h hsm (by omega) hlen (by omega) (by omega)
  rw [decWhirCutP.c0.price_eq, hcfg, Option.bind.c0.price_eq]
  simp only []
  rw [decWhirCutP.c0.lam0.price_eq]
  kit_omega [dec_atoms]

/-- **The body's decoder**, on an admitted shape: within `2^28.7`, whatever the history. -/
theorem decBodyL_price_le {lay : LayoutLite} {ρ : ℕ} (hok : LayOK lay ρ) (h : List EvP) :
    LeanVM.Ram.Extractor.decBodyLC.price lay ρ h ≤ 420000000 := by
  have := skBodyHeadL_price_le hok
  have hl := skBodyHeadL_length_le hok
  have := (length_le (skBodyHeadL lay ρ) (by omega)).trans (loop_mono (n' := 2 ^ 15) hl le_rfl)
  have := (drop_le (skBodyHeadL lay ρ).length h (by omega)).trans
    (loop_mono (n' := 2 ^ 15) hl le_rfl)
  have := decWhirCutP_le hok.adm (h.drop (skBodyHeadL lay ρ).length)
  rw [LeanVM.Ram.Extractor.decBodyLC.price_eq]
  simp only [loop_eq] at *
  kit_omega [dec_atoms]

end Body

/-! ## The layout -/

section Layout

open _root_.LeanVM.Protocol.Verifier Cost.Ram.Auto.LeanVM.Protocol.Verifier _root_.Iop
  Cost.Ram.Auto.Iop
open LeanVM.Extraction.Fast (keccakSlot_lt columnKappas_facts)
open Common (bitLength log2Ceil)

/-- A column's `q_keccak` slot. -/
theorem keccakSlot_price_le {c : ℕ} (hc : c < 2 ^ 64) : keccakSlot.c0.price c ≤ 80000 := by
  have hg := (getD_le globalColumnBases (i := opKeccak) (by decide) 0).trans
    (nth_mono (i' := 5) (by decide))
  have hb : globalColumnBases.getD opKeccak 0 = 66 := by decide
  have := op_le_word (o := .lessThan) (a := c) (b := globalColumnBases.getD opKeccak 0) hc
    (by rw [hb]; decide)
  have := op_le_word (o := .truncatedSubtract) (a := c) (b := globalColumnBases.getD opKeccak 0)
    hc (by rw [hb]; decide)
  have := op_le_word (o := .lessThan) (a := c - globalColumnBases.getD opKeccak 0) (b := 16)
    (by omega) (by decide)
  have := op_le_word (o := .add) (a := 16) (b := 25) (by decide) (by decide)
  have := op_le_word (o := .lessThan) (a := c - globalColumnBases.getD opKeccak 0) (b := 16 + 25)
    (by omega) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := c - globalColumnBases.getD opKeccak 0)
    (b := 16) (by omega) (by decide)
  have hf := findIdxOptGo_le (fun x ↦ x == c - globalColumnBases.getD opKeccak 0)
    (fun x ↦ keccakSlot.c0.lam1.price c x + capture 1) (c := 3500)
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] 0 (by decide) fun x hx ↦ by
      have := op_le_word (o := .equal) (a := x) (b := c - globalColumnBases.getD opKeccak 0)
        (by simp at hx; omega) (by omega)
      rw [keccakSlot.c0.lam1.price_eq]
      simp only [nth_eq, show step = 439 from rfl, show stop = 249 from rfl] at hg
      kit_omega [dec_atoms]
  have hm : Option.map.c0.price (fun x ↦ 50 + x) (fun x ↦ keccakSlot.c0.lam0.price x + capture 0)
      (List.idxOf? (c - globalColumnBases.getD opKeccak 0)
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]) ≤ 300 := by
    rcases ho : List.idxOf? (c - globalColumnBases.getD opKeccak 0)
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] with _ | x
    · rw [Option.map.c0.price_eq]; simp only []; kit_omega [dec_atoms]
    · obtain ⟨hx, -⟩ := List.idxOf?_eq_some_iff.mp ho
      have := op_le_word (o := .add) (a := 50) (b := x) (by decide) (by simp at hx; omega)
      rw [Option.map.c0.price_eq]; simp only []
      rw [keccakSlot.c0.lam0.price_eq]; kit_omega [dec_atoms]
  have : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].length = 14 := rfl
  rw [keccakSlot.c0.price_eq]
  simp only [nth_eq, loop_eq, show step = 439 from rfl, show stop = 249 from rfl] at *
  split
  · split
    · split <;> kit_omega [dec_atoms]
    · split <;> kit_omega [dec_atoms]
  · kit_omega [dec_atoms]

theorem virtCols_facts :
    keccakVirtualColumns.length = 56 ∧ ∀ c ∈ keccakVirtualColumns, c < 2 ^ 64 := by
  rw [LeanVM.Ram.Extractor.keccakVirtualColumnsLit]
  decide

/-- The `KECCAK` table's `56` virtual columns, built, and a column looked up among them. -/
theorem virtCols_le {c : ℕ} (hc : c < 2 ^ 64) :
    List.range.loop.c0.price 56 [] + List.map.c0.price (fun x ↦ 107 + x)
      (fun x ↦ placementsOf.c0.lam0.lam0.price x + capture 0) (List.range 56) +
      List.elem.c0.price c keccakVirtualColumns ≤ 3 * loop 56 0 := by
  have := rangeLoop_le 56 [] (by decide)
  have := map_le (fun x ↦ 107 + x) (fun x ↦ placementsOf.c0.lam0.lam0.price x + capture 0)
    (c := 0) (List.range 56) fun x hx ↦ by
      have := op_le_word (o := .add) (a := 107) (b := x) (by decide)
        (by simp at hx; omega)
      rw [placementsOf.c0.lam0.lam0.price_eq]; kit_omega [dec_atoms]
  have := elem_le hc keccakVirtualColumns virtCols_facts.2
  rw [List.length_range] at *
  rw [virtCols_facts.1] at *
  omega

/-- A column's placement test. -/
theorem placementTest_le {c : ℕ} (hc : c < 2 ^ 64) : placementsOf.c0.lam0.price c ≤ 230000 := by
  have := keccakSlot_price_le hc
  have := virtCols_le hc
  rw [placementsOf.c0.lam0.price_eq]
  simp only [loop_eq] at *
  rcases keccakSlot c with _ | v <;> simp only [Option.isNone_none, Option.isNone_some,
    ↓reduceIte, Bool.false_eq_true] <;> kit_omega [dec_atoms]

theorem placed_le_total (size : ℕ → ℕ) : ∀ (order : List ℕ) (acc : List ℕ × ℕ),
    (∀ x ∈ acc.1, x ≤ acc.2) →
    ∀ x ∈ (order.foldl (fun (a : List ℕ × ℕ) i ↦ (a.1.set i a.2, a.2 + 2 ^ size i)) acc).1,
      x ≤ (order.foldl (fun (a : List ℕ × ℕ) i ↦ (a.1.set i a.2, a.2 + 2 ^ size i)) acc).2
  | [], _, h => h
  | i :: l, acc, h => placed_le_total size l _ fun x hx ↦ by
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact Nat.le_add_right_of_le (h x hx)
      · exact Nat.le_add_right _ _

/-- `stackOffsets`' offsets are below the total. -/
theorem stackOffsets_fst_le (sizes : List ℕ) :
    ∀ x ∈ (stackOffsets sizes).1, x ≤ (sizes.map (2 ^ ·)).sum := by
  intro x hx
  unfold stackOffsets at hx
  dsimp only at hx
  have := placed_le_total (fun i ↦ sizes.getD i 0) _ (List.replicate sizes.length 0, 0)
    (fun x hx ↦ by simp [List.mem_replicate] at hx; omega) x hx
  rw [Protocol.Verifier.placed_snd] at this
  rw [((List.mergeSort_perm _ _).map _).sum_eq] at this
  have e : ((List.range sizes.length).map fun i ↦ 2 ^ sizes.getD i 0) = sizes.map (2 ^ ·) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp at h1
    simp [List.getD_eq_getElem?_getD, h1]
  rw [e] at this
  simpa using this

/-- A column's placement, among at most `99` stacked columns at offsets below `2^47`. -/
theorem placementLam2_le {fst cap0 : List ℕ} (x : ℕ × ℕ) (hκ : x.1 ≤ 40) (hc : x.2 < 2 ^ 64)
    (hcap : cap0.length ≤ 99) (hcm : ∀ y ∈ cap0, y < 2 ^ 64) (hfst : ∀ o ∈ fst, o ≤ 2 ^ 47) :
    placementsOf.c0.lam2.price fst cap0 x ≤ 300000 := by
  obtain ⟨κ, col⟩ := x
  simp only at hκ hc
  have := keccakSlot_price_le hc
  have := virtCols_le hc
  have hf₁ := (findIdxGo_le (fun x ↦ x == col)
    (fun x ↦ placementsOf.c0.lam2.lam0.price col x + capture 1) (c := 0) cap0 0 (by omega)
    fun y hy ↦ by
      have := op_le_word (o := .equal) (a := y) (b := col) (hcm y hy) hc
      rw [placementsOf.c0.lam2.lam0.price_eq]; kit_omega [dec_atoms]).trans
    (loop_mono (n' := 99) hcap le_rfl)
  have hf₂ := (findIdxGo_le (fun x ↦ x == qkeccak)
    (fun x ↦ placementsOf.c0.lam2.lam1.price x + capture 0) (c := 0) cap0 0 (by omega)
    fun y hy ↦ by
      have := op_le_word (o := .equal) (a := y) (b := qkeccak) (hcm y hy) (by decide)
      rw [placementsOf.c0.lam2.lam1.price_eq]; kit_omega [dec_atoms]).trans
    (loop_mono (n' := 99) hcap le_rfl)
  have hi₁ : cap0.idxOf col ≤ cap0.length := List.idxOf_le_length
  have hi₂ : cap0.idxOf qkeccak ≤ cap0.length := List.idxOf_le_length
  have hg₁ := (getD_le fst (i := cap0.idxOf col) (by omega) 0).trans
    (nth_mono (i' := 99) (hi₁.trans hcap))
  have hg₂ := (getD_le fst (i := cap0.idxOf qkeccak) (by omega) 0).trans
    (nth_mono (i' := 99) (hi₂.trans hcap))
  have hfv := getD_le_of_le hfst (cap0.idxOf qkeccak)
  have h2 : 2 ^ κ ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) hκ
  have := op_shl_one_le_word (k := κ) (by omega)
  rw [placementsOf.c0.lam2.price_eq]
  simp only [loop_eq, nth_eq, show step = 439 from rfl, show stop = 249 from rfl] at *
  rcases hs : keccakSlot col with _ | v
  · simp only []
    split <;> kit_omega [dec_atoms]
  · have hv := keccakSlot_lt hs
    have := op_le_word (o := .multiply) (a := v) (b := 2 ^ κ) (by omega) (by omega)
    have := Nat.mul_le_mul (le_of_lt hv) h2
    have := op_le_word (o := .add) (a := fst.getD (cap0.idxOf qkeccak) 0) (b := v * 2 ^ κ)
      (by omega) (by omega)
    simp only []
    kit_omega [dec_atoms]

/-- The stacked columns: `99` of the `194`. -/
theorem blockCols_length :
    ((List.range 194).filter fun c ↦
      decide ((keccakSlot c).isNone = true ∧ c ∉ keccakVirtualColumns)).length = 99 := by
  decide +kernel

/-- The committed lanes of a stack below `2^60` words. -/
theorem committedLanes_le {placed stackLog : ℕ} (hp : placed < 2 ^ 62) (hs : stackLog ≤ 60) :
    committedLanes.c0.price placed stackLog ≤ 400 := by
  have h2 : 2 ^ (stackLog - _root_.Pcs.Parameters.Whir.initialFold) ≤ 2 ^ 60 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have := op_le_word (o := .truncatedSubtract) (a := stackLog) (b := _root_.Pcs.Parameters.Whir.initialFold) (by omega)
    (by decide)
  have := op_shl_one_le_word (k := stackLog - _root_.Pcs.Parameters.Whir.initialFold) (by omega)
  have := op_le_word (o := .add) (a := placed) (b := 2 ^ (stackLog - _root_.Pcs.Parameters.Whir.initialFold)) (by omega)
    (by omega)
  have := op_le_word (o := .truncatedSubtract)
    (a := placed + 2 ^ (stackLog - _root_.Pcs.Parameters.Whir.initialFold)) (b := 1) (by omega) (by decide)
  have := op_le_word (o := .divide) (a := placed + 2 ^ (stackLog - _root_.Pcs.Parameters.Whir.initialFold) - 1)
    (b := 2 ^ (stackLog - _root_.Pcs.Parameters.Whir.initialFold)) (by omega) (by omega)
  rw [committedLanes.c0.price_eq]
  kit_omega [dec_atoms]

/-- **The placements** of `194` columns of at most `2^40` rows: within `2^28.8`. -/
theorem placementsOf_le {kappas : List ℕ} (hl : kappas.length = 194)
    (hk : ∀ k ∈ kappas, k ≤ 40) : placementsOf.c0.price kappas ≤ 436000000 := by
  have hlen := length_le kappas (by omega)
  have hrange := rangeLoop_le kappas.length [] (by omega)
  have hfil := filter_le (fun c ↦ decide ((keccakSlot c).isNone = true ∧ c ∉ keccakVirtualColumns))
    (fun c ↦ placementsOf.c0.lam0.price c + capture 0) (c := 230000)
    (List.range kappas.length) fun c hc ↦ by
      have := placementTest_le (c := c) (by simp at hc; omega)
      kit_omega [dec_atoms]
  rw [List.length_range] at hfil
  have hbl : (List.filter (fun c ↦ decide ((keccakSlot c).isNone = true ∧
      c ∉ keccakVirtualColumns)) (List.range kappas.length)).length = 99 := by
    rw [hl]; exact blockCols_length
  have hbm : ∀ c ∈ List.filter (fun c ↦ decide ((keccakSlot c).isNone = true ∧
      c ∉ keccakVirtualColumns)) (List.range kappas.length), c < 194 := fun c hc ↦ by
    have := (List.mem_filter.mp hc).1; simp at this; omega
  have hmap := map_le (fun x ↦ kappas.getD x 0)
    (fun x ↦ placementsOf.c0.lam1.price kappas x + capture 1) (c := 100000)
    (List.filter (fun c ↦ decide ((keccakSlot c).isNone = true ∧ c ∉ keccakVirtualColumns))
      (List.range kappas.length)) fun x hx ↦ by
      have := (getD_le kappas (i := x) (by have := hbm x hx; omega) 0).trans
        (nth_mono (i' := 194) (hbm x hx).le)
      rw [placementsOf.c0.lam1.price_eq]
      simp only [nth_eq, show step = 439 from rfl, show stop = 249 from rfl] at this
      kit_omega [dec_atoms]
  rw [hbl] at hmap
  have hpow := map_le (fun c ↦ 2 ^ kappas.getD c 0)
    (fun c ↦ placementsOf.c0.lam3.price kappas c + capture 1) (c := 100100)
    (List.filter (fun c ↦ decide ((keccakSlot c).isNone = true ∧ c ∉ keccakVirtualColumns))
      (List.range kappas.length)) fun x hx ↦ by
      have hg := (getD_le kappas (i := x) (by have := hbm x hx; omega) 0).trans
        (nth_mono (i' := 194) (hbm x hx).le)
      have := op_shl_one_le_word (k := kappas.getD x 0) (by have := getD_le_of_le hk x; omega)
      rw [placementsOf.c0.lam3.price_eq]
      simp only [nth_eq, show step = 439 from rfl, show stop = 249 from rfl] at hg
      kit_omega [dec_atoms]
  rw [hbl] at hpow
  have hsz : ∀ s ∈ (List.filter (fun c ↦ decide ((keccakSlot c).isNone = true ∧
      c ∉ keccakVirtualColumns)) (List.range kappas.length)).map (kappas.getD · 0), s ≤ 40 := by
    intro s hs
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs
    exact getD_le_of_le hk c
  have hso := stackOffsets_le (by rw [List.length_map, hbl]; omega) hsz
  rw [List.length_map, hbl] at hso
  have hfst := stackOffsets_fst_le ((List.filter (fun c ↦ decide ((keccakSlot c).isNone = true ∧
      c ∉ keccakVirtualColumns)) (List.range kappas.length)).map (kappas.getD · 0))
  have htot := sum_pow_le hsz
  rw [List.length_map, hbl] at htot
  have hzip := zipIdx_le kappas 0 (by omega)
  -- the committed lanes: the blocks' sizes summed, below `2^47`
  have htot' := htot
  simp only [List.map_map, Function.comp_def] at htot'
  have hsum := sumNat_price_le _ (htot'.trans_lt (by norm_num))
  rw [List.length_map, hbl] at hsum
  have hsnd : (stackOffsets ((List.filter (fun c ↦ decide ((keccakSlot c).isNone = true ∧
      c ∉ keccakVirtualColumns)) (List.range kappas.length)).map (kappas.getD · 0))).2 ≤ 47 := by
    rw [Protocol.Verifier.stackOffsets_snd]
    exact log2Ceil_le_pow (htot.trans (by norm_num))
  have hmin : Pcs.Parameters.Whir.minLogStack = 16 := rfl
  rw [placementsOf.c0.price_eq]
  generalize hS : stackOffsets ((List.filter (fun c ↦ decide ((keccakSlot c).isNone = true ∧
      c ∉ keccakVirtualColumns)) (List.range kappas.length)).map (kappas.getD · 0)) = S at hfst
  obtain ⟨fst, snd⟩ := S
  have hm2 := map_le (β := Option Placement) (fun x ↦ Prod.casesOn x fun fst_1 snd ↦
      Option.casesOn (keccakSlot snd) (if snd ∈ keccakVirtualColumns then none else
        some { variableCount := fst_1, index := (fun c ↦ fst.getD (List.idxOf c (List.filter
          (fun c ↦ decide ((keccakSlot c).isNone = true ∧ c ∉ keccakVirtualColumns))
          (List.range kappas.length))) 0) snd }) fun val ↦
        some { variableCount := fst_1, index := (fun c ↦ fst.getD (List.idxOf c (List.filter
          (fun c ↦ decide ((keccakSlot c).isNone = true ∧ c ∉ keccakVirtualColumns))
          (List.range kappas.length))) 0) qkeccak + val * 2 ^ fst_1 })
    (fun x ↦ placementsOf.c0.lam2.price fst (List.filter (fun c ↦
      decide ((keccakSlot c).isNone = true ∧ c ∉ keccakVirtualColumns))
      (List.range kappas.length)) x + capture 2) (c := 300000) kappas.zipIdx fun x hx ↦ by
    have hm := List.mem_zipIdx' (x := x.1) (i := x.2) hx
    have := placementLam2_le (fst := fst) x (hk x.1 (List.fst_mem_of_mem_zipIdx hx))
      (by omega) (by rw [hbl]) (fun y hy ↦ by have := hbm y hy; omega)
      (fun o ho ↦ (hfst o ho).trans (by omega))
    kit_omega [dec_atoms]
  rw [List.length_zipIdx, hl] at hm2
  have := op_lt_le_word (a := snd) (b := Pcs.Parameters.Whir.minLogStack) (by decide)
  rw [hS] at hsnd
  have hlanes := committedLanes_le (placed := ((List.filter (fun c ↦
      decide ((keccakSlot c).isNone = true ∧ c ∉ keccakVirtualColumns))
      (List.range kappas.length)).map fun c ↦ 2 ^ kappas.getD c 0).sum)
    (stackLog := max Pcs.Parameters.Whir.minLogStack snd)
    (htot'.trans_lt (by norm_num)) (by simp only at hsnd; omega)
  simp only [hl, loop_eq] at *
  split <;> kit_omega [dec_atoms]

/-- `log2Strict v`, `v < 2^64`. -/
theorem log2Strict_le {v : ℕ} (hv : v < 2 ^ 64) : log2Strict.c0.price v ≤ 13000 := by
  have := op_lt_le_word (a := 0) hv
  have := op_le_word (o := .truncatedSubtract) hv (b := 1) (by decide)
  have := op_le_word (o := .bitwiseAnd) hv (b := v - 1) (by omega)
  have := op_eq0_le_word (a := v &&& (v - 1)) (Nat.lt_of_le_of_lt Nat.and_le_left hv)
  have := bitLength_le hv
  have hb : bitLength v < 2 ^ 64 := by
    unfold bitLength
    split
    · omega
    · have := (Nat.log2_lt (by assumption)).mpr hv; omega
  have := op_le_word (o := .truncatedSubtract) hb (b := 1) (by decide)
  rw [log2Strict.c0.price_eq]
  split
  · split <;> kit_omega [dec_atoms]
  · split <;> kit_omega [dec_atoms]

theorem log2Strict_le_self {v k : ℕ} (h : log2Strict v = some k) : k ≤ v := by
  unfold log2Strict at h
  split at h
  · cases h; unfold bitLength; have := Nat.log2_le_self v; split <;> omega
  · cases h

/-- **The layout from the bytecode's length** (`layoutOfLength`): within `2^28.8`. -/
theorem layoutOfLength_le {n lm : ℕ} {rows : List ℕ} (hn : n < 2 ^ 64) (hr : rows.length ≤ 6) :
    LeanVM.Extraction.Fast.layoutOfLength.c0.price n lm rows ≤ 437100000 := by
  have := log2Strict_le hn
  have hall := (all_le (fun x ↦ decide (x ≤ 2 ^ 30))
    (fun x ↦ LeanVM.Extraction.Fast.layoutOfLength.c0.lam0.price x + capture 0) (c := 0) rows
    fun x hx ↦ by
      have := op_shl_one_le_word (k := 30) (by decide)
      have := op_lt_le_word_left (a := 2 ^ 30) (b := x) (by decide)
      rw [LeanVM.Extraction.Fast.layoutOfLength.c0.lam0.price_eq]; kit_omega [dec_atoms]).trans
    (loop_mono (n' := 6) hr le_rfl)
  have hrl := (length_le rows (by omega)).trans (loop_mono (n' := 6) hr le_rfl)
  have hgr := (getD_le rows (i := opKeccak) (by decide) 0).trans (nth_mono (i' := 5) (by decide))
  have := op_lt_le_word (a := lm) (b := 1) (by decide)
  have := op_lt_le_word_left (a := 30) (b := lm) (by decide)
  have := op_le_word (o := .equal) (a := rows.length) (b := tables.length)
    (by omega) (by decide)
  have h17 : ctor 5 = 73 := rfl
  rw [LeanVM.Extraction.Fast.layoutOfLength.c0.price_eq]
  rcases hv : log2Strict n with _ | val
  · simp only [loop_eq] at *; kit_omega [dec_atoms]
  · have hval := log2Strict_le_self hv
    have := op_lt_le_word_left (a := val) (b := busBits) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := val) (b := busBits)
      (by omega) (by decide)
    have := op_lt_le_word_left (a := 30) (b := val - busBits) (by decide)
    simp only []
    by_cases hC : busBits ≤ val ∧ 1 ≤ lm ∧ lm ≤ 30 ∧ (rows.all fun x ↦ decide (x ≤ 2 ^ 30)) = true ∧
        val - busBits ≤ 30 ∧ rows.length = tables.length
    · obtain ⟨h1, h2, hm, hrows, hlb, hrl6⟩ := hC
      have hrb : ∀ r ∈ rows, r ≤ 2 ^ 30 := fun r hr ↦ by
        have := List.all_eq_true.mp hrows r hr; simpa using this
      have hfl : tableLogFloors.c0.price ≤ 300 := by
        rw [tableLogFloors.c0.price_eq]; kit_omega [dec_atoms]
      have hz := (zipWith_le_mem (fun rows floor ↦ max (log2Ceil rows) floor)
        (fun rows floor ↦ LeanVM.Extraction.Fast.layoutOfLength.c0.lam1.price rows floor +
          capture 0) (c := 25000) rows tableLogFloors fun r hr' f ↦ by
          have hr30 := hrb r hr'
          have := op_le_word (o := .truncatedSubtract) (a := r) (b := 1) (by omega) (by decide)
          have := bitLength_le (n := r - 1) (by omega)
          have := op_lt_le_word (a := f) (b := log2Ceil r) (by have := log2Ceil_le_pow hr30; omega)
          rw [LeanVM.Extraction.Fast.layoutOfLength.c0.lam1.price_eq]
          split <;> kit_omega [dec_atoms]).trans (loop_mono (n' := 6) hr le_rfl)
      have hheights : ∀ x ∈ List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows
          tableLogFloors, x ≤ 30 := by
        intro x hx
        rw [← List.map_uncurry_zip_eq_zipWith, List.mem_map] at hx
        obtain ⟨⟨r, f⟩, hrf, rfl⟩ := hx
        exact max_le (log2Ceil_le_pow (hrb r (List.of_mem_zip hrf).1))
          ((show ∀ f ∈ tableLogFloors, f ≤ 30 by decide) f (List.of_mem_zip hrf).2)
      have hg := getD_le_of_le hheights opKeccak
      have := (getD_le (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows
        tableLogFloors) (i := opKeccak) (by decide) 0).trans (nth_mono (i' := 5) (by decide))
      have := op_le_word (o := .divide) (a := 24) (b := keccakDepth) (by decide) (by decide)
      have := op_le_word (o := .multiply) (a := 25) (b := keccakSegments)
        (by decide) (by decide)
      have := op_le_word (o := .truncatedSubtract) (a := 25 * keccakSegments) (b := 1)
        (by decide) (by decide)
      have := bitLength_le (n := 25 * keccakSegments - 1) (by decide)
      have := op_le_word (o := .add) (a := (List.zipWith (fun rows floor ↦ max (log2Ceil rows)
        floor) rows tableLogFloors).getD opKeccak 0) (b := qkeccakSlotBits) (by omega) (by decide)
      have := op_le_word (o := .equal) (a := tables.length) (b := tables.length) (by decide)
        (by decide)
      have hmap := map_le (fun p : ℕ × ℕ ↦ List.replicate p.1 ((List.zipWith (fun rows floor ↦
          max (log2Ceil rows) floor) rows tableLogFloors).getD p.2 0))
        (fun p ↦ LeanVM.Extraction.Fast.layoutOfLength.c0.lam2.price (List.zipWith
          (fun rows floor ↦ max (log2Ceil rows) floor) rows tableLogFloors) p + capture 1)
        (c := 80000) [(13, 0), (13, 1), (7, 2), (14, 3), (14, 4), (128, 5)] fun p hp ↦ by
          have hp' : p.1 ≤ 128 ∧ p.2 ≤ 5 := by
            simp at hp; rcases hp with h | h | h | h | h | h <;> simp [h]
          have := (getD_le (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows
            tableLogFloors) (i := p.2) (by omega) 0).trans (nth_mono (i' := 5) hp'.2)
          have := replicate_le_closed
            ((List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows
              tableLogFloors).getD p.2 0) (n := p.1) (by omega)
          rw [LeanVM.Extraction.Fast.layoutOfLength.c0.lam2.price_eq]
          simp only [nth_eq, show step = 439 from rfl, show stop = 249 from rfl] at *
          kit_omega [dec_atoms]
      have hflat := flatten_le ([(13, 0), (13, 1), (7, 2), (14, 3), (14, 4), (128, 5)].map
        fun p : ℕ × ℕ ↦ List.replicate p.1 ((List.zipWith (fun rows floor ↦
          max (log2Ceil rows) floor) rows tableLogFloors).getD p.2 0))
      have hfl6 : ([(13, 0), (13, 1), (7, 2), (14, 3), (14, 4), (128, 5)].map
        fun p : ℕ × ℕ ↦ List.replicate p.1 ((List.zipWith (fun rows floor ↦
          max (log2Ceil rows) floor) rows tableLogFloors).getD p.2 0)).flatten.length = 189 := by
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.length_append, List.length_replicate, List.length_nil]
      rw [hfl6] at hflat
      obtain ⟨hk1, hk2⟩ := columnKappas_facts (lm := lm) (lb := val - busBits) hm hlb hheights
      have hpl := placementsOf_le hk1 hk2
      simp only [h1, h2, hm, hrows, hlb, hrl6, ↓reduceIte, and_self]
      simp only [Closed.append_eq, List.length_cons, List.length_nil, List.length_map, loop_eq,
        nth_eq, show step = 439 from rfl, show stop = 249 from rfl] at *
      kit_omega [dec_atoms, show ctor 6 = 85 from rfl, show ctor 7 = 97 from rfl]
    · simp only [hC, ↓reduceIte]
      simp only [loop_eq] at *
      repeat' split
      all_goals kit_omega [dec_atoms]

theorem kToNat_lt (a : Common.Parameters.K) : kToNat a < 2 ^ 64 := a.lane.toNat_lt

/-- **The announced sizes' check from the bytecode's length** (`sizesOfN`), at most `9` announced
values. -/
theorem sizesOfN_le {n : ℕ} {ann : List Common.Parameters.E} (hn : n < 2 ^ 64)
    (ha : ann.length ≤ 9) : LeanVM.Extraction.AgreementSet.sizesOfN.c0.price n ann ≤ 438100000 := by
  have hall := (all_le (fun value : Common.Parameters.E ↦ decide (value.limb 1 = 0))
    (fun value ↦ LeanVM.Extraction.AgreementSet.sizesOfN.c0.lam0.price value + capture 0) (c := 0) ann
    fun v _ ↦ by rw [LeanVM.Extraction.AgreementSet.sizesOfN.c0.lam0.price_eq]; kit_omega [dec_atoms]).trans
    (loop_mono (n' := 9) ha le_rfl)
  have := drop_le 1 ann (by decide)
  have := take_le tables.length (ann.drop 1) (by decide)
  have hmap := (map_le (fun value : Common.Parameters.E ↦ kToNat (value.limb 0))
    (fun value ↦ LeanVM.Extraction.AgreementSet.sizesOfN.c0.lam1.price value + capture 0) (c := 0)
    ((ann.drop 1).take tables.length) fun v _ ↦ by
      rw [LeanVM.Extraction.AgreementSet.sizesOfN.c0.lam1.price_eq]; kit_omega [dec_atoms]).trans
    (loop_mono (n' := 6) (by simp [show tables.length = 6 from rfl]) le_rfl)
  have := (reverseAux_le ann []).trans (loop_mono (n' := 9) ha le_rfl)
  have hv := kToNat_lt ((ann.getLastD 0).limb 0)
  have := op_le_word (o := .lessThan) hv (b := 1) (by decide)
  have := op_le_word (o := .lessThan) (a := 4) (by decide) hv
  have := layoutOfLength_le (lm := kToNat ((ann.headD 0).limb 0))
    (rows := ((ann.drop 1).take tables.length).map fun value ↦ kToNat (value.limb 0)) hn
    (by simp [show tables.length = 6 from rfl])
  have hb := optionBind_le (LeanVM.Extraction.Fast.layoutOfLength n
      (kToNat ((ann.headD 0).limb 0))
      (((ann.drop 1).take tables.length).map fun value ↦ kToNat (value.limb 0)))
    (fun layout ↦ if Pcs.Parameters.Whir.minLogStack ≤ layout.stackLog ∧
        layout.stackLog ≤ Pcs.Parameters.Whir.maxLogStack then
      some (layout, kToNat ((ann.getLastD 0).limb 0)) else none)
    (fun layout ↦ LeanVM.Extraction.AgreementSet.sizesOfN.c0.lam2.price (kToNat ((ann.getLastD 0).limb 0))
      layout + capture 1) (c := 1000) fun layout ↦ by
      have := op_lt_le_word (a := layout.stackLog) (b := Pcs.Parameters.Whir.minLogStack)
        (by decide)
      have := op_lt_le_word_left (a := Pcs.Parameters.Whir.maxLogStack) (b := layout.stackLog)
        (by decide)
      rw [LeanVM.Extraction.AgreementSet.sizesOfN.c0.lam2.price_eq]
      repeat' split
      all_goals kit_omega [dec_atoms]
  rw [LeanVM.Extraction.AgreementSet.sizesOfN.c0.price_eq]
  have ht : tables.length = 6 := rfl
  simp only [loop_eq, ht] at *
  generalize ann.reverse = rv at *
  rcases ann with _ | ⟨a, l⟩ <;> rcases rv with _ | ⟨b, l'⟩ <;> simp only [] <;>
    (repeat' split) <;> kit_omega [dec_atoms]


theorem mapM_fst_length : ∀ {l : List LeanVM.Protocol.EndToEnd.Sound.EvP}
    {a : List Common.Parameters.E}, l.mapM (fun p ↦ p.1) = some a → a.length = l.length
  | [], a, h => by simp at h; subst h; rfl
  | x :: l, a, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨y, -, ys, hys, rfl⟩ := h
    simp [mapM_fst_length hys]

/-- **The sizes' decoder**: a round per bytecode word and at most `2^28.8`. -/
theorem decSizesL_price_le (bc : List Common.Parameters.K)
    (h : List LeanVM.Protocol.EndToEnd.Sound.EvP) (hbc : bc.length < 2 ^ 64)
    (hh : h.length ≤ 2 + tables.length) :
    LeanVM.Ram.Extractor.decSizesLC.price bc h ≤ 439 * bc.length + 439100000 := by
  have ht : 2 + tables.length = 8 := rfl
  have := readScalars_le h (k := 9) (by omega)
  rw [LeanVM.Ram.Extractor.decSizesLC.price_eq]
  rcases hm : h.mapM (fun p ↦ p.1) with _ | ann
  · rw [Option.bind.c0.price_eq]; simp only [hm, loop_eq] at *; kit_omega [dec_atoms]
  · have := length_le bc hbc
    have := sizesOfN_le (ann := ann) hbc (by rw [mapM_fst_length hm]; omega)
    rw [Option.bind.c0.price_eq]
    simp only [hm]
    rw [LeanVM.Ram.Extractor.decSizesLC.lam0.price_eq]
    simp only [loop_eq] at *
    kit_omega [dec_atoms]

end Layout

/-! ## On the sizes' check's output -/

section Decoded

variable {bc : List Common.Parameters.K} {h : List LeanVM.Protocol.EndToEnd.Sound.EvP}
  {lay : LeanVM.Extraction.Fast.LayoutLite} {ρ : ℕ}

theorem skBodyL_price_le_of (hd : LeanVM.Extraction.AgreementSet.decSizesL bc h = some (lay, ρ)) :
    LeanVM.Ram.Extractor.skBodyLC.price lay ρ ≤ 321000000 :=
  skBodyL_price_le (layOK_of_decSizesL hd)

theorem decBodyL_price_le_of (hd : LeanVM.Extraction.AgreementSet.decSizesL bc h = some (lay, ρ))
    (h' : List LeanVM.Protocol.EndToEnd.Sound.EvP) :
    LeanVM.Ram.Extractor.decBodyLC.price lay ρ h' ≤ 420000000 :=
  decBodyL_price_le (layOK_of_decSizesL hd) h'

theorem skBodyL_length_le_of (hd : LeanVM.Extraction.AgreementSet.decSizesL bc h = some (lay, ρ)) :
    (LeanVM.Extraction.AgreementSet.skBodyL lay ρ).length ≤ 2 ^ 15 :=
  skBodyL_length_le (layOK_of_decSizesL hd)

theorem commitShapes_skBodyL_le_of (hd : LeanVM.Extraction.AgreementSet.decSizesL bc h = some (lay, ρ)) :
    (commitShapes (LeanVM.Extraction.AgreementSet.skBodyL lay ρ)).length ≤ 64 :=
  commitShapes_skBodyL_le (layOK_of_decSizesL hd)

end Decoded

end

end LeanVM.Ram.Price.Ext
