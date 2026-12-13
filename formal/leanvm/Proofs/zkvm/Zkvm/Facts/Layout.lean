/-
  Zkvm.Facts.Layout

  The verifier's stack, on the specification's side: every column's log-size over the tables'
  heights, the stacked columns, and the stack's log-size.
-/

module

public import Spec.Zkvm.Verifier.Layout
import Iop.ToMathlib.List
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring

/-!
# The stack's layout

* `stackOffsets_snd`: `stackOffsets`' log-size is `log2Ceil` of its blocks' total, whatever their
  order (the merge sort permutes the blocks); `le_two_pow_log2Ceil`.
* `columnKappas_eq`: the `194` columns' log-sizes over the heights `[h₀, …, h₅]`: the memory's
  three, the bytecode's, `q_keccak`'s (`h₅ + 6`), then each table's columns (`tables_shape`).
* `blockCols_194`: the stacked columns, all but `KECCAK`'s input lanes, its columns with a
  `q_keccak` slot and its virtual columns: global columns `0 … 65`, `80`, `81` and `163 … 193`.
* **`stackLog_columnKappas`**: the stack's log-size is `log2Ceil` of
  `3·2^ℓ_m + 2^ℓ_b + 2^(h₅+6) + 13·2^h₀ + 13·2^h₁ + 7·2^h₂ + 14·2^h₃ + 14·2^h₄ + 33·2^h₅`
  (`stackSum_columnKappas`), at least `2^16`.
* `committedLanes_le`, `placementsOf_lanes_le`, `buildLayout_stackLanes_le`: the committed lanes
  fit a level-`0` leaf, `2^ℓ_0` words.
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters Pcs.Parameters Iop Common Common.Parameters

public section

/-! ## `stackOffsets` -/

theorem placed_snd (size : ℕ → ℕ) : ∀ (order : List ℕ) (acc : List ℕ × ℕ),
    (order.foldl (fun (a : List ℕ × ℕ) i ↦ (a.1.set i a.2, a.2 + 2 ^ size i)) acc).2 =
      acc.2 + (order.map (2 ^ size ·)).sum
  | [], _ => rfl
  | i :: l, acc => by
    rw [List.foldl_cons, placed_snd size l, List.map_cons, List.sum_cons]
    omega

/-- **`stackOffsets`' log-size** is `log2Ceil` of its blocks' total. -/
theorem stackOffsets_snd (sizes : List ℕ) :
    (stackOffsets sizes).2 = log2Ceil (sizes.map (2 ^ ·)).sum := by
  unfold stackOffsets
  dsimp only
  rw [placed_snd, zero_add, ((List.mergeSort_perm _ _).map _).sum_eq,
    List.map_range_getD sizes 0 (2 ^ ·)]

theorem le_two_pow_log2Ceil (n : ℕ) : n ≤ 2 ^ log2Ceil n := by
  unfold log2Ceil bitLength
  split
  · omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

/-! ## The columns' log-sizes -/

theorem tables_shape :
    tables.map (fun t ↦ (t.width, t.opcode)) =
      [(13, 0), (13, 1), (7, 2), (14, 3), (14, 4), (128, 5)] := by
  decide +kernel

theorem columnKappas_eq (lm lb h0 h1 h2 h3 h4 h5 : ℕ) :
    columnKappas lm lb [h0, h1, h2, h3, h4, h5] = [lm, lm, lm, lb, h5 + 6] ++
      List.replicate 13 h0 ++ List.replicate 13 h1 ++ List.replicate 7 h2 ++
      List.replicate 14 h3 ++ List.replicate 14 h4 ++ List.replicate 128 h5 := by
  have e (hs : List ℕ) : tables.flatMap (fun t ↦ List.replicate t.width (hs.getD t.opcode 0)) =
      (tables.map fun t ↦ (t.width, t.opcode)).flatMap
        fun p ↦ List.replicate p.1 (hs.getD p.2 0) := by
    rw [List.flatMap_map]
  unfold columnKappas
  rw [e, tables_shape, show qkeccakSlotBits = 6 by decide +kernel]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.append_assoc]
  rfl

/-- The stacked columns: all but `KECCAK`'s input lanes and its columns with a `q_keccak` slot,
and its virtual columns (the output and input words). -/
theorem blockCols_194 :
    (List.range 194).filter (fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns) =
      List.range 66 ++ [80, 81] ++ (List.range 31).map (· + 163) := by
  decide +kernel

/-! ## The stack's size -/

/-- Column `c`'s log-size is entry `colSrc[c]` of `[ℓ_m, ℓ_b, h₅ + 6, h₀, …, h₅]`. -/
private def colSrc : List ℕ :=
  [0, 0, 0, 1, 2] ++ List.replicate 13 3 ++ List.replicate 13 4 ++ List.replicate 7 5 ++
    List.replicate 14 6 ++ List.replicate 14 7 ++ List.replicate 128 8

/-- The stacked columns' entries of `colSrc`, `9` (out of range) past it. -/
private theorem stackSrc :
    (List.range 66 ++ [80, 81] ++ (List.range 31).map (· + 163)).map (colSrc.getD · 9) =
      [0, 0, 0, 1, 2] ++ List.replicate 13 3 ++ List.replicate 13 4 ++ List.replicate 7 5 ++
        List.replicate 14 6 ++ List.replicate 14 7 ++ List.replicate 33 8 := by
  decide +kernel

/-- **The stacked columns' total**: the memory's three columns, the bytecode's, `q_keccak`, and
`13`, `13`, `7`, `14`, `14`, `33` columns of the tables. -/
theorem stackSum_columnKappas (lm lb h0 h1 h2 h3 h4 h5 : ℕ) :
    ((((List.range 194).filter fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns).map
        ((columnKappas lm lb [h0, h1, h2, h3, h4, h5]).getD · 0)).map (2 ^ ·)).sum =
      3 * 2 ^ lm + 2 ^ lb + 2 ^ (h5 + 6) + 13 * 2 ^ h0 + 13 * 2 ^ h1 + 7 * 2 ^ h2 +
        14 * 2 ^ h3 + 14 * 2 ^ h4 + 33 * 2 ^ h5 := by
  set val : ℕ → ℕ := ([lm, lb, h5 + 6, h0, h1, h2, h3, h4, h5].getD · 0)
  have hk : columnKappas lm lb [h0, h1, h2, h3, h4, h5] = colSrc.map val := by
    rw [columnKappas_eq]
    simp only [colSrc, List.map_append, List.map_cons, List.map_nil, List.map_replicate]
    rfl
  have hg (c : ℕ) : (colSrc.map val).getD c 0 = val (colSrc.getD c 9) :=
    List.getD_map colSrc 9 val
  have hm (l : List ℕ) :
      l.map (fun c ↦ val (colSrc.getD c 9)) = (l.map (colSrc.getD · 9)).map val := by
    rw [List.map_map]
    rfl
  rw [hk, blockCols_194, List.map_congr_left fun c _ ↦ hg c, hm, stackSrc]
  simp only [val, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
    List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul,
    List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The stack's log-size** over the heights `[h₀, …, h₅]`, at least `2^16`. -/
theorem stackLog_columnKappas (lm lb h0 h1 h2 h3 h4 h5 : ℕ) :
    (placementsOf (columnKappas lm lb [h0, h1, h2, h3, h4, h5])).2.1 =
      max Whir.minLogStack (log2Ceil (3 * 2 ^ lm + 2 ^ lb + 2 ^ (h5 + 6) +
        13 * 2 ^ h0 + 13 * 2 ^ h1 + 7 * 2 ^ h2 + 14 * 2 ^ h3 + 14 * 2 ^ h4 + 33 * 2 ^ h5)) := by
  have hl : (columnKappas lm lb [h0, h1, h2, h3, h4, h5]).length = 194 := by
    rw [columnKappas_eq]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  rw [← stackSum_columnKappas, ← stackOffsets_snd, ← hl]
  rfl

/-! ## The committed lanes -/

/-- **The committed lanes fit a level-`0` leaf**: at most `2^ℓ_0` lanes for words within the
stack. -/
theorem committedLanes_le {placed stackLog : ℕ} (hp : placed ≤ 2 ^ stackLog)
    (hs : Whir.initialFold ≤ stackLog) : committedLanes placed stackLog ≤ 2 ^ Whir.initialFold := by
  unfold committedLanes
  have hd : 0 < 2 ^ (stackLog - Whir.initialFold) := Nat.two_pow_pos _
  have hsplit : 2 ^ stackLog = 2 ^ (stackLog - Whir.initialFold) * 2 ^ Whir.initialFold := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [Nat.div_le_iff_le_mul_add_pred hd]
  omega

/-- **A layout's committed lanes fit a level-`0` leaf.** -/
theorem placementsOf_lanes_le (kappas : List ℕ) :
    (placementsOf kappas).2.2 ≤ 2 ^ Whir.initialFold := by
  unfold placementsOf
  dsimp only
  refine committedLanes_le ?_ ((by decide : Whir.initialFold ≤ Whir.minLogStack).trans
    (le_max_left _ _))
  refine (le_two_pow_log2Ceil _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  rw [stackOffsets_snd, List.map_map]
  exact le_max_right _ _

/-- **The committed lanes of the layout the verifier builds fit a level-`0` leaf.** -/
theorem buildLayout_stackLanes_le {bytecode : List K} {logMemory : ℕ} {tableRows : List ℕ}
    {layout : Layout} (h : buildLayout bytecode logMemory tableRows = some layout) :
    layout.stackLanes ≤ 2 ^ Whir.initialFold := by
  unfold buildLayout at h
  split at h
  · cases h
  · split at h
    · rw [← Option.some.inj h]
      exact placementsOf_lanes_le _
    · cases h

end

end LeanVM.Protocol.Verifier
