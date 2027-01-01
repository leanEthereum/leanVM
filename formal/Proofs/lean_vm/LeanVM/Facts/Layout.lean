/-
  LeanVM.Facts.Layout

  The verifier's stack, on the specification's side: every column's log-size over the tables'
  heights, the stacked columns, and the stack's log-size.
-/

module

public import Spec.Verifier.Layout
import LeanVM.ToMathlib.List
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring
import LeanVM.Facts.LayoutNumbers

/-!
# The stack's layout

* `stackOffsets_snd`: `stackOffsets`' log-size is `log2Ceil` of its blocks' total, whatever their
  order (the merge sort permutes the blocks); `le_two_pow_log2Ceil`.
* `columnKappas_length`: every layout has `nGlobalCols` columns.
* `columnKappas_eq`: the columns' log-sizes over the heights `[h₀, …, h₅]`: the memory's
  four, the bytecode's, `q_keccak`'s (`h₅ + 6`), then each table's columns (`tables_shape`).
* `stackedColumns_eq`: the stacked columns, all but `KECCAK`'s virtual columns: the global
  columns before `keccakBase`, and those from `keccakCommittedAt` on.
* `keccakVirtualColumns_eq`: the virtual columns, by the layout's positions.
* **`stackLog_columnKappas`**: the stack's log-size is `log2Ceil` of
  `4·2^ℓ_m + 2^ℓ_b + 2^(h₅+6) + 15·2^h₀ + 15·2^h₁ + 8·2^h₂ + 13·2^h₃ + 14·2^h₄ + 27·2^h₅`
  (`stackSum_columnKappas`), at least `2^16`.
* `committedLanes_le`, `placementsOf_lanes_le`, `buildLayout_stackLanes_le`: the committed lanes
  fit a level-`0` leaf, `2^ℓ_0` words.
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters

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
      [(15, 0), (15, 1), (8, 2), (13, 3), (14, 4), (lit% nKeccakCols, 5)] := by
  decide +kernel

theorem columnKappas_eq (lm lb h0 h1 h2 h3 h4 h5 : ℕ) :
    columnKappas lm lb [h0, h1, h2, h3, h4, h5] = [lm, lm, lm, lm, lb, h5 + 6] ++
      List.replicate 15 h0 ++ List.replicate 15 h1 ++ List.replicate 8 h2 ++
      List.replicate 13 h3 ++ List.replicate 14 h4 ++ List.replicate (lit% nKeccakCols) h5 := by
  have e (hs : List ℕ) : tables.flatMap (fun t ↦ List.replicate t.width (hs.getD t.opcode 0)) =
      (tables.map fun t ↦ (t.width, t.opcode)).flatMap
        fun p ↦ List.replicate p.1 (hs.getD p.2 0) := by
    rw [List.flatMap_map]
  unfold columnKappas
  rw [e, tables_shape, show qkeccakSlotBits = 6 by decide +kernel]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.append_assoc]
  rfl

/-- Whatever the sizes, there are `nGlobalCols` columns. -/
theorem columnKappas_length (lm lb : ℕ) (hs : List ℕ) :
    (columnKappas lm lb hs).length = lit% nGlobalCols := by
  simp only [columnKappas, List.length_append, List.length_cons, List.length_nil,
    List.length_flatMap, List.length_replicate]
  decide +kernel

/-- The stacked columns: all but `KECCAK`'s virtual columns (the output and input words). -/
theorem stackedColumns_eq :
    (List.range lit% nGlobalCols).filter (fun c ↦ c ∉ keccakVirtualColumns) =
      List.range lit% keccakBase ++ (List.range lit% (nStackedCols - keccakBase)).map (· + lit% keccakCommittedAt) := by
  decide +kernel

/-! ## The `KECCAK` columns off the stack -/

/-- `KECCAK`'s virtual columns (the output words, then the input words) are the global columns from
`keccakOutAt` up to `keccakCommittedAt`. -/
theorem keccakVirtualColumns_eq :
    keccakVirtualColumns = (List.range lit% nVirtualCols).map (lit% keccakOutAt + ·) := by
  decide +kernel

/-! ## The stack's size -/

/-- Column `c`'s log-size is entry `colSrc[c]` of `[ℓ_m, ℓ_b, h₅ + 6, h₀, …, h₅]`. -/
private def colSrc : List ℕ :=
  [0, 0, 0, 0, 1, 2] ++ List.replicate 15 3 ++ List.replicate 15 4 ++ List.replicate 8 5 ++
    List.replicate 13 6 ++ List.replicate 14 7 ++ List.replicate (lit% nKeccakCols) 8

/-- The stacked columns' entries of `colSrc`, `9` (out of range) past it. -/
private theorem stackSrc :
    (List.range lit% keccakBase ++
        (List.range lit% (nStackedCols - keccakBase)).map (· + lit% keccakCommittedAt)).map (colSrc.getD · 9) =
      [0, 0, 0, 0, 1, 2] ++ List.replicate 15 3 ++ List.replicate 15 4 ++ List.replicate 8 5 ++
        List.replicate 13 6 ++ List.replicate 14 7 ++ List.replicate (lit% (nStackedCols - keccakBase)) 8 := by
  decide +kernel

/-- **The stacked columns' total**: the memory's four columns, the bytecode's, `q_keccak`, and
the tables' committed columns. -/
theorem stackSum_columnKappas (lm lb h0 h1 h2 h3 h4 h5 : ℕ) :
    ((((List.range lit% nGlobalCols).filter fun c ↦ c ∉ keccakVirtualColumns).map
        ((columnKappas lm lb [h0, h1, h2, h3, h4, h5]).getD · 0)).map (2 ^ ·)).sum =
      4 * 2 ^ lm + 2 ^ lb + 2 ^ (h5 + 6) + 15 * 2 ^ h0 + 15 * 2 ^ h1 + 8 * 2 ^ h2 +
        13 * 2 ^ h3 + 14 * 2 ^ h4 + lit% (nStackedCols - keccakBase) * 2 ^ h5 := by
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
  rw [hk, stackedColumns_eq, List.map_congr_left fun c _ ↦ hg c, hm, stackSrc]
  simp only [val, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
    List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul,
    List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The stack's log-size** over the heights `[h₀, …, h₅]`, at least `2^16`. -/
theorem stackLog_columnKappas (lm lb h0 h1 h2 h3 h4 h5 : ℕ) :
    (placementsOf (columnKappas lm lb [h0, h1, h2, h3, h4, h5])).2.1 =
      max Whir.minLogStack (log2Ceil (4 * 2 ^ lm + 2 ^ lb + 2 ^ (h5 + 6) +
        15 * 2 ^ h0 + 15 * 2 ^ h1 + 8 * 2 ^ h2 + 13 * 2 ^ h3 + 14 * 2 ^ h4 + 27 * 2 ^ h5)) := by
  rw [← stackSum_columnKappas, ← stackOffsets_snd,
    ← columnKappas_length lm lb [h0, h1, h2, h3, h4, h5]]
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
