module

public import LeanVM.Protocol.Extraction.Fast.RunVec
import LeanVM.ToMathlib.List
import all Statement.Verifier.Layout
import all Statement.Verifier.Multilinear

/-!
# The layout bound

Every block the step cap counts sits in the stack: the memory's three columns, the bytecode's
counters, `q_keccak` (`2^6` times `KECCAK`'s height) and each other table's columns. So the
stack's log-size is `max 16 (log2Ceil (3·2^κ + 2^ℓ + 2^(h₅+6) + Σ_t n_t·2^h_t))`, `n` the
tables' stacked column counts `13, 13, 7, 14, 14, 28` (`stackLog_columnKappas`), and wherever the
verifier admits a layout (`buildLayoutLite`), `stepCapLite ≤ 2^stackLog` (`stepCapLite_le_stack`)
and the memory's and bytecode's log-sizes are below `stackLog` (`logMemory_lt_stackLog`,
`logBytecode_lt_stackLog`): every program-dependent cost folds into the stack's `2^μ`.
-/

namespace LeanVM.Extraction.Fast

open LeanVM.Parameters LeanVM.Protocol.Verifier

public section

private theorem placed_snd (size : ℕ → ℕ) : ∀ (order : List ℕ) (acc : List ℕ × ℕ),
    (order.foldl (fun (a : List ℕ × ℕ) i ↦ (a.1.set i a.2, a.2 + 2 ^ size i)) acc).2 =
      acc.2 + (order.map (2 ^ size ·)).sum
  | [], _ => rfl
  | i :: l, acc => by
    rw [List.foldl_cons, placed_snd size l, List.map_cons, List.sum_cons]
    omega

/-- `stackOffsets`' log-size is `log2Ceil` of its blocks' total. -/
private theorem stackOffsets_snd_eq (sizes : List ℕ) :
    (stackOffsets sizes).2 = log2Ceil (sizes.map (2 ^ ·)).sum := by
  unfold stackOffsets
  dsimp only
  rw [placed_snd, zero_add, ((List.mergeSort_perm _ _).map _).sum_eq,
    List.map_range_getD sizes 0 (2 ^ ·)]

private theorem tables_shape :
    tables.map (fun t ↦ (t.width, t.opcode)) =
      [(13, 0), (13, 1), (7, 2), (14, 3), (14, 4), (92, 5)] := by
  decide +kernel

private theorem columnKappas_eq (lm lb h0 h1 h2 h3 h4 h5 : ℕ) :
    columnKappas lm lb [h0, h1, h2, h3, h4, h5] = [lm, lm, lm, lb, h5 + 6] ++
      List.replicate 13 h0 ++ List.replicate 13 h1 ++ List.replicate 7 h2 ++
      List.replicate 14 h3 ++ List.replicate 14 h4 ++ List.replicate 92 h5 := by
  have e (hs : List ℕ) : tables.flatMap (fun t ↦ List.replicate t.width (hs.getD t.opcode 0)) =
      (tables.map fun t ↦ (t.width, t.opcode)).flatMap
        fun p ↦ List.replicate p.1 (hs.getD p.2 0) := by
    rw [List.flatMap_map]
  unfold columnKappas
  dsimp only
  rw [e, tables_shape, show qkeccakSlotBits = 6 by decide +kernel]
  rfl

private theorem placementsOf_snd (kappas : List ℕ) :
    (placementsOf kappas).2 = max Whir.minLogStack (stackOffsets
      (((List.range kappas.length).filter fun c ↦ (keccakSlot c).isNone ∧
        c ∉ keccakOutputColumns).map (kappas.getD · 0))).2 :=
  rfl

/-- The stacked columns: all but `KECCAK`'s value lanes and its columns with a `q_keccak`
slot. -/
private theorem blockCols_eq :
    (List.range 158).filter (fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakOutputColumns) =
      List.range 66 ++ [80] ++ (List.range 27).map (· + 131) := by
  decide +kernel

/-- **The stack's size**: the memory's three columns, the bytecode's, `q_keccak`, and `13`, `13`,
`7`, `14`, `14`, `28` columns of the tables, rounded up to a power of two, at least `2^16`. -/
theorem stackLog_columnKappas (lm lb h0 h1 h2 h3 h4 h5 : ℕ) :
    (placementsOf (columnKappas lm lb [h0, h1, h2, h3, h4, h5])).2 =
      max Whir.minLogStack (log2Ceil (3 * 2 ^ lm + 2 ^ lb + 2 ^ (h5 + 6) + 13 * 2 ^ h0 +
        13 * 2 ^ h1 + 7 * 2 ^ h2 + 14 * 2 ^ h3 + 14 * 2 ^ h4 + 28 * 2 ^ h5)) := by
  have e : ((List.range 66 ++ [80] ++ (List.range 27).map (· + 131)).map fun c ↦
      ([lm, lm, lm, lb, h5 + 6] ++ List.replicate 13 h0 ++ List.replicate 13 h1 ++
        List.replicate 7 h2 ++ List.replicate 14 h3 ++ List.replicate 14 h4 ++
        List.replicate 92 h5).getD c 0) = [lm, lm, lm, lb, h5 + 6] ++ List.replicate 13 h0 ++
      List.replicate 13 h1 ++ List.replicate 7 h2 ++ List.replicate 14 h3 ++
      List.replicate 14 h4 ++ List.replicate 28 h5 :=
    rfl
  rw [placementsOf_snd, columnKappas_eq, show List.length _ = 158 by simp, blockCols_eq, e,
    stackOffsets_snd_eq]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate, List.sum_append,
    List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul]
  congr 2
  ring

private theorem le_two_pow_log2Ceil (n : ℕ) : n ≤ 2 ^ log2Ceil n := by
  unfold log2Ceil bitLength
  split
  · omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

variable {bytecode : List K} {logMemory : ℕ} {tableRows : List ℕ}

/-- The stack holds the step cap's blocks and two more memory columns. -/
private theorem stack_covers {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    stepCapLite L + 2 * 2 ^ L.logMemory ≤ 2 ^ L.stackLog := by
  unfold buildLayoutLite at h
  split at h
  · cases h
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    obtain ⟨-, -, -, -, -, hrows⟩ := hc
    generalize hH : List.zipWith _ tableRows tableLogFloors = H
    have hl : H.length = 6 := by rw [← hH, List.length_zipWith, hrows]; rfl
    obtain ⟨h0, h1, h2, h3, h4, h5, rfl⟩ :
        ∃ h0 h1 h2 h3 h4 h5, H = [h0, h1, h2, h3, h4, h5] :=
      match H, hl with
      | [h0, h1, h2, h3, h4, h5], _ => ⟨h0, h1, h2, h3, h4, h5, rfl⟩
    simp only [stepCapLite, stackLog_columnKappas, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos (le_max_right _ _))
    refine le_trans ?_ (le_two_pow_log2Ceil _)
    have := Nat.pow_le_pow_right two_pos (Nat.le_add_right h5 6)
    omega

/-- **The step cap is at most the stack**, wherever the verifier admits the layout. -/
theorem stepCapLite_le_stack {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    stepCapLite L ≤ 2 ^ L.stackLog := by
  have := stack_covers h
  omega

private theorem pow_lt_stack {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    2 ^ L.logMemory < 2 ^ L.stackLog ∧ 2 ^ L.logBytecode < 2 ^ L.stackLog := by
  have h1 := stack_covers h
  have : 1 ≤ 2 ^ L.logMemory := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ L.logBytecode := Nat.one_le_two_pow
  unfold stepCapLite at h1
  omega

/-- **The memory is below the stack.** -/
theorem logMemory_lt_stackLog {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    L.logMemory < L.stackLog :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).1 (pow_lt_stack h).1

/-- **The bytecode is below the stack.** -/
theorem logBytecode_lt_stackLog {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    L.logBytecode < L.stackLog :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).1 (pow_lt_stack h).2

/-- `stepCapLite_le_stack` on the verifier's layout. -/
theorem stepCap_le_stack {layout : Layout}
    (h : buildLayout bytecode logMemory tableRows = some layout) :
    stepCap layout ≤ 2 ^ layout.stackLog := by
  rw [← stepCapLite_layoutLite]
  exact stepCapLite_le_stack (L := layoutLite layout) (by rw [buildLayoutLite_eq, h]; rfl)

end

end LeanVM.Extraction.Fast
