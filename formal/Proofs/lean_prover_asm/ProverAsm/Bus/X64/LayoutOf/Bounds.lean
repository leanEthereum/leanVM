module

public import ProverAsm.Model.Layout.LayoutOf
public import Common.Log2Ceil
import Mathlib.Tactic.NormNum

/-!
# `layout_of`'s numbers fit in 64 bits

`layout_of` computes in `usize`: `1 << log_bytecode`, `1 << log_mem`, `(1 << log_bytecode) - 1` as a
`u32` (the final `pc`), each table's height (`log2_ceil` of its rows), the columns' log-sizes, the
stack's running offsets (`stack_offsets`: `total += 1 << size`), the placed words
(`Σ 1 << kappa`), the stack's log-size and its committed lanes (`div_ceil` by
`1 << (stack_log - INITIAL_FOLDING_FACTOR)`). The model (`Model.Layout.layoutOf`) computes them in
natural numbers. They agree when nothing wraps, which these bounds give from `LayoutOfPre`'s
(`log_bytecode, log_mem ≤ 30`, at most `2^30` rows a table, the verifier's window, as
`buildLayoutLite` admits):

- `tableLogHeightsRs_facts`: six heights, each at most `30`;
- `columnKappasRs_facts`: `210` columns, each of log-size at most `36` (`q_keccak`'s is its
  height plus `6` slot bits);
- `stackOffsetsRs_facts`: blocks of log-size at most `s`: the running total, so every offset and
  the total, at most `2^s` times the blocks' count, the fold's every step adding `2^size`;
- `stackRs_facts`: the stack's `108` blocks, every running total and the placed words below
  `2^43`, the stack's log-size at most `43` and at least `16`, so its shifts are below `64`;
- `finalPc_lt`: the final `pc`, `2^log_bytecode - 1`, fits in a `u32`.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier ProverAsm.Model.Layout

/-- `log2Ceil` of a count at most `2^k` is at most `k`. -/
theorem log2Ceil_le_of_le {n k : Nat} (h : n ≤ 2 ^ k) : log2Ceil n ≤ k := by
  rw [log2Ceil_eq_clog]
  exact (Nat.clog_le_iff_le_pow (by norm_num)).2 h

/-- An entry of a list of naturals each at most `b`, read with the default `0`, is at most `b`. -/
theorem getD_le {l : List Nat} {b : Nat} (h : ∀ x ∈ l, x ≤ b) (i : Nat) : l.getD i 0 ≤ b := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact Nat.zero_le _
  | some x => exact h x (List.mem_of_getElem? hi)

/-- A sum of powers of two of exponents at most `s`: at most `2^s` a term. -/
theorem sum_pow_le {l : List Nat} {s : Nat} (h : ∀ x ∈ l, x ≤ s) :
    (l.map fun k ↦ 2 ^ k).sum ≤ l.length * 2 ^ s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 2 ^ a ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (h a (by simp))
    have := ih fun x hx ↦ h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- **The tables' heights**: six, each at most `30`, from at most `2^30` rows a table. -/
theorem tableLogHeightsRs_facts {rows : List Nat} (hl : rows.length = 6)
    (hr : ∀ r ∈ rows, r ≤ 2 ^ 30) :
    (tableLogHeightsRs rows).length = 6 ∧ ∀ h ∈ tableLogHeightsRs rows, h ≤ 30 := by
  have hfl : tableLogFloors = [0, 0, 0, 0, 0, 9] := rfl
  refine ⟨by simp [tableLogHeightsRs, hl, hfl], fun h hh ↦ ?_⟩
  obtain ⟨⟨r, f⟩, hm, rfl⟩ := List.mem_map.1 hh
  have hf : f ≤ 30 := by
    have := (List.of_mem_zip hm).2
    rw [hfl] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  exact max_le (log2Ceil_le_of_le (hr r (List.of_mem_zip hm).1)) hf

/-- The tables' widths, `15 + 15 + 8 + 15 + 14 + 137`. -/
theorem sum_widths : (tables.map Table.width).sum = 204 := by
  set_option maxRecDepth 8192 in rfl

/-- **The columns' log-sizes**: `210` columns, each at most `36`. -/
theorem columnKappasRs_facts {lm lb : Nat} {hs : List Nat} (hm : lm ≤ 30) (hb : lb ≤ 30)
    (hh : ∀ h ∈ hs, h ≤ 30) :
    (columnKappasRs lm lb hs).length = 210 ∧ ∀ k ∈ columnKappasRs lm lb hs, k ≤ 36 := by
  rw [columnKappasRs_eq]
  have hlen : (columnKappas lm lb hs).length = 6 + (tables.map Table.width).sum := by
    simp only [columnKappas, List.length_append, List.length_cons, List.length_nil,
      List.length_flatMap, List.length_replicate]
  refine ⟨by rw [hlen, sum_widths], fun k hk ↦ ?_⟩
  simp only [columnKappas, List.cons_append, List.mem_cons, List.nil_append, List.mem_flatMap,
    List.mem_replicate] at hk
  have hq : qkeccakSlotBits = 6 := rfl
  have := getD_le hh opKeccak
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | ⟨t, -, -, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact (getD_le hh t.opcode).trans (by omega)

/-- `stack_offsets`' step: the block `i` at the running total, the total grown by `2^size`. -/
abbrev offsetsStep (sizes : List Nat) (acc : List Nat × Nat) (i : Nat) : List Nat × Nat :=
  (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)

/-- `stack_offsets`' fold from `acc`: every offset at most the running total, which grows by at most
`2^s` a block and never shrinks. -/
theorem offsetsFold_facts (sizes : List Nat) (s : Nat) (hs : ∀ i, sizes.getD i 0 ≤ s) :
    ∀ (order : List Nat) (acc : List Nat × Nat), (∀ x ∈ acc.1, x ≤ acc.2) →
      (∀ x ∈ (order.foldl (offsetsStep sizes) acc).1, x ≤ (order.foldl (offsetsStep sizes) acc).2) ∧
      acc.2 ≤ (order.foldl (offsetsStep sizes) acc).2 ∧
      (order.foldl (offsetsStep sizes) acc).2 ≤ acc.2 + 2 ^ s * order.length := by
  intro order
  induction order with
  | nil => intro acc h; exact ⟨h, le_rfl, by simp⟩
  | cons i order ih =>
    intro acc h
    have hp : 2 ^ sizes.getD i 0 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (hs i)
    have hp0 : 0 < 2 ^ sizes.getD i 0 := Nat.two_pow_pos _
    obtain ⟨h1, h2, h3⟩ := ih (offsetsStep sizes acc i) (fun x hx ↦ by
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · have := h x hx; dsimp only [offsetsStep]; omega
      · dsimp only [offsetsStep]; omega)
    simp only [List.foldl_cons, List.length_cons, Nat.mul_succ] at h1 h2 h3 ⊢
    dsimp only [offsetsStep] at h1 h2 h3 ⊢
    exact ⟨h1, by omega, by omega⟩

/-- `stack_offsets`' order: the blocks' indices, each once. -/
abbrev offsetsOrder (sizes : List Nat) : List Nat :=
  (List.range sizes.length).mergeSort fun i j ↦
    decide (sizes.getD j 0 < sizes.getD i 0 ∨ sizes.getD i 0 = sizes.getD j 0 ∧ i ≤ j)

/-- **The stack's offsets**: blocks of log-size at most `s`; along the fold every running total, so
every offset and the total, at most `2^s` times the blocks' count. -/
theorem stackOffsetsRs_facts (sizes : List Nat) (s : Nat) (hs : ∀ x ∈ sizes, x ≤ s) :
    (∀ n ≤ (offsetsOrder sizes).length,
        (((offsetsOrder sizes).take n).foldl (offsetsStep sizes)
          (List.replicate sizes.length 0, 0)).2 ≤ 2 ^ s * sizes.length) ∧
      ∀ x ∈ (stackOffsetsRs sizes).1, x ≤ 2 ^ s * sizes.length := by
  have hs' : ∀ i, sizes.getD i 0 ≤ s := getD_le hs
  have hlen : (offsetsOrder sizes).length = sizes.length := by simp [offsetsOrder]
  have h0 : ∀ x ∈ (List.replicate sizes.length 0, 0).1, x ≤ (List.replicate sizes.length 0, 0).2 :=
    fun y hy ↦ by simp [List.eq_of_mem_replicate hy]
  refine ⟨fun n hn ↦ ?_, fun x hx ↦ ?_⟩
  · have := (offsetsFold_facts sizes s hs' ((offsetsOrder sizes).take n) _ h0).2.2
    simp only [List.length_take, Nat.zero_add] at this
    have : 2 ^ s * min n (offsetsOrder sizes).length ≤ 2 ^ s * sizes.length :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · obtain ⟨h1, -, h3⟩ := offsetsFold_facts sizes s hs' (offsetsOrder sizes) _ h0
    have := h1 x hx
    rw [hlen] at h3
    dsimp only at h3
    omega

/-- The stacked columns of `210`: `108`. -/
theorem stackedBlocksRs_length : (stackedBlocksRs 210).length = 108 := by
  decide +kernel

/-- **The stack**: of `210` columns each of log-size at most `36`, its `108` blocks; every running
total of `stack_offsets` and the placed words at most `108 · 2^36 < 2^43`; the stack's log-size
between `16` and `43`. -/
theorem stackRs_facts {kappas : List Nat} (hl : kappas.length = 210) (hk : ∀ k ∈ kappas, k ≤ 36) :
    let blockKappas := (stackedBlocksRs kappas.length).map fun c ↦ kappas.getD c 0
    blockKappas.length = 108 ∧ (∀ k ∈ blockKappas, k ≤ 36) ∧
      (∀ n ≤ (offsetsOrder blockKappas).length,
        (((offsetsOrder blockKappas).take n).foldl (offsetsStep blockKappas)
          (List.replicate blockKappas.length 0, 0)).2 ≤ 108 * 2 ^ 36) ∧
      (∀ x ∈ (stackOffsetsRs blockKappas).1, x ≤ 108 * 2 ^ 36) ∧
      (blockKappas.map fun k ↦ 2 ^ k).sum ≤ 108 * 2 ^ 36 ∧
      16 ≤ (stackRs kappas).2.1 ∧ (stackRs kappas).2.1 ≤ 43 := by
  intro blockKappas
  have hbl : blockKappas.length = 108 := by
    simp only [blockKappas, List.length_map, hl, stackedBlocksRs_length]
  have hbk : ∀ k ∈ blockKappas, k ≤ 36 := fun k hk' ↦ by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hk'
    exact getD_le hk c
  obtain ⟨hrun0, hoff0⟩ := stackOffsetsRs_facts blockKappas 36 hbk
  have hb2 : 2 ^ 36 * blockKappas.length = 108 * 2 ^ 36 := by rw [hbl, Nat.mul_comm]
  have hrun : ∀ n ≤ (offsetsOrder blockKappas).length,
      (((offsetsOrder blockKappas).take n).foldl (offsetsStep blockKappas)
        (List.replicate blockKappas.length 0, 0)).2 ≤ 108 * 2 ^ 36 :=
    fun n hn ↦ hb2 ▸ hrun0 n hn
  have hoff : ∀ x ∈ (stackOffsetsRs blockKappas).1, x ≤ 108 * 2 ^ 36 := fun x hx ↦ hb2 ▸ hoff0 x hx
  have hsum : (blockKappas.map fun k ↦ 2 ^ k).sum ≤ 108 * 2 ^ 36 := by
    have := sum_pow_le hbk
    rwa [hbl] at this
  have htotal : ((offsetsOrder blockKappas).foldl (offsetsStep blockKappas)
      (List.replicate blockKappas.length 0, 0)).2 ≤ 108 * 2 ^ 36 := by
    have := hrun (offsetsOrder blockKappas).length le_rfl
    rwa [List.take_length] at this
  have hlog : log2Ceil ((offsetsOrder blockKappas).foldl (offsetsStep blockKappas)
      (List.replicate blockKappas.length 0, 0)).2 ≤ 43 :=
    log2Ceil_le_of_le (htotal.trans (by norm_num))
  have hmin : Whir.minLogStack = 16 := rfl
  refine ⟨hbl, hbk, hrun, hoff, hsum, ?_, ?_⟩
  · show 16 ≤ max Whir.minLogStack (stackOffsetsRs blockKappas).2
    rw [hmin]; exact le_max_left _ _
  · show max Whir.minLogStack (stackOffsetsRs blockKappas).2 ≤ 43
    rw [hmin]; exact max_le (by norm_num) hlog

/-- **The final `pc`**, `2^log_bytecode - 1`, fits in a `u32`. -/
theorem finalPc_lt {lb : Nat} (hb : lb ≤ 30) : 2 ^ lb - 1 < 2 ^ 32 := by
  have : 2 ^ lb ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hb
  omega

end ProverAsm.Bus.X64.LayoutOf

end
