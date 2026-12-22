module

public import Spec.Verifier.Layout

/-!
# The stack's placements, as the Rust computes them

`verifier::layout::{table_log_heights, column_kappas, qkeccak_slot, stacked_blocks, stack,
stacked_placements}` and `multilinear::stack_offsets` (`crates/verifier/src/`), which `layout_of`
calls: each table's log-height, every column's log-size, the columns with a block of their own in
the stack, their offsets (sorted by size, larger first, then by index), the stack's log-size and
its committed lanes. The offsets are a `BTreeMap` from column to offset, here the association
list of the stacked columns in increasing order (`List.lookup`).

`stackedPlacementsRs_eq` proves the placements `buildLayout`'s (`placementsOf`), but for the columns
that ride a slot of `q_keccak` (`keccakSlot`): the prover's layout places those nowhere, as it
reads them through `q_keccak`'s window, where the verifier's places each at its slot.
-/

@[expose] public section

namespace ProverAsm.Model.Layout

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## The model -/

/-- `table_log_heights`: each table's least log-height holding its rows, floored. -/
def tableLogHeightsRs (tableRows : List Nat) : List Nat :=
  (tableRows.zip tableLogFloors).map fun (rows, floor) ↦ max (log2Ceil rows) floor

/-- `column_kappas`: every column's log-size, the framework's, `q_keccak`'s
(`log_steps + slot_bits`), then each table's columns at its height, appended table by table. -/
def columnKappasRs (logMemory logBytecode : Nat) (heights : List Nat) : List Nat :=
  let qkeccakKappa := heights.getD opKeccak 0 + log2Ceil (25 * (24 / keccakDepth))
  tables.foldl (fun kappas t ↦ kappas ++ List.replicate t.width (heights.getD t.opcode 0))
    [logMemory, logMemory, logMemory, logMemory, logBytecode, qkeccakKappa]

/-- `spare_local`: the local `KECCAK` column riding spare slot `k`, the head's then the read
counts'. -/
def spareLocal (k : Nat) : Nat := if k < keccakIn then k else keccakCnt + (k - keccakIn)

/-- `qkeccak_slot`: the slot of `q_keccak` a global column is, a spare slot's column (searched over
the spare slots) or an input lane. -/
def qkeccakSlotRs (column : Nat) : Option Nat :=
  let base := globalColumnBases.getD opKeccak 0
  if column < base then none
  else
    let l := column - base
    match (List.range qkeccakSpare).find? (fun k ↦ spareLocal k == l) with
    | some k => some (qkeccakSlots + k)
    | none => if keccakIn ≤ l ∧ l < keccakOut then some (l - keccakIn) else none

/-- `stacked_blocks`: the columns with a block of their own, those neither on a slot of `q_keccak`
nor an output or input word. -/
def stackedBlocksRs (columns : Nat) : List Nat :=
  let base := globalColumnBases.getD opKeccak 0
  (List.range columns).filter fun c ↦
    (qkeccakSlotRs c).isNone && !(decide (base + keccakOut ≤ c) && decide (c < base + keccakCnt))

/-- `stack_offsets`: the blocks sorted by the key `(Reverse(size), index)` (`sort_by_key`), each
placed after the ones before it; the offsets and the total's `log2_ceil`. -/
def stackOffsetsRs (sizes : List Nat) : List Nat × Nat :=
  let order := (List.range sizes.length).mergeSort fun i j ↦
    decide (sizes.getD j 0 < sizes.getD i 0 ∨ sizes.getD i 0 = sizes.getD j 0 ∧ i ≤ j)
  let (offsets, total) := order.foldl (fun (acc : List Nat × Nat) index ↦
    (acc.1.set index acc.2, acc.2 + 2 ^ sizes.getD index 0)) (List.replicate sizes.length 0, 0)
  (offsets, log2Ceil total)

/-- `u64::div_ceil`. -/
def divCeil (a b : Nat) : Nat := if a % b > 0 then a / b + 1 else a / b

/-- `committed_lanes`. -/
def committedLanesRs (placed stackLog : Nat) : Nat :=
  divCeil placed (2 ^ (stackLog - Whir.initialFold))

/-- `stack`: the stacked columns with their offsets (the `BTreeMap`), the stack's log-size, floored
at `MIN_STACKED_LOG`, and its committed lanes. -/
def stackRs (kappas : List Nat) : List (Nat × Nat) × Nat × Nat :=
  let blocks := stackedBlocksRs kappas.length
  let blockKappas := blocks.map fun c ↦ kappas.getD c 0
  let (blockOffsets, totalLog) := stackOffsetsRs blockKappas
  let stackLog := max Whir.minLogStack totalLog
  let placed := (blockKappas.map fun k ↦ 2 ^ k).sum
  (blocks.zip blockOffsets, stackLog, committedLanesRs placed stackLog)

/-- `stacked_placements`: each column's placement, `None` for a column with no block of its own,
the stack's log-size and its committed lanes. -/
def stackedPlacementsRs (logMemory logBytecode : Nat) (heights : List Nat) :
    List (Option Placement) × Nat × Nat :=
  let kappas := columnKappasRs logMemory logBytecode heights
  let (offsets, stackLog, lanes) := stackRs kappas
  (kappas.zipIdx.map fun (variables, column) ↦
    (offsets.lookup column).map fun index ↦ ({ variableCount := variables, index } : Placement),
    stackLog, lanes)

/-! ## The model is `buildLayout`'s -/

theorem tableLogHeightsRs_eq (tableRows : List Nat) :
    tableLogHeightsRs tableRows =
      List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows tableLogFloors := by
  rw [tableLogHeightsRs, List.map_zip_eq_zipWith]
  rfl

private theorem foldl_append_eq_flatMap {α β : Type} (f : α → List β) (l : List α) (init : List β) :
    l.foldl (fun acc a ↦ acc ++ f a) init = init ++ l.flatMap f := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, List.flatMap_cons, List.append_assoc]

theorem columnKappasRs_eq (logMemory logBytecode : Nat) (heights : List Nat) :
    columnKappasRs logMemory logBytecode heights = columnKappas logMemory logBytecode heights := by
  rw [columnKappasRs, columnKappas, foldl_append_eq_flatMap]
  rfl

private theorem find?_spareLocal (l : Nat) :
    ∀ n, n ≤ keccakIn →
      (List.range n).find? (fun k ↦ spareLocal k == l) = if l < n then some l else none := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hs : spareLocal n = n := by rw [spareLocal, ite_eq_left (by omega : n < keccakIn)]
    rw [List.range_succ, List.find?_append, ih (by omega), List.find?_singleton, hs]
    by_cases hl : l < n
    · simp [hl, show l < n + 1 by omega]
    · by_cases he : l = n
      · subst he; simp
      · simp [hl, show ¬l < n + 1 by omega, Ne.symm he]

private theorem qkeccakSpare_le : qkeccakSpare ≤ keccakIn := by decide

theorem qkeccakSlotRs_eq (column : Nat) : qkeccakSlotRs column = keccakSlot column := by
  unfold qkeccakSlotRs keccakSlot keccakSlotOf
  dsimp only
  generalize globalColumnBases.getD opKeccak 0 = base
  by_cases hb : column < base
  · simp [hb, show ¬base ≤ column by omega]
  · rw [find?_spareLocal _ _ qkeccakSpare_le]
    simp only [hb, ↓reduceIte, show base ≤ column by omega]
    by_cases hs : column - base < qkeccakSpare
    · simp [hs]
    · simp only [hs, ↓reduceIte, keccakOut]
      by_cases hk : keccakIn ≤ column - base ∧ column - base < keccakIn + 25 <;> simp [hk]

theorem mem_keccakVirtualColumns (c : Nat) :
    c ∈ keccakVirtualColumns ↔
      globalColumnBases.getD opKeccak 0 + keccakOut ≤ c ∧
        c < globalColumnBases.getD opKeccak 0 + keccakCnt := by
  have h : keccakOut ≤ keccakCnt := by unfold keccakCnt keccakInw; omega
  unfold keccakVirtualColumns
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro hc; exact ⟨c - (globalColumnBases.getD opKeccak 0 + keccakOut), by omega, by omega⟩

/-- The stacked columns are `placementsOf`'s. -/
theorem stackedBlocksRs_eq (kappas : List Nat) :
    stackedBlocksRs kappas.length = (List.range kappas.length).filter fun c ↦
      (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns := by
  unfold stackedBlocksRs
  dsimp only
  congr 1
  funext c
  rw [qkeccakSlotRs_eq]
  simp only [mem_keccakVirtualColumns, decide_not, Bool.decide_and]
  rfl

theorem stackOffsetsRs_eq (sizes : List Nat) : stackOffsetsRs sizes = stackOffsets sizes := by
  unfold stackOffsetsRs stackOffsets
  have h : (fun i j ↦ decide (sizes.getD j 0 < sizes.getD i 0 ∨
      sizes.getD i 0 = sizes.getD j 0 ∧ i ≤ j)) = fun i j ↦
      decide (sizes.getD j 0 < sizes.getD i 0) ||
        (decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j)) := by
    funext i j
    simp only [Bool.decide_or, Bool.decide_and]
  rw [h]

theorem divCeil_eq (a b : Nat) (hb : 0 < b) : divCeil a b = (a + b - 1) / b := by
  have key : ∀ x z, x < b → (x + b * z) / b = z := fun x z hx ↦ by
    rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, Nat.zero_add]
  have hq := Nat.div_add_mod a b
  have hr := Nat.mod_lt a hb
  unfold divCeil
  generalize a / b = q at *
  generalize a % b = r at *
  subst hq
  by_cases h : r > 0
  · rw [ite_eq_left h, show b * q + r + b - 1 = (r - 1) + b * (q + 1) by
      rw [Nat.mul_add, Nat.mul_one]; omega, key _ _ (by omega)]
  · rw [ite_eq_right h, show b * q + r + b - 1 = (b - 1) + b * q by omega, key _ _ (by omega)]

theorem committedLanesRs_eq (placed stackLog : Nat) :
    committedLanesRs placed stackLog = committedLanes placed stackLog := by
  rw [committedLanesRs, committedLanes, divCeil_eq _ _ (Nat.two_pow_pos _)]

/-- The offsets' length is the blocks'. -/
theorem length_stackOffsets (sizes : List Nat) : (stackOffsets sizes).1.length = sizes.length := by
  unfold stackOffsets
  dsimp only
  generalize (List.range sizes.length).mergeSort _ = order
  suffices ∀ (acc : List Nat × Nat), acc.1.length = sizes.length →
      (order.foldl (fun (acc : List Nat × Nat) i ↦
        (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)) acc).1.length = sizes.length from
    this _ (List.length_replicate ..)
  induction order with
  | nil => intro acc h; exact h
  | cons i order ih =>
    intro acc h
    rw [List.foldl_cons]
    exact ih _ (by rw [List.length_set]; exact h)

/-- An association list of keys `l` and values `m` looks up a key at its first index. -/
theorem lookup_zip (l m : List Nat) (h : l.length ≤ m.length) (c : Nat) :
    (l.zip m).lookup c = if c ∈ l then some (m.getD (l.idxOf c) 0) else none := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    match m, h with
    | b :: m, h =>
      rw [List.zip_cons_cons, List.lookup_cons]
      by_cases hc : c = a
      · subst hc; simp
      · have hca : (c == a) = false := by simpa using hc
        rw [hca, ih m (by simp at h; omega)]
        simp only [List.mem_cons, hc, false_or, List.idxOf_cons]
        split <;> simp [Ne.symm hc]

/-- **The prover's placements are the verifier's**, but for the columns on a slot of `q_keccak`,
which the prover places nowhere; the stack's log-size and committed lanes are the verifier's. -/
theorem stackedPlacementsRs_eq (logMemory logBytecode : Nat) (heights : List Nat) :
    stackedPlacementsRs logMemory logBytecode heights =
      let s := placementsOf (columnKappas logMemory logBytecode heights)
      (s.1.zipIdx.map fun (p, c) ↦ if (keccakSlot c).isSome then none else p, s.2.1, s.2.2) := by
  unfold stackedPlacementsRs stackRs placementsOf
  rw [columnKappasRs_eq]
  generalize columnKappas logMemory logBytecode heights = kappas
  dsimp only
  rw [stackedBlocksRs_eq, stackOffsetsRs_eq]
  generalize hB : (List.range kappas.length).filter
    (fun c ↦ decide ((keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns)) = blocks
  have hlen := length_stackOffsets (blocks.map fun c ↦ kappas.getD c 0)
  generalize hS : stackOffsets (blocks.map fun c ↦ kappas.getD c 0) = S
  obtain ⟨offs, totalLog⟩ := S
  simp only [List.map_map, committedLanesRs_eq, Prod.mk.injEq]
  refine ⟨?_, trivial, rfl⟩
  apply List.ext_getElem (by simp)
  intro c h1 _
  have hc : c < kappas.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  generalize kappas[c] = kappa
  rw [hS] at hlen
  rw [lookup_zip _ _ (by simp [hlen])]
  have hmem : c ∈ blocks ↔ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns := by
    rw [← hB, List.mem_filter, List.mem_range, decide_eq_true_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩
  cases hk : keccakSlot c with
  | some s =>
    have : c ∉ blocks := by rw [hmem, hk]; simp
    simp [this]
  | none =>
    by_cases hv : c ∈ keccakVirtualColumns
    · have : c ∉ blocks := by rw [hmem]; simp [hv]
      simp [this, hv]
    · have : c ∈ blocks := by rw [hmem, hk]; simp [hv]
      simp [this, hv]

end ProverAsm.Model.Layout

end
