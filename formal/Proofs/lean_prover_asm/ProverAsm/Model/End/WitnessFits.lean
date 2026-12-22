module

public import Spec.Prover.Columns
import Mathlib.Tactic.Ring

/-!
# The statement's witness exists where `prove_execution`'s stack fits

`witness?` (`Spec/Prover/Witness.lean`) makes no witness of an execution on four grounds: the
public boundary fails, the replay of the trace fails, the committed size passes `maxCommitted`,
or `buildLayout` refuses the sizes. `prove_execution` refuses a run only on its stack's log-size
`mu` past `maxLogStack`. This module shows the two agree on a valid execution:

* `committed_le_iff_stackLog`: the committed size `witness?` checks is the number of words the
  layout's stack places (`blockSum_eq`: the 108 committed columns, four of the memory, one of the
  bytecode, `q_keccak`'s block and the tables' 15, 15, 8, 15, 14 and 35), so it is at most
  `2^30` exactly when the stack's log-size is at most `maxLogStack`;
* `buildLayout_some`: `buildLayout` takes the sizes of an execution of a program of fewer than
  `2^30` instructions, with a memory of `2^1` to `2^30` words and rows below `2^30`;
* `witness?_isSome`: on the public boundary and a replay that ends in the final state, with each
  table's rows its opcode's count, a stack of log-size at most `maxLogStack` gives a witness.

The boundary and the replay hold of every execution `Exec.execute` returns (`execute_sound` and
`runSteps_eq` in `Proofs/lean_vm/LeanVM/Prover/`), and the rows' counts are the replay's
(`opCount_traceSteps` there); the stack's log-size is `prove_execution`'s `mu` by lane A's
`layoutOf_eq` on the run's sizes.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction

@[expose] public section

/-! ## The stack's placed words -/

/-- The committed columns `placementsOf` stacks, among the 210 global columns. -/
theorem blockCols_eq : ((List.range 210).filter fun c ↦
    (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns) =
    List.range 73 ++ (List.range 4).map (· + 87) ++ (List.range 31).map (· + 179) := by
  decide

set_option maxRecDepth 100000 in
/-- Every global column's log-size: the memory's four, the bytecode's, `q_keccak`'s block, then
each table's columns at its log-height. -/
theorem columnKappas_eq (κ lb h0 h1 h2 h3 h4 h5 : Nat) :
    columnKappas κ lb [h0, h1, h2, h3, h4, h5] =
      [κ, κ, κ, κ, lb, h5 + qkeccakSlotBits] ++ List.replicate 15 h0 ++ List.replicate 15 h1 ++
        List.replicate 8 h2 ++ List.replicate 15 h3 ++ List.replicate 14 h4 ++
        List.replicate 137 h5 := by
  simp only [columnKappas, tables, opKeccak, List.flatMap_cons, List.flatMap_nil]
  rfl

theorem columnKappas_length (κ lb h0 h1 h2 h3 h4 h5 : Nat) :
    (columnKappas κ lb [h0, h1, h2, h3, h4, h5]).length = 210 := by
  simp only [columnKappas_eq, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]

/-- The words the stack places: the committed columns' `2^κ`, summed. -/
def blockSum (κ lb h0 h1 h2 h3 h4 h5 : Nat) : Nat :=
  4 * 2 ^ κ + 2 ^ lb + 2 ^ (h5 + qkeccakSlotBits) + 15 * 2 ^ h0 + 15 * 2 ^ h1 + 8 * 2 ^ h2 +
    15 * 2 ^ h3 + 14 * 2 ^ h4 + 35 * 2 ^ h5

set_option maxRecDepth 100000 in
/-- **The committed columns' words** are `blockSum`. -/
theorem blockSum_eq (κ lb h0 h1 h2 h3 h4 h5 : Nat) :
    (((List.range 210).filter fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns).map
      fun c ↦ 2 ^ (columnKappas κ lb [h0, h1, h2, h3, h4, h5]).getD c 0).sum =
    blockSum κ lb h0 h1 h2 h3 h4 h5 := by
  rw [blockCols_eq, columnKappas_eq, blockSum]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.replicate_succ,
    List.replicate_zero, List.cons_append, List.getD_cons_zero,
    List.getD_cons_succ, Nat.reduceAdd]
  omega

/-! ## `stackOffsets` and `placementsOf` -/

/-- A fold that adds `2^size i` to its counter adds the indices' sum. -/
theorem foldl_offsets_snd (size : Nat → Nat) :
    ∀ (order : List Nat) (acc : List Nat × Nat),
      (order.foldl (fun (acc : List Nat × Nat) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ size i)) acc).2 =
        acc.2 + (order.map fun i ↦ 2 ^ size i).sum
  | [], acc => by simp
  | i :: order, acc => by
    rw [List.foldl_cons, foldl_offsets_snd size order]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **`stackOffsets`' log-size** is that of the blocks' total. -/
theorem stackOffsets_snd (sizes : List Nat) :
    (stackOffsets sizes).2 = log2Ceil (sizes.map (2 ^ ·)).sum := by
  unfold stackOffsets
  dsimp only
  rw [foldl_offsets_snd, Nat.zero_add]
  congr 1
  rw [((List.mergeSort_perm _ _).map _).sum_nat]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using h1), Option.getD_some]

/-- **`placementsOf`' stack log-size**: at least `minLogStack`, else that of the committed
columns' total. -/
theorem placementsOf_stackLog (kappas : List Nat) :
    (placementsOf kappas).2.1 = max Whir.minLogStack
      (log2Ceil ((((List.range kappas.length).filter fun c ↦
        (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns).map fun c ↦
          2 ^ kappas.getD c 0).sum)) := by
  unfold placementsOf
  dsimp only
  rw [stackOffsets_snd, List.map_map]
  rfl

/-! ## `log2Ceil` -/

/-- `bitLength x ≤ n` exactly below `2^n`. -/
theorem bitLength_le_iff (x n : Nat) : bitLength x ≤ n ↔ x < 2 ^ n := by
  unfold bitLength
  split_ifs with h
  · subst h; simp
  · rw [Nat.add_one_le_iff, Nat.log2_lt h]

/-- `log2Ceil S ≤ n` exactly at `S ≤ 2^n`. -/
theorem log2Ceil_le_iff (S n : Nat) : log2Ceil S ≤ n ↔ S ≤ 2 ^ n := by
  unfold log2Ceil
  rw [bitLength_le_iff]
  have := Nat.two_pow_pos n
  omega

/-! ## `buildLayout` -/

/-- The bytecode has `16` words an instruction. -/
theorem bytecodeWords_length (prog : LeanIsaProgram) :
    (bytecodeWords prog).length = 2 ^ (prog.logSize + 4) := by
  unfold bytecodeWords
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate_nat]
  rw [Nat.pow_add]; ring

/-- `log2Strict` of a power of two is its exponent. -/
theorem log2Strict_two_pow (n : Nat) : log2Strict (2 ^ n) = some n := by
  unfold log2Strict
  have hpos := Nat.two_pow_pos n
  have hand : 2 ^ n &&& (2 ^ n - 1) = 0 := by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  have hne : 2 ^ n ≠ 0 := by omega
  simp only [hpos, hand, and_self, ↓reduceIte, bitLength, hne, Nat.log2_two_pow,
    Nat.add_sub_cancel]

/-- The table log-heights `buildLayout` takes from the rows. -/
def heightsOf (rows : List Nat) : List Nat :=
  List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows tableLogFloors

/-- **`buildLayout` takes an execution's sizes**: a program of fewer than `2^30` instructions, a
memory of `2^1` to `2^30` words, six row counts below `2^30`; its layout's stack log-size is
`placementsOf`'. -/
theorem buildLayout_some (prog : LeanIsaProgram) (hlog : prog.logSize < 30) {κ : Nat}
    (hκ1 : minLogMem ≤ κ) (hκ2 : κ ≤ maxLogMem) {r0 r1 r2 r3 r4 r5 : Nat}
    (hr : ∀ r ∈ [r0, r1, r2, r3, r4, r5], r ≤ 2 ^ 30) :
    ∃ L, buildLayout (bytecodeWords prog) κ [r0, r1, r2, r3, r4, r5] = some L ∧
      L.stackLog = (placementsOf (columnKappas κ prog.logSize
        (heightsOf [r0, r1, r2, r3, r4, r5]))).2.1 := by
  unfold buildLayout
  rw [bytecodeWords_length, log2Strict_two_pow]
  dsimp only
  have hall : [r0, r1, r2, r3, r4, r5].all (· ≤ 2 ^ 30) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]; exact hr
  have hc : busBits ≤ prog.logSize + 4 ∧ minLogMem ≤ κ ∧ κ ≤ maxLogMem ∧
      [r0, r1, r2, r3, r4, r5].all (· ≤ 2 ^ 30) = true ∧ prog.logSize + 4 - busBits ≤ 30 ∧
      [r0, r1, r2, r3, r4, r5].length = tables.length :=
    ⟨by unfold busBits; omega, hκ1, hκ2, hall, by unfold busBits; omega, by simp [tables]⟩
  simp only [hc, and_self, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  simp only [busBits, Nat.add_sub_cancel]
  rfl

/-! ## The committed size -/

/-- **The committed size is the stack's placed words**, at heights `2^⌈log₂ count⌉` and the
`KECCAK` table's floor. -/
theorem committedSizeOf_eq_blockSum (logSize κ : Nat) (count : Opcode → Nat) :
    committedSizeOf logSize κ count =
      blockSum κ logSize (log2Ceil (count .xor)) (log2Ceil (count .mulNative))
        (log2Ceil (count .setConstant)) (log2Ceil (count .deref)) (log2Ceil (count .jump))
        (max (log2Ceil (count .keccak)) 9) := by
  have h6 : qkeccakSlotBits = 6 := by decide
  unfold committedSizeOf blockSum
  rw [h6, Nat.pow_add]
  ring

/-- **The committed size fits exactly when the stack does**: on the rows of an execution whose
tables' rows are their opcodes' counts, the committed size `witness?` checks is at most
`maxCommitted` exactly when the layout's stack log-size is at most `maxLogStack`. -/
theorem committed_le_iff_stackLog (logSize κ : Nat) (count : Opcode → Nat) :
    committedSizeOf logSize κ count ≤ maxCommitted ↔
      (placementsOf (columnKappas κ logSize (heightsOf [count .xor, count .mulNative,
        count .setConstant, count .deref, count .jump, count .keccak]))).2.1 ≤ Whir.maxLogStack := by
  have hh : heightsOf [count .xor, count .mulNative, count .setConstant, count .deref,
      count .jump, count .keccak] =
      [log2Ceil (count .xor), log2Ceil (count .mulNative), log2Ceil (count .setConstant),
        log2Ceil (count .deref), log2Ceil (count .jump), max (log2Ceil (count .keccak)) 9] := by
    simp [heightsOf, tableLogFloors, keccakMinStepsLog]
  rw [hh, placementsOf_stackLog, columnKappas_length, blockSum_eq, committedSizeOf_eq_blockSum,
    Nat.max_le, log2Ceil_le_iff]
  simp only [maxCommitted, Whir.maxLogStack, Whir.minLogStack]
  constructor
  · intro h; exact ⟨by decide, h⟩
  · intro h; exact h.2

/-! ## The witness -/

/-- The six tables' counts of a run, in the ensemble's order. -/
def countsOf (steps : Array Step) : List Nat :=
  [opCount steps .xor, opCount steps .mulNative, opCount steps .setConstant, opCount steps .deref,
    opCount steps .jump, opCount steps .keccak]

/-- **The statement's witness exists exactly when the stack fits**: on the public boundary, a
replay that ends in the final state with at most `2^30` steps, and tables whose rows are their
opcodes' counts, `witness?` makes a witness exactly when the stack of the layout of the run's
sizes has log-size at most `maxLogStack`. -/
theorem witness?_isSome_iff {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {steps : Array Step} (hlog : prog.logSize < 30) (hb : boundaryOK input t = true)
    (hrun : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps)
    (hsteps : steps.size ≤ 2 ^ 30)
    (hrows : (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps).tabs.toList.map
      (·.size) = countsOf steps) :
    (witness? prog input t).isSome ↔
      (placementsOf (columnKappas t.logMemorySize prog.logSize
        (heightsOf (countsOf steps)))).2.1 ≤ Whir.maxLogStack := by
  have hκ : minLogMem ≤ t.logMemorySize ∧ t.logMemorySize ≤ maxLogMem := by
    unfold boundaryOK at hb
    split_ifs at hb with h
    exact h
  have hr : ∀ r ∈ countsOf steps, r ≤ 2 ^ 30 := by
    intro r hr
    simp only [countsOf, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Array.countP_le_size).trans hsteps
  obtain ⟨L, hL, hLs⟩ := buildLayout_some prog hlog hκ.1 hκ.2 hr
  refine Iff.trans ?_ (committed_le_iff_stackLog prog.logSize t.logMemorySize (opCount steps))
  unfold witness?
  simp only [hb, ↓reduceIte, hrun, hrows, countsOf]
  split_ifs with hc
  · simp [hc, hL]
  · simp [hc]

end

end ProverAsm.Model.End
