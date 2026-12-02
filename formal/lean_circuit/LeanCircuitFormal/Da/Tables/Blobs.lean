module

public import LeanCircuitFormal.Da.Vocab
public import LeanCircuitFormal.Xmss.Tables.SigPath.Basic

/-!
# `da blobs` flushes its vocabulary's tuples and enforces `BlobsRow`
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open LeanVM.Parameters LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.FixedDa
open LeanCircuitFormal.Xmss (gp chanId kch shared16 RowOk gated)
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Xmss.SigPath

private theorem range'_four : List.range' 0 4 = [0, 1, 2, 3] := rfl

private theorem char2_eq_of_add_zero {x y : K} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, CharTwo.add_self_eq_zero] using this

private theorem char2_bool_of_sq_add_self {x : K} (h : x * x + x = 0) : x = 0 ∨ x = 1 := by
  have hmul : x * (x + 1) = 0 := by
    calc x * (x + 1) = x * x + x := by ring
      _ = 0 := h
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (char2_eq_of_add_zero h1)

theorem blobsTable {tbl : Table}
    (h : TB.run "da blobs" DA_MAX_ROWS.toUInt64 shared16.cmap
      (daBlobsBody blobRootCh activeCh countCh) = .ok ((), tbl)) :
    tbl.rows = 32 ∧ tbl.logHeight = 5 ∧
      ∀ z < 32, ∀ r, RowOk tbl z r →
        BlobsRow r ∧ rowFlushes .push tbl r = blobsPushes z r ∧
          rowFlushes .pull tbl r = blobsPulls z r := by
  have h32 : DA_MAX_ROWS.toUInt64 = 32 := rfl
  have hlog : log2Ceil 32 = 5 := log2Ceil_eq_of_toNat (b := 5) rfl
  rw [h32] at h
  obtain ⟨st, hrun, hc⟩ := tbRun_ok h
  simp only [Option.getD_none, daBlobsBody, DA_MAX_ROWS, show Nat.toUInt64 32 = 32 from rfl, hlog,
    run_bind, run_pure, TB.committedArray_run, TB.boolean_run, TB.structureCol_run,
    TB.constrain_run, TB.pull_run, TB.push_run, TB.flush_run,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero, Nat.add_one_sub_one,
    Nat.div_one, range'_four, List.forIn_cons, List.forIn_nil, Array.empty_append, Array.size_empty,
    Array.size_push, Array.size_map, Array.size_range, Nat.reduceAdd, getElem!_map_range,
    Nat.reduceLT, zero_add] at hrun
  obtain ⟨-, rfl⟩ := Prod.mk.inj hrun
  dsimp only at hc
  obtain ⟨hrows, hlh, hp⟩ := compileCleanTable_shape hc
  simp only [Array.toList_push, Array.toList_map, Array.toList_range,
    show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] at hp
  refine ⟨hrows, hlh, fun z hz r hr ↦ ?_⟩
  have hz5 : z < 2 ^ 5 := hz
  have h7 : r 7 = gp z := by
    rw [rowOk_col hr hp (i := 7) rfl,
      structureEval_rowIds (b := 0) (s := 1) rfl rfl (by norm_num) hz5, Nat.zero_add, Nat.one_mul]
  have h8 : r 8 = gp (z + 1) := by
    rw [rowOk_col hr hp (i := 8) rfl,
      structureEval_rowIds (b := 1) (s := 1) rfl rfl (by norm_num) hz5, Nat.one_mul, Nat.add_comm]
  have h9 : r 9 = word (z + 1).toUInt64 := by
    rw [rowOk_col hr hp (i := 9) rfl,
      structureEval_byLowBits_of_size (bits := 5) (by decide) (by simp)]
    simp [Nat.mod_eq_of_lt hz, Array.getD_eq_getD_getElem?, hz]
  have data : ProverData K := fun _ _ ↦ #[]
  have hcon := compileCleanTable_constraints hc r data hr.constraints
  simp only [toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_assertZero, toFlat_pure,
    List.nil_append, constraintsHoldFlat_flushDynamic, and_true, eval_colVar, eval_constWord,
    eval_add', eval_mul', word_one, and_assoc] at hcon
  obtain ⟨hb4, hb5, hb6, hmono, htr, hp0, hp1, hp2, hp3⟩ := hcon
  have h4 := char2_bool_of_sq_add_self hb4
  have h5 := char2_bool_of_sq_add_self hb5
  have h6 := char2_bool_of_sq_add_self hb6
  have hMonoImpl : r 4 = 0 → r 5 = 0 := by
    intro h0; rw [h0, zero_add, mul_one] at hmono; exact hmono
  have hBlobsRow : BlobsRow r := by
    refine ⟨h4, h5, h6, hMonoImpl, ?_, ?_⟩
    · constructor
      · intro h6_1
        rcases h4 with h4_0 | h4_1
        · have h5_0 := hMonoImpl h4_0
          rw [h6_1, h4_0, h5_0, add_zero, add_zero] at htr
          exact absurd htr one_ne_zero
        · rcases h5 with h5_0 | h5_1
          · exact ⟨h4_1, h5_0⟩
          · rw [h6_1, h4_1, h5_1, CharTwo.add_self_eq_zero, zero_add] at htr
            exact absurd htr one_ne_zero
      · rintro ⟨h4_1, h5_0⟩
        rw [h4_1, h5_0, add_zero] at htr
        exact char2_eq_of_add_zero htr
    · intro h4_0 l hl
      rw [h4_0, zero_add, one_mul] at hp0 hp1 hp2 hp3
      interval_cases l
      · exact char2_eq_of_add_zero hp0
      · exact char2_eq_of_add_zero hp1
      · exact char2_eq_of_add_zero hp2
      · exact char2_eq_of_add_zero hp3
  refine ⟨hBlobsRow, ?_, ?_⟩ <;>
  rw [compileCleanTable_flushes hc _ r data] <;>
  simp only [toFlat_seq, List.filterMap_append, toFlat_pure, toFlat_assertZero,
    List.filterMap_cons, List.filterMap_nil, flatTuple_assert, flatTuples_flushDynamic] <;>
  simp only [blobsPushes, blobsPulls, gated, List.nil_append, List.cons_append, List.append_nil,
    List.map_cons, List.map_nil, Array.toList_append, Array.toList_map, Array.toList_range,
    show List.range 4 = [0, 1, 2, 3] from rfl, eval_colVar, eval_constWord, Option.map_none,
    Option.map_some, Option.getD_none, Option.getD_some, ↓reduceIte, reduceCtorEq, false_and,
    true_and, and_true, h7, h8, h9]

end LeanCircuitFormal.Da

end
