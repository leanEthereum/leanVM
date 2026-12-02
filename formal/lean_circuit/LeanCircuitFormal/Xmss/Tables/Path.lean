module

public import LeanCircuitFormal.Xmss.Tables.SigPath.Basic

/-!
# `xmss path` flushes its vocabulary's tuples
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss Chains SigPath

theorem pathTable {tbl : Table}
    (h : TB.run "xmss path" 512 shared16.cmap
      (xmssPathBody 512 33 (chanId 8) (chanId 9) sponge16) = .ok ((), tbl)) :
    tbl.rows = 512 ∧ tbl.logHeight = 9 ∧
      ∀ z < 512, ∀ r, RowOk tbl z r →
        PathRow r ∧ rowFlushes .push tbl r = pathPushes z r ∧
          rowFlushes .pull tbl r = pathPulls z r := by
  obtain ⟨st, hrun, hc⟩ := tbRun_ok h
  have hlog : log2Ceil 512 = 9 := log2Ceil_eq_of_toNat (b := 9) rfl
  simp only [Option.getD_none, hlog, xmssPathBody, run_bind, TB.committed_run,
    TB.boolean_run, TB.committedArray_run, TB.structureCol_run, TB.emit_run, TB.flush_run,
    TB.push_run, Array.size_push, Array.size_append, Array.size_map, Array.size_range,
    Array.size_empty, Nat.reduceAdd, getElem!_map_range, Nat.reduceLT, zero_add] at hrun
  obtain ⟨-, rfl⟩ := Prod.mk.inj hrun
  dsimp only at hc
  obtain ⟨hrows, hlh, hp⟩ := compileCleanTable_shape hc
  simp only [Array.toList_push, Array.toList_append, Array.toList_map, Array.toList_range] at hp
  refine ⟨hrows, hlh, fun z hz r hr ↦ ?_⟩
  have hz9 : z < 2 ^ 9 := hz
  have h10 : r 10 =
      word (address TWEAK_NODE 0 ((z % 16 + 1).toUInt64 ||| layerHi (z % 32 / 16)) 0) := by
    rw [rowOk_col hr hp (i := 10) rfl,
      structureEval_byLowBits_of_size (bits := 5) (by norm_num) (by simp)]
    have hm : z % 32 < 32 := Nat.mod_lt _ (by norm_num)
    simp only [Array.size_map, Array.size_range, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_range, hm, ↓reduceIte, Option.map_some, Option.getD_some,
      Nat.mod_mod_of_dvd z (by norm_num : 16 ∣ 32)]
  have h11 : r 11 = ind (z % 16 = 0) := by
    rw [rowOk_col hr hp (i := 11) rfl, structureEval_pattern (by norm_num)]
    simp only [ind, UInt64.toNat_zero, Nat.zero_mod, Nat.reducePow]
  have h12 : r 12 = ind (z % 16 ≠ 0) := by
    rw [rowOk_col hr hp (i := 12) rfl, structureEval_add (isSeparable_constant 1)
      (isSeparable_pattern 0 4), structureEval_constant, structureEval_pattern (by norm_num)]
    by_cases h16 : z % 16 = 0 <;> simp [ind, h16, word_one, CharTwo.add_self_eq_zero]
  have h13 : r 13 = gp (33 + z) := by
    rw [rowOk_col hr hp (i := 13) rfl, structureEval_rowIds (b := 33) (s := 1) rfl rfl (by norm_num)
      hz9, Nat.one_mul]
  have h14 : r 14 = gp (z / 16) := by
    rw [rowOk_col hr hp (i := 14) rfl,
      structureEval_highSteps (b := 0) (c := 1) rfl rfl (by norm_num) hz (by norm_num),
      Nat.zero_add, Nat.one_mul]
  have h15 : r 15 = gp (6696 + 8 * (z / 16)) := by
    rw [rowOk_col hr hp (i := 15) rfl]
    exact structureEval_highSteps rfl rfl (by norm_num) hz (by norm_num)
  have h16 : r 16 = gp z := by
    rw [rowOk_col hr hp (i := 16) rfl,
      structureEval_rowIds (b := 0) (s := 1) rfl rfl (by norm_num) hz9, Nat.zero_add, Nat.one_mul]
  have h17 : r 17 = gp (z + 1) := by
    rw [rowOk_col hr hp (i := 17) rfl,
      structureEval_rowIds (b := 1) (s := 1) rfl rfl (by norm_num) hz9, Nat.one_mul, Nat.add_comm]
  have hcon := compileCleanTable_constraints hc r (fun _ _ ↦ #[]) hr.constraints
  simp only [toFlat_seq, constraintsHoldFlat_append, toFlat_keccakCall,
    constraintsHoldFlat_keccakInputs, constraintsHoldFlat_keccakOutputs,
    constraintsHoldFlat_flushDynamic, constraintsHoldFlat_assertZero, and_true] at hcon
  have hbit : r 0 * r 0 + r 0 = 0 := hcon.2
  have hk := lookupChannel_standardChannelMap shared16.publicId kch
  have hin0 : lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 := hk.2.1
  have hin1 : lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 := hk.2.2.1
  have hout0 : lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 := hk.2.2.2.1
  refine ⟨⟨eq_zero_or_one_of_sq_add hbit⟩, ?_, ?_⟩ <;>
  rw [compileCleanTable_flushes hc _ r fun _ _ ↦ #[]] <;>
  simp only [toFlat_seq, List.filterMap_append, toFlat_pure, List.filterMap_nil, toFlat_keccakCall,
    toFlat_assertZero, List.filterMap_cons, flatTuple_assert, flatTuples_flushDynamic,
    flatTuples_keccakInputs hin0 hin1, flatTuples_keccakOutputs_digest16 hout0, map_oneBlock14,
    map_oneBlock11] <;>
  simp only [pathPushes, pathPulls, pathMsg, pathIndex, gated, kin, kout0, List.range_succ,
    List.range_zero, List.nil_append, List.cons_append, List.append_nil, List.append_assoc,
    List.map_cons, List.map_nil, eval_colVar, eval_constWord, eval_add', eval_mul', word_zero,
    Nat.reduceAdd,
    ↓reduceIte, reduceCtorEq, false_and, true_and, and_true, Option.map_none, Option.getD_none,
    Option.map_some, Option.getD_some, h10, h11, h12, h13, h14, h15, h16, h17, getElem!_map_range,
    Nat.reduceLT]

end LeanCircuitFormal.Xmss

end
