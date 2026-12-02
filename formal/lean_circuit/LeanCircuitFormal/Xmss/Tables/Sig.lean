module

public import LeanCircuitFormal.Xmss.Tables.SigPath.Basic

/-!
# `xmss sig` flushes its vocabulary's tuples
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss Chains SigPath

theorem sigTable {tbl : Table}
    (h : TB.run "xmss sig" 16 shared16.cmap
      (xmssSigBody 16 (chanId 7) 1 (chanId 8) (chanId 9) chains16 sponge16) = .ok ((), tbl)) :
    tbl.rows = 16 ∧ tbl.logHeight = 4 ∧
      ∀ z < 16, ∀ r, RowOk tbl z r →
        rowFlushes .push tbl r = sigPushes z r ∧ rowFlushes .pull tbl r = sigPulls z r := by
  obtain ⟨st, hrun, hc⟩ := tbRun_ok h
  have hlog : log2Ceil 16 = 4 := log2Ceil_eq_of_toNat (b := 4) rfl
  simp only [Option.getD_none, hlog, xmssSigBody, run_bind, run_pure, TB.committedArray_run,
    TB.structureCol_run, TB.emit_run, TB.push_run, TB.pull_run,
    Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_cons, List.forIn_nil, Array.size_push,
    Array.size_append, Array.size_map, Array.size_range, Array.size_empty, Nat.reduceAdd,
    getElem!_map_range, Nat.reduceLT, CLAIM_LANES, Std.Legacy.Range.size, Nat.reduceSub,
    Nat.reduceDiv, range'_two, Nat.reduceBEq, ↓reduceIte, pair_getElem!_zero, pair_getElem!_one,
    extract_map_range, Nat.reduceLeDiff, Array.empty_append, zero_add, ChainsInfo.startTuple,
    ChainsInfo.endTuple, ChainsInfo.wireExponents, Bool.false_eq_true] at hrun
  obtain ⟨-, rfl⟩ := Prod.mk.inj hrun
  dsimp only at hc
  obtain ⟨hrows, hlh, hp⟩ := compileCleanTable_shape hc
  simp only [Array.toList_push, Array.toList_append, Array.toList_map, Array.toList_range] at hp
  refine ⟨hrows, hlh, fun z hz r hr ↦ ?_⟩
  have hz4 : z < 2 ^ 4 := hz
  have h20 : r 20 = gp z := by
    rw [rowOk_col hr hp (i := 20) rfl,
      structureEval_rowIds (b := 0) (s := 1) rfl rfl (by norm_num) hz4, Nat.zero_add, Nat.one_mul]
  have h21 : r 21 = gp (1 + 2 * z) := by
    rw [rowOk_col hr hp (i := 21) rfl]; exact structureEval_rowIds rfl rfl (by norm_num) hz4
  have h22 : r 22 = gp (130 * z) := by
    rw [rowOk_col hr hp (i := 22) rfl,
      structureEval_rowIds (b := 0) (s := 130) rfl rfl (by norm_num) hz4, Nat.zero_add]
  have h23 : r 23 = gp (64 + 130 * z) := by
    rw [rowOk_col hr hp (i := 23) rfl]; exact structureEval_rowIds rfl rfl (by norm_num) hz4
  have h24 : r 24 = gp (2 * z) := by
    rw [rowOk_col hr hp (i := 24) rfl,
      structureEval_rowIds (b := 0) (s := 2) rfl rfl (by norm_num) hz4, Nat.zero_add]
  have h25 : r 25 = gp (16 + 32 * z) := by
    rw [rowOk_col hr hp (i := 25) rfl]; exact structureEval_rowIds rfl rfl (by norm_num) hz4
  have h26 : r 26 = gp (2 + 2 * z) := by
    rw [rowOk_col hr hp (i := 26) rfl]; exact structureEval_rowIds rfl rfl (by norm_num) hz4
  have h27 : r 27 = gp (65 + 130 * z) := by
    rw [rowOk_col hr hp (i := 27) rfl]; exact structureEval_rowIds rfl rfl (by norm_num) hz4
  have h28 : r 28 = gp (129 + 130 * z) := by
    rw [rowOk_col hr hp (i := 28) rfl]; exact structureEval_rowIds rfl rfl (by norm_num) hz4
  have h29 : r 29 = gp (1 + 2 * z) := by
    rw [rowOk_col hr hp (i := 29) rfl]; exact structureEval_rowIds rfl rfl (by norm_num) hz4
  have h30 : r 30 = gp (32 + 32 * z) := by
    rw [rowOk_col hr hp (i := 30) rfl]; exact structureEval_rowIds rfl rfl (by norm_num) hz4
  have hk := lookupChannel_standardChannelMap shared16.publicId kch
  have hin0 : lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 := hk.2.1
  have hin1 : lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 := hk.2.2.1
  have hout0 : lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 := hk.2.2.2.1
  refine ⟨?_, ?_⟩ <;> rw [compileCleanTable_flushes hc _ r fun _ _ ↦ #[]] <;>
  simp only [toFlat_seq, List.filterMap_append, toFlat_pure, List.filterMap_nil, toFlat_keccakCall,
    flatTuples_flushDynamic, flatTuples_keccakInputs hin0 hin1,
    flatTuples_keccakOutputs_digest16 hout0, map_oneBlock14, map_oneBlock11] <;>
  simp only [sigPushes, sigPulls, sigMsg, sigChainKey, kin, kout0, List.range_succ, List.range_zero,
    List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append, List.append_nil,
    List.map_cons, List.map_nil, Array.toList_append, Array.toList_map, Array.toList_range,
    eval_colVar, eval_constWord, eval_add', word_zero, word_one, chains16, sponge16, Nat.reduceAdd,
    Nat.reduceMul, Nat.zero_add, Nat.add_zero, ↓reduceIte, reduceCtorEq, and_true, Option.map_none,
    Option.getD_none, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, getElem!_map_range,
    Nat.reduceLT]

end LeanCircuitFormal.Xmss

end
