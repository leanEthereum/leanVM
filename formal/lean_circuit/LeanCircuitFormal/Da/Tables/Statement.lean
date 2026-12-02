module

public import LeanCircuitFormal.Da.Vocab
public import LeanCircuitFormal.Xmss.Tables.ClaimsStmt.Common

/-!
# `statement` flushes `daStmtPulls` for `FixedDa`
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.FixedDa LeanCircuitFormal.Xmss

theorem daStmtTable {req : UInt64} {tbl : Table} {reqs' : Requests}
    (h : buildStatement shared16 { next := 69634 }
      #[.constant emptyListDigest, .constant emptyListDigest, .list 4097] = .ok (req, tbl, reqs')) :
    req = 69634 ∧ reqs' = { next := 69635 } ∧ tbl.rows = 1 ∧ tbl.logHeight = 0 ∧
      ∀ r, RowOk tbl 0 r → rowFlushes .push tbl r = [] ∧ rowFlushes .pull tbl r = daStmtPulls r := by
  unfold buildStatement at h
  obtain ⟨⟨u, tbl'⟩, hrun, h⟩ := except_bind_ok h
  cases h
  obtain ⟨st, hst, hc⟩ := tbRun_ok hrun
  simp only [List.size_toArray, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
    List.getElem!_toArray, List.getElem!_eq_getElem?_getD, Array.forIn_pure_yield_eq_foldl,
    Array.foldl_push_eq_append, bind_pure_comp, map_pure, Nat.toString_eq_repr,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero, Nat.add_one_sub_one,
    Nat.div_one, List.range'_succ, List.range'_zero, List.forIn_pure_yield_eq_foldl,
    List.foldl_cons, List.foldl_nil, List.forIn_cons, Nat.ofNat_pos, getElem?_pos,
    List.getElem_cons_zero, Option.getD_some, Nat.one_lt_ofNat, List.getElem_cons_succ,
    Nat.lt_add_one, List.forIn_nil, pure_bind,
    Array.append_assoc, bind_assoc, bind_map_left, Option.getD_none,
    TB.committedArray_run, Array.empty_append, TB.emit_run, Chains.run_bind, Array.size_map,
    Array.size_range, getElem!_pos, Array.getElem_map, Array.getElem_range, add_zero,
    Nat.reduceLT] at hst
  cases hst
  obtain ⟨hrows, hlh, -⟩ := compileCleanTable_shape hc
  refine ⟨rfl, rfl, hrows, hlh.trans (by decide), fun r _ ↦ ?_⟩
  have hf := fun dir ↦ compileCleanTable_flushes hc dir r noData
  simp only [toFlat_seq, toFlat_pure, toFlat_keccakCall, List.filterMap_append, channel_pull,
    List.nil_append] at hf
  obtain ⟨hp, hi0, hi1, ho0, ho1, -⟩ : lookupChannel shared16.cmap "public" = .ok (chanId 1) ∧
      lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 ∧
      lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 ∧
      lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 ∧
      lookupChannel shared16.cmap "keccak_out_1" = .ok kch.out1 ∧
      lookupChannel shared16.cmap "keccak_out_2" = .ok kch.out2 :=
    lookupChannel_standardChannelMap _ _
  simp only [flatTuples_flushChan, flatTuples_keccakInputs hi0 hi1,
    flatTuples_keccakOutputs_wide ho0 ho1] at hf
  have hname : publicChan.name = "public" := rfl
  constructor
  · simp [hf]
  · rw [hf]
    simp (disch := omega) only [Option.map_none, Option.getD_none, and_self, ↓reduceIte, hname, hp,
      map_getElem!_map_range, map_getElem!_map_range₀, map_eval_oneBlockExpr,
      map_eval_oneBlockExpr₀, Chains.eval_constWord, word_gpow, Chains.eval_colVar]
    simp only [daStmtPulls, daStmtMsg, kin, kout0, kout1, stmtReq, Array.toList_append,
      Array.toList_push, Array.toList_map, List.map_append, List.map_map, Function.comp_def,
      Chains.eval_constWord, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, Vector.toList_mk, Chains.eval_colVar, UInt64.reduceToNat]
    have hd : ("public" = "dynamic") = False := by decide
    simp only [hd, ↓reduceIte, Except.toOption, Option.toList, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append]
    rfl

end LeanCircuitFormal.Da

end
