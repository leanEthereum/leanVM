module

public import LeanCircuitFormal.Xmss.Tables.ClaimsStmt.ClaimLemmas

/-!
# `claim list` flushes its vocabulary's tuples
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss Claims

theorem claimsTable {info : ClaimListInfo} {tbl : Table} {ch' : Channels} {reqs' : Requests}
    (h : buildClaimList shared16 { next := 12 } (chanId 7) { next := 6945 } 16 =
      .ok (info, tbl, ch', reqs')) :
    info = { claims := 16, blocks := 8, requests := 6945 } ∧ ch' = { next := 13 } ∧
      reqs' = { next := 6953 } ∧ tbl.rows = 8 ∧ tbl.logHeight = 3 ∧
      ∀ z < 8, ∀ r, RowOk tbl z r →
        ClaimsRow z r ∧ rowFlushes .push tbl r = claimsPushes z r ∧
          rowFlushes .pull tbl r = claimsPulls z r := by
  have hb : log2Ceil 8 = 3 := log2Ceil_eq_of_toNat (by decide)
  unfold buildClaimList at h
  rw [show CLAIM_LANES.toUInt64 * 16 = 128 by decide] at h
  dsimp only at h
  rw [show 8 * (128 : UInt64) / 136 + 1 = 8 by decide, hb] at h
  simp only [Requests.take, Channels.fresh] at h
  rw [show gpowWord ((1 : UInt64) <<< 40 ||| 12 + 1) = chanId 13 from rfl] at h
  obtain ⟨⟨u, tbl'⟩, hrun, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, ?_⟩
  obtain ⟨st, hst, hc⟩ := tbRun_ok hrun
  clear hrun
  simp only [RATE_LANES, STATE_LANES, CLAIM_LANES, UInt64.reduceSub, bind_pure_comp,
    Array.forIn_yield_eq_foldlM, id_map', ← Array.foldlM_toList, UInt64.reduceMul,
    UInt64.reduceToNat, beq_iff_eq, Nat.add_one_sub_one, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.reduceSub, Nat.reduceAdd, Nat.div_one, List.range'_succ,
    List.range'_zero, List.forIn_yield_eq_foldlM, List.foldlM_cons, ↓reduceIte, List.foldlM_nil,
    bind_pure, lt_self_iff_false, decide_false, Nat.reduceShiftLeft, ge_iff_le, Bool.false_and,
    Bool.false_eq_true, Nat.toUInt64_eq, min_self, Nat.toString_eq_repr, add_tsub_cancel_right,
    tsub_zero, zero_add, mul_zero, Nat.reduceDiv, UInt64.reduceOfNat, List.forIn_cons, zero_le,
    mul_one, UInt64.toNat_zero, Nat.ofNat_pos, gate_allZero, Array.take_eq_extract,
    Nat.one_le_ofNat, UInt64.ofNat_one, Nat.reduceLeDiff, Nat.reduceMul, List.forIn_nil,
    bind_assoc, bind_map_left, Nat.one_lt_ofNat, Nat.reduceLT, Nat.div_self, Nat.lt_add_one,
    Std.le_refl, tsub_self, inf_of_le_left, gate_allZero_empty, pure_bind, map_bind,
    Option.getD_none, Chains.run_bind, TB.committedArray_run, List.size_toArray, List.length_nil,
    Array.empty_append, getElem!_map_range, Array.size_map, Array.size_range, Array.size_append,
    Array.toList_map, Array.toList_range, List.range_eq_range', List.map_cons, List.map_nil,
    TB.structureCol_run, Array.size_push, TB.constrain_run, TB.flush_run, TB.emit_run] at hst
  cases hst
  obtain ⟨hrows, hlh, hpre⟩ := compileCleanTable_shape hc
  refine ⟨hrows, hlh.trans hb, ?_⟩
  intro z hz r hrow
  simp only [Array.push_eq_append, Array.append_assoc, List.append_toArray, List.cons_append,
    List.nil_append] at hpre
  clear h
  have hS := structCol_append hpre hrow (n := 49) (by simp)
  have hz3 : z < 2 ^ 3 := hz
  have r49 : r 49 = ind (z ≠ 0) := (hS 0 _ rfl (by simp) _ rfl).trans
    ((structureEval_notFirst (by norm_num) hz3).trans (by by_cases h0 : z = 0 <;> simp [h0, ind]))
  have r50 : r 50 = ind (z = 7) := (hS 1 _ rfl (by simp) _ rfl).trans
    ((structureEval_pattern (by norm_num) z).trans (by simp [Nat.mod_eq_of_lt hz, ind]))
  have r51 : r 51 = ind (z = 0) := (hS 2 _ rfl (by simp) _ rfl).trans
    ((structureEval_pattern (by norm_num) z).trans (by simp [Nat.mod_eq_of_lt hz, ind]))
  have r52 : r 52 = ind (z < 7) := (hS 3 _ rfl (by simp) _ rfl).trans
    ((structureEval_lessThan (by norm_num) (by decide) hz3).trans (by simp [ind]))
  have r53 : r 53 = gp z := (hS 4 _ rfl (by simp) _ rfl).trans
    ((structureEval_gpowIndex (by norm_num) hz3).trans (by rw [word_two_pow_mod]; simp))
  have r54 : r 54 = gp (1 + z) := (hS 5 _ rfl (by simp) _ rfl).trans
    ((structureEval_gpowIndex (by norm_num) hz3).trans (by rw [word_two_pow_mod]; simp))
  have r55 : r 55 = gp (6945 + z) := (hS 6 _ rfl (by simp) _ rfl).trans
    ((structureEval_gpowIndex (by norm_num) hz3).trans (by rw [word_two_pow_mod]; simp))
  have r56 : r 56 = gp (6944 + z) := (hS 7 _ rfl (by simp) _ rfl).trans
    ((structureEval_gpowIndex (by norm_num) hz3).trans (by rw [word_two_pow_mod]; simp))
  have g0 : r 57 = ind (z = 0) := (hS 8 _ rfl (by simp) _ rfl).trans (gate_eval 0 hz (by decide))
  have i0 : r 58 = gp 0 := (hS 9 _ rfl (by simp) _ rfl).trans (id_eval 0 z)
  have g1 : r 59 = ind (z = 0) := (hS 10 _ rfl (by simp) _ rfl).trans (gate_eval 0 hz (by decide))
  have i1 : r 60 = gp 1 := (hS 11 _ rfl (by simp) _ rfl).trans (id_eval 1 z)
  have g2 : r 61 = ind (z = 0) := (hS 12 _ rfl (by simp) _ rfl).trans (gate_eval 0 hz (by decide))
  have i2 : r 62 = gp 2 := (hS 13 _ rfl (by simp) _ rfl).trans (id_eval 2 z)
  have g3 : r 63 = ind (z = 1) := (hS 14 _ rfl (by simp) _ rfl).trans (gate_eval 1 hz (by decide))
  have i3 : r 64 = gp 3 := (hS 15 _ rfl (by simp) _ rfl).trans (id_eval 3 z)
  have g4 : r 65 = ind (z = 1) := (hS 16 _ rfl (by simp) _ rfl).trans (gate_eval 1 hz (by decide))
  have i4 : r 66 = gp 4 := (hS 17 _ rfl (by simp) _ rfl).trans (id_eval 4 z)
  have g5 : r 67 = ind (z = 2) := (hS 18 _ rfl (by simp) _ rfl).trans (gate_eval 2 hz (by decide))
  have i5 : r 68 = gp 5 := (hS 19 _ rfl (by simp) _ rfl).trans (id_eval 5 z)
  have g6 : r 69 = ind (z = 2) := (hS 20 _ rfl (by simp) _ rfl).trans (gate_eval 2 hz (by decide))
  have i6 : r 70 = gp 6 := (hS 21 _ rfl (by simp) _ rfl).trans (id_eval 6 z)
  have g7 : r 71 = ind (z = 3) := (hS 22 _ rfl (by simp) _ rfl).trans (gate_eval 3 hz (by decide))
  have i7 : r 72 = gp 7 := (hS 23 _ rfl (by simp) _ rfl).trans (id_eval 7 z)
  have g8 : r 73 = ind (z = 3) := (hS 24 _ rfl (by simp) _ rfl).trans (gate_eval 3 hz (by decide))
  have i8 : r 74 = gp 8 := (hS 25 _ rfl (by simp) _ rfl).trans (id_eval 8 z)
  have g9 : r 75 = ind (z = 4) := (hS 26 _ rfl (by simp) _ rfl).trans (gate_eval 4 hz (by decide))
  have i9 : r 76 = gp 9 := (hS 27 _ rfl (by simp) _ rfl).trans (id_eval 9 z)
  have g10 : r 77 = ind (z = 4) := (hS 28 _ rfl (by simp) _ rfl).trans (gate_eval 4 hz (by decide))
  have i10 : r 78 = gp 10 := (hS 29 _ rfl (by simp) _ rfl).trans (id_eval 10 z)
  have g11 : r 79 = ind (z = 5) := (hS 30 _ rfl (by simp) _ rfl).trans (gate_eval 5 hz (by decide))
  have i11 : r 80 = gp 11 := (hS 31 _ rfl (by simp) _ rfl).trans (id_eval 11 z)
  have g12 : r 81 = ind (z = 5) := (hS 32 _ rfl (by simp) _ rfl).trans (gate_eval 5 hz (by decide))
  have i12 : r 82 = gp 12 := (hS 33 _ rfl (by simp) _ rfl).trans (id_eval 12 z)
  have g13 : r 83 = ind (z = 6) := (hS 34 _ rfl (by simp) _ rfl).trans (gate_eval 6 hz (by decide))
  have i13 : r 84 = gp 13 := (hS 35 _ rfl (by simp) _ rfl).trans (id_eval 13 z)
  have g14 : r 85 = ind (z = 6) := (hS 36 _ rfl (by simp) _ rfl).trans (gate_eval 6 hz (by decide))
  have i14 : r 86 = gp 14 := (hS 37 _ rfl (by simp) _ rfl).trans (id_eval 14 z)
  have g15 : r 87 = ind (z = 7) := (hS 38 _ rfl (by simp) _ rfl).trans (gate_eval 7 hz (by decide))
  have i15 : r 88 = gp 15 := (hS 39 _ rfl (by simp) _ rfl).trans (id_eval 15 z)
  have hcon := compileCleanTable_constraints hc r noData hrow.constraints
  simp only [toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_assertZero, toFlat_pure,
    List.nil_append, constraintsHoldFlat_flushDynamic, constraintsHoldFlat_keccakInputs,
    constraintsHoldFlat_keccakOutputs, and_true, Chains.eval_colVar,
    Chains.eval_constWord, Chains.eval_add', Chains.eval_mul'] at hcon
  obtain ⟨hi0, hi1, ho0, ho1, ho2⟩ : lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 ∧
      lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 ∧
      lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 ∧
      lookupChannel shared16.cmap "keccak_out_1" = .ok kch.out1 ∧
      lookupChannel shared16.cmap "keccak_out_2" = .ok kch.out2 :=
    (lookupChannel_standardChannelMap _ _).2
  have hfl := fun dir ↦ compileCleanTable_flushes hc dir r noData
  simp only [toFlat_seq, List.filterMap_append, toFlat_pure, toFlat_assertZero, List.filterMap_cons,
    List.filterMap_nil, flatTuple_assert, flatTuples_flushDynamic, flatTuples_keccakInputs hi0 hi1,
    flatTuples_keccakOutputs_full ho0 ho1 ho2, List.nil_append, List.append_nil, Option.map_none,
    Option.map_some, Option.getD_none, Option.getD_some, Chains.eval_colVar] at hfl
  have hpush := hfl .push
  have hpull := hfl .pull
  clear hfl hc
  simp only [reduceCtorEq, true_and, false_and, and_true, ↓reduceIte, List.nil_append,
    List.append_nil] at hpush hpull
  simp (disch := omega) only [Array.toList_append, List.cons_append,
    List.nil_append, extract_claim, toList_extract_map_range, Array.toList_map, Array.toList_range,
    List.map_map, Function.comp_def, map_claimsInput, map_claimsInput₀, map_getElem!_map_range,
    map_getElem!_map_range₀, Chains.eval_colVar, Chains.eval_constWord, Nat.sub_zero, Nat.zero_add,
    List.map_cons] at hpush hpull
  refine ⟨⟨fun hz0 l hl ↦ ?_, fun hz7 l hl1 hl2 ↦ ?_⟩, ?_, ?_⟩
  · subst hz0
    simp only [r51, ind, ↓reduceIte, one_mul] at hcon
    interval_cases l <;> simp only [Nat.reduceAdd, hcon]
  · subst hz7
    simp only [r50, ind, ↓reduceIte, one_mul, add_eq_zero_iff_eq'] at hcon
    interval_cases l <;> simp only [hcon, ↓reduceIte, Nat.reduceEqDiff]
  · rw [hpush]
    have c0 : claimsOfRow 0 = [0, 1, 2] := by decide
    have c1 : claimsOfRow 1 = [3, 4] := by decide
    have c2 : claimsOfRow 2 = [5, 6] := by decide
    have c3 : claimsOfRow 3 = [7, 8] := by decide
    have c4 : claimsOfRow 4 = [9, 10] := by decide
    have c5 : claimsOfRow 5 = [11, 12] := by decide
    have c6 : claimsOfRow 6 = [13, 14] := by decide
    have c7 : claimsOfRow 7 = [15] := by decide
    clear hpush hpull hcon
    interval_cases z <;>
      simp only [claimsPushes, gated, c0, c1, c2, c3, c4, c5, c6, c7, r52, r54,
        g0, i0, g1, i1, g2, i2, g3, i3, g4, i4, g5, i5, g6, i6, g7, i7, g8, i8, g9, i9, g10, i10,
        g11, i11, g12, i12, g13, i13, g14, i14, g15, i15, ind, ↓reduceIte, Nat.reduceEqDiff,
        Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, zero_ne_one, List.map_cons, List.map_nil, List.nil_append, List.cons_append, Nat.zero_add]
  · rw [hpull]
    simp only [claimsPulls, gated, kin, kout0, kout1, kout2, r49, r53, r55, r56]

end LeanCircuitFormal.Xmss

end
