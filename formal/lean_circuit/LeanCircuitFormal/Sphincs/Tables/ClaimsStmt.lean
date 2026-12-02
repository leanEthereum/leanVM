module

public import LeanCircuitFormal.Sphincs.Tables.Common
public import LeanCircuitFormal.Xmss.Tables.ClaimsStmt.ClaimLemmas

/-!
# `claim list` (`2` rows) and `statement` (`1` row) for `buildSphincsCircuit 4`
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Sphincs LeanCircuitFormal.Xmss
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Xmss.Claims LeanCircuitFormal.Sphincs.Tables

/-! ## Table 8: `claim list` (`2` rows, `4` claims) -/

private theorem lessThan_two : Structure.lessThan 2 1 = Structure.constant 1 := by decide
private theorem lessThan_zero1 : Structure.lessThan 0 1 = .separable #[] := by decide

private theorem gate1_eval (c : UInt64) {z : Nat} (hz : z < 2) (hc : c.toNat < 2) :
    structureEval ((Structure.pattern c 1).times (Structure.lessThan 2 1)) z = ind (z = c.toNat) := by
  rw [structureEval_times (by simp) (by simp), structureEval_pattern (by norm_num), lessThan_two,
    structureEval_constant, word_one, mul_one, show (2 : Nat) ^ 1 = 2 from rfl, Nat.mod_eq_of_lt hz,
    Nat.mod_eq_of_lt hc]
  rfl

private theorem gate1_allZero (c : UInt64) (hc : c.toNat < 2) :
    ((Structure.pattern c 1).times (Structure.lessThan 2 1)).allZero 1 = false := by
  have hm : mulKWord 1 1 = 1 := word_injective (by rw [word_mulKWord, word_one, mul_one])
  have hst : (Structure.pattern c 1).times (Structure.lessThan 2 1) = .separable
      #[Separable.times { coeff := 1, factors := (Array.range 1).map fun k ↦
        if (c >>> k.toUInt64) &&& 1 == 0 then ((1 : UInt64), (0 : UInt64)) else (0, 1) }
        { coeff := 1, factors := #[] }] := by
    rw [lessThan_two]
    simp [Structure.times, Structure.pattern, Structure.constant, Separable.times, hm]
  have hv : structureEval ((Structure.pattern c 1).times (Structure.lessThan 2 1)) c.toNat ≠ 0 := by
    rw [gate1_eval c hc hc]
    simp [ind]
  rw [hst] at hv ⊢
  exact allZero_eq_false (by omega) (by norm_num) (by simp [Separable.times]) hv

private theorem gate1_allZero_empty (c : UInt64) :
    ((Structure.pattern c 1).times (Structure.lessThan 0 1)).allZero 1 = true := by
  rw [lessThan_zero1]
  exact allZero_empty 1

theorem sphincsClaimsTable {info : ClaimListInfo} {tbl : Table} {ch' : Channels} {reqs' : Requests}
    (h : buildClaimList shared16 { next := 21 } claimCh4 { next := 3597 } 4 =
      .ok (info, tbl, ch', reqs')) :
    info = claims4 ∧ ch' = { next := 22 } ∧ reqs' = { next := 3599 } ∧
      tbl.rows = 2 ∧ tbl.logHeight = 1 ∧
      ∀ z < 2, ∀ r, RowOk tbl z r →
        SphincsClaimsRow z r ∧
        rowFlushes .push tbl r = sphincsClaimsPushes z r ∧
        rowFlushes .pull tbl r = sphincsClaimsPulls z r := by
  have hb : log2Ceil 2 = 1 := log2Ceil_eq_of_toNat (by decide)
  unfold buildClaimList at h
  rw [show CLAIM_LANES.toUInt64 * 4 = 32 by decide] at h
  dsimp only at h
  rw [show 8 * (32 : UInt64) / 136 + 1 = 2 by decide, hb] at h
  simp only [Requests.take, Channels.fresh] at h
  rw [show gpowWord ((1 : UInt64) <<< 40 ||| 21 + 1) = chanId 22 from rfl] at h
  obtain ⟨⟨u, tbl'⟩, hrun, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, ?_⟩
  obtain ⟨st, hst, hc⟩ := tbRun_ok hrun
  clear hrun
  have hlt_0 : ((Structure.pattern 0 1).times (Structure.lessThan 2 1)).allZero 1 = false :=
    gate1_allZero 0 (by decide)
  have hlt_1 : ((Structure.pattern 1 1).times (Structure.lessThan 2 1)).allZero 1 = false :=
    gate1_allZero 1 (by decide)
  simp only [RATE_LANES, STATE_LANES, CLAIM_LANES, UInt64.reduceSub, bind_pure_comp,
    Array.forIn_yield_eq_foldlM, id_map', ← Array.foldlM_toList, UInt64.reduceMul,
    UInt64.reduceToNat, beq_iff_eq, Nat.add_one_sub_one, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.reduceSub, Nat.reduceAdd, Nat.div_one, List.range'_succ,
    List.range'_zero, List.forIn_yield_eq_foldlM, List.foldlM_cons, ↓reduceIte, List.foldlM_nil,
    bind_pure, decide_false, decide_true, Bool.true_and, Bool.false_eq_true,
    Nat.reduceShiftLeft, ge_iff_le,
    Nat.toUInt64_eq, Nat.toString_eq_repr, add_tsub_cancel_right,
    tsub_zero, zero_add, mul_zero, Nat.reduceDiv, UInt64.reduceOfNat, List.forIn_cons, zero_le,
    Nat.ofNat_pos, Array.take_eq_extract,
    Nat.one_le_ofNat, UInt64.ofNat_one, Nat.reduceLeDiff, Nat.reduceMul, List.forIn_nil,
    bind_assoc, bind_map_left, Nat.reduceLT, Nat.div_self, Nat.lt_add_one,
    Std.le_refl, tsub_self, pure_bind, map_bind,
    Option.getD_none, Chains.run_bind, TB.committedArray_run, List.size_toArray, List.length_nil,
    Array.empty_append, getElem!_map_range, Array.size_map, Array.size_range, Array.size_append,
    Array.toList_map, Array.toList_range, List.range_eq_range', List.map_cons, List.map_nil,
    TB.structureCol_run, Array.size_push, TB.constrain_run, TB.flush_run, TB.emit_run,
    hlt_0, hlt_1, gate1_allZero_empty, Nat.min_def] at hst
  cases hst
  obtain ⟨hrows, hlh, hpre⟩ := compileCleanTable_shape hc
  refine ⟨hrows, hlh.trans hb, ?_⟩
  intro z hz r hrow
  simp only [Array.push_eq_append, Array.append_assoc, List.append_toArray, List.cons_append,
    List.nil_append] at hpre
  clear h
  have hS := structCol_append hpre hrow (n := 49) (by simp)
  have hz1 : z < 2 ^ 1 := hz
  have r49 : r 49 = ind (z = 1) := (hS 0 _ rfl (by simp) _ rfl).trans
    ((structureEval_notFirst (by norm_num) hz1).trans (by interval_cases z <;> simp [ind]))
  have r50 : r 50 = ind (z = 1) := (hS 1 _ rfl (by simp) _ rfl).trans
    ((structureEval_pattern (by norm_num) z).trans (by interval_cases z <;> simp [ind]))
  have r51 : r 51 = ind (z = 0) := (hS 2 _ rfl (by simp) _ rfl).trans
    ((structureEval_pattern (by norm_num) z).trans (by interval_cases z <;> simp [ind]))
  have r52 : r 52 = ind (z = 0) := (hS 3 _ rfl (by simp) _ rfl).trans
    ((structureEval_lessThan (by norm_num) (by decide) hz1).trans (by interval_cases z <;> simp [ind]))
  have r53 : r 53 = gp z := (hS 4 _ rfl (by simp) _ rfl).trans
    ((structureEval_gpowIndex (by norm_num) hz1).trans (by rw [word_two_pow_mod]; simp))
  have r54 : r 54 = gp (1 + z) := (hS 5 _ rfl (by simp) _ rfl).trans
    ((structureEval_gpowIndex (by norm_num) hz1).trans (by rw [word_two_pow_mod]; simp))
  have r55 : r 55 = gp (3597 + z) := (hS 6 _ rfl (by simp) _ rfl).trans
    ((structureEval_gpowIndex (by norm_num) hz1).trans (by rw [word_two_pow_mod]; simp))
  have r56 : r 56 = gp (3596 + z) := (hS 7 _ rfl (by simp) _ rfl).trans
    ((structureEval_gpowIndex (by norm_num) hz1).trans (by rw [word_two_pow_mod]; simp))
  have g0 : r 57 = ind (z = 0) := (hS 8 _ rfl (by simp) _ rfl).trans (gate1_eval 0 hz (by decide))
  have hid : ∀ (w : UInt64), w.toNat < 4 →
      structureEval (Structure.gpowAffine w
        (Array.map (fun i ↦ if i < 3 then (0 : UInt64) else 17 <<< UInt64.ofNat (i - 3)) (Array.range 1))) z =
        gp w.toNat := by
    intro w hw
    rw [structureEval_gpowAffine]
    have hsz : (Array.map (fun i ↦ if i < 3 then (0 : UInt64) else 17 <<< UInt64.ofNat (i - 3))
        (Array.range 1)).size = 1 := by simp
    rw [hsz, show List.range 1 = [0] by rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h0 : (Array.map (fun i ↦ if i < 3 then (0 : UInt64) else 17 <<< UInt64.ofNat (i - 3))
        (Array.range 1))[0]! = 0 := by
      rw [getElem!_pos _ 0 (by simp)]; simp
    rw [h0]
    simp only [UInt64.toNat_zero, ite_self, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64 - 1)]
  have i0 : r 58 = gp 0 := (hS 9 _ rfl (by simp) _ rfl).trans (hid 0 (by decide))
  have g1 : r 59 = ind (z = 0) := (hS 10 _ rfl (by simp) _ rfl).trans (gate1_eval 0 hz (by decide))
  have i1 : r 60 = gp 1 := (hS 11 _ rfl (by simp) _ rfl).trans (hid 1 (by decide))
  have g2 : r 61 = ind (z = 0) := (hS 12 _ rfl (by simp) _ rfl).trans (gate1_eval 0 hz (by decide))
  have i2 : r 62 = gp 2 := (hS 13 _ rfl (by simp) _ rfl).trans (hid 2 (by decide))
  have g3 : r 63 = ind (z = 1) := (hS 14 _ rfl (by simp) _ rfl).trans (gate1_eval 1 hz (by decide))
  have i3 : r 64 = gp 3 := (hS 15 _ rfl (by simp) _ rfl).trans (hid 3 (by decide))
  have hcon := compileCleanTable_constraints hc r noData hrow.constraints
  have hpad15 : (PAD_FIRST ||| 0) = PAD_FIRST := by decide
  have hpad16 : (0 ||| PAD_LAST) = PAD_LAST := by decide
  simp only [toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_assertZero, toFlat_pure,
    List.nil_append, constraintsHoldFlat_flushDynamic, constraintsHoldFlat_keccakInputs,
    constraintsHoldFlat_keccakOutputs, and_true, Chains.eval_colVar,
    Chains.eval_constWord, Chains.eval_add', Chains.eval_mul',
    Nat.reduceEqDiff, ↓reduceIte, hpad15, hpad16] at hcon
  obtain ⟨hi0, hi1, ho0, ho1, ho2⟩ : lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 ∧
      lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 ∧
      lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 ∧
      lookupChannel shared16.cmap "keccak_out_1" = .ok kch.out1 ∧
      lookupChannel shared16.cmap "keccak_out_2" = .ok kch.out2 :=
    (lookupChannel_standardChannelMap _ _).2
  have hfl := fun dir ↦ compileCleanTable_flushes hc dir r noData
  simp only [toFlat_seq, List.filterMap_append, toFlat_pure, toFlat_assertZero, List.filterMap_cons,
    List.filterMap_nil, flatTuple_assert, flatTuples_flushDynamic,
    flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_full ho0 ho1 ho2,
    List.nil_append, List.append_nil, Option.map_none, Option.map_some, Option.getD_none,
    Option.getD_some, Chains.eval_colVar] at hfl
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
  refine ⟨⟨fun hz0 l hl ↦ ?_, fun hz1 ↦ ?_, fun hz1 ↦ ?_⟩, ?_, ?_⟩
  · subst hz0
    simp only [r51, ind, ↓reduceIte, one_mul] at hcon
    interval_cases l <;> simp only [Nat.reduceAdd, hcon]
  · subst hz1
    simp only [r50, ind, ↓reduceIte, one_mul, add_eq_zero_iff_eq'] at hcon
    exact hcon.1.2
  · subst hz1
    simp only [r50, ind, ↓reduceIte, one_mul, add_eq_zero_iff_eq'] at hcon
    exact hcon.2
  · rw [hpush]
    clear hpush hpull hpre hS hrow hcon
    have h7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
    have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    interval_cases z <;>
      simp only [sphincsClaimsPushes, gated, r52, r54, g0, i0, g1, i1, g2, i2, g3, i3,
        h7, h8, ind, ↓reduceIte, Nat.reduceAdd, zero_ne_one, one_ne_zero,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil]
  · rw [hpull]
    clear hpush hpull hpre hS hrow hcon
    have h7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
    have hci : claimsIn r = absorbAt r 24 0 := funext fun l ↦ by simp [claimsIn, absorbAt]
    interval_cases z <;>
      simp only [sphincsClaimsPulls, gated, kin, koutFull, kout0, kout1, kout2, hci, h7,
        r49, r53, r55, r56, ind, ↓reduceIte, Nat.reduceAdd, zero_ne_one,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil]

/-! ## Table 9: `statement` (`1` row) -/

theorem sphincsStmtTable {req : UInt64} {tbl : Table} {reqs' : Requests}
    (h : buildStatement shared16 { next := 3599 } sphincsStmtParts = .ok (req, tbl, reqs')) :
    req = 3599 ∧ reqs' = { next := 3600 } ∧ tbl.rows = 1 ∧ tbl.logHeight = 0 ∧
      ∀ r, RowOk tbl 0 r →
        rowFlushes .push tbl r = [] ∧ rowFlushes .pull tbl r = sphincsStmtPulls r := by
  unfold buildStatement sphincsStmtParts at h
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
    bind_assoc, bind_map_left, Option.getD_none,
    TB.committedArray_run, Array.empty_append, TB.emit_run, Chains.run_bind, Array.size_map,
    Array.size_range, getElem!_pos, Array.getElem_map, Array.getElem_range, add_zero,
    Nat.reduceLT, claims4, ClaimListInfo.finalRequest] at hst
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
    simp only [sphincsStmtPulls, sphincsStmtMsg, kin, koutWide, kout0, kout1, Array.toList_append,
      Array.toList_push, Array.toList_map, List.map_append, List.map_map, Function.comp_def,
      Chains.eval_constWord, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, Vector.toList_mk, Chains.eval_colVar, UInt64.reduceToNat, word_zero,
      show (3597 + 2 - 1 : UInt64).toNat = 3598 by decide]
    have hd : ("public" = "dynamic") = False := by decide
    simp only [hd, ↓reduceIte, Except.toOption, Option.toList, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append]
    rfl

end LeanCircuitFormal.Sphincs

end
