module

public import LeanCircuitFormal.Xmss.Tables.Chains.Lemmas

/-!
# `xmss chains` flushes its vocabulary's tuples
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss Chains

theorem chainsTable {info : ChainsInfo} {tbl : Table} {ch' : Channels} {reqs' : Requests}
    (h : buildChains "xmss chains" xmssChainSpec shared16 { next := 9 } { next := 545 } 32 =
      .ok (info, tbl, ch', reqs')) :
    info = chains16 ∧ ch' = { next := 11 } ∧ reqs' = { next := 6689 } ∧ tbl.rows = 2048 ∧
      tbl.logHeight = 11 ∧
      ∀ z < 2048, ∀ r, RowOk tbl z r →
        ChainsRow z r ∧ rowFlushes .push tbl r = chainsPushes z r ∧
          rowFlushes .pull tbl r = chainsPulls z r := by
  unfold buildChains at h
  simp only [Requests.take, Channels.fresh] at h
  generalize hr : TB.run _ _ _ _ _ = res at h
  cases res with
  | error e => simp at h
  | ok p =>
  obtain ⟨u, t⟩ := p
  simp only [Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨st, hst, hc⟩ := tbRun_ok hr
  have range2 : Array.range 2 = #[0, 1] := by
    apply Array.toList_inj.mp; simp [List.range_succ]
  have hbits : log2Ceil (GROUP.toUInt64 * 32) = 11 := log2Ceil_eq_of_toNat (by decide +kernel)
  simp only [run_bind, run_pure, TB.committed_run, TB.committedArray_run, TB.structureCol_run,
    TB.emit_run, TB.constrain_run, TB.boolean_run, TB.flush_run, TB.push_run, TB.pull_run,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range'_succ,
    List.range'_zero, List.forIn_cons, List.forIn_nil, List.forIn_toArray, xmssChainSpec,
    POSITIONS, Array.mkEmpty, List.push_toArray, List.nil_append, List.cons_append,
    List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, range2, List.map_toArray,
    List.map_cons, List.map_nil, List.append_toArray, List.getElem!_toArray,
    List.getElem!_cons_zero, List.getElem!_cons_succ, Option.getD_none, hbits] at hst
  cases hst
  obtain ⟨hrows, hlh, hpre⟩ := compileCleanTable_shape hc
  refine ⟨?_, rfl, rfl, hrows.trans (by decide +kernel), hlh, ?_⟩
  · simp only [chains16, chanId]
    rw [show (9 + 1 + 1 : UInt64) = 11 by decide, show (9 + 1 : UInt64) = 10 by decide]
    congr 1
    exact target_eq
  intro z hz r hrow
  have data : ProverData K := fun _ _ ↦ #[]
  have hS := structCol hpre hrow
  have r17 : r 17 = ind (chainActive z) := (hS 17 (by simp) _ rfl).trans (active_eval z)
  have r18 : r 18 = word (if chainActive z then 63 - z % 64 else 0).toUInt64 :=
    (hS 18 (by simp) _ rfl).trans (tag_eval z)
  have r19 : r 19 = ind (z % 64 < 32) := (hS 19 (by simp) _ rfl).trans (high_eval z)
  have r20 : r 20 = ind (z % 64 < 32 ∧ chainActive z) :=
    (hS 20 (by simp) _ rfl).trans (highAct_eval z)
  have r21 : r 21 = ind (¬ z % 64 < 32 ∧ chainActive z) :=
    (hS 21 (by simp) _ rfl).trans (lowAct_eval z)
  have r22 : r 22 = gp z := (hS 22 (by simp) _ rfl).trans
    ((rowIds_eval (by decide) hz (by simp; omega)).trans (by simp))
  have r23 : r 23 = gp (z + z / 64) := (hS 23 (by simp) _ rfl).trans
    ((wireId_eval 0 hz (by decide)).trans (by simp))
  have r24 : r 24 = gp (z + z / 64 + 1) := (hS 24 (by simp) _ rfl).trans
    ((wireId_eval 1 hz (by decide)).trans (by simp [Nat.add_comm]))
  have r25 : r 25 = gp (545 + 0 + 3 * z) := (hS 25 (by simp) _ rfl).trans
    ((rowIds_eval (by decide) hz (by simp; omega)).trans (by simp))
  have r26 : r 26 = gp (545 + 1 + 3 * z) := (hS 26 (by simp) _ rfl).trans
    ((rowIds_eval (by decide) hz (by simp; omega)).trans (by simp))
  have r27 : r 27 = gp (545 + 2 + 3 * z) := (hS 27 (by simp) _ rfl).trans
    ((rowIds_eval (by decide) hz (by simp; omega)).trans (by simp))
  have hcon := compileCleanTable_constraints hc r data hrow.constraints
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, toFlat_seq,
    constraintsHoldFlat_append, constraintsHoldFlat_assertZero, toFlat_pure, List.nil_append,
    constraintsHoldFlat_flushDynamic, toFlat_keccakCall, constraintsHoldFlat_keccakInputs,
    constraintsHoldFlat_keccakOutputs, and_true, eval_colVar, eval_constWord, eval_add',
    eval_mul'] at hcon
  simp only [r17, word_one] at hcon
  obtain ⟨⟨⟨⟨⟨⟨⟨c3, c4⟩, c5⟩, c01⟩, c12⟩, i3⟩, i4⟩, i5⟩ := hcon
  have hi0 : lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 :=
    (lookupChannel_standardChannelMap _ _).2.1
  have hi1 : lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 :=
    (lookupChannel_standardChannelMap _ _).2.2.1
  have ho0 : lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 :=
    (lookupChannel_standardChannelMap _ _).2.2.2.1
  have hfl := fun dir ↦ compileCleanTable_flushes hc dir r data
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, toFlat_seq,
    List.filterMap_append, toFlat_pure, toFlat_assertZero, List.filterMap_cons, List.filterMap_nil,
    flatTuple_assert, flatTuples_flushDynamic, toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1,
    flatTuples_keccakOutputs_digest16 ho0, List.nil_append, List.append_nil, Option.map_none,
    Option.map_some, Option.getD_none, Option.getD_some, eval_colVar] at hfl
  have hpush := hfl .push
  have hpull := hfl .pull
  simp only [reduceCtorEq, true_and, false_and, and_true, ↓reduceIte, List.nil_append,
    List.append_nil] at hpush hpull
  have range2l : List.range 2 = [0, 1] := by simp [List.range_succ]
  have range3l : List.range 3 = [0, 1, 2] := by simp [List.range_succ]
  have h10 : (9 + 1 : UInt64) = 10 := by decide
  have h11 : (10 + 1 : UInt64) = 11 := by decide
  refine ⟨⟨fun s hs ↦ ?_, c01, c12, fun s hs ↦ ?_⟩, ?_, ?_⟩
  · interval_cases s
    exacts [eq_zero_or_one_of_sq_add c3, eq_zero_or_one_of_sq_add c4, eq_zero_or_one_of_sq_add c5]
  · interval_cases s
    exacts [i3, i4, i5]
  · rw [hpush]
    simp only [chainsPushes, gated, chanId, h10, h11, List.map_cons, List.map_nil, eval_colVar,
      eval_constWord, eval_add', eval_mul', r17, r19, r20, r21, r22, r24, accLowK, accHighK, digitK,
      gDigitK, word_one]
  · rw [hpull]
    simp only [chainsPulls, gated, kin, kout0, chainMsg, chanId, h10, range3l, range2l,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, ite_append_ite,
      map_oneBlock14, map_oneBlock11, List.map_cons, List.map_nil, eval_colVar, eval_constWord,
      eval_add', r18, r23, r25, r26, r27, List.getElem!_toArray, List.getElem!_cons_zero,
      List.getElem!_cons_succ, word_zero,
      List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceMul]

end LeanCircuitFormal.Xmss

end
