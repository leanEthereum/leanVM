module

public import LeanCircuitFormal.Sphincs.Tables.Common

/-!
# `sphincs chains` (`768` rows) flushes its vocabulary's tuples
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Sphincs LeanCircuitFormal.Xmss
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Sphincs.Tables

private theorem sphincs_active_eval (z : Nat) :
    structureEval
      (Structure.byLowBits (Array.map (fun k ↦ if (sphincsChainSpec.chainOfRow k).isSome then (1 : UInt64) else 0)
        (Array.range GROUP))) z = 1 := by
  have hsz : (Array.map (fun k ↦ if (sphincsChainSpec.chainOfRow k).isSome then (1 : UInt64) else 0)
      (Array.range GROUP)).size = 2 ^ 6 := by simp [GROUP]
  rw [structureEval_byLowBits_of_size (by decide) hsz z, hsz]
  have hlt : z % 64 < 64 := Nat.mod_lt z (by decide)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [GROUP]; exact hlt)]
  simp [sphincsChainSpec, word_one]

private theorem sphincs_tag_eval (z : Nat) :
    structureEval
      (Structure.byLowBits (Array.map (fun k ↦ match sphincsChainSpec.chainOfRow k with
        | some c => sphincsChainSpec.tag c | none => 0) (Array.range GROUP))) z =
      word (((z % 64) ^^^ 60).toUInt64 <<< 24) := by
  have hsz : (Array.map (fun k ↦ match sphincsChainSpec.chainOfRow k with
      | some c => sphincsChainSpec.tag c | none => 0) (Array.range GROUP)).size = 2 ^ 6 := by
    simp [GROUP]
  rw [structureEval_byLowBits_of_size (by decide) hsz z, hsz]
  have hlt : z % 64 < 64 := Nat.mod_lt z (by decide)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [GROUP]; exact hlt)]
  simp [sphincsChainSpec]

private theorem sphincs_high_eval (z : Nat) :
    structureEval
      (Structure.byLowBits (Array.map (fun k ↦ if k < GROUP / 2 then (1 : UInt64) else 0)
        (Array.range GROUP))) z = ind (z % 64 < 32) := by
  have hsz : (Array.map (fun k ↦ if k < GROUP / 2 then (1 : UInt64) else 0)
      (Array.range GROUP)).size = 2 ^ 6 := by simp [GROUP]
  rw [structureEval_byLowBits_of_size (by decide) hsz z, hsz]
  have hlt : z % 64 < 64 := Nat.mod_lt z (by decide)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [GROUP]; exact hlt)]
  simp only [Option.getD_some, Array.getElem_map, Array.getElem_range, GROUP, Nat.reduceDiv,
    show (2 : Nat) ^ 6 = 64 by decide, ind]
  split <;> simp [word_one, word_zero]

private theorem sphincs_highAct_eval (z : Nat) :
    structureEval
      (Structure.byLowBits (Array.map
        (fun k ↦ (if k < GROUP / 2 then (1 : UInt64) else 0) *
          if (sphincsChainSpec.chainOfRow k).isSome then 1 else 0)
        (Array.range GROUP))) z = ind (z % 64 < 32) := by
  have hsz : (Array.map
      (fun k ↦ (if k < GROUP / 2 then (1 : UInt64) else 0) *
        if (sphincsChainSpec.chainOfRow k).isSome then 1 else 0)
      (Array.range GROUP)).size = 2 ^ 6 := by simp [GROUP]
  rw [structureEval_byLowBits_of_size (by decide) hsz z, hsz]
  have hlt : z % 64 < 64 := Nat.mod_lt z (by decide)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [GROUP]; exact hlt)]
  simp only [Option.getD_some, Array.getElem_map, Array.getElem_range, GROUP, Nat.reduceDiv,
    show (2 : Nat) ^ 6 = 64 by decide, sphincsChainSpec, Option.isSome_some, ↓reduceIte, ind]
  split <;> simp [word_one, word_zero]

private theorem sphincs_lowAct_eval (z : Nat) :
    structureEval
      (Structure.byLowBits (Array.map
        (fun k ↦ (1 - if k < GROUP / 2 then (1 : UInt64) else 0) *
          if (sphincsChainSpec.chainOfRow k).isSome then 1 else 0)
        (Array.range GROUP))) z = ind (¬ z % 64 < 32) := by
  have hsz : (Array.map
      (fun k ↦ (1 - if k < GROUP / 2 then (1 : UInt64) else 0) *
        if (sphincsChainSpec.chainOfRow k).isSome then 1 else 0)
      (Array.range GROUP)).size = 2 ^ 6 := by simp [GROUP]
  rw [structureEval_byLowBits_of_size (by decide) hsz z, hsz]
  have hlt : z % 64 < 64 := Nat.mod_lt z (by decide)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [GROUP]; exact hlt)]
  simp only [Option.getD_some, Array.getElem_map, Array.getElem_range, GROUP, Nat.reduceDiv,
    show (2 : Nat) ^ 6 = 64 by decide, sphincsChainSpec, Option.isSome_some, ↓reduceIte, ind]
  split <;> simp [word_one, word_zero]

private theorem sphincs_wireId_eval (base : UInt64) {z : Nat} (hz : z < 768) (hb : base.toNat ≤ 1) :
    structureEval
      (Structure.gpowAffine base
        (Array.map (fun k ↦ ((1 : UInt64) <<< k.toUInt64) +
          if k ≥ 6 then (1 : UInt64) <<< (k - 6).toUInt64 else 0) (Array.range 10))) z =
      gp (base.toNat + z + z / 64) := by
  rw [structureEval_gpowAffine]
  have hsz : (Array.map (fun k ↦ ((1 : UInt64) <<< k.toUInt64) +
      if k ≥ 6 then (1 : UInt64) <<< (k - 6).toUInt64 else 0) (Array.range 10)).size = 10 := by simp
  rw [hsz]
  have hterm : ∀ k ∈ List.range 10,
      (if z.testBit k then
        ((Array.map (fun k ↦ ((1 : UInt64) <<< k.toUInt64) +
          if k ≥ 6 then (1 : UInt64) <<< (k - 6).toUInt64 else 0) (Array.range 10))[k]!).toNat
      else 0) =
      (if z.testBit k then 2 ^ k else 0) + (if 6 ≤ k ∧ z.testBit k then 2 ^ (k - 6) else 0) := by
    intro k hk
    have hk10 : k < 10 := List.mem_range.mp hk
    rw [getElem!_pos _ k (by simp; omega)]
    simp only [Array.getElem_map, Array.getElem_range]
    by_cases ht : z.testBit k = true
    · simp only [ht, ↓reduceIte, and_true]
      interval_cases k <;> decide
    · simp [ht]
  rw [List.map_congr_left hterm]
  have hsum_add : ∀ (l : List Nat) (f g : Nat → Nat),
      (l.map fun k ↦ f k + g k).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons a t ih => simp [ih]; omega
  rw [hsum_add, sum_testBit' z 10, Nat.mod_eq_of_lt (by omega : z < 2 ^ 10)]
  have hhi : ((List.range 10).map fun k ↦ if 6 ≤ k ∧ z.testBit k then 2 ^ (k - 6) else 0).sum = z / 64 := by
    rw [show (10 : Nat) = 6 + 4 by decide, List.range_add, List.map_append, List.sum_append]
    have hlo : ((List.range 6).map fun k ↦ if 6 ≤ k ∧ z.testBit k then 2 ^ (k - 6) else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hk
      simp [show ¬ (6 ≤ k) by omega]
    rw [hlo, zero_add, List.map_map]
    have hcongr : ((List.range 4).map fun x ↦
        if 6 ≤ 6 + x ∧ z.testBit (6 + x) then 2 ^ (6 + x - 6) else 0) =
        (List.range 4).map fun x ↦ if (z / 64).testBit x then 2 ^ x else 0 := by
      refine List.map_congr_left fun x _ ↦ ?_
      have htb : z.testBit (6 + x) = (z / 64).testBit x := by
        rw [show (64 : Nat) = 2 ^ 6 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]
      simp [htb]
    change ((List.range 4).map fun x ↦
      if 6 ≤ 6 + x ∧ z.testBit (6 + x) then 2 ^ (6 + x - 6) else 0).sum = _
    rw [hcongr, sum_testBit' (z / 64) 4, Nat.mod_eq_of_lt (by omega : z / 64 < 2 ^ 4)]
  rw [hhi, Nat.mod_eq_of_lt (by omega), ← Nat.add_assoc]

private theorem sphincs_target_eq :
    TARGET_SUM + 3 * (Id.run do
      let mut n := 0
      for k in [:GROUP] do
        if (sphincsChainSpec.chainOfRow k).isNone then
          n := n + 1
      return n).toUInt64 = TARGET_SUM := by
  have hzero : ∀ (l : List Nat) (acc : Nat),
      forIn (m := Id) l acc (fun k n ↦
        if (sphincsChainSpec.chainOfRow k).isNone = true then pure (ForInStep.yield (n + 1))
        else pure (ForInStep.yield n)) = pure acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons a t ih =>
      intro acc
      simp only [List.forIn_cons, sphincsChainSpec, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte, pure_bind]
      exact ih acc
  unfold Id.run
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one]
  rw [hzero]
  decide

theorem sphincsChainsTable {info : ChainsInfo} {tbl : Table} {ch' : Channels} {reqs' : Requests}
    (h : buildChains "sphincs chains" sphincsChainSpec shared16 { next := 17 } { next := 1181 } 12 =
      .ok (info, tbl, ch', reqs')) :
    info = chains4 ∧ ch' = { next := 19 } ∧ reqs' = { next := 3485 } ∧ tbl.rows = 768 ∧
      tbl.logHeight = 10 ∧
      ∀ z < 768, ∀ r, RowOk tbl z r →
        SphincsChainsRow r ∧
        rowFlushes .push tbl r = sphincsChainsPushes z r ∧
        rowFlushes .pull tbl r = sphincsChainsPulls z r := by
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
  have hbits : log2Ceil (GROUP.toUInt64 * 12) = 10 :=
    log2Ceil_eq_of_bounds (k := 9) (by decide) (by decide)
  simp only [run_bind, run_pure, TB.committed_run, TB.committedArray_run, TB.structureCol_run,
    TB.emit_run, TB.constrain_run, TB.boolean_run, TB.flush_run, TB.push_run, TB.pull_run,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range'_succ,
    List.range'_zero, List.forIn_cons, List.forIn_nil, List.forIn_toArray, sphincsChainSpec,
    POSITIONS, Array.mkEmpty, List.push_toArray, List.nil_append, List.cons_append,
    List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, range2, List.map_toArray,
    List.map_cons, List.map_nil, List.append_toArray, List.getElem!_toArray,
    List.getElem!_cons_zero, List.getElem!_cons_succ, Option.getD_none, hbits] at hst
  cases hst
  obtain ⟨hrows, hlh, hpre⟩ := compileCleanTable_shape hc
  refine ⟨?_, rfl, rfl, hrows.trans (by decide +kernel), hlh, ?_⟩
  · simp only [chains4, chanId]
    rw [show (17 + 1 + 1 : UInt64) = 19 by decide, show (17 + 1 : UInt64) = 18 by decide]
    congr 1
    exact sphincs_target_eq
  intro z hz r hrow
  have data : ProverData K := fun _ _ ↦ #[]
  have hS := structCol hpre hrow
  have hz10 : z < 2 ^ 10 := by omega
  have r19 : r 19 = 1 := (hS 19 (by simp) _ rfl).trans (sphincs_active_eval z)
  have r20 : r 20 = word (((z % 64) ^^^ 60).toUInt64 <<< 24) :=
    (hS 20 (by simp) _ rfl).trans (sphincs_tag_eval z)
  have r21 : r 21 = ind (z % 64 < 32) := (hS 21 (by simp) _ rfl).trans (sphincs_high_eval z)
  have r22 : r 22 = ind (z % 64 < 32) := (hS 22 (by simp) _ rfl).trans (sphincs_highAct_eval z)
  have r23 : r 23 = ind (¬ z % 64 < 32) := (hS 23 (by simp) _ rfl).trans (sphincs_lowAct_eval z)
  have r24 : r 24 = gp z := (hS 24 (by simp) _ rfl).trans
    ((rowIds_eval_bits (by decide) hz10 (by simp; omega)).trans (by simp))
  have r25 : r 25 = gp (z + z / 64) := (hS 25 (by simp) _ rfl).trans
    ((sphincs_wireId_eval 0 hz (by decide)).trans (by simp))
  have r26 : r 26 = gp (z + z / 64 + 1) := (hS 26 (by simp) _ rfl).trans
    ((sphincs_wireId_eval 1 hz (by decide)).trans (by congr 1; simp; omega))
  have h1181_0 : (1181 + Nat.toUInt64 0).toNat = 1181 := by decide
  have h1181_1 : (1181 + Nat.toUInt64 1).toNat = 1182 := by decide
  have h1181_2 : (1181 + Nat.toUInt64 2).toNat = 1183 := by decide
  have r27 : r 27 = gp (1181 + 0 + 3 * z) := (hS 27 (by simp) _ rfl).trans
    ((rowIds_eval_bits (by decide) hz10 (by rw [h1181_0]; simp; omega)).trans (by rw [h1181_0]; rfl))
  have r28 : r 28 = gp (1181 + 1 + 3 * z) := (hS 28 (by simp) _ rfl).trans
    ((rowIds_eval_bits (by decide) hz10 (by rw [h1181_1]; simp; omega)).trans (by rw [h1181_1]; rfl))
  have r29 : r 29 = gp (1181 + 2 + 3 * z) := (hS 29 (by simp) _ rfl).trans
    ((rowIds_eval_bits (by decide) hz10 (by rw [h1181_2]; simp; omega)).trans (by rw [h1181_2]; rfl))
  have hcon := compileCleanTable_constraints hc r data hrow.constraints
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, toFlat_seq,
    constraintsHoldFlat_append, constraintsHoldFlat_assertZero, toFlat_pure, List.nil_append,
    constraintsHoldFlat_flushDynamic, toFlat_keccakCall, constraintsHoldFlat_keccakInputs,
    constraintsHoldFlat_keccakOutputs, and_true, eval_colVar, eval_constWord, eval_add',
    eval_mul'] at hcon
  simp only [r19, word_one] at hcon
  obtain ⟨⟨⟨⟨⟨⟨⟨c5, c6⟩, c7⟩, c01⟩, c12⟩, _⟩, _⟩, _⟩ := hcon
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
  have h18 : (17 + 1 : UInt64) = 18 := by decide
  have h19 : (18 + 1 : UInt64) = 19 := by decide
  refine ⟨⟨fun s hs ↦ ?_, c01, c12⟩, ?_, ?_⟩
  · interval_cases s
    exacts [eq_zero_or_one_of_sq_add c5, eq_zero_or_one_of_sq_add c6, eq_zero_or_one_of_sq_add c7]
  · rw [hpush]
    simp only [sphincsChainsPushes, chanId, h18, h19, List.map_cons, List.map_nil, eval_colVar,
      eval_constWord, eval_add', eval_mul', r19, r21, r22, r23, r24, r26, sphincsAccLowK,
      sphincsAccHighK, digitK, gDigitK, word_one, ↓reduceIte, List.cons_append, List.nil_append]
  · rw [hpull]
    simp only [sphincsChainsPulls, gated, kin, kout16, kout0, sphincsChainMsg, chanId, h18,
      range3l, range2l, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      ite_append_ite, map_oneBlock14, map_oneBlock11, List.map_cons, List.map_nil, eval_colVar,
      eval_constWord, eval_add', r20, r25, r27, r28, r29, List.getElem!_toArray,
      List.getElem!_cons_zero, List.getElem!_cons_succ, List.cons_append,
      List.nil_append, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte]

end LeanCircuitFormal.Sphincs

end
