module

public import LeanCircuitFormal.Sphincs.Tables.Common
public import LeanCircuitFormal.Xmss.Tables.Leaf.Lemmas

/-!
# `sphincs leaf` (`48` rows) flushes its vocabulary's tuples
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Sphincs LeanCircuitFormal.Xmss
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Xmss.Leaf LeanCircuitFormal.Sphincs.Tables

private theorem log2Ceil_48 : log2Ceil 48 = 6 := log2Ceil_eq_of_bounds (k := 5) (by decide) (by decide)

private theorem sphincsLeaf_itemAt_eq (b k : Nat) :
    (if 17 * b + k ≥ 3 && 17 * b + k - 3 < 64 then some (17 * b + k - 3) else none) =
      leafItemAt b k := by
  simp only [leafItemAt, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]

private theorem sphincsLeaf_valid_all (k : Nat) (hk : k < 17) :
    (Array.map (fun b => if (leafItemAt b k).isSome then (1 : UInt64) else 0) (Array.range 4)).all
      (fun a => a == 0) 0 4 = false := by
  simp only [range4, List.map_toArray, List.map_cons, List.map_nil, List.all_toArray',
    List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, List.all_cons,
    List.all_nil]
  revert k
  decide

private theorem sphincs_find_tip : ∀ i < 64,
    (List.range' 0 64).find? (fun k => sphincsChainSpec.chainOfRow k == some i) = some (i ^^^ 60) := by
  decide +kernel

private theorem sphincs_tipExponent_eq (i : Nat) (hi : i < 64) :
    ChainsInfo.tipExponent sphincsChainSpec 0 i = (i ^^^ 60).toUInt64 := by
  unfold ChainsInfo.tipExponent
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, GROUP]
  rw [forIn_find (fun k => sphincsChainSpec.chainOfRow k == some i)
    (fun k => (64 : Nat).toUInt64 * 0 + k.toUInt64), Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    sphincs_find_tip i hi]
  simp
  rfl

private theorem highSteps6_toNat (s : UInt64) (hs : s = 1 ∨ s = 64) {k : Nat} (hk : k < 6) :
    ((highSteps 2 s 6)[k]!).toNat = if 2 ≤ k then s.toNat * 2 ^ (k - 2) else 0 := by
  rw [getElem!_pos (highSteps 2 s 6) k (by simpa [highSteps] using hk)]
  simp only [highSteps, Array.getElem_map, Array.getElem_range]
  rcases hs with rfl | rfl <;> interval_cases k <;> decide

private theorem highSteps6_sum (s : UInt64) (hs : s = 1 ∨ s = 64) {z : Nat} (hz : z < 48) :
    ((List.range (highSteps 2 s 6).size).map fun k ↦
      if z.testBit k then (highSteps 2 s 6)[k]!.toNat else 0).sum = s.toNat * (z / 4) := by
  have hsz : (highSteps 2 s 6).size = 6 := by simp [highSteps]
  rw [hsz, show (6 : Nat) = 2 + 4 by decide, List.range_add, List.map_append, List.sum_append]
  have hlo : ((List.range 2).map fun k ↦ if z.testBit k then (highSteps 2 s 6)[k]!.toNat else 0).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hk
    rw [highSteps6_toNat s hs (by omega)]
    simp [show ¬ 2 ≤ k by omega]
  rw [hlo, zero_add, List.map_map]
  have hhi : ((List.range 4).map fun x ↦
      if z.testBit (2 + x) then (highSteps 2 s 6)[2 + x]!.toNat else 0) =
      (List.range 4).map fun x ↦ s.toNat * (if (z / 4).testBit x then 2 ^ x else 0) := by
    refine List.map_congr_left fun x hx ↦ ?_
    have hx4 : x < 4 := List.mem_range.mp hx
    rw [highSteps6_toNat s hs (by omega)]
    have htb : z.testBit (2 + x) = (z / 4).testBit x := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]
    simp [htb]
  change ((List.range 4).map fun x ↦
    if z.testBit (2 + x) then (highSteps 2 s 6)[2 + x]!.toNat else 0).sum = _
  rw [hhi]
  have hmul : ∀ l : List Nat, (l.map fun x ↦ s.toNat * (if (z / 4).testBit x then 2 ^ x else 0)).sum =
      s.toNat * (l.map fun x ↦ if (z / 4).testBit x then 2 ^ x else 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Nat.mul_add]
  rw [hmul, sum_testBit' (z / 4) 4, Nat.mod_eq_of_lt (by omega : z / 4 < 2 ^ 4)]

private theorem sl_first_eval (z : Nat) :
    structureEval (Structure.pattern 0 2) z = ind (z % 4 = 0) := by
  rw [structureEval_pattern (by norm_num)]
  by_cases h : z % 4 = 0 <;> simp [h, ind]

private theorem sl_notFirst_eval (z : Nat) :
    structureEval (Structure.add (Structure.constant 1) (Structure.pattern 0 2)) z = ind (z % 4 ≠ 0) := by
  rw [structureEval_add (by simp) (by simp), structureEval_constant, word_one, sl_first_eval]
  by_cases h : z % 4 = 0 <;> simp [h, ind, CharTwo.add_self_eq_zero]

private theorem sl_groupId_eval {z : Nat} (hz : z < 48) :
    structureEval (Structure.gpowAffine 0 (highSteps 2 1 6)) z = gp (z / 4) := by
  rw [structureEval_gpowAffine, highSteps6_sum 1 (Or.inl rfl) hz]
  simp only [UInt64.toNat_zero, UInt64.toNat_one, Nat.zero_add, Nat.one_mul,
    Nat.mod_eq_of_lt (by omega : z / 4 < 2 ^ 64 - 1), gp]

private theorem sl_pad_eval {z : Nat} (hz : z < 48) :
    structureEval (Structure.times (Structure.pattern 3 2) (Structure.lessThan 48 6)) z = ind (z % 4 = 3) := by
  rw [structureEval_times (by simp) (by simp), structureEval_pattern (by norm_num),
    structureEval_lessThan (by norm_num) (by decide) (by omega : z < 2 ^ 6)]
  have hlt : z < 48 := hz
  by_cases h : z % 4 = 3 <;> simp [h, hlt, ind]

private theorem sl_gate_eval (k z : Nat) :
    structureEval (Structure.byLowBits (Array.map (fun b ↦ if (leafItemAt b k).isSome then (1 : UInt64) else 0)
      (Array.range 4))) z = ind (leafItemAt (z % 4) k).isSome := by
  have hsz : (Array.map (fun b ↦ if (leafItemAt b k).isSome then (1 : UInt64) else 0) (Array.range 4)).size = 2 ^ 2 := by
    simp
  rw [structureEval_byLowBits_of_size (by decide) hsz z, hsz]
  have hlt : z % 4 < 4 := Nat.mod_lt z (by decide)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; exact hlt)]
  simp only [Option.getD_some, Array.getElem_map, Array.getElem_range, show (2 : Nat) ^ 2 = 4 by decide, ind]
  split <;> simp [word_one, word_zero]

private theorem sl_id_eval (k : Nat) {z : Nat} (hz : z < 48) :
    structureEval (Structure.times (Structure.gpowAffine 0 (highSteps 2 64 6))
      (Structure.byLowBits (Array.map (fun b ↦ gpowWord (match leafItemAt b k with
        | some i => ChainsInfo.tipExponent sphincsChainSpec 0 i | none => 0)) (Array.range 4)))) z =
      gp (64 * (z / 4) + match leafItemAt (z % 4) k with | some i => i ^^^ 60 | none => 0) := by
  rw [structureEval_times (by simp) (by simp), structureEval_gpowAffine, highSteps6_sum 64 (Or.inr rfl) hz]
  have hsz : (Array.map (fun b ↦ gpowWord (match leafItemAt b k with
      | some i => ChainsInfo.tipExponent sphincsChainSpec 0 i | none => 0)) (Array.range 4)).size = 2 ^ 2 := by
    simp
  rw [structureEval_byLowBits_of_size (by decide) hsz z, hsz]
  have hlt : z % 4 < 4 := Nat.mod_lt z (by decide)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; exact hlt)]
  simp only [Option.getD_some, Array.getElem_map, Array.getElem_range, UInt64.toNat_zero,
    Nat.zero_add, show (2 : Nat) ^ 2 = 4 by decide]
  have h64 : (64 : UInt64).toNat = 64 := by decide
  rw [h64, Nat.mod_eq_of_lt (by omega : 64 * (z / 4) < 2 ^ 64 - 1)]
  cases hitem : leafItemAt (z % 4) k with
  | none =>
    simp [word_gpowWord]
  | some i =>
    dsimp only
    have hi : i < 64 := by
      unfold leafItemAt at hitem
      by_cases hcond : 3 ≤ 17 * (z % 4) + k ∧ 17 * (z % 4) + k - 3 < 64
      · simp only [hcond, and_self, ↓reduceIte, Option.some.injEq] at hitem
        rw [← hitem]; exact hcond.2
      · simp [hcond] at hitem
    rw [sphincs_tipExponent_eq i hi, word_gpow_nat' (i ^^^ 60) (by
      have : i ^^^ 60 < 64 := Nat.xor_lt_two_pow (by omega : i < 2 ^ 6) (by decide : 60 < 2 ^ 6)
      omega), ← pow_add]

private theorem rowIds_eval6 (base : Nat) {z : Nat} (hz : z < 48) (hb : base + 2 * 48 < 2 ^ 64 - 1) :
    structureEval (rowIds base.toUInt64 2 6) z = gp (base + 2 * z) := by
  have hz6 : z < 2 ^ 6 := by omega
  have hbase : base.toUInt64.toNat = base := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hres := rowIds_eval_bits (base := base.toUInt64) (stride := 2) (bits := 6) (by decide) hz6
    (by rw [hbase]; simp; omega)
  rw [hbase] at hres
  exact hres

theorem sphincsLeafTable {info : SpongeInfo} {tbl : Table} {ch' : Channels} {reqs' : Requests}
    (h : buildSponge shared16 { next := 19 } { next := 3485 } sphincsLeafShape =
      .ok (info, tbl, ch', reqs')) :
    info = leaves4 ∧ ch' = { next := 20 } ∧ reqs' = { next := 3581 } ∧ tbl.rows = 48 ∧
      tbl.logHeight = 6 ∧
      ∀ z < 48, ∀ r, RowOk tbl z r →
        SphincsLeafRow z r ∧ rowFlushes .push tbl r = [] ∧
          rowFlushes .pull tbl r = sphincsLeafPulls z r := by
  have h4 : (4 : Nat).toUInt64 = 4 := rfl
  have h0 : (0 : Nat).toUInt64 = 0 := rfl
  have hG : GROUP.toUInt64 = 64 := rfl
  have hlg4 : log2Ceil 4 = 2 := log2Ceil_eq_of_toNat (by decide)
  unfold buildSponge at h
  simp only [sphincsLeafShape, V, RATE_LANES, SPONGE_LANES, STATE_LANES, Requests.take,
    Channels.fresh, List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, h4, h0, hG, UInt64.reduceAdd, UInt64.reduceSub,
    UInt64.reduceMul, log2Ceil_48, hlg4] at h
  simp only [sphincsLeaf_itemAt_eq] at h
  generalize hr : TB.run _ _ _ _ _ = res at h
  cases res with
  | error e => simp at h
  | ok p =>
  obtain ⟨u, t⟩ := p
  simp only [Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨st, hst, hc⟩ := tbRun_ok hr
  simp only [run_bind, run_pure, TB.committed_run, TB.committedArray_run, TB.structureCol_run,
    TB.emit_run, TB.constrain_run, TB.flush_run, Option.getD_none, log2Ceil_48,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range'_succ,
    List.range'_zero, List.forIn_cons, List.forIn_nil, List.forIn_toArray, range25,
    List.map_toArray, List.append_toArray, List.map_cons, List.map_nil, Array.size_extract,
    Nat.min_def, Array.getElem_extract, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, ↓reduceDIte,
    Array.mkEmpty, List.push_toArray, List.nil_append, List.cons_append, List.size_toArray,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul,
    Array.size_map, Array.size_range, List.getElem!_toArray,
    List.getElem!_cons_zero, List.getElem!_cons_succ, ↓reduceIte, gt_iff_lt, ge_iff_le,
    Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceBEq, Bool.not_eq_true', List.isEmpty_toArray,
    List.isEmpty_cons, List.isEmpty_nil, Bool.true_eq_false, Bool.false_eq_true,
    sphincsLeaf_valid_all] at hst
  cases hst
  obtain ⟨hrows, hlh, hpre⟩ := compileCleanTable_shape hc
  refine ⟨rfl, rfl, rfl, hrows, hlh, ?_⟩
  intro z hz r hrow
  have data : ProverData K := fun _ _ ↦ #[]
  have hS := structCol hpre hrow
  have r84 : r 84 = ind (z % 4 = 0) := (hS 84 (by simp) _ rfl).trans (sl_first_eval z)
  have r85 : r 85 = ind (z % 4 ≠ 0) := (hS 85 (by simp) _ rfl).trans (sl_notFirst_eval z)
  have r86 : r 86 = gp (z / 4) := (hS 86 (by simp) _ rfl).trans (sl_groupId_eval hz)
  have r87 : r 87 = ind (z % 4 = 3) := (hS 87 (by simp) _ rfl).trans (sl_pad_eval hz)
  have g0 := (hS 88 (by simp) _ rfl).trans (sl_gate_eval 0 z)
  have i0 := (hS 89 (by simp) _ rfl).trans (sl_id_eval 0 hz)
  have g1 := (hS 90 (by simp) _ rfl).trans (sl_gate_eval 1 z)
  have i1 := (hS 91 (by simp) _ rfl).trans (sl_id_eval 1 hz)
  have g2 := (hS 92 (by simp) _ rfl).trans (sl_gate_eval 2 z)
  have i2 := (hS 93 (by simp) _ rfl).trans (sl_id_eval 2 hz)
  have g3 := (hS 94 (by simp) _ rfl).trans (sl_gate_eval 3 z)
  have i3 := (hS 95 (by simp) _ rfl).trans (sl_id_eval 3 hz)
  have g4 := (hS 96 (by simp) _ rfl).trans (sl_gate_eval 4 z)
  have i4 := (hS 97 (by simp) _ rfl).trans (sl_id_eval 4 hz)
  have g5 := (hS 98 (by simp) _ rfl).trans (sl_gate_eval 5 z)
  have i5 := (hS 99 (by simp) _ rfl).trans (sl_id_eval 5 hz)
  have g6 := (hS 100 (by simp) _ rfl).trans (sl_gate_eval 6 z)
  have i6 := (hS 101 (by simp) _ rfl).trans (sl_id_eval 6 hz)
  have g7 := (hS 102 (by simp) _ rfl).trans (sl_gate_eval 7 z)
  have i7 := (hS 103 (by simp) _ rfl).trans (sl_id_eval 7 hz)
  have g8 := (hS 104 (by simp) _ rfl).trans (sl_gate_eval 8 z)
  have i8 := (hS 105 (by simp) _ rfl).trans (sl_id_eval 8 hz)
  have g9 := (hS 106 (by simp) _ rfl).trans (sl_gate_eval 9 z)
  have i9 := (hS 107 (by simp) _ rfl).trans (sl_id_eval 9 hz)
  have g10 := (hS 108 (by simp) _ rfl).trans (sl_gate_eval 10 z)
  have i10 := (hS 109 (by simp) _ rfl).trans (sl_id_eval 10 hz)
  have g11 := (hS 110 (by simp) _ rfl).trans (sl_gate_eval 11 z)
  have i11 := (hS 111 (by simp) _ rfl).trans (sl_id_eval 11 hz)
  have g12 := (hS 112 (by simp) _ rfl).trans (sl_gate_eval 12 z)
  have i12 := (hS 113 (by simp) _ rfl).trans (sl_id_eval 12 hz)
  have g13 := (hS 114 (by simp) _ rfl).trans (sl_gate_eval 13 z)
  have i13 := (hS 115 (by simp) _ rfl).trans (sl_id_eval 13 hz)
  have g14 := (hS 116 (by simp) _ rfl).trans (sl_gate_eval 14 z)
  have i14 := (hS 117 (by simp) _ rfl).trans (sl_id_eval 14 hz)
  have g15 := (hS 118 (by simp) _ rfl).trans (sl_gate_eval 15 z)
  have i15 := (hS 119 (by simp) _ rfl).trans (sl_id_eval 15 hz)
  have g16 := (hS 120 (by simp) _ rfl).trans (sl_gate_eval 16 z)
  have i16 := (hS 121 (by simp) _ rfl).trans (sl_id_eval 16 hz)
  have r122 : r 122 = gp (3485 + 2 * z) :=
    (hS 122 (by simp) _ rfl).trans (rowIds_eval6 3485 hz (by decide))
  have r123 : r 123 = gp (3486 + 2 * z) :=
    (hS 123 (by simp) _ rfl).trans (rowIds_eval6 3486 hz (by decide))
  have r124 : r 124 = gp (3484 + 2 * z) :=
    (hS 124 (by simp) _ rfl).trans (rowIds_eval6 3484 hz (by decide))
  have hcon := compileCleanTable_constraints hc r data hrow.constraints
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, toFlat_seq,
    constraintsHoldFlat_append, constraintsHoldFlat_assertZero, toFlat_pure, List.nil_append,
    constraintsHoldFlat_flushDynamic, toFlat_keccakCall, constraintsHoldFlat_keccakInputs,
    constraintsHoldFlat_keccakOutputs, and_true, eval_colVar, eval_constWord, eval_add',
    eval_mul', and_assoc] at hcon
  obtain ⟨c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51,
    c52, c53, c54, c55, c56, c57, c58, c5, p32, p33⟩ := hcon
  have hi0 : lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 :=
    (lookupChannel_standardChannelMap _ _).2.1
  have hi1 : lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 :=
    (lookupChannel_standardChannelMap _ _).2.2.1
  have ho0 : lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 :=
    (lookupChannel_standardChannelMap _ _).2.2.2.1
  have ho1 : lookupChannel shared16.cmap "keccak_out_1" = .ok kch.out1 :=
    (lookupChannel_standardChannelMap _ _).2.2.2.2.1
  have ho2 : lookupChannel shared16.cmap "keccak_out_2" = .ok kch.out2 :=
    (lookupChannel_standardChannelMap _ _).2.2.2.2.2
  have hfl := fun dir ↦ compileCleanTable_flushes hc dir r data
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, toFlat_seq,
    List.filterMap_append, toFlat_pure, toFlat_assertZero, List.filterMap_cons, List.filterMap_nil,
    flatTuple_assert, flatTuples_flushDynamic, toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1,
    flatTuples_keccakOutputs_full ho0 ho1 ho2, List.nil_append, List.append_nil, Option.map_none,
    Option.map_some, Option.getD_none, Option.getD_some, eval_colVar] at hfl
  have hpush := hfl .push
  have hpull := hfl .pull
  simp only [reduceCtorEq, true_and, false_and, and_true, ↓reduceIte,
    List.append_nil] at hpush hpull
  refine ⟨⟨fun h0 l hl ↦ ?_, fun h0 ↦ ?_, fun h3 ↦ ?_, fun h3 ↦ ?_⟩, hpush, ?_⟩
  · have h84 : r 84 = 1 := by rw [r84, h0]; rfl
    interval_cases l
    exacts [eq_zero_of_gate_one h84 c34, eq_zero_of_gate_one h84 c35, eq_zero_of_gate_one h84 c36,
      eq_zero_of_gate_one h84 c37, eq_zero_of_gate_one h84 c38, eq_zero_of_gate_one h84 c39,
      eq_zero_of_gate_one h84 c40, eq_zero_of_gate_one h84 c41, eq_zero_of_gate_one h84 c42,
      eq_zero_of_gate_one h84 c43, eq_zero_of_gate_one h84 c44, eq_zero_of_gate_one h84 c45,
      eq_zero_of_gate_one h84 c46, eq_zero_of_gate_one h84 c47, eq_zero_of_gate_one h84 c48,
      eq_zero_of_gate_one h84 c49, eq_zero_of_gate_one h84 c50, eq_zero_of_gate_one h84 c51,
      eq_zero_of_gate_one h84 c52, eq_zero_of_gate_one h84 c53, eq_zero_of_gate_one h84 c54,
      eq_zero_of_gate_one h84 c55, eq_zero_of_gate_one h84 c56, eq_zero_of_gate_one h84 c57,
      eq_zero_of_gate_one h84 c58]
  · have h84 : r 84 = 1 := by rw [r84, h0]; rfl
    have := eq_of_gate_one h84 c5
    simpa [word_zero] using this
  · have h87 : r 87 = 1 := by rw [r87, h3]; rfl
    simpa [PAD_FIRST] using eq_of_gate_one h87 p32
  · have h87 : r 87 = 1 := by rw [r87, h3]; rfl
    simpa [PAD_LAST] using eq_of_gate_one h87 p33
  · rw [hpull]
    clear hfl hc hpre hS hrow
    obtain hmod | hmod | hmod | hmod : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    all_goals
      simp only [sphincsLeafPulls, gated, kin, koutFull, kout0, kout1, kout2, absorbAt,
        chains4, chanId, range17, range14, range11, range9, range2,
        List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.append_nil,
        eval_colVar, eval_constWord, eval_add', Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
        Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, and_true, and_false,
        r84, r85, r86, g0, i0, g1, i1, g2, i2, g3, i3, g4, i4, g5, i5, g6, i6, g7, i7, g8, i8,
        g9, i9, g10, i10, g11, i11, g12, i12, g13, i13, g14, i14, g15, i15, g16, i16,
        r122, r123, r124, hmod, leafItemAt, ind, ↓reduceIte, Option.isSome_some, Option.isSome_none,
        Bool.false_eq_true, zero_ne_one, ne_eq, not_true_eq_false, not_false_eq_true,
        List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ]

end LeanCircuitFormal.Sphincs

end
