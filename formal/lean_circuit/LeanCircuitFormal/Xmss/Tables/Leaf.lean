module

public import LeanCircuitFormal.Xmss.Tables.Leaf.Lemmas

/-!
# `xmss leaf` flushes its vocabulary's tuples
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss Chains Leaf

theorem leafTable {info : SpongeInfo} {tbl : Table} {ch' : Channels} {reqs' : Requests}
    (h : buildSponge shared16 { next := 11 } { next := 6689 } leafShape = .ok (info, tbl, ch', reqs')) :
    info = sponge16 ∧ ch' = { next := 12 } ∧ reqs' = { next := 6945 } ∧ tbl.rows = 128 ∧
      tbl.logHeight = 7 ∧
      ∀ z < 128, ∀ r, RowOk tbl z r →
        LeafRow z r ∧ rowFlushes .push tbl r = [] ∧ rowFlushes .pull tbl r = leafPulls z r := by
  have h4 : (4 : Nat).toUInt64 = 4 := rfl
  have h0 : (0 : Nat).toUInt64 = 0 := rfl
  have hG : GROUP.toUInt64 = 64 := rfl
  have hlg4 : log2Ceil 4 = 2 := log2Ceil_eq_of_toNat (by decide)
  unfold buildSponge at h
  simp only [leafShape, V, RATE_LANES, SPONGE_LANES, STATE_LANES, Requests.take, Channels.fresh,
    List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceDiv, Nat.reduceSub, h4, h0, hG, UInt64.reduceAdd, UInt64.reduceSub, UInt64.reduceMul,
    log2Ceil_128, hlg4] at h
  simp only [itemAt_eq] at h
  generalize hr : TB.run _ _ _ _ _ = res at h
  cases res with
  | error e => simp at h
  | ok p =>
  obtain ⟨u, t⟩ := p
  simp only [Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨st, hst, hc⟩ := tbRun_ok hr
  simp only [run_bind, run_pure, TB.committed_run, TB.committedArray_run, TB.structureCol_run,
    TB.emit_run, TB.constrain_run, TB.flush_run, Option.getD_none, log2Ceil_128,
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
    List.isEmpty_cons, List.isEmpty_nil, Bool.true_eq_false, Bool.false_eq_true, valid_all] at hst
  cases hst
  obtain ⟨hrows, hlh, hpre⟩ := compileCleanTable_shape hc
  refine ⟨rfl, rfl, rfl, hrows, hlh, ?_⟩
  intro z hz r hrow
  have data : ProverData K := fun _ _ ↦ #[]
  have hS := structCol hpre hrow
  have r84 : r 84 = ind (z % 4 = 0) := (hS 84 (by simp) _ rfl).trans (first_eval z)
  have r85 : r 85 = ind (z % 4 ≠ 0) := (hS 85 (by simp) _ rfl).trans (notFirst_eval z)
  have r86 : r 86 = gp (z / 4) := (hS 86 (by simp) _ rfl).trans (groupId_eval hz)
  have r87 : r 87 = ind (z % 4 = 3) := (hS 87 (by simp) _ rfl).trans (padding_eval hz)
  have g0 := (hS 88 (by simp) _ rfl).trans (gate_eval 0 z)
  have i0 := (hS 89 (by simp) _ rfl).trans (id_eval _ hz)
  have g1 := (hS 90 (by simp) _ rfl).trans (gate_eval 1 z)
  have i1 := (hS 91 (by simp) _ rfl).trans (id_eval _ hz)
  have g2 := (hS 92 (by simp) _ rfl).trans (gate_eval 2 z)
  have i2 := (hS 93 (by simp) _ rfl).trans (id_eval _ hz)
  have g3 := (hS 94 (by simp) _ rfl).trans (gate_eval 3 z)
  have i3 := (hS 95 (by simp) _ rfl).trans (id_eval _ hz)
  have g4 := (hS 96 (by simp) _ rfl).trans (gate_eval 4 z)
  have i4 := (hS 97 (by simp) _ rfl).trans (id_eval _ hz)
  have g5 := (hS 98 (by simp) _ rfl).trans (gate_eval 5 z)
  have i5 := (hS 99 (by simp) _ rfl).trans (id_eval _ hz)
  have g6 := (hS 100 (by simp) _ rfl).trans (gate_eval 6 z)
  have i6 := (hS 101 (by simp) _ rfl).trans (id_eval _ hz)
  have g7 := (hS 102 (by simp) _ rfl).trans (gate_eval 7 z)
  have i7 := (hS 103 (by simp) _ rfl).trans (id_eval _ hz)
  have g8 := (hS 104 (by simp) _ rfl).trans (gate_eval 8 z)
  have i8 := (hS 105 (by simp) _ rfl).trans (id_eval _ hz)
  have g9 := (hS 106 (by simp) _ rfl).trans (gate_eval 9 z)
  have i9 := (hS 107 (by simp) _ rfl).trans (id_eval _ hz)
  have g10 := (hS 108 (by simp) _ rfl).trans (gate_eval 10 z)
  have i10 := (hS 109 (by simp) _ rfl).trans (id_eval _ hz)
  have g11 := (hS 110 (by simp) _ rfl).trans (gate_eval 11 z)
  have i11 := (hS 111 (by simp) _ rfl).trans (id_eval _ hz)
  have g12 := (hS 112 (by simp) _ rfl).trans (gate_eval 12 z)
  have i12 := (hS 113 (by simp) _ rfl).trans (id_eval _ hz)
  have g13 := (hS 114 (by simp) _ rfl).trans (gate_eval 13 z)
  have i13 := (hS 115 (by simp) _ rfl).trans (id_eval _ hz)
  have g14 := (hS 116 (by simp) _ rfl).trans (gate_eval 14 z)
  have i14 := (hS 117 (by simp) _ rfl).trans (id_eval _ hz)
  have g15 := (hS 118 (by simp) _ rfl).trans (gate_eval 15 z)
  have i15 := (hS 119 (by simp) _ rfl).trans (id_eval _ hz)
  have g16 := (hS 120 (by simp) _ rfl).trans (gate_eval 16 z)
  have i16 := (hS 121 (by simp) _ rfl).trans (id_eval _ hz)
  have r122 : r 122 = gp (6689 + 2 * z) :=
    (hS 122 (by simp) _ rfl).trans (rowIds_eval7 6689 hz (by decide))
  have r123 : r 123 = gp (6690 + 2 * z) :=
    (hS 123 (by simp) _ rfl).trans (rowIds_eval7 6690 hz (by decide))
  have r124 : r 124 = gp (6688 + 2 * z) :=
    (hS 124 (by simp) _ rfl).trans (rowIds_eval7 6688 hz (by decide))
  have hcon := compileCleanTable_constraints hc r data hrow.constraints
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, toFlat_seq,
    constraintsHoldFlat_append, constraintsHoldFlat_assertZero, toFlat_pure, List.nil_append,
    constraintsHoldFlat_flushDynamic, toFlat_keccakCall, constraintsHoldFlat_keccakInputs,
    constraintsHoldFlat_keccakOutputs, and_true, eval_colVar, eval_constWord, eval_add',
    eval_mul', and_assoc] at hcon
  obtain ⟨c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51,
    c52, c53, c54, c55, c56, c57, c58, c3, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28,
    p29, p30, p31, p32, p33⟩ := hcon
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
  clear hfl hc hpre hS hrow
  have hfirst : ∀ l < 25, r 84 * r (34 + l) = 0 := fun l hl ↦ by
    interval_cases l
    exacts [c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50,
      c51, c52, c53, c54, c55, c56, c57, c58]
  have hpad : ∀ l, 18 ≤ l → l < 34 → r 87 * (r l +
      word ((if l = 18 then PAD_FIRST else 0) ||| (if l = 33 then PAD_LAST else 0))) = 0 :=
    fun l h1 h2 ↦ by
      interval_cases l
      exacts [p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33]
  refine ⟨⟨fun h0 l hl ↦ ?_, fun h0 ↦ ?_, fun h3 l hl1 hl2 ↦ ?_⟩, hpush, ?_⟩
  · exact eq_zero_of_gate_one (by simp only [r84, ind, h0, ↓reduceIte]) (hfirst l hl)
  · simpa only [word_zero, add_zero] using
      eq_of_gate_one (by simp only [r84, ind, h0, ↓reduceIte]) c3
  · exact eq_of_gate_one (by simp only [r87, ind, h3, ↓reduceIte]) (hpad l hl1 hl2)
  rw [hpull]
  obtain h | h | h | h : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  all_goals
    simp only [leafPulls, gated, kin, kout0, kout1, kout2, leafInA, leafInB, range2, range9,
      range11, range14, range17, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      eval_colVar, eval_constWord, eval_add', r84, r85, r86, r122, r123, r124, g0, g1, g2, g3, g4,
      g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9,
      i10, i11, i12, i13, i14, i15, i16, h, leafItem, ind, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceEqDiff, and_self, and_true,
      and_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
      item_id, zero_ne_one, List.getElem!_toArray, List.getElem!_cons_zero,
      List.getElem!_cons_succ, List.cons_append, List.nil_append,
      List.append_nil, chanId, ne_eq, not_true_eq_false, not_false_eq_true]

end LeanCircuitFormal.Xmss

end
