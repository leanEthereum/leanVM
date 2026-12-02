module

public import LeanCircuitFormal.Da.Vocab
public import LeanCircuitFormal.Xmss.Tables.ClaimsStmt.Common
public import LeanCircuitFormal.Xmss.Tables.SigPath.Basic

/-!
# `da merkle` flushes `merklePushes` and `merklePulls`
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.FixedDa LeanCircuitFormal.Xmss
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Xmss.SigPath

private theorem structureEval_gpowStride {base stride : UInt64} {bits z : Nat}
    (hb : bits < 64) (hs : stride.toNat * 2 ^ bits ≤ 2 ^ 64) (hz : z < 2 ^ bits) :
    structureEval (Structure.gpowAffine base (strideSteps stride bits)) z =
      word 2 ^ ((base.toNat + stride.toNat * z) % (2 ^ 64 - 1)) := by
  have heq : strideSteps stride bits = (Array.range bits).map fun i ↦ stride * ((1 : UInt64) <<< i.toUInt64) := by
    unfold strideSteps
    apply Array.ext (by simp)
    intro k h1 h2
    simp only [Array.size_map, Array.size_range] at h1
    simp only [Array.getElem_map, Array.getElem_range]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_mul, UInt64.toNat_shiftLeft, UInt64.toNat_one,
      toNat_toUInt64 (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 64),
      Nat.shiftLeft_eq, Nat.one_shiftLeft,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega : k < 64))]
  rw [heq]
  exact structureEval_gpowIndex hs hz

private theorem range'_two : List.range' 0 2 = [0, 1] := rfl

private theorem merkleChildReq_eval (side : ℕ) (hside : side < 2) {z : ℕ} (hz : z < 4095) :
    let inner := Structure.lessThan 2047 12
    let leaf := Structure.add (Structure.constant 1) inner
    let node := Structure.gpowAffine (1 + 1 + side.toUInt64) (strideSteps 2 12)
    let cellExp := signedExp ((4113 : ℤ) + (16 : ℤ) * (2 + (side : ℤ) - (4096 : ℤ)))
    let cell := Structure.gpowAffine cellExp (strideSteps (2 * 16) 12)
    structureEval (Structure.add (Structure.times inner node) (Structure.times leaf cell)) z =
      merkleChildReq z side := by
  have hz12 : z < 2 ^ 12 := by omega
  have hinner : structureEval (Structure.lessThan 2047 12) z = if z < 2047 then 1 else 0 := by
    simpa only [show (2047 : UInt64).toNat = 2047 from rfl] using
      structureEval_lessThan (n := 2047) (bits := 12) (by decide) (by decide) hz12
  have hleaf : structureEval (Structure.add (Structure.constant 1) (Structure.lessThan 2047 12)) z =
      if z < 2047 then 0 else 1 := by
    rw [structureEval_add (isSeparable_constant _) (isSeparable_lessThan _ _),
      structureEval_constant, hinner, word_one]
    by_cases hlt : z < 2047
    · simp only [hlt, ↓reduceIte, CharTwo.add_self_eq_zero]
    · simp only [hlt, ↓reduceIte, add_zero]
  dsimp only
  rw [structureEval_add (isSeparable_times _ _) (isSeparable_times _ _),
    structureEval_times (isSeparable_lessThan _ _) (isSeparable_gpowAffine _ _),
    structureEval_times (isSeparable_add _ _) (isSeparable_gpowAffine _ _),
    hinner, hleaf]
  unfold merkleChildReq
  by_cases hlt : z < 2047
  · simp only [hlt, ↓reduceIte, one_mul, zero_mul, add_zero]
    rw [structureEval_gpowStride (by decide) (by decide) hz12]
    have hbase : ((1 : UInt64) + 1 + side.toUInt64).toNat = 2 + side := by
      interval_cases side <;> decide
    rw [hbase, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega : 2 + side + 2 * z < 2 ^ 64 - 1)]
  · simp only [hlt, ↓reduceIte, zero_mul, one_mul, zero_add]
    rw [structureEval_gpowStride (by decide) (by decide) hz12]
    have h32 : ((2 : UInt64) * 16).toNat = 32 := rfl
    rw [h32]
    have hmod :
        ((signedExp ((4113 : ℤ) + (16 : ℤ) * (2 + (side : ℤ) - (4096 : ℤ)))).toNat + 32 * z) %
          (2 ^ 64 - 1) =
        4113 + 16 * (2 * z + 2 + side - 4096) := by
      interval_cases side
      · have hexp : (signedExp ((4113 : ℤ) + 16 * (2 + ((0 : ℕ) : ℤ) - 4096))).toNat =
            2 ^ 64 - 1 - 61391 := by decide
        rw [hexp]
        have hsum : 2 ^ 64 - 1 - 61391 + 32 * z =
            (2 ^ 64 - 1) + (4113 + 16 * (2 * z + 2 + 0 - 4096)) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have hexp : (signedExp ((4113 : ℤ) + 16 * (2 + ((1 : ℕ) : ℤ) - 4096))).toNat =
            2 ^ 64 - 1 - 61375 := by decide
        rw [hexp]
        have hsum : 2 ^ 64 - 1 - 61375 + 32 * z =
            (2 ^ 64 - 1) + (4113 + 16 * (2 * z + 2 + 1 - 4096)) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]

private theorem isBlobParent_eval {z : ℕ} (hz : z < 4095) :
    structureEval (Structure.add (Structure.lessThan 31 12) (Structure.lessThan 15 12)) z =
      ind (15 ≤ z ∧ z < 31) := by
  have hz12 : z < 2 ^ 12 := by omega
  rw [structureEval_add (isSeparable_lessThan _ _) (isSeparable_lessThan _ _),
    structureEval_lessThan (by decide) (by decide) hz12,
    structureEval_lessThan (by decide) (by decide) hz12,
    show (31 : UInt64).toNat = 31 from rfl, show (15 : UInt64).toNat = 15 from rfl]
  unfold ind
  by_cases h15 : z < 15
  · have h31 : z < 31 := by omega
    have hnot : ¬ (15 ≤ z ∧ z < 31) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    simp only [h15, h31, ↓reduceIte, CharTwo.add_self_eq_zero]
  · by_cases h31 : z < 31
    · have hyes : 15 ≤ z ∧ z < 31 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hyes h]
      simp only [h15, h31, ↓reduceIte, add_zero]
    · have hnot : ¬ (15 ≤ z ∧ z < 31) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      simp only [h15, h31, ↓reduceIte, add_zero]

private theorem blobIdLeft_eval {z : ℕ} (h15 : 15 ≤ z) (h31 : z < 31) :
    structureEval (Structure.gpowAffine (signedExp (-30)) (strideSteps 2 12)) z =
      gp (2 * (z - 15)) := by
  rw [structureEval_gpowStride (by decide) (by decide) (by omega : z < 2 ^ 12)]
  have hexp : (signedExp (-30)).toNat = 2 ^ 64 - 1 - 30 := by decide
  rw [hexp, show (2 : UInt64).toNat = 2 from rfl]
  have hsum : 2 ^ 64 - 1 - 30 + 2 * z = (2 ^ 64 - 1) + 2 * (z - 15) := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem blobIdRight_eval {z : ℕ} (h15 : 15 ≤ z) (h31 : z < 31) :
    structureEval (Structure.gpowAffine (signedExp (-29)) (strideSteps 2 12)) z =
      gp (2 * (z - 15) + 1) := by
  rw [structureEval_gpowStride (by decide) (by decide) (by omega : z < 2 ^ 12)]
  have hexp : (signedExp (-29)).toNat = 2 ^ 64 - 1 - 29 := by decide
  rw [hexp, show (2 : UInt64).toNat = 2 from rfl]
  have hsum : 2 ^ 64 - 1 - 29 + 2 * z = (2 ^ 64 - 1) + (2 * (z - 15) + 1) := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem getElem?_append_right_eq {α : Type} {l₁ l₂ : List α} {n k : ℕ}
    (hl : l₁.length = n) : (l₁ ++ l₂)[n + k]? = l₂[k]? := by
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

theorem merkleTable {tbl : Table}
    (h : TB.run "da merkle" (LEAVES.toUInt64 - 1) shared16.cmap
      (daMerkleBody 1 4113 16 blobRootCh) = .ok ((), tbl)) :
    tbl.rows = 4095 ∧ tbl.logHeight = 12 ∧
      ∀ z < 4095, ∀ r, RowOk tbl z r →
        rowFlushes .push tbl r = merklePushes z r ∧
        rowFlushes .pull tbl r = merklePulls z r := by
  have h4095 : LEAVES.toUInt64 - 1 = 4095 := rfl
  have h2047 : LEAVES.toUInt64 / 2 - 1 = 2047 := rfl
  have hlog : log2Ceil 4095 = 12 := by decide
  rw [h4095] at h
  obtain ⟨st, hrun, hc⟩ := tbRun_ok h
  unfold daMerkleBody at hrun
  rw [h4095, h2047, hlog] at hrun
  simp only [Option.getD_none, run_bind, run_pure, TB.committedArray_run, TB.structureCol_run,
    TB.emit_run, TB.flush_run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    tsub_zero, Nat.add_one_sub_one, Nat.div_one, range'_two, List.forIn_cons, List.forIn_nil,
    Array.empty_append, Array.size_empty, Array.size_push, Array.size_append, Array.size_map,
    Array.size_range, Nat.reduceAdd, extract_map_range,
    Nat.reduceLeDiff, zero_add, List.getElem!_toArray, List.getElem!_cons_zero,
    List.getElem!_cons_succ, LEAVES, DA_MAX_ROWS, CELLS_PER_ROW, Nat.reduceMul] at hrun
  obtain ⟨-, rfl⟩ := Prod.mk.inj hrun
  dsimp only at hc
  obtain ⟨hrows, hlh, hp⟩ := compileCleanTable_shape hc
  simp only [Array.toList_push, Array.toList_append, List.append_assoc, List.singleton_append] at hp
  have hlen32 : ∀ {α : Type} (f g : ℕ → α),
      ((Array.map f (Array.range 16)).toList ++ (Array.map g (Array.range 16)).toList).length = 32 :=
    fun _ _ ↦ by simp
  rw [← List.append_assoc] at hp
  refine ⟨hrows, hlh, fun z hz r hr ↦ ?_⟩
  have h32 : r 32 = merkleChildReq z 0 := by
    rw [rowOk_col hr hp (i := 32) (by
      rw [show (32 : ℕ) = 32 + 0 from rfl, getElem?_append_right_eq (hlen32 _ _)]; rfl)]
    exact merkleChildReq_eval 0 (by decide) hz
  have h33 : r 33 = merkleChildReq z 1 := by
    rw [rowOk_col hr hp (i := 33) (by
      rw [show (33 : ℕ) = 32 + 1 from rfl, getElem?_append_right_eq (hlen32 _ _)]; rfl)]
    exact merkleChildReq_eval 1 (by decide) hz
  have h34 : r 34 = gp (1 + z) := by
    rw [rowOk_col hr hp (i := 34) (by
      rw [show (34 : ℕ) = 32 + 2 from rfl, getElem?_append_right_eq (hlen32 _ _)]; rfl),
      structureEval_rowIds (b := 1) (s := 1) rfl rfl (by norm_num) (by omega : z < 2 ^ 12),
      Nat.one_mul]
  have h35 : r 35 = ind (15 ≤ z ∧ z < 31) := by
    rw [rowOk_col hr hp (i := 35) (by
      rw [show (35 : ℕ) = 32 + 3 from rfl, getElem?_append_right_eq (hlen32 _ _)]; rfl)]
    exact isBlobParent_eval hz
  have h36 : 15 ≤ z → z < 31 → r 36 = gp (2 * (z - 15)) := fun h15 h31 ↦ by
    rw [rowOk_col hr hp (i := 36) (by
      rw [show (36 : ℕ) = 32 + 4 from rfl, getElem?_append_right_eq (hlen32 _ _)]; rfl)]
    exact blobIdLeft_eval h15 h31
  have h37 : 15 ≤ z → z < 31 → r 37 = gp (2 * (z - 15) + 1) := fun h15 h31 ↦ by
    rw [rowOk_col hr hp (i := 37) (by
      rw [show (37 : ℕ) = 32 + 5 from rfl, getElem?_append_right_eq (hlen32 _ _)]; rfl)]
    exact blobIdRight_eval h15 h31
  have hf := fun dir ↦ compileCleanTable_flushes hc dir r noData
  obtain ⟨-, hi0, hi1, ho0, ho1, -⟩ : lookupChannel shared16.cmap "public" = .ok (chanId 1) ∧
      lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 ∧
      lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 ∧
      lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 ∧
      lookupChannel shared16.cmap "keccak_out_1" = .ok kch.out1 ∧
      lookupChannel shared16.cmap "keccak_out_2" = .ok kch.out2 :=
    lookupChannel_standardChannelMap _ _
  constructor
  · rw [hf .push]
    simp only [toFlat_seq, toFlat_pure, List.filterMap_append,
      flatTuples_flushDynamic, flatTuples_keccakInputs hi0 hi1,
      flatTuples_keccakOutputs_wide ho0 ho1, Option.map_some, Option.getD_some,
      eval_constWord, eval_colVar, h35, merklePushes, gated,
      List.nil_append, List.cons_append, List.append_nil, Array.toList_append,
      Array.toList_map, Array.toList_range,
      show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
      reduceCtorEq, false_and, true_and, ↓reduceIte]
    by_cases hbp : 15 ≤ z ∧ z < 31
    · have hind1 : ind (15 ≤ z ∧ z < 31) = 1 := by simp [ind, hbp]
      simp only [hind1, ↓reduceIte, h36 hbp.1 hbp.2, h37 hbp.1 hbp.2, List.cons_append,
        List.nil_append]
    · have hind0 : ind (15 ≤ z ∧ z < 31) = 0 := by simp [ind, hbp]
      simp only [hind0, zero_ne_one, ↓reduceIte, List.nil_append]
  · rw [hf .pull]
    simp only [toFlat_seq, toFlat_pure, List.filterMap_append, List.filterMap_nil,
      flatTuples_flushDynamic, flatTuples_keccakInputs hi0 hi1,
      flatTuples_keccakOutputs_wide ho0 ho1]
    simp (disch := omega) only [Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, and_self, ↓reduceIte, reduceCtorEq, false_and,
      map_getElem!_map_range, map_getElem!_map_range₀, map_eval_oneBlockExpr,
      map_eval_oneBlockExpr₀, eval_colVar, h32, h33, h34]
    simp only [merklePulls, kin, kout0, kout1, Array.toList_append, Array.toList_map,
      Array.toList_range, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, List.append_nil, eval_colVar]

end LeanCircuitFormal.Da

end
