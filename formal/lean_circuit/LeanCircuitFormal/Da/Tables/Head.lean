module

public import LeanCircuitFormal.Da.Vocab
public import LeanCircuitFormal.Xmss.Tables.ClaimsStmt.Common
public import LeanCircuitFormal.Xmss.Tables.SigPath.Basic

/-!
# `da head` flushes `headPushes` and `headPulls`
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.FixedDa LeanCircuitFormal.Xmss
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Xmss.SigPath

private theorem word_gpow_eq {e : UInt64} {n : ℕ} (h : e.toNat = n) (hn : n < 2 ^ 64 - 1) :
    word (LeanCircuit.gpowWord e) = gp n := by
  rw [word_gpowWord, h, Nat.mod_eq_of_lt hn]

private def accStepCir (accCh : UInt64) (cir : Circuit K Unit) (b : ℕ) : Circuit K Unit :=
  let b64 := b.toUInt64
  let start := LeanCircuit.gpowWord (b64 * (1024 + 1))
  let stop := LeanCircuit.gpowWord (b64 * (1024 + 1) + 1024)
  do (do cir; flushDynamic .push #[constWord accCh, constWord start, constWord 0, constWord 0] none)
     flushDynamic .pull #[constWord accCh, constWord stop, constWord 0, constWord 0] none

private theorem forIn_accLoop (accCh : UInt64) (l : List ℕ) (st : CleanTB) :
    StateT.run (forIn (m := TB) l () fun b _ ↦ do
      let b64 := b.toUInt64
      let start := LeanCircuit.gpowWord (b64 * (1024 + 1))
      let stop := LeanCircuit.gpowWord (b64 * (1024 + 1) + 1024)
      TB.push #[constWord accCh, constWord start, constWord 0, constWord 0]
      TB.pull #[constWord accCh, constWord stop, constWord 0, constWord 0]
      pure (ForInStep.yield ())) st =
    ((), { st with body := l.foldl (accStepCir accCh) st.body }) := by
  induction l generalizing st with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, run_bind, run_pure, TB.push_run, TB.pull_run]
    exact ih _

private theorem flatTuples_accLoop (accCh : UInt64) (dir : Direction) (r : Row) (data : ProverData K)
    (l : List ℕ) (hl : ∀ b ∈ l, b < 32) (cir : Circuit K Unit) (n : ℕ) :
    (Operations.toFlat ((l.foldl (accStepCir accCh) cir) n).2).filterMap
      (flatTuple shared16.cmap dir ⟨r, data⟩) =
    (Operations.toFlat (cir n).2).filterMap (flatTuple shared16.cmap dir ⟨r, data⟩) ++
      l.map fun b ↦
        match dir with
        | .push => tupleOf [word accCh, gp (1025 * b), 0, 0]
        | .pull => tupleOf [word accCh, gp (1025 * b + 1024), 0, 0] := by
  induction l generalizing cir with
  | nil => simp
  | cons b rest ih =>
    have hb : b < 32 := hl b List.mem_cons_self
    rw [List.foldl_cons, ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))]
    simp only [accStepCir, toFlat_seq, List.filterMap_append, flatTuples_flushDynamic, List.map_cons,
      List.map_nil, Option.map_none, Option.getD_none, eval_constWord, word_zero, List.append_assoc]
    have hmul : (b.toUInt64 * (1024 + 1)).toNat = 1025 * b := by
      rw [UInt64.toNat_mul, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        show ((1024 : UInt64) + 1).toNat = 1025 from rfl,
        Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      ring
    have hadd : (b.toUInt64 * (1024 + 1) + 1024).toNat = 1025 * b + 1024 := by
      rw [UInt64.toNat_add, hmul, show (1024 : UInt64).toNat = 1024 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hstart : word (LeanCircuit.gpowWord (b.toUInt64 * (1024 + 1))) = gp (1025 * b) :=
      word_gpow_eq hmul (by omega)
    have hstop : word (LeanCircuit.gpowWord (b.toUInt64 * (1024 + 1) + 1024)) = gp (1025 * b + 1024) :=
      word_gpow_eq hadd (by omega)
    cases dir <;> simp only [hstart, hstop, ↓reduceIte, reduceCtorEq, false_and, and_self,
      List.nil_append, List.cons_append]

private theorem range'_zero_32 : List.range' 0 32 = List.range 32 := by
  simp [List.range'_eq_map_range]

theorem headTable {tbl : Table}
    (h : TB.run "da head" 1 shared16.cmap (daHeadBody 1 4096 zCh accCh activeCh countCh) = .ok ((), tbl)) :
    tbl.rows = 1 ∧ tbl.logHeight = 0 ∧
      ∀ r, RowOk tbl 0 r →
        rowFlushes .push tbl r = headPushes r ∧ rowFlushes .pull tbl r = headPulls r := by
  obtain ⟨st, hrun, hc⟩ := tbRun_ok h
  have hblobs : DA_MAX_ROWS.toUInt64 = 32 := rfl
  have hbr : (CELL_ROWS * CELLS_PER_ROW).toUInt64 = 1024 := rfl
  unfold daHeadBody at hrun
  rw [hblobs, hbr] at hrun
  simp only [show (32 : UInt64).toNat = 32 from rfl,
    run_bind, TB.committedArray_run, TB.committed_run, TB.emit_run, TB.push_run,
    TB.pull_run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    Nat.add_one_sub_one, Nat.div_one, range'_zero_32, forIn_accLoop,
    Array.size_push, Array.size_append, Array.size_map, Array.size_range, Array.size_empty,
    Nat.reduceAdd, SigPath.getElem!_map_range, extract_map_range, Nat.reduceLT, Nat.reduceLeDiff,
    Array.empty_append, zero_add] at hrun
  obtain ⟨-, rfl⟩ := Prod.mk.inj hrun
  dsimp only at hc
  obtain ⟨hrows, hlh, -⟩ := compileCleanTable_shape hc
  refine ⟨hrows, hlh.trans (by decide), fun r _ ↦ ?_⟩
  have hf := fun dir ↦ compileCleanTable_flushes hc dir r noData
  obtain ⟨-, hi0, hi1, ho0, ho1, -⟩ : lookupChannel shared16.cmap "public" = .ok (chanId 1) ∧
      lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 ∧
      lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 ∧
      lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 ∧
      lookupChannel shared16.cmap "keccak_out_1" = .ok kch.out1 ∧
      lookupChannel shared16.cmap "keccak_out_2" = .ok kch.out2 :=
    lookupChannel_standardChannelMap _ _
  have hacc := fun dir c n ↦
    flatTuples_accLoop accCh dir r noData (List.range 32) (fun b hb ↦ List.mem_range.mp hb) c n
  have hg0 : word (LeanCircuit.gpowWord 0) = gp 0 := word_gpow_eq rfl (by decide)
  have hg1 : word (LeanCircuit.gpowWord 1) = gp 1 := word_gpow_eq rfl (by decide)
  have hg32 : word (LeanCircuit.gpowWord 32) = gp 32 := word_gpow_eq rfl (by decide)
  have hg4096 : word (LeanCircuit.gpowWord 4096) = gp 4096 := word_gpow_eq rfl (by decide)
  have hg4097 : word (LeanCircuit.gpowWord (4096 + 1)) = gp 4097 := word_gpow_eq rfl (by decide)
  have hg16384 : word (LeanCircuit.gpowWord CODEWORD_SYMBOLS.toUInt64) = gp 16384 :=
    word_gpow_eq rfl (by decide)
  constructor
  · rw [hf .push]
    simp only [toFlat_seq, toFlat_pure, toFlat_keccakCall, List.filterMap_append,
      List.filterMap_nil, flatTuples_flushDynamic, flatTuples_keccakInputs hi0 hi1,
      flatTuples_keccakOutputs_wide ho0 ho1, hacc .push]
    simp only [Option.map_none, Option.getD_none, List.map_cons, List.map_nil, eval_constWord,
      eval_colVar, word_one, hg0, headPushes, List.nil_append, List.cons_append, List.append_nil,
      reduceCtorEq, false_and, ↓reduceIte, and_self]
  · rw [hf .pull]
    simp only [toFlat_seq, toFlat_pure, toFlat_keccakCall, List.filterMap_append,
      List.filterMap_nil, flatTuples_flushDynamic, flatTuples_keccakInputs hi0 hi1,
      flatTuples_keccakOutputs_wide ho0 ho1, hacc .pull]
    simp (disch := omega) only [Option.map_none, Option.getD_none, and_self, ↓reduceIte,
      reduceCtorEq, false_and, map_getElem!_map_range, map_getElem!_map_range₀,
      map_eval_oneBlockExpr, map_eval_oneBlockExpr₀, eval_constWord, eval_colVar,
      hg1, hg4096, hg4097]
    simp only [headPulls, kin, kout0, kout1, Array.toList_append, Array.toList_map,
      Array.toList_range, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc, eval_constWord, eval_colVar, word_zero, hg32, hg16384,
      show List.range 4 = [0, 1, 2, 3] from rfl]

end LeanCircuitFormal.Da

end
