module

public import LeanCircuitFormal.Sphincs.Tables.Common

/-!
# `sphincs layer l` (`l ∈ {0, 1, 2}`, `4` rows each) flushes its vocabulary's tuples
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Sphincs LeanCircuitFormal.Xmss
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Xmss.SigPath LeanCircuitFormal.Sphincs.Tables

private theorem log2Ceil_4 : log2Ceil 4 = 2 := log2Ceil_eq_of_toNat (by decide)

/-- The `Clean` body emitted by `k` steps of a hypertree layer's Merkle climb loop. -/
private def layerClimbBody (layer height : Nat) (lseed0 lseed1 a0 a1 : Expression K)
    (lbits : Array (Expression K)) (siblings parents : Array (Array (Expression K)))
    (colBase : Nat) (body : Circuit K Unit) : Nat → Array (Expression K) → Circuit K Unit
  | 0, _ => body
  | k + 1, init =>
    let cur := if k = 0 then init else parents[k - 1]!
    let b := lbits[k]!
    let sib := siblings[k]!
    let flip0 := b * (cur[0]! + sib[0]!)
    let flip1 := b * (cur[1]! + sib[1]!)
    let left0 := cur[0]! + flip0
    let left1 := cur[1]! + flip1
    let right0 := sib[0]! + flip0
    let right1 := sib[1]! + flip1
    let nw := spreadExpr (lbits.extract (k + 1) height) (fun b ↦ be32Bit b 1) +
      constWord ((k + 1).toUInt64 <<< 24)
    let nodeIn := oneBlockExpr #[lseed0, lseed1, a0, a1,
      constWord (typeLane TREE), nw, left0, left1, right0, right1]
    layerClimbBody layer height lseed0 lseed1 a0 a1 lbits siblings parents colBase body k init >>=
      fun _ ↦ keccakCall (colVar (colBase + k)) nodeIn (.digest16 parents[k]!) none

private def layerClimbCols (pathReq : UInt64) (height bitsL k : Nat) : Array Column :=
  (Array.range k).map fun j ↦
    { name := s!"node req {j}",
      kind := .structure (rowIds (pathReq + j.toUInt64) height.toUInt64 bitsL) }

private theorem forIn_layerClimb (layer height : Nat) (lseed0 lseed1 a0 a1 : Expression K)
    (lbits : Array (Expression K)) (siblings parents : Array (Array (Expression K)))
    (pathReq : UInt64) (bitsL k : Nat) :
    ∀ (colBase : Nat) (init : Array (Expression K)) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      cols.size = colBase →
      StateT.run (forIn (m := TB) [0:k] init fun j cur ↦ do
        let b := lbits[j]!
        let sib := siblings[j]!
        let flip0 := b * (cur[0]! + sib[0]!)
        let flip1 := b * (cur[1]! + sib[1]!)
        let left0 := cur[0]! + flip0
        let left1 := cur[1]! + flip1
        let right0 := sib[0]! + flip0
        let right1 := sib[1]! + flip1
        let nw := spreadExpr (lbits.extract (j + 1) height) (fun b ↦ be32Bit b 1) +
          constWord ((j + 1).toUInt64 <<< 24)
        let nodeIn := oneBlockExpr #[lseed0, lseed1, a0, a1,
          constWord (typeLane TREE), nw, left0, left1, right0, right1]
        let reqZ ← TB.structureCol s!"node req {j}"
          (rowIds (pathReq + j.toUInt64) height.toUInt64 bitsL)
        TB.emit (keccakCall reqZ nodeIn (.digest16 parents[j]!) none)
        pure (ForInStep.yield parents[j]!)) ⟨nm, rows, lh, cols, body⟩ =
      (if k = 0 then init else parents[k - 1]!,
        ⟨nm, rows, lh,
          cols ++ layerClimbCols pathReq height bitsL k,
          layerClimbBody layer height lseed0 lseed1 a0 a1 lbits siblings parents colBase body k init⟩) := by
  induction k with
  | zero =>
    intro colBase init nm rows lh cols body _
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_one_sub_one, Nat.div_one, List.range'_zero, List.forIn_nil, run_pure, ↓reduceIte,
      layerClimbCols, layerClimbBody]
    have hr0 : Array.range 0 = #[] := Array.toList_inj.mp (by simp)
    simp [hr0]
  | succ k ih =>
    intro colBase init nm rows lh cols body hbase
    have hprev := ih colBase init nm rows lh cols body hbase
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hprev ⊢
    have hsz' : ([0:k] : Std.Legacy.Range).size = k := by simp [Std.Legacy.Range.size]
    have hsz : ([0:k + 1] : Std.Legacy.Range).size = k + 1 := by simp [Std.Legacy.Range.size]
    rw [hsz', ← List.range_eq_range'] at hprev
    rw [hsz, ← List.range_eq_range', List.range_succ, forIn_list_append hprev
      (fun j cur s ↦ by
        rw [run_bind, TB.structureCol_run, run_bind, TB.emit_run, run_pure]; exact ⟨_, _, rfl⟩)]
    simp only [List.forIn_cons, List.forIn_nil, run_bind, run_pure, TB.structureCol_run,
      TB.emit_run, Array.size_append, layerClimbCols, Array.size_map, Array.size_range, hbase,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, layerClimbBody]
    congr 2
    rw [Array.range_succ, Array.map_append, Array.map_singleton, ← Array.append_assoc]; rfl

private theorem constraintsHoldFlat_layerClimb (layer height : Nat) (lseed0 lseed1 a0 a1 : Expression K)
    (lbits : Array (Expression K)) (siblings parents : Array (Array (Expression K)))
    (colBase : Nat) (body : Circuit K Unit) (init : Array (Expression K))
    (r : Row) (data : ProverData K) (k : Nat) :
    ∀ off, FlatOperation.ConstraintsHoldFlat ⟨r, data⟩
        (Operations.toFlat (layerClimbBody layer height lseed0 lseed1 a0 a1 lbits siblings parents
          colBase body k init off).2) ↔
      FlatOperation.ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat (body off).2) := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro off
    simp only [layerClimbBody, toFlat_seq, constraintsHoldFlat_append, toFlat_keccakCall,
      constraintsHoldFlat_keccakInputs, constraintsHoldFlat_keccakOutputs, and_true, ih]

private theorem layerNodeWord_eval (r : Row) (data : ProverData K) (h : Nat) {j : Nat} :
    Expression.eval ⟨r, data⟩
      (spreadExpr (((Array.range h).map fun b ↦ colVar (4 + b)).extract (j + 1) h) (fun b ↦ be32Bit b 1) +
        constWord ((j + 1).toUInt64 <<< 24)) =
      layerNodeWord h r j := by
  rw [eval_add', eval_spreadExpr, eval_constWord]
  unfold layerNodeWord
  refine congrArg (· + word ((j + 1).toUInt64 <<< 24)) ?_
  have hsz : (((Array.range h).map fun b ↦ colVar (4 + b)).extract (j + 1) h).size = h - (j + 1) := by
    simp [Array.size_extract]
  rw [hsz]
  unfold spreadK
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  have ht' : t < h - (j + 1) := List.mem_range.mp ht
  refine congrArg (· * word ((1 : UInt64) <<< (be32Bit t 1).toUInt64)) ?_
  dsimp only
  rw [getElem!_pos _ t (by rw [hsz]; exact ht'), Array.getElem_extract, Array.getElem_map,
    Array.getElem_range]
  simp [eval_colVar, Nat.add_assoc]

private theorem filterMap_layerClimb (layer h : Nat) (r : Row) (data : ProverData K) (z : Nat)
    (hi0 : lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0)
    (hi1 : lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1)
    (ho0 : lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0)
    (colBase : Nat) (hreq : ∀ j < h, r (colBase + j) = gp (pathReq4 layer + j + h * z))
    (body : Circuit K Unit) (k : Nat) (hk : k ≤ h) :
    ∀ off,
      ((Operations.toFlat (layerClimbBody layer h (colVar 0) (colVar 1)
        (constWord (layer.toUInt64 <<< 24)) (colVar 2)
        ((Array.range h).map fun b ↦ colVar (4 + b))
        ((Array.range h).map fun j ↦ #[colVar (42 + h + 2 * j), colVar (42 + h + 2 * j + 1)])
        ((Array.range h).map fun j ↦ #[colVar (42 + 3 * h + 2 * j), colVar (42 + 3 * h + 2 * j + 1)])
        colBase body k #[colVar (40 + h), colVar (41 + h)] off).2).filterMap
          (flatTuple shared16.cmap .push ⟨r, data⟩) =
        (Operations.toFlat (body off).2).filterMap (flatTuple shared16.cmap .push ⟨r, data⟩)) ∧
      ((Operations.toFlat (layerClimbBody layer h (colVar 0) (colVar 1)
        (constWord (layer.toUInt64 <<< 24)) (colVar 2)
        ((Array.range h).map fun b ↦ colVar (4 + b))
        ((Array.range h).map fun j ↦ #[colVar (42 + h + 2 * j), colVar (42 + h + 2 * j + 1)])
        ((Array.range h).map fun j ↦ #[colVar (42 + 3 * h + 2 * j), colVar (42 + 3 * h + 2 * j + 1)])
        colBase body k #[colVar (40 + h), colVar (41 + h)] off).2).filterMap
          (flatTuple shared16.cmap .pull ⟨r, data⟩) =
        (Operations.toFlat (body off).2).filterMap (flatTuple shared16.cmap .pull ⟨r, data⟩) ++
        (List.range k).flatMap fun j ↦
          let req := gp (pathReq4 layer + j + h * z)
          kin req (oneBlockLanes (layerNodeMsg layer h r j)) ++
            [kout16 req (r (42 + 3 * h + 2 * j)) (r (43 + 3 * h + 2 * j))]) := by
  induction k with
  | zero =>
    intro off; simp [layerClimbBody]
  | succ k ih =>
    intro off
    obtain ⟨ihPush, ihPull⟩ := ih (by omega) off
    have hcur0 : Expression.eval ⟨r, data⟩
        ((if k = 0 then #[colVar (40 + h), colVar (41 + h)]
          else ((Array.range h).map fun j ↦
            #[colVar (42 + 3 * h + 2 * j), colVar (42 + 3 * h + 2 * j + 1)])[k - 1]!)[0]!) =
        layerCur0 h r k := by
      cases k with
      | zero => rfl
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [getElem!_pos _ m (by simp; omega)]
        simp [layerCur0]
    have hcur1 : Expression.eval ⟨r, data⟩
        ((if k = 0 then #[colVar (40 + h), colVar (41 + h)]
          else ((Array.range h).map fun j ↦
            #[colVar (42 + 3 * h + 2 * j), colVar (42 + 3 * h + 2 * j + 1)])[k - 1]!)[1]!) =
        layerCur1 h r k := by
      cases k with
      | zero => rfl
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [getElem!_pos _ m (by simp; omega)]
        simp [layerCur1, show 42 + 3 * h + 2 * m + 1 = 43 + 3 * h + 2 * m by omega]
    have hlb : Expression.eval ⟨r, data⟩
        (((Array.range h).map fun b ↦ colVar (4 + b))[k]!) = r (4 + k) := by
      rw [getElem!_pos _ k (by simp; omega)]; simp
    have hsib0 : Expression.eval ⟨r, data⟩
        ((((Array.range h).map fun j ↦
          #[colVar (42 + h + 2 * j), colVar (42 + h + 2 * j + 1)])[k]!)[0]!) =
        r (42 + h + 2 * k) := by
      rw [getElem!_pos _ k (by simp; omega)]; simp
    have hsib1 : Expression.eval ⟨r, data⟩
        ((((Array.range h).map fun j ↦
          #[colVar (42 + h + 2 * j), colVar (42 + h + 2 * j + 1)])[k]!)[1]!) =
        r (43 + h + 2 * k) := by
      rw [getElem!_pos _ k (by simp; omega)]
      simp [show 42 + h + 2 * k + 1 = 43 + h + 2 * k by omega]
    have hpar0 : Expression.eval ⟨r, data⟩
        ((((Array.range h).map fun j ↦
          #[colVar (42 + 3 * h + 2 * j), colVar (42 + 3 * h + 2 * j + 1)])[k]!)[0]!) =
        r (42 + 3 * h + 2 * k) := by
      rw [getElem!_pos _ k (by simp; omega)]; simp
    have hpar1 : Expression.eval ⟨r, data⟩
        ((((Array.range h).map fun j ↦
          #[colVar (42 + 3 * h + 2 * j), colVar (42 + 3 * h + 2 * j + 1)])[k]!)[1]!) =
        r (43 + 3 * h + 2 * k) := by
      rw [getElem!_pos _ k (by simp; omega)]
      simp [show 42 + 3 * h + 2 * k + 1 = 43 + 3 * h + 2 * k by omega]
    have hnw := layerNodeWord_eval r data h (j := k)
    constructor
    · simp only [layerClimbBody, toFlat_seq, List.filterMap_append, ihPush, toFlat_keccakCall,
        flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_digest16 ho0,
        reduceCtorEq, false_and, ↓reduceIte, List.append_nil]
    · simp only [layerClimbBody, toFlat_seq, List.filterMap_append, ihPull, toFlat_keccakCall,
        flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_digest16 ho0,
        Option.map_none, Option.getD_none, and_self, ↓reduceIte, List.range_succ (n := k),
        List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      congr 1; congr 1
      simp only [kin, map_oneBlock14, map_oneBlock11, List.map_cons,
        List.map_nil, show List.range 2 = [0, 1] from rfl, eval_colVar, eval_constWord,
        eval_add', eval_mul', hcur0, hcur1, hlb, hsib0, hsib1, hpar0, hpar1, hnw,
        hreq k (by omega), layerNodeMsg, kout0_two]

theorem sphincsLayerTable {tbl : Table} (layer : Nat) (hl : layer < 3)
    (h : TB.run s!"sphincs layer {layer}" 4 shared16.cmap
      (sphincsLayerBody 4 layer (layerH layer) (keyCh4 layer) (msgCh4 layer) (nextCh4 layer)
        (reqEnc4 layer).toUInt64 (pathReq4 layer).toUInt64 chains4 leaves4 forsKey4) = .ok ((), tbl)) :
    tbl.rows = 4 ∧ tbl.logHeight = 2 ∧
      ∀ z < 4, ∀ r, RowOk tbl z r →
        SphincsLayerRow (layerH layer) r ∧
        rowFlushes .push tbl r = sphincsLayerPushes layer (layerH layer) z r ∧
        rowFlushes .pull tbl r = sphincsLayerPulls layer (layerH layer) z r := by
  have hht_eq : layerH layer = 8 ∨ layerH layer = 10 := by
    interval_cases layer <;> decide
  set ht := layerH layer
  have hht_pos : 0 < ht := by omega
  have hht_le : ht ≤ 10 := by omega
  obtain ⟨st, hst, hc⟩ := tbRun_ok h
  unfold sphincsLayerBody at hst
  rw [log2Ceil_4] at hst
  have hcommArr_mk : ∀ (p : String) (n : Nat) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.committedArray p n) ⟨nm, rows, lh, cols, body⟩ =
        ((Array.range n).map fun i ↦ colVar (cols.size + i),
          ⟨nm, rows, lh, cols ++ (Array.range n).map fun i ↦ { name := s!"{p}_{i}", kind := .committed 0 }, body⟩) :=
    fun p n nm rows lh cols body ↦ TB.committedArray_run p n ⟨nm, rows, lh, cols, body⟩
  have hcomm_mk : ∀ (n : String) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.committed n) ⟨nm, rows, lh, cols, body⟩ =
        (colVar cols.size, ⟨nm, rows, lh, cols.push { name := n, kind := .committed 0 }, body⟩) :=
    fun _ _ _ _ _ _ ↦ rfl
  simp only [run_bind, hcommArr_mk, hcomm_mk, Array.mkEmpty_eq,
    Array.size_append, Array.size_map, Array.size_range, Array.size_push, Array.size_empty,
    Nat.zero_add, Nat.reduceAdd] at hst
  rw [forIn_booleans (fun b ↦ s!"leaf bit {b}") ht 4 #[] _ _ _ _ _ (by simp)] at hst
  simp only [Array.empty_append, Array.size_append,
    Array.size_map, Array.size_range, Array.size_push, Nat.reduceAdd] at hst
  rw [forIn_booleans (fun b ↦ s!"counter bit {b}") 32 (6 + ht) #[] _ _ _ _ _
    (by simp; omega)] at hst
  simp only [Array.empty_append, Array.size_append,
    Array.size_map, Array.size_range, Array.size_push, Nat.reduceAdd] at hst
  rw [forIn_committedArray2 (fun z ↦ s!"sibling {z}") ht (42 + ht) #[] _ _ _ _ _
    (by simp; omega)] at hst
  simp only [Array.empty_append] at hst
  have hflS := flatten_committed2_size (fun z ↦ s!"sibling {z}") ht
  rw [forIn_committedArray2 (fun z ↦ s!"parent {z + 1}") ht (42 + 3 * ht) #[] _ _ _ _ _
    (by simp only [Array.size_append, Array.size_map, Array.size_range, Array.size_push, hflS]; omega)] at hst
  simp only [Array.empty_append] at hst
  have hflP := flatten_committed2_size (fun z ↦ s!"parent {z + 1}") ht
  have hsz_comm : ((((((Array.range 2).map (fun i ↦ ({ name := s!"{"seed"}_{i}", kind := .committed 0 } : Column))).push
        { name := "a1", kind := .committed 0 }).push { name := "key pair", kind := .committed 0 } ++
      (Array.range ht).map (fun b ↦ ({ name := s!"leaf bit {b}", kind := .committed 0 } : Column))) ++
      (Array.range 2).map (fun i ↦ ({ name := s!"{"message"}_{i}", kind := .committed 0 } : Column)) ++
      (Array.range 32).map (fun b ↦ ({ name := s!"counter bit {b}", kind := .committed 0 } : Column))) ++
      (Array.range 2).map (fun i ↦ ({ name := s!"{"encoding"}_{i}", kind := .committed 0 } : Column)) ++
      (Array.range 2).map (fun i ↦ ({ name := s!"{"leaf"}_{i}", kind := .committed 0 } : Column)) ++
      ((Array.range ht).map (fun b ↦ #[({ name := s!"{s!"sibling {b}"}_{0}", kind := .committed 0 } : Column),
        { name := s!"{s!"sibling {b}"}_{1}", kind := .committed 0 }])).flatten ++
      ((Array.range ht).map (fun b ↦ #[({ name := s!"{s!"parent {b + 1}"}_{0}", kind := .committed 0 } : Column),
        { name := s!"{s!"parent {b + 1}"}_{1}", kind := .committed 0 }])).flatten).size = 42 + 5 * ht := by
    simp only [Array.size_append, Array.size_map, Array.size_range, Array.size_push, hflS, hflP]
    omega
  -- Split on `layer == 0` vs `layer ≠ 0` cleanly.
  have hstruct_mk : ∀ (n : String) (st : Ir.Structure) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.structureCol n st) ⟨nm, rows, lh, cols, body⟩ =
        (colVar cols.size, ⟨nm, rows, lh, cols.push { name := n, kind := .structure st }, body⟩) :=
    fun _ _ _ _ _ _ _ ↦ rfl
  have hpush_mk : ∀ (t : Array (Expression K)) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.push t) ⟨nm, rows, lh, cols, body⟩ =
        ((), ⟨nm, rows, lh, cols, body >>= fun _ ↦ flushDynamic .push t none⟩) := fun _ _ _ _ _ _ ↦ rfl
  have hpull_mk : ∀ (t : Array (Expression K)) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.pull t) ⟨nm, rows, lh, cols, body⟩ =
        ((), ⟨nm, rows, lh, cols, body >>= fun _ ↦ flushDynamic .pull t none⟩) := fun _ _ _ _ _ _ ↦ rfl
  have hemit_mk : ∀ (op : Circuit K Unit) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.emit op) ⟨nm, rows, lh, cols, body⟩ =
        ((), ⟨nm, rows, lh, cols, body >>= fun _ ↦ op⟩) := fun _ _ _ _ _ _ ↦ rfl
  have hfk_dig : forsKey4.digestRequests = (3584, 4) := by decide
  have hlf_dig : leaves4.digestRequests = (3492, 8) := by decide
  have hcw : ChainsInfo.wireExponents layer.toUInt64 = (65 * layer.toUInt64, 65 * layer.toUInt64 + 64) := rfl
  simp only [hstruct_mk, hpull_mk, hfk_dig, hlf_dig, hcw,
    ChainsInfo.startTuple, ChainsInfo.endTuple, getElem!_map_range, Nat.reduceLT,
    hsz_comm] at hst
  -- Evaluate the `if layer == 0` branch and climb loop.
  set fkOff := if layer = 0 then 1 else 0
  have hpush_at : ∀ (xs : Array Column) (a : Column) (i : Nat) (hi : i = xs.size),
      (xs.push a)[i]'(by rw [Array.size_push, hi]; exact Nat.lt_succ_self _) = a := by
    intro xs a i hi; subst hi; exact Array.getElem_push_eq
  -- Shared post-processing helper for both `layer = 0` and `layer ≠ 0`.
  have hcur_h0 : ∀ r : Row, r (42 + 3 * ht + 2 * (ht - 1)) = layerCur0 ht r ht := fun r ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hht_pos)
    rw [hm]; simp [layerCur0]
  have hcur_h1 : ∀ r : Row, r (42 + 3 * ht + 2 * (ht - 1) + 1) = layerCur1 ht r ht := fun r ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hht_pos)
    rw [hm]; simp [layerCur1, show 42 + 3 * (m + 1) + 2 * m + 1 = 43 + 3 * (m + 1) + 2 * m by omega]
  have hsib_eq : ((Array.range ht).map fun b ↦ #[colVar (42 + (ht + 2 * b)), colVar (42 + (ht + (2 * b + 1)))]) =
      (Array.range ht).map fun b ↦ #[colVar (42 + ht + 2 * b), colVar (42 + ht + 2 * b + 1)] := by
    congr 1; funext b
    rw [show 42 + (ht + 2 * b) = 42 + ht + 2 * b by omega,
        show 42 + (ht + (2 * b + 1)) = 42 + ht + 2 * b + 1 by omega]
  have hpar_eq : ((Array.range ht).map fun b ↦ #[colVar (42 + (3 * ht + 2 * b)), colVar (42 + (3 * ht + (2 * b + 1)))]) =
      (Array.range ht).map fun b ↦ #[colVar (42 + 3 * ht + 2 * b), colVar (42 + 3 * ht + 2 * b + 1)] := by
    congr 1; funext b
    rw [show 42 + (3 * ht + 2 * b) = 42 + 3 * ht + 2 * b by omega,
        show 42 + (3 * ht + (2 * b + 1)) = 42 + 3 * ht + 2 * b + 1 by omega]
  have hleaf2 : ((Array.range 2).map fun i ↦ colVar (4 + (ht + (36 + i)))) = #[colVar (40 + ht), colVar (41 + ht)] :=
    Array.toList_inj.mp (by
      simp [List.range_succ, show 4 + (ht + 36) = 40 + ht by omega, show 4 + (ht + 37) = 41 + ht by omega])
  have henc2 : ((Array.range 2).map fun i ↦ colVar (4 + (ht + (34 + i)))) = #[colVar (38 + ht), colVar (39 + ht)] :=
    Array.toList_inj.mp (by
      simp [List.range_succ, show 4 + (ht + 34) = 38 + ht by omega, show 4 + (ht + 35) = 39 + ht by omega])
  have hmsg2 : ((Array.range 2).map fun i ↦ colVar (4 + (ht + i))) = #[colVar (4 + ht), colVar (5 + ht)] :=
    Array.toList_inj.mp (by
      simp [List.range_succ, show 4 + (ht + 1) = 5 + ht by omega])
  have hcnt_fn : (fun b ↦ colVar (6 + (ht + b))) = (fun b ↦ colVar (6 + ht + b)) :=
    funext fun b ↦ by congr 1; omega
  have hidx_norm : 42 + (5 * ht + 1) = 43 + 5 * ht ∧ 42 + (5 * ht + 2) = 44 + 5 * ht ∧
      42 + (5 * ht + 3) = 45 + 5 * ht ∧ 42 + (5 * ht + 4) = 46 + 5 * ht ∧
      42 + (5 * ht + 5) = 47 + 5 * ht ∧ 42 + (5 * ht + 6) = 48 + 5 * ht ∧
      4 + (ht + 0) = 4 + ht ∧ 4 + (ht + 1) = 5 + ht ∧
      4 + (ht + (34 + 0)) = 38 + ht ∧ 4 + (ht + (34 + 1)) = 39 + ht ∧
      4 + (ht + (36 + 0)) = 40 + ht ∧ 4 + (ht + (36 + 1)) = 41 + ht ∧
      42 + (3 * ht + 2 * (ht - 1)) = 42 + 3 * ht + 2 * (ht - 1) ∧
      42 + (3 * ht + (2 * (ht - 1) + 1)) = 42 + 3 * ht + 2 * (ht - 1) + 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have henc_in : ∀ (r : Row) (data : ProverData K) (l : Nat) (hl25 : l < 25),
      Expression.eval ⟨r, data⟩
        ((((((((((Array.replicate STATE_LANES (constWord 0)).set! 0 (colVar 0)).set! 1 (colVar 1)).set!
          2 (constWord (layer.toUInt64 <<< 24))).set! 3 (colVar 2)).set!
          4 (colVar 3 + constWord (typeLane WOTS_ENC))).set!
          6 (colVar (4 + ht))).set! 7 (colVar (5 + ht))).set!
          8 (spreadExpr ((Array.range 32).map fun b ↦ colVar (6 + ht + b)) (fun b ↦ b) +
            constWord ((1 : UInt64) <<< 32))).set! 16 (constWord PAD_LAST))[l]! =
        layerEncLanes layer ht r l := by
    intro r data l hl25
    have hcnt : Expression.eval ⟨r, data⟩
        (spreadExpr ((Array.range 32).map fun b ↦ colVar (6 + ht + b)) (fun b ↦ b)) =
        layerCounterWord ht r := by
      rw [eval_spreadExpr]
      simp only [Array.size_map, Array.size_range, layerCounterWord, spreadK]
      refine congrArg List.sum (List.map_congr_left fun t ht32 ↦ ?_)
      have ht32' : t < 32 := List.mem_range.mp ht32
      rw [getElem!_pos _ t (by simp; omega)]; simp
    have hset : ∀ (a : Array (Expression K)) (idx j : Nat) (v : Expression K),
        idx < a.size → j < a.size → (a.set! idx v)[j]! = if j = idx then v else a[j]! := by
      intro a idx j v hi hj
      rw [Array.set!_eq_setIfInBounds, getElem!_pos _ j (by rw [Array.size_setIfInBounds]; exact hj),
        Array.getElem_setIfInBounds]
      · by_cases hji : j = idx
        · subst hji; simp
        · simp [hji, Ne.symm hji, getElem!_pos a j hj]
      · exact hj
    have hrep : ∀ j < 25, (Array.replicate STATE_LANES (constWord 0))[j]! = constWord 0 := by
      intro j hj; rw [getElem!_pos _ j (by simp [STATE_LANES]; exact hj)]; simp
    interval_cases l <;>
      simp (disch := simp [STATE_LANES]) only [hset, hrep, ↓reduceIte, Nat.reduceEqDiff,
        eval_colVar, eval_constWord, eval_add', word_zero, hcnt, layerEncLanes]
  have hi0 : lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 :=
    (lookupChannel_standardChannelMap _ _).2.1
  have hi1 : lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 :=
    (lookupChannel_standardChannelMap _ _).2.2.1
  have ho0 : lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 :=
    (lookupChannel_standardChannelMap _ _).2.2.2.1
  have hreqEnc_toNat : (reqEnc4 layer).toUInt64.toNat = reqEnc4 layer := by
    interval_cases layer <;> decide
  have hpathReq_toNat : (pathReq4 layer).toUInt64.toNat = pathReq4 layer := by
    interval_cases layer <;> decide
  have hlayer_toNat : layer.toUInt64.toNat = layer := by
    interval_cases layer <;> decide
  have hht_toNat : ht.toUInt64.toNat = ht := by
    dsimp [ht]; interval_cases layer <;> decide
  -- Now dispatch `layer = 0` vs `layer = 1 ∨ layer = 2`.
  by_cases h0 : layer = 0
  · subst h0
    simp only [BEq.rfl, ↓reduceIte, run_bind, hstruct_mk, hemit_mk,
      hpush_mk, hpull_mk, Array.size_push, hsz_comm, Nat.add_assoc, Nat.reduceAdd] at hst
    rw [forIn_layerClimb 0 ht _ _ _ _ _ _ _ (pathReq4 0).toUInt64 2 ht (48 + 5 * ht + fkOff)
      _ _ _ _ _ _ (by simp only [Array.size_push, hsz_comm, fkOff, ↓reduceIte]; omega)] at hst
    simp only [Nat.ne_of_gt hht_pos, ↓reduceIte, getElem!_map_range, show ht - 1 < ht by omega] at hst
    rcases st with ⟨nm, rows, lh, cols, body⟩
    dsimp only [Option.getD] at hst hc
    obtain ⟨rfl, rfl, rfl, rfl, hbody⟩ := CleanTB.mk.inj (Prod.mk.inj hst).2
    obtain ⟨hrows, hlh, hpre⟩ := compileCleanTable_shape hc
    refine ⟨hrows, hlh, fun z hz r hrow ↦ ?_⟩
    have data : ProverData K := fun _ _ ↦ #[]
    have hz2 : z < 2 ^ 2 := hz
    have h42 : r (42 + 5 * ht) = gp z := by
      have hk := structCol_at hpre hrow (42 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        iterate 6 rw [Array.getElem_push_lt (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [hpush_at _ _ _ hsz_comm.symm])
      rw [hk, rowIds_eval_bits (by decide) hz2 (by simp; omega)]; simp
    have h43 : r (43 + 5 * ht) = gp (3584 + 4 * z) := by
      have hk := structCol_at hpre hrow (43 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        iterate 5 rw [Array.getElem_push_lt (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [hpush_at _ _ _ (by simp only [Array.size_push, hsz_comm]; omega)])
      rw [hk, rowIds_eval_bits (by decide) hz2 (by simp; omega)]; simp
    have h44 : r (44 + 5 * ht) = gp (reqEnc4 0 + z) := by
      have hk := structCol_at hpre hrow (44 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        iterate 4 rw [Array.getElem_push_lt (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [hpush_at _ _ _ (by simp only [Array.size_push, hsz_comm]; omega)])
      rw [hk, rowIds_eval_bits (by decide) hz2 (by simp [reqEnc4]; omega)]
      simp [hreqEnc_toNat]
    have h45 : r (45 + 5 * ht) = gp (65 * 0 + 195 * z) := by
      have hk := structCol_at hpre hrow (45 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        iterate 3 rw [Array.getElem_push_lt (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [hpush_at _ _ _ (by simp only [Array.size_push, hsz_comm]; omega)])
      rw [hk, rowIds_eval_bits (by decide) hz2 (by simp; omega)]; simp
    have h46 : r (46 + 5 * ht) = gp (65 * 0 + 64 + 195 * z) := by
      have hk := structCol_at hpre hrow (46 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        iterate 2 rw [Array.getElem_push_lt (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [hpush_at _ _ _ (by simp only [Array.size_push, hsz_comm]; omega)])
      rw [hk, rowIds_eval_bits (by decide) hz2 (by simp; omega)]; simp
    have h47 : r (47 + 5 * ht) = gp (0 + 3 * z) := by
      have hk := structCol_at hpre hrow (47 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [Array.getElem_push_lt (by simp only [Array.size_push, hsz_comm]; omega),
          hpush_at _ _ _ (by simp only [Array.size_push, hsz_comm]; omega)])
      rw [hk, rowIds_eval_bits (by decide) hz2 (by simp; omega)]; simp
    have h48 : r (48 + 5 * ht) = gp (3492 + 8 * 0 + 24 * z) := by
      have hk := structCol_at hpre hrow (48 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [hpush_at _ _ _ (by simp only [Array.size_push, hsz_comm]; omega)])
      rw [hk, rowIds_eval_bits (by decide) hz2 (by simp; omega)]; simp
    have hreq : ∀ j < ht, r (48 + 5 * ht + fkOff + j) = gp (pathReq4 0 + j + ht * z) := by
      intro j hj
      have hk := structCol_at hpre hrow (48 + 5 * ht + fkOff + j)
        (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range, fkOff, ↓reduceIte]; omega) (by
          rw [Array.getElem_append_right (by simp only [Array.size_push, hsz_comm, fkOff, ↓reduceIte]; omega)]
          have hidx : 48 + 5 * ht + fkOff + j - (42 + 5 * ht + 1 + 1 + 1 + 1 + 1 + 1 + 1) = j := by
            simp [fkOff]; omega
          simp only [Array.size_push, hsz_comm, layerClimbCols, hidx, Array.getElem_map,
            Array.getElem_range]
          rfl)
      rw [hk, rowIds_eval_bits (by simp [hht_toNat]; omega) hz2 (by
        have hj64 : j.toUInt64.toNat = j := by simp [Nat.toUInt64_eq]
        have hadd : ((pathReq4 0).toUInt64 + j.toUInt64).toNat = pathReq4 0 + j := by
          rw [UInt64.toNat_add, hpathReq_toNat, hj64, Nat.mod_eq_of_lt (by simp [pathReq4]; omega)]
        have hmul : ht * z ≤ 10 * 4 := Nat.mul_le_mul hht_le (by omega)
        rw [hadd, hht_toNat]; simp [pathReq4]; omega)]
      have hadd : ((pathReq4 0).toUInt64 + j.toUInt64).toNat = pathReq4 0 + j := by
        have hj64 : j.toUInt64.toNat = j := by simp [Nat.toUInt64_eq]
        rw [UInt64.toNat_add, hpathReq_toNat, hj64, Nat.mod_eq_of_lt (by simp [pathReq4]; omega)]
      rw [hadd, hht_toNat]
    have hcon := compileCleanTable_constraints hc r data hrow.constraints
    rw [← hbody] at hcon
    simp only [toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_flushDynamic,
      constraintsHoldFlat_layerClimb, toFlat_keccakCall, constraintsHoldFlat_keccakInputs,
      constraintsHoldFlat_keccakOutputs, constraintsHoldFlat_boolLoop, toFlat_pure,
      FlatOperation.ConstraintsHoldFlat, true_and, and_true] at hcon
    have hfl := fun dir ↦ compileCleanTable_flushes hc dir r data
    have hclimb := fun body off ↦ filterMap_layerClimb 0 ht r data z hi0 hi1 ho0 (48 + 5 * ht + fkOff) hreq body ht le_rfl off
    refine ⟨⟨hcon.1, fun b hb ↦ by simpa [show 6 + (ht + b) = 6 + ht + b by omega] using hcon.2 b hb⟩, ?_, ?_⟩
    · rw [hfl .push, ← hbody]
      simp only [toFlat_seq, List.filterMap_append, hsib_eq, hpar_eq, hleaf2, (hclimb _ _).1,
        flatTuples_flushDynamic, toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1,
        flatTuples_keccakOutputs_digest16 ho0, filterMap_boolLoop, toFlat_pure, List.filterMap_nil,
        reduceCtorEq, false_and, true_and, ↓reduceIte, Option.map_none, Option.getD_none,
        List.nil_append, List.append_nil, Array.toList_append,
        List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ,
        List.map_cons, List.map_nil, eval_colVar, eval_constWord, eval_add', word_one, word_zero,
        hidx_norm, h42, h45, h47, hcur_h0, hcur_h1, sphincsLayerPushes, chains4, leaves4, List.cons_append]
    · rw [hfl .pull, ← hbody]
      have henc14 : (List.range 14).map (fun i ↦ Expression.eval ⟨r, data⟩
          ((((((((((Array.replicate STATE_LANES (constWord 0)).set! 0 (colVar 0)).set! 1 (colVar 1)).set!
            2 (constWord ((0 : Nat).toUInt64 <<< 24))).set! 3 (colVar 2)).set!
            4 (colVar 3 + constWord (typeLane WOTS_ENC))).set!
            6 (colVar (4 + ht))).set! 7 (colVar (5 + ht))).set!
            8 (spreadExpr ((Array.range 32).map fun b ↦ colVar (6 + ht + b)) (fun b ↦ b) +
              constWord ((1 : UInt64) <<< 32))).set! 16 (constWord PAD_LAST))[i]!) =
          (List.range 14).map (layerEncLanes 0 ht r) :=
        List.map_congr_left fun i hi ↦ henc_in r data i (by have := List.mem_range.mp hi; omega)
      have henc11 : (List.range 11).map (fun i ↦ Expression.eval ⟨r, data⟩
          ((((((((((Array.replicate STATE_LANES (constWord 0)).set! 0 (colVar 0)).set! 1 (colVar 1)).set!
            2 (constWord ((0 : Nat).toUInt64 <<< 24))).set! 3 (colVar 2)).set!
            4 (colVar 3 + constWord (typeLane WOTS_ENC))).set!
            6 (colVar (4 + ht))).set! 7 (colVar (5 + ht))).set!
            8 (spreadExpr ((Array.range 32).map fun b ↦ colVar (6 + ht + b)) (fun b ↦ b) +
              constWord ((1 : UInt64) <<< 32))).set! 16 (constWord PAD_LAST))[14 + i]!) =
          (List.range 11).map fun i ↦ layerEncLanes 0 ht r (14 + i) :=
        List.map_congr_left fun i hi ↦ henc_in r data (14 + i) (by have := List.mem_range.mp hi; omega)
      simp only [toFlat_seq, List.filterMap_append, hsib_eq, hpar_eq, hleaf2, henc2, hmsg2, hcnt_fn,
        hidx_norm, (hclimb _ _).2, flatTuples_flushDynamic,
        toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_digest16 ho0,
        filterMap_boolLoop, toFlat_pure, List.filterMap_nil,
        reduceCtorEq, false_and, and_self, ↓reduceIte, Option.map_none, Option.getD_none,
        List.nil_append, List.append_nil, List.append_assoc,
        Array.toList_append, Array.toList_map, Array.toList_range,
        List.map_map, List.map_cons, List.map_nil, Function.comp_def,
        eval_colVar, eval_constWord, eval_add', henc14, henc11,
        h42, h43, h44, h46, h48, sphincsLayerPulls, kin, chains4, List.cons_append]
      rfl
  · have hbeq0 : (layer == 0) = false := beq_false_of_ne h0
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, run_bind, hstruct_mk,
      hemit_mk, hpush_mk, hpull_mk, Array.size_push, hsz_comm, Nat.add_assoc, Nat.reduceAdd] at hst
    rw [forIn_layerClimb layer ht _ _ _ _ _ _ _ (pathReq4 layer).toUInt64 2 ht (48 + 5 * ht + fkOff)
      _ _ _ _ _ _ (by simp only [Array.size_push, hsz_comm, fkOff, h0, ↓reduceIte]; omega)] at hst
    simp only [Nat.ne_of_gt hht_pos, ↓reduceIte, getElem!_map_range, show ht - 1 < ht by omega] at hst
    rcases st with ⟨nm, rows, lh, cols, body⟩
    dsimp only [Option.getD] at hst hc
    obtain ⟨rfl, rfl, rfl, rfl, hbody⟩ := CleanTB.mk.inj (Prod.mk.inj hst).2
    obtain ⟨hrows, hlh, hpre⟩ := compileCleanTable_shape hc
    refine ⟨hrows, hlh, fun z hz r hrow ↦ ?_⟩
    have data : ProverData K := fun _ _ ↦ #[]
    have hz2 : z < 2 ^ 2 := hz
    have h42 : r (42 + 5 * ht) = gp z := by
      have hk := structCol_at hpre hrow (42 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        iterate 5 rw [Array.getElem_push_lt (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [hpush_at _ _ _ hsz_comm.symm])
      rw [hk, rowIds_eval_bits (by decide) hz2 (by simp; omega)]; simp
    have h43 : r (43 + 5 * ht) = gp (reqEnc4 layer + z) := by
      have hk := structCol_at hpre hrow (43 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        iterate 4 rw [Array.getElem_push_lt (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [hpush_at _ _ _ (by simp only [Array.size_push, hsz_comm]; omega)])
      rw [hk, rowIds_eval_bits (by decide) hz2 (by
        have : reqEnc4 layer ≤ 1073 := by interval_cases layer <;> decide
        rw [hreqEnc_toNat]; simp; omega)]
      simp [hreqEnc_toNat]
    have h44 : r (44 + 5 * ht) = gp (65 * layer + 195 * z) := by
      have hk := structCol_at hpre hrow (44 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        iterate 3 rw [Array.getElem_push_lt (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [hpush_at _ _ _ (by simp only [Array.size_push, hsz_comm]; omega)])
      have hm65 : (65 * layer.toUInt64).toNat = 65 * layer := by interval_cases layer <;> decide
      rw [hk, rowIds_eval_bits (by decide) hz2 (by rw [hm65]; simp; omega), hm65]; rfl
    have h45 : r (45 + 5 * ht) = gp (65 * layer + 64 + 195 * z) := by
      have hk := structCol_at hpre hrow (45 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        iterate 2 rw [Array.getElem_push_lt (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [hpush_at _ _ _ (by simp only [Array.size_push, hsz_comm]; omega)])
      have hm65 : (65 * layer.toUInt64 + 64).toNat = 65 * layer + 64 := by interval_cases layer <;> decide
      rw [hk, rowIds_eval_bits (by decide) hz2 (by rw [hm65]; simp; omega), hm65]; rfl
    have h46 : r (46 + 5 * ht) = gp (layer + 3 * z) := by
      have hk := structCol_at hpre hrow (46 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [Array.getElem_push_lt (by simp only [Array.size_push, hsz_comm]; omega),
          hpush_at _ _ _ (by simp only [Array.size_push, hsz_comm]; omega)])
      rw [hk, rowIds_eval_bits (by decide) hz2 (by rw [hlayer_toNat]; simp; omega), hlayer_toNat]; rfl
    have h47 : r (47 + 5 * ht) = gp (3492 + 8 * layer + 24 * z) := by
      have hk := structCol_at hpre hrow (47 + 5 * ht) (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range]; omega) (by
        rw [Array.getElem_append_left (by simp only [Array.size_push, hsz_comm]; omega)]
        rw [hpush_at _ _ _ (by simp only [Array.size_push, hsz_comm]; omega)])
      have hl3492 : (3492 + 8 * layer.toUInt64).toNat = 3492 + 8 * layer := by interval_cases layer <;> decide
      rw [hk, rowIds_eval_bits (by decide) hz2 (by rw [hl3492]; simp; omega), hl3492]; rfl
    have hreq : ∀ j < ht, r (48 + 5 * ht + fkOff + j) = gp (pathReq4 layer + j + ht * z) := by
      intro j hj
      have hk := structCol_at hpre hrow (48 + 5 * ht + fkOff + j)
        (by rw [Array.size_append]; simp only [Array.size_push, hsz_comm, layerClimbCols, Array.size_map, Array.size_range, fkOff, h0, ↓reduceIte]; omega) (by
          rw [Array.getElem_append_right (by simp only [Array.size_push, hsz_comm, fkOff, h0, ↓reduceIte]; omega)]
          have hidx : 48 + 5 * ht + fkOff + j - (42 + 5 * ht + 1 + 1 + 1 + 1 + 1 + 1) = j := by
            simp [fkOff, h0]; omega
          simp only [Array.size_push, hsz_comm, layerClimbCols, hidx, Array.getElem_map,
            Array.getElem_range]
          rfl)
      rw [hk, rowIds_eval_bits (by simp [hht_toNat]; omega) hz2 (by
        have hj64 : j.toUInt64.toNat = j := by simp [Nat.toUInt64_eq]
        have hadd : ((pathReq4 layer).toUInt64 + j.toUInt64).toNat = pathReq4 layer + j := by
          rw [UInt64.toNat_add, hpathReq_toNat, hj64, Nat.mod_eq_of_lt (by
            have : pathReq4 layer ≤ 1141 := by interval_cases layer <;> decide
            omega)]
        have hmul : ht * z ≤ 10 * 4 := Nat.mul_le_mul hht_le (by omega)
        rw [hadd, hht_toNat]
        have : pathReq4 layer ≤ 1141 := by interval_cases layer <;> decide
        omega)]
      have hadd : ((pathReq4 layer).toUInt64 + j.toUInt64).toNat = pathReq4 layer + j := by
        have hj64 : j.toUInt64.toNat = j := by simp [Nat.toUInt64_eq]
        rw [UInt64.toNat_add, hpathReq_toNat, hj64, Nat.mod_eq_of_lt (by
          have : pathReq4 layer ≤ 1141 := by interval_cases layer <;> decide
          omega)]
      rw [hadd, hht_toNat]
    have hcon := compileCleanTable_constraints hc r data hrow.constraints
    rw [← hbody] at hcon
    simp only [toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_flushDynamic,
      constraintsHoldFlat_layerClimb, toFlat_keccakCall, constraintsHoldFlat_keccakInputs,
      constraintsHoldFlat_keccakOutputs, constraintsHoldFlat_boolLoop, toFlat_pure,
      FlatOperation.ConstraintsHoldFlat, true_and, and_true] at hcon
    have hfl := fun dir ↦ compileCleanTable_flushes hc dir r data
    have hclimb := fun body off ↦ filterMap_layerClimb layer ht r data z hi0 hi1 ho0 (48 + 5 * ht + fkOff) hreq body ht le_rfl off
    refine ⟨⟨hcon.1, fun b hb ↦ by simpa [show 6 + (ht + b) = 6 + ht + b by omega] using hcon.2 b hb⟩, ?_, ?_⟩
    · rw [hfl .push, ← hbody]
      simp only [toFlat_seq, List.filterMap_append, hsib_eq, hpar_eq, hleaf2, (hclimb _ _).1,
        flatTuples_flushDynamic, toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1,
        flatTuples_keccakOutputs_digest16 ho0, filterMap_boolLoop, toFlat_pure, List.filterMap_nil,
        reduceCtorEq, false_and, true_and, ↓reduceIte, Option.map_none, Option.getD_none,
        List.nil_append, List.append_nil, Array.toList_append,
        List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ,
        List.map_cons, List.map_nil, eval_colVar, eval_constWord, eval_add', word_one, word_zero,
        hidx_norm, h42, h44, h46, hcur_h0, hcur_h1, sphincsLayerPushes, chains4, leaves4, List.cons_append]
    · rw [hfl .pull, ← hbody]
      have henc14 : (List.range 14).map (fun i ↦ Expression.eval ⟨r, data⟩
          ((((((((((Array.replicate STATE_LANES (constWord 0)).set! 0 (colVar 0)).set! 1 (colVar 1)).set!
            2 (constWord (layer.toUInt64 <<< 24))).set! 3 (colVar 2)).set!
            4 (colVar 3 + constWord (typeLane WOTS_ENC))).set!
            6 (colVar (4 + ht))).set! 7 (colVar (5 + ht))).set!
            8 (spreadExpr ((Array.range 32).map fun b ↦ colVar (6 + ht + b)) (fun b ↦ b) +
              constWord ((1 : UInt64) <<< 32))).set! 16 (constWord PAD_LAST))[i]!) =
          (List.range 14).map (layerEncLanes layer ht r) :=
        List.map_congr_left fun i hi ↦ henc_in r data i (by have := List.mem_range.mp hi; omega)
      have henc11 : (List.range 11).map (fun i ↦ Expression.eval ⟨r, data⟩
          ((((((((((Array.replicate STATE_LANES (constWord 0)).set! 0 (colVar 0)).set! 1 (colVar 1)).set!
            2 (constWord (layer.toUInt64 <<< 24))).set! 3 (colVar 2)).set!
            4 (colVar 3 + constWord (typeLane WOTS_ENC))).set!
            6 (colVar (4 + ht))).set! 7 (colVar (5 + ht))).set!
            8 (spreadExpr ((Array.range 32).map fun b ↦ colVar (6 + ht + b)) (fun b ↦ b) +
              constWord ((1 : UInt64) <<< 32))).set! 16 (constWord PAD_LAST))[14 + i]!) =
          (List.range 11).map fun i ↦ layerEncLanes layer ht r (14 + i) :=
        List.map_congr_left fun i hi ↦ henc_in r data (14 + i) (by have := List.mem_range.mp hi; omega)
      simp only [toFlat_seq, List.filterMap_append, hsib_eq, hpar_eq, hleaf2, henc2, hcnt_fn,
        hidx_norm, (hclimb _ _).2, flatTuples_flushDynamic,
        toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_digest16 ho0,
        filterMap_boolLoop, toFlat_pure, List.filterMap_nil,
        reduceCtorEq, false_and, and_self, ↓reduceIte, Option.map_none, Option.getD_none,
        List.nil_append, List.append_nil, List.append_assoc,
        Array.toList_append, Array.toList_map, Array.toList_range,
        List.map_map, List.map_cons, List.map_nil, Function.comp_def,
        eval_colVar, eval_constWord, eval_add', henc14, henc11,
        h42, h43, h45, h47, sphincsLayerPulls, h0, kin, chains4, List.cons_append]
      rfl

end LeanCircuitFormal.Sphincs

end
