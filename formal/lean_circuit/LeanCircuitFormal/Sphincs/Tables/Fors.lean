module

public import LeanCircuitFormal.Sphincs.Tables.Common

/-!
# `sphincs fors` (`96` rows) flushes its vocabulary's tuples
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Sphincs LeanCircuitFormal.Xmss
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Xmss.SigPath LeanCircuitFormal.Sphincs.Tables

private theorem log2Ceil_96 : log2Ceil 96 = 7 :=
  log2Ceil_eq_of_bounds (k := 6) (by decide) (by decide)

/-- The `Clean` body emitted by `k` steps of the FORS Merkle climb loop. -/
private def forsClimbBody (nLeafCols : Array (Expression K)) (treeCols : Array (Expression K))
    (fseed0 fseed1 a1 a2 : Expression K)
    (siblings parents : Array (Array (Expression K))) (colBase : Nat) (body : Circuit K Unit) :
    Nat → Array (Expression K) → Circuit K Unit
  | 0, _ => body
  | k + 1, init =>
    let cur := if k = 0 then init else parents[k - 1]!
    let b := nLeafCols[k]!
    let sib := siblings[k]!
    let flip0 := b * (cur[0]! + sib[0]!)
    let flip1 := b * (cur[1]! + sib[1]!)
    let left0 := cur[0]! + flip0
    let left1 := cur[1]! + flip1
    let right0 := sib[0]! + flip0
    let right1 := sib[1]! + flip1
    let nw := spreadExpr (nLeafCols.extract (k + 1) FORS_HEIGHT ++ treeCols) (fun b ↦ be32Bit b 1) +
      constWord ((k + 1).toUInt64 <<< 24)
    let nodeIn := oneBlockExpr #[fseed0, fseed1, constWord 0, a1, a2, nw, left0, left1, right0, right1]
    forsClimbBody nLeafCols treeCols fseed0 fseed1 a1 a2 siblings parents colBase body k init >>=
      fun _ ↦ keccakCall (colVar (colBase + k)) nodeIn (.digest16 parents[k]!) none

private def forsClimbCols (reqFors : UInt64) (bitsF : Nat) (k : Nat) : Array Column :=
  (Array.range k).map fun j ↦
    { name := s!"node req {j}",
      kind := .structure (rowIds (reqFors + 1 + j.toUInt64) (1 + FORS_HEIGHT.toUInt64) bitsF) }

private theorem forIn_forsClimb (leafBits treeBits : Array (Expression K))
    (fseed0 fseed1 a1 a2 : Expression K) (siblings parents : Array (Array (Expression K)))
    (reqFors : UInt64) (bitsF : Nat) (k : Nat) :
    ∀ (colBase : Nat) (init : Array (Expression K)) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      cols.size = colBase →
      StateT.run (forIn (m := TB) [0:k] init fun j cur ↦ do
        let b := leafBits[j]!
        let sib := siblings[j]!
        let flip0 := b * (cur[0]! + sib[0]!)
        let flip1 := b * (cur[1]! + sib[1]!)
        let left0 := cur[0]! + flip0
        let left1 := cur[1]! + flip1
        let right0 := sib[0]! + flip0
        let right1 := sib[1]! + flip1
        let nodeWord := spreadExpr (leafBits.extract (j + 1) FORS_HEIGHT ++ treeBits) (fun b ↦ be32Bit b 1) +
          constWord ((j + 1).toUInt64 <<< 24)
        let nodeIn := oneBlockExpr #[fseed0, fseed1, constWord 0, a1, a2,
          nodeWord, left0, left1, right0, right1]
        let reqZ ← TB.structureCol s!"node req {j}"
          (rowIds (reqFors + 1 + j.toUInt64) (1 + FORS_HEIGHT.toUInt64) bitsF)
        TB.emit (keccakCall reqZ nodeIn (.digest16 parents[j]!) none)
        pure (ForInStep.yield parents[j]!)) ⟨nm, rows, lh, cols, body⟩ =
      (if k = 0 then init else parents[k - 1]!,
        ⟨nm, rows, lh,
          cols ++ forsClimbCols reqFors bitsF k,
          forsClimbBody leafBits treeBits fseed0 fseed1 a1 a2 siblings parents colBase body k init⟩) := by
  induction k with
  | zero =>
    intro colBase init nm rows lh cols body _
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_one_sub_one, Nat.div_one, List.range'_zero, List.forIn_nil, run_pure, ↓reduceIte,
      forsClimbCols, forsClimbBody]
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
      TB.emit_run, Array.size_append, forsClimbCols, Array.size_map, Array.size_range, hbase,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, forsClimbBody]
    congr 2
    rw [Array.range_succ, Array.map_append, Array.map_singleton, ← Array.append_assoc]; rfl

private theorem constraintsHoldFlat_forsClimb (leafBits treeBits : Array (Expression K))
    (fseed0 fseed1 a1 a2 : Expression K) (siblings parents : Array (Array (Expression K)))
    (colBase : Nat) (body : Circuit K Unit) (init : Array (Expression K))
    (r : Row) (data : ProverData K) (k : Nat) :
    ∀ off, FlatOperation.ConstraintsHoldFlat ⟨r, data⟩
        (Operations.toFlat (forsClimbBody leafBits treeBits fseed0 fseed1 a1 a2 siblings parents
          colBase body k init off).2) ↔
      FlatOperation.ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat (body off).2) := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro off
    simp only [forsClimbBody, toFlat_seq, constraintsHoldFlat_append, toFlat_keccakCall,
      constraintsHoldFlat_keccakInputs, constraintsHoldFlat_keccakOutputs, and_true, ih]

private theorem forsNodeWord_eval (r : Row) (data : ProverData K) {j : Nat} :
    Expression.eval ⟨r, data⟩
      (spreadExpr
        (((Array.range FORS_HEIGHT).map fun b ↦ colVar (5 + b)).extract j FORS_HEIGHT ++
          (Array.range 5).map fun b ↦ colVar b)
        (fun b ↦ be32Bit b 1) + constWord (j.toUInt64 <<< 24)) =
      forsNodeWord r j := by
  rw [eval_add', eval_spreadExpr, eval_constWord]
  unfold forsNodeWord
  refine congrArg (· + word (j.toUInt64 <<< 24)) ?_
  have hsz1 : (((Array.range FORS_HEIGHT).map fun b ↦ colVar (5 + b)).extract j FORS_HEIGHT).size =
      FORS_HEIGHT - j := by
    simp [Array.size_extract, FORS_HEIGHT]
  have hsz : (((Array.range FORS_HEIGHT).map fun b ↦ colVar (5 + b)).extract j FORS_HEIGHT ++
      (Array.range 5).map fun b ↦ colVar b).size = (FORS_HEIGHT - j) + 5 := by
    rw [Array.size_append, hsz1, Array.size_map, Array.size_range]
  rw [hsz]
  unfold spreadK
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  have ht' : t < (FORS_HEIGHT - j) + 5 := List.mem_range.mp ht
  refine congrArg (· * word ((1 : UInt64) <<< (be32Bit t 1).toUInt64)) ?_
  dsimp only
  rw [getElem!_pos _ t (by rw [hsz]; exact ht')]
  by_cases hlt : t < FORS_HEIGHT - j
  · rw [Array.getElem_append_left (by rw [hsz1]; exact hlt), Array.getElem_extract,
      Array.getElem_map, Array.getElem_range]
    simp [hlt, eval_colVar, Nat.add_assoc]
  · rw [Array.getElem_append_right (by rw [hsz1]; omega), Array.getElem_map,
      Array.getElem_range]
    simp [hlt, hsz1, eval_colVar]

private theorem filterMap_forsClimb (r : Row) (data : ProverData K) (z : Nat)
    (hi0 : lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0)
    (hi1 : lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1)
    (ho0 : lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0)
    (hreq : ∀ j < 10, r (65 + j) = gp (10 + j + 11 * z))
    (body : Circuit K Unit) (k : Nat) (hk : k ≤ 10) :
    ∀ off,
      ((Operations.toFlat (forsClimbBody
        ((Array.range FORS_HEIGHT).map fun b ↦ colVar (5 + b))
        ((Array.range 5).map fun b ↦ colVar b)
        (colVar 15) (colVar 16) (colVar 17) (colVar 18)
        ((Array.range FORS_HEIGHT).map fun j ↦ #[colVar (23 + 2 * j), colVar (23 + 2 * j + 1)])
        ((Array.range FORS_HEIGHT).map fun j ↦ #[colVar (43 + 2 * j), colVar (43 + 2 * j + 1)])
        65 body k #[colVar 21, colVar 22] off).2).filterMap (flatTuple shared16.cmap .push ⟨r, data⟩) =
        (Operations.toFlat (body off).2).filterMap (flatTuple shared16.cmap .push ⟨r, data⟩)) ∧
      ((Operations.toFlat (forsClimbBody
        ((Array.range FORS_HEIGHT).map fun b ↦ colVar (5 + b))
        ((Array.range 5).map fun b ↦ colVar b)
        (colVar 15) (colVar 16) (colVar 17) (colVar 18)
        ((Array.range FORS_HEIGHT).map fun j ↦ #[colVar (23 + 2 * j), colVar (23 + 2 * j + 1)])
        ((Array.range FORS_HEIGHT).map fun j ↦ #[colVar (43 + 2 * j), colVar (43 + 2 * j + 1)])
        65 body k #[colVar 21, colVar 22] off).2).filterMap (flatTuple shared16.cmap .pull ⟨r, data⟩) =
        (Operations.toFlat (body off).2).filterMap (flatTuple shared16.cmap .pull ⟨r, data⟩) ++
        (List.range k).flatMap fun j ↦
          let req := gp (10 + j + 11 * z)
          kin req (oneBlockLanes (forsNodeMsg r j)) ++
            [kout16 req (r (43 + 2 * j)) (r (44 + 2 * j))]) := by
  induction k with
  | zero =>
    intro off; simp [forsClimbBody]
  | succ k ih =>
    intro off
    obtain ⟨ihPush, ihPull⟩ := ih (by omega) off
    have hcur0 : Expression.eval ⟨r, data⟩
        ((if k = 0 then #[colVar 21, colVar 22]
          else ((Array.range FORS_HEIGHT).map fun j ↦ #[colVar (43 + 2 * j), colVar (43 + 2 * j + 1)])[k - 1]!)[0]!) =
        forsCur0 r k := by
      cases k with
      | zero => rfl
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [getElem!_pos _ m (by simp [FORS_HEIGHT]; omega)]
        simp [forsCur0]
    have hcur1 : Expression.eval ⟨r, data⟩
        ((if k = 0 then #[colVar 21, colVar 22]
          else ((Array.range FORS_HEIGHT).map fun j ↦ #[colVar (43 + 2 * j), colVar (43 + 2 * j + 1)])[k - 1]!)[1]!) =
        forsCur1 r k := by
      cases k with
      | zero => rfl
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [getElem!_pos _ m (by simp [FORS_HEIGHT]; omega)]
        simp [forsCur1, show 43 + 2 * m + 1 = 44 + 2 * m by omega]
    have hlb : Expression.eval ⟨r, data⟩
        (((Array.range FORS_HEIGHT).map fun b ↦ colVar (5 + b))[k]!) = r (5 + k) := by
      rw [getElem!_pos _ k (by simp [FORS_HEIGHT]; omega)]; simp
    have hsib0 : Expression.eval ⟨r, data⟩
        ((((Array.range FORS_HEIGHT).map fun j ↦ #[colVar (23 + 2 * j), colVar (23 + 2 * j + 1)])[k]!)[0]!) =
        r (23 + 2 * k) := by
      rw [getElem!_pos _ k (by simp [FORS_HEIGHT]; omega)]; simp
    have hsib1 : Expression.eval ⟨r, data⟩
        ((((Array.range FORS_HEIGHT).map fun j ↦ #[colVar (23 + 2 * j), colVar (23 + 2 * j + 1)])[k]!)[1]!) =
        r (24 + 2 * k) := by
      rw [getElem!_pos _ k (by simp [FORS_HEIGHT]; omega)]; simp [show 23 + 2 * k + 1 = 24 + 2 * k by omega]
    have hpar0 : Expression.eval ⟨r, data⟩
        ((((Array.range FORS_HEIGHT).map fun j ↦ #[colVar (43 + 2 * j), colVar (43 + 2 * j + 1)])[k]!)[0]!) =
        r (43 + 2 * k) := by
      rw [getElem!_pos _ k (by simp [FORS_HEIGHT]; omega)]; simp
    have hpar1 : Expression.eval ⟨r, data⟩
        ((((Array.range FORS_HEIGHT).map fun j ↦ #[colVar (43 + 2 * j), colVar (43 + 2 * j + 1)])[k]!)[1]!) =
        r (44 + 2 * k) := by
      rw [getElem!_pos _ k (by simp [FORS_HEIGHT]; omega)]; simp [show 43 + 2 * k + 1 = 44 + 2 * k by omega]
    have hnw := forsNodeWord_eval r data (j := k + 1)
    constructor
    · simp only [forsClimbBody, toFlat_seq, List.filterMap_append, ihPush, toFlat_keccakCall,
        flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_digest16 ho0,
        reduceCtorEq, false_and, ↓reduceIte, List.append_nil]
    · simp only [forsClimbBody, toFlat_seq, List.filterMap_append, ihPull, toFlat_keccakCall,
        flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_digest16 ho0,
        Option.map_none, Option.getD_none, and_self, ↓reduceIte, List.range_succ (n := k),
        List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      congr 1; congr 1
      simp only [kin, map_oneBlock14, map_oneBlock11, List.map_cons,
        List.map_nil, show List.range 2 = [0, 1] from rfl, eval_colVar, eval_constWord,
        eval_add', eval_mul', word_zero, hcur0, hcur1, hlb, hsib0, hsib1, hpar0, hpar1, hnw,
        hreq k (by omega), forsNodeMsg, kout0_two]

theorem sphincsForsTable {tbl : Table}
    (h : TB.run "sphincs fors" (FORS_TREES.toUInt64 * 4) shared16.cmap
      (sphincsForsBody (FORS_TREES.toUInt64 * 4) forsKeyCh4 forsBitsCh4 rootCh4 9) = .ok ((), tbl)) :
    tbl.rows = 96 ∧ tbl.logHeight = 7 ∧
      ∀ z < 96, ∀ r, RowOk tbl z r →
        SphincsForsRow r ∧
        rowFlushes .push tbl r = sphincsForsPushes z r ∧
        rowFlushes .pull tbl r = sphincsForsPulls z r := by
  have hrows96 : FORS_TREES.toUInt64 * 4 = 96 := by decide
  rw [hrows96] at h
  obtain ⟨st, hst, hc⟩ := tbRun_ok h
  unfold sphincsForsBody at hst
  rw [log2Ceil_96] at hst
  -- Evaluate the builder symbolically using our `forIn` lemmas.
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
  simp only [run_bind, Array.mkEmpty_eq] at hst
  rw [forIn_booleans (fun b ↦ s!"tree bit {b}") 5 0 #[] _ _ _ _ _ rfl] at hst
  simp only [Array.empty_append] at hst
  rw [forIn_booleans (fun b ↦ s!"leaf bit {b}") FORS_HEIGHT 5 #[] _ _ _ _ _ (by simp)] at hst
  simp only [Array.empty_append, hcommArr_mk, hcomm_mk,
    Array.size_append, Array.size_map, Array.size_range, Array.size_push,
    show 5 + FORS_HEIGHT = 15 from rfl, Nat.reduceAdd] at hst
  rw [forIn_committedArray2 (fun z ↦ s!"sibling {z}") FORS_HEIGHT 23 #[] _ _ _ _ _
    (by simp [FORS_HEIGHT])] at hst
  simp only [Array.empty_append] at hst
  have hfl10 := flatten_committed2_size (fun b ↦ s!"sibling {b}") FORS_HEIGHT
  rw [forIn_committedArray2 (fun z ↦ s!"parent {z + 1}") FORS_HEIGHT 43 #[] _ _ _ _ _
    (by simp only [Array.size_append, Array.size_map, Array.size_range, Array.size_push, hfl10]; rfl)] at hst
  simp only [Array.empty_append] at hst
  have hfl10' := flatten_committed2_size (fun b ↦ s!"parent {b + 1}") FORS_HEIGHT
  simp only [hstruct_mk, hpull_mk, hemit_mk, Array.size_append, Array.size_map,
    Array.size_range, Array.size_push, hfl10, hfl10', show 5 + FORS_HEIGHT = 15 from rfl,
    show 2 * FORS_HEIGHT = 20 from rfl, Nat.reduceAdd, getElem!_map_range, Nat.reduceLT] at hst
  rw [forIn_forsClimb _ _ _ _ _ _ _ _ 9 7 FORS_HEIGHT 65 _ _ _ _ _ _
    (by simp only [Array.size_append, Array.size_map, Array.size_range, Array.size_push, hfl10, hfl10']; rfl)] at hst
  simp only [show (FORS_HEIGHT = 0) = False by decide, ↓reduceIte,
    show FORS_HEIGHT - 1 = 9 from rfl, getElem!_map_range, show 9 < FORS_HEIGHT by decide,
    hpush_mk] at hst
  rcases st with ⟨nm, rows, lh, cols, body⟩
  dsimp only [Option.getD] at hst hc
  cases hst
  obtain ⟨hrows, hlh, hpre⟩ := compileCleanTable_shape hc
  refine ⟨hrows, hlh, ?_⟩
  intro z hz r hrow
  have data : ProverData K := fun _ _ ↦ #[]
  have hz7 : z < 2 ^ 7 := by omega
  have hbase_sz : (((((Array.range 5).map (fun b ↦ ({ name := s!"tree bit {b}", kind := .committed 0 } : Column)) ++
      (Array.range FORS_HEIGHT).map (fun b ↦ ({ name := s!"leaf bit {b}", kind := .committed 0 } : Column))) ++
      (Array.range 2).map (fun i ↦ ({ name := s!"{"seed"}_{i}", kind := .committed 0 } : Column))).push
        { name := "a1", kind := .committed 0 }).push
        { name := "a2", kind := .committed 0 } ++
      (Array.range 2).map (fun i ↦ ({ name := s!"{"secret"}_{i}", kind := .committed 0 } : Column)) ++
      (Array.range 2).map (fun i ↦ ({ name := s!"{"leaf"}_{i}", kind := .committed 0 } : Column)) ++
      ((Array.range FORS_HEIGHT).map (fun b ↦
        #[({ name := s!"{s!"sibling {b}"}_{0}", kind := .committed 0 } : Column),
          ({ name := s!"{s!"sibling {b}"}_{1}", kind := .committed 0 } : Column)])).flatten ++
      ((Array.range FORS_HEIGHT).map (fun b ↦
        #[({ name := s!"{s!"parent {b + 1}"}_{0}", kind := .committed 0 } : Column),
          ({ name := s!"{s!"parent {b + 1}"}_{1}", kind := .committed 0 } : Column)])).flatten).size = 63 := by
    simp only [Array.size_append, Array.size_map, Array.size_range, Array.size_push, hfl10, hfl10']
    rfl
  have hpush_at : ∀ (xs : Array Column) (a : Column) (i : Nat) (hi : i = xs.size),
      (xs.push a)[i]'(by rw [Array.size_push, hi]; exact Nat.lt_succ_self _) = a := by
    intro xs a i hi; subst hi; exact Array.getElem_push_eq
  have hcol63 : r 63 = gp z := by
    have hk := structCol_at hpre hrow 63 (by rw [Array.size_append]; simp only [Array.size_push, hbase_sz, forsClimbCols, Array.size_map, Array.size_range]; change 63 < _ + 10; omega) (by
      rw [Array.getElem_append_left (by simp only [Array.size_push, hbase_sz]; omega),
        Array.getElem_push_lt (by simp only [Array.size_push, hbase_sz]; omega),
        hpush_at _ _ 63 hbase_sz.symm])
    rw [hk, rowIds_eval_bits (by decide) hz7 (by simp; omega)]; simp
  have hcol64 : r 64 = gp (9 + 11 * z) := by
    have hk := structCol_at hpre hrow 64 (by rw [Array.size_append]; simp only [Array.size_push, hbase_sz, forsClimbCols, Array.size_map, Array.size_range]; change 64 < _ + 10; omega) (by
      rw [Array.getElem_append_left (by simp only [Array.size_push, hbase_sz]; omega),
        hpush_at _ _ 64 (by simp only [Array.size_push, hbase_sz])])
    rw [hk, rowIds_eval_bits (by decide) hz7 (by simp [FORS_HEIGHT]; omega)]; simp [FORS_HEIGHT]
  have hreq : ∀ j < 10, r (65 + j) = gp (10 + j + 11 * z) := by
    intro j hj
    have hk := structCol_at hpre hrow (65 + j) (by rw [Array.size_append]; simp only [Array.size_push, hbase_sz, forsClimbCols, Array.size_map, Array.size_range]; change 65 + j < _ + 10; omega) (by
      rw [Array.getElem_append_right (by simp only [Array.size_push, hbase_sz]; omega)]
      simp only [Array.size_push, hbase_sz, forsClimbCols, Array.getElem_map, Array.getElem_range,
        show 65 + j - (63 + 1 + 1) = j by omega]
      rfl)
    rw [hk, rowIds_eval_bits (by decide) hz7 (by
      have hj64 : j.toUInt64.toNat = j := by simp [Nat.toUInt64_eq]
      simp [FORS_HEIGHT, hj64]; omega)]
    have h10 : (9 + 1 + j.toUInt64).toNat = 10 + j := by
      have : j < 10 := hj; interval_cases j <;> decide
    rw [h10]; rfl
  have hcon := compileCleanTable_constraints hc r data hrow.constraints
  simp only [toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_flushDynamic,
    constraintsHoldFlat_forsClimb, toFlat_keccakCall, constraintsHoldFlat_keccakInputs,
    constraintsHoldFlat_keccakOutputs, constraintsHoldFlat_boolLoop, toFlat_pure,
    FlatOperation.ConstraintsHoldFlat, true_and, and_true] at hcon
  have hi0 : lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 :=
    (lookupChannel_standardChannelMap _ _).2.1
  have hi1 : lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 :=
    (lookupChannel_standardChannelMap _ _).2.2.1
  have ho0 : lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 :=
    (lookupChannel_standardChannelMap _ _).2.2.2.1
  have hfl := fun dir ↦ compileCleanTable_flushes hc dir r data
  have hclimb := fun body off ↦ filterMap_forsClimb r data z hi0 hi1 ho0 hreq body FORS_HEIGHT le_rfl off
  have hcol0 : ((Array.range 5).map fun b ↦ colVar (0 + b)) = (Array.range 5).map fun b ↦ colVar b := by
    simp
  have hleaf2 : ((Array.range 2).map fun i ↦ colVar (21 + i)) = #[colVar 21, colVar 22] :=
    Array.toList_inj.mp (by simp [List.range_succ])
  refine ⟨⟨fun b hb ↦ by simpa using hcon.1 b hb, hcon.2⟩, ?_, ?_⟩
  · rw [hfl .push]
    simp only [toFlat_seq, List.filterMap_append, hcol0, hleaf2, (hclimb _ _).1, flatTuples_flushDynamic,
      toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_digest16 ho0,
      filterMap_boolLoop, toFlat_pure, List.filterMap_nil,
      reduceCtorEq, false_and, true_and, ↓reduceIte, Option.map_none, Option.getD_none,
      List.nil_append, List.append_nil, List.map_cons, List.map_nil,
      eval_colVar, eval_constWord, hcol63, sphincsForsPushes]
    rfl
  · rw [hfl .pull]
    have htree : Expression.eval ⟨r, data⟩
        (spreadExpr ((Array.range 5).map fun b ↦ colVar b) (fun b ↦ b)) = forsTreeLane r := by
      rw [eval_spreadExpr]
      simp only [Array.size_map, Array.size_range, forsTreeLane, spreadK]
      refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
      have ht5 : t < 5 := List.mem_range.mp ht
      rw [getElem!_pos _ t (by simp; omega)]; simp
    have hnw0 := forsNodeWord_eval r data (j := 0)
    rw [hcol0, hleaf2, toFlat_seq, List.filterMap_append, (hclimb _ _).2]
    simp only [toFlat_seq, List.filterMap_append, flatTuples_flushDynamic,
      toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_digest16 ho0,
      filterMap_boolLoop, toFlat_pure, List.filterMap_nil,
      reduceCtorEq, false_and, and_self, ↓reduceIte, Option.map_none, Option.getD_none,
      List.nil_append, List.append_nil, List.append_assoc,
      Array.toList_append, Array.toList_map, Array.toList_range,
      List.map_map, List.map_cons, List.map_nil, Function.comp_def,
      show List.range 2 = [0, 1] from rfl,
      eval_colVar, eval_constWord, word_zero, map_oneBlock14, map_oneBlock11,
      hcol63, hcol64, htree, hnw0, sphincsForsPulls, kin, kout16, List.cons_append]
    rfl

end LeanCircuitFormal.Sphincs

end
