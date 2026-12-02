module

public import LeanCircuitFormal.Da.Vocab
public import LeanCircuitFormal.Xmss.Tables.ClaimsStmt.Common
public import LeanCircuitFormal.Xmss.Tables.SigPath.Basic

/-!
# `da weights` flushes `weightsPushes`/`weightsPulls` and enforces `WeightsRow`
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.FixedDa LeanCircuitFormal.Xmss
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Xmss.SigPath

private theorem char2_eq_of_add_zero {x y : K} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, CharTwo.add_self_eq_zero] using this

private theorem TB.assertEq_run (a b : Expression K) (st : CleanTB) :
    StateT.run (TB.assertEq a b) st = ((), { st with body := do st.body; assertZero (a + b) }) := rfl

private theorem forIn_vhat_eq (xs : Array (ℕ × UInt64)) (init : Structure) (st : CleanTB) :
    StateT.run (forIn (m := TB) xs init fun p vhat ↦
      pure (ForInStep.yield (Structure.add vhat (Structure.scaled (Structure.bitIndicator p.1) p.2)))) st =
    (xs.foldl (fun acc (bit, v) ↦ Structure.add acc (Structure.scaled (Structure.bitIndicator bit) v)) init, st) := by
  cases xs with | mk l =>
  rw [List.forIn_toArray, List.foldl_toArray]
  induction l generalizing init with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, run_bind, run_pure]
    exact ih _

/-! ## Loop 1 & Loop 4: allocating `n` committed 2-column arrays -/

private def pairColArr (base : ℕ) : Array (Expression K) :=
  (Array.range 2).map fun k ↦ colVar (base + k)

private def pairCols (pfx : String) (j : ℕ) : List Ir.Column :=
  ((Array.range 2).map fun k ↦
    ({ name := toString (toString pfx ++ toString j) ++ toString "_" ++ toString k,
       kind := .committed 0 } : Ir.Column)).toList

private theorem forIn_pairArrays (pfx : String) (start n : ℕ) (acc : Array (Array (Expression K)))
    (name : String) (rows : UInt64) (lh : ℕ) (cols : Array Ir.Column) (body : Circuit K Unit) :
    StateT.run (forIn (m := TB) (List.range' start n) acc fun j cur ↦ do
      let arr ← TB.committedArray (toString pfx ++ toString j) 2
      pure (ForInStep.yield (cur.push arr))) ⟨name, rows, lh, cols, body⟩ =
    (acc ++ ((List.range n).map fun i ↦ pairColArr (cols.size + 2 * i)).toArray,
     ⟨name, rows, lh, cols ++ ((List.range' start n).flatMap (pairCols pfx)).toArray, body⟩) := by
  induction n generalizing start acc cols with
  | zero =>
    simp only [List.range'_zero, List.forIn_nil, run_pure, List.range_zero, List.map_nil,
      List.flatMap_nil, Array.append_empty]
  | succ n ih =>
    simp only [List.range'_succ, List.forIn_cons, run_bind, run_pure, TB.committedArray_run]
    rw [ih]
    refine Prod.ext ?_ ?_
    · apply Array.ext'
      simp only [Array.toList_append, Array.toList_push, List.range_succ_eq_map, List.map_cons,
        List.map_map, Function.comp_def, List.append_assoc, List.singleton_append,
        Array.size_append, Array.size_map, Array.size_range]
      refine congrArg (acc.toList ++ ·) (congrArg₂ List.cons ?_ ?_)
      · simp [pairColArr]
      · refine List.map_congr_left fun i _ ↦ ?_
        congr 1; omega
    · simp only [CleanTB.mk.injEq, true_and, and_true]
      apply Array.ext'
      simp only [Array.toList_append, List.flatMap_cons, List.append_assoc, pairCols]

/-! ## Loop 2: squaring `zPows` -/

private def sqStepCir (zPows : Array (Array (Expression K))) (cir : Circuit K Unit) (j : ℕ) :
    Circuit K Unit :=
  let prevZp := zPows[j - 1]!
  let curZp := zPows[j]!
  let (sq0, sq1) := eSquareExpr prevZp[0]! prevZp[1]!
  do (do cir; assertZero (curZp[0]! + sq0))
     assertZero (curZp[1]! + sq1)

private theorem forIn_sqLoop (zPows : Array (Array (Expression K))) (l : List ℕ)
    (name : String) (rows : UInt64) (lh : ℕ) (cols : Array Ir.Column) (body : Circuit K Unit) :
    StateT.run (forIn (m := TB) l () fun j _ ↦ do
      let prevZp := zPows[j - 1]!
      let curZp := zPows[j]!
      let (sq0, sq1) := eSquareExpr prevZp[0]! prevZp[1]!
      TB.assertEq curZp[0]! sq0
      TB.assertEq curZp[1]! sq1
      pure (ForInStep.yield ())) ⟨name, rows, lh, cols, body⟩ =
    ((), ⟨name, rows, lh, cols, l.foldl (sqStepCir zPows) body⟩) := by
  induction l generalizing body with
  | nil => rfl
  | cons j rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, run_bind, run_pure, TB.assertEq_run]
    exact ih _

private theorem constraints_sqLoop (zPows : Array (Array (Expression K))) (r : Row) (data : ProverData K)
    (l : List ℕ) (cir : Circuit K Unit) (n : ℕ) :
    ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat ((l.foldl (sqStepCir zPows) cir) n).2) ↔
      ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat (cir n).2) ∧
      ∀ j ∈ l,
        let prevZp := zPows[j - 1]!
        let curZp := zPows[j]!
        let (sq0, sq1) := eSquareExpr prevZp[0]! prevZp[1]!
        Expression.eval ⟨r, data⟩ curZp[0]! = Expression.eval ⟨r, data⟩ sq0 ∧
        Expression.eval ⟨r, data⟩ curZp[1]! = Expression.eval ⟨r, data⟩ sq1 := by
  induction l generalizing cir with
  | nil => simp
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    simp only [sqStepCir, toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_assertZero,
      eval_add', List.mem_cons, forall_eq_or_imp, and_assoc]
    constructor
    · rintro ⟨hc, h0, h1, hrest⟩
      exact ⟨hc, char2_eq_of_add_zero h0, char2_eq_of_add_zero h1, hrest⟩
    · rintro ⟨hc, h0, h1, hrest⟩
      exact ⟨hc, by rw [h0, CharTwo.add_self_eq_zero], by rw [h1, CharTwo.add_self_eq_zero], hrest⟩

private theorem flatTuples_sqLoop (zPows : Array (Array (Expression K))) (dir : Direction)
    (r : Row) (data : ProverData K) (l : List ℕ) (cir : Circuit K Unit) (n : ℕ) :
    (Operations.toFlat ((l.foldl (sqStepCir zPows) cir) n).2).filterMap
      (flatTuple shared16.cmap dir ⟨r, data⟩) =
    (Operations.toFlat (cir n).2).filterMap (flatTuple shared16.cmap dir ⟨r, data⟩) := by
  induction l generalizing cir with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    simp [sqStepCir, toFlat_seq]

/-! ## Loop 3: `vhat j` + `factor j` -/

private def factorCols (ntt : AdditiveNtt) (j : ℕ) : List Ir.Column :=
  { name := toString "vhat " ++ toString j, kind := .structure (vhatStructure ntt j) } ::
    pairCols "factor " j

private def factorStepCir (zPows : Array (Array (Expression K))) (base : ℕ)
    (cir : Circuit K Unit) (j : ℕ) : Circuit K Unit :=
  let vhatCol := colVar (base + 3 * j)
  let f0 := colVar (base + 3 * j + 1)
  let f1 := colVar (base + 3 * j + 2)
  let curZp := zPows[j]!
  do (do cir; assertZero (f0 + (curZp[0]! * vhatCol + constWord 1)))
     assertZero (f1 + curZp[1]! * vhatCol)

private theorem forIn_factorLoop (ntt : AdditiveNtt) (zPows : Array (Array (Expression K)))
    (start n : ℕ) (acc : Array (Array (Expression K)))
    (name : String) (rows : UInt64) (lh : ℕ) (cols : Array Ir.Column) (body : Circuit K Unit)
    (hbase : cols.size = 28 + 3 * start) :
    StateT.run (forIn (m := TB) (List.range' start n) acc fun j factors ↦ do
      let mut vhat := Structure.empty
      for (bit, v) in vhatBasis ntt j do
        vhat := Structure.add vhat (Structure.scaled (Structure.bitIndicator bit) v)
      let vhatCol ← TB.structureCol (toString "vhat " ++ toString j) vhat
      let f ← TB.committedArray (toString "factor " ++ toString j) 2
      let curZp := zPows[j]!
      TB.assertEq f[0]! (curZp[0]! * vhatCol + constWord 1)
      TB.assertEq f[1]! (curZp[1]! * vhatCol)
      pure (ForInStep.yield (factors.push f))) ⟨name, rows, lh, cols, body⟩ =
    (acc ++ ((List.range' start n).map fun j ↦ pairColArr (28 + 3 * j + 1)).toArray,
     ⟨name, rows, lh,
      cols ++ ((List.range' start n).flatMap (factorCols ntt)).toArray,
      (List.range' start n).foldl (factorStepCir zPows 28) body⟩) := by
  induction n generalizing start acc cols body with
  | zero =>
    simp only [List.range'_zero, List.forIn_nil, run_pure, List.map_nil, List.flatMap_nil,
      List.foldl_nil, Array.append_empty]
  | succ n ih =>
    rw [List.range'_succ, List.forIn_cons, List.foldl_cons]
    simp only [run_bind, run_pure]
    rw [forIn_vhat_eq (vhatBasis ntt start) Structure.empty ⟨name, rows, lh, cols, body⟩]
    simp only [TB.structureCol_run, TB.committedArray_run, TB.assertEq_run,
      Array.size_push, hbase, SigPath.getElem!_map_range, Nat.reduceLT]
    have hnext : (cols.push
        ({ name := toString "vhat " ++ toString start,
           kind := .structure ((vhatBasis ntt start).foldl
             (fun acc (bit, v) ↦ Structure.add acc (Structure.scaled (Structure.bitIndicator bit) v))
             Structure.empty) } : Ir.Column) ++
        (Array.range 2).map fun i ↦
          ({ name := toString (toString "factor " ++ toString start) ++ toString "_" ++ toString i,
             kind := .committed 0 } : Ir.Column)).size =
        28 + 3 * (start + 1) := by
      simp [hbase]; omega
    rw [ih (start + 1) _ _ _ hnext]
    refine Prod.ext ?_ ?_
    · apply Array.ext'
      simp only [Array.toList_append, Array.toList_push, List.map_cons, List.append_assoc,
        List.singleton_append, pairColArr]
    · simp only [CleanTB.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · apply Array.ext'
        simp only [Array.toList_append, Array.toList_push, List.flatMap_cons, List.append_assoc,
          List.singleton_append, factorCols, pairCols, vhatStructure]
      · congr 1

private theorem constraints_factorLoop (zPows : Array (Array (Expression K))) (base : ℕ)
    (r : Row) (data : ProverData K) (l : List ℕ) (cir : Circuit K Unit) (n : ℕ) :
    ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat ((l.foldl (factorStepCir zPows base) cir) n).2) ↔
      ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat (cir n).2) ∧
      ∀ j ∈ l,
        let curZp := zPows[j]!
        r (base + 3 * j + 1) = Expression.eval ⟨r, data⟩ curZp[0]! * r (base + 3 * j) + 1 ∧
        r (base + 3 * j + 2) = Expression.eval ⟨r, data⟩ curZp[1]! * r (base + 3 * j) := by
  induction l generalizing cir with
  | nil => simp
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    simp only [factorStepCir, toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_assertZero,
      eval_add', eval_mul', eval_colVar, eval_constWord, word_one, List.mem_cons, forall_eq_or_imp,
      and_assoc]
    constructor
    · rintro ⟨hc, h0, h1, hrest⟩
      exact ⟨hc, char2_eq_of_add_zero h0, char2_eq_of_add_zero h1, hrest⟩
    · rintro ⟨hc, h0, h1, hrest⟩
      exact ⟨hc, by rw [h0, CharTwo.add_self_eq_zero], by rw [h1, CharTwo.add_self_eq_zero], hrest⟩

private theorem flatTuples_factorLoop (zPows : Array (Array (Expression K))) (base : ℕ)
    (dir : Direction) (r : Row) (data : ProverData K) (l : List ℕ) (cir : Circuit K Unit) (n : ℕ) :
    (Operations.toFlat ((l.foldl (factorStepCir zPows base) cir) n).2).filterMap
      (flatTuple shared16.cmap dir ⟨r, data⟩) =
    (Operations.toFlat (cir n).2).filterMap (flatTuple shared16.cmap dir ⟨r, data⟩) := by
  induction l generalizing cir with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    simp [factorStepCir, toFlat_seq]

/-! ## Loop 5: running product of factors -/

private def prodStepCir (factors products : Array (Array (Expression K)))
    (cir : Circuit K Unit) (prev : Array (Expression K)) (j : ℕ) : Circuit K Unit :=
  let prod := products[j]!
  let nxt := factors[j + 1]!
  let (q0, q1) := eMulExpr prev[0]! prev[1]! nxt[0]! nxt[1]!
  do (do cir; assertZero (prod[0]! + q0))
     assertZero (prod[1]! + q1)

private def prodLoopCir (factors products : Array (Array (Expression K)))
    (start n : ℕ) (prev : Array (Expression K)) (cir : Circuit K Unit) : Circuit K Unit :=
  (List.range' start n).foldl (fun c j ↦
    prodStepCir factors products c (if j = start then prev else products[j - 1]!) j) cir

private theorem forIn_prodLoop (factors products : Array (Array (Expression K)))
    (start n : ℕ) (prev : Array (Expression K))
    (name : String) (rows : UInt64) (lh : ℕ) (cols : Array Ir.Column) (body : Circuit K Unit) :
    StateT.run (forIn (m := TB) (List.range' start n) prev fun j cur ↦ do
      let prod := products[j]!
      let nxt := factors[j + 1]!
      let (q0, q1) := eMulExpr cur[0]! cur[1]! nxt[0]! nxt[1]!
      TB.assertEq prod[0]! q0
      TB.assertEq prod[1]! q1
      pure (ForInStep.yield prod)) ⟨name, rows, lh, cols, body⟩ =
    (if n = 0 then prev else products[start + n - 1]!,
     ⟨name, rows, lh, cols, prodLoopCir factors products start n prev body⟩) := by
  induction n generalizing start prev body with
  | zero =>
    simp only [List.range'_zero, List.forIn_nil, run_pure, ↓reduceIte, prodLoopCir, List.foldl_nil]
  | succ n ih =>
    simp only [List.range'_succ, List.forIn_cons, prodLoopCir, List.foldl_cons, run_bind, run_pure,
      TB.assertEq_run, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [ih (start + 1) products[start]!]
    refine Prod.ext ?_ ?_
    · cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        congr 1; omega
    · simp only [CleanTB.mk.injEq, true_and, prodLoopCir]
      have hcongr : ∀ (l : List ℕ) (_ : ∀ j ∈ l, start + 1 ≤ j) (c : Circuit K Unit),
          l.foldl (fun cir j ↦
            prodStepCir factors products cir (if j = start + 1 then products[start]! else products[j - 1]!) j) c =
          l.foldl (fun cir j ↦
            prodStepCir factors products cir (if j = start then prev else products[j - 1]!) j) c := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons j rest ih' =>
          intro hl c
          have hj : start + 1 ≤ j := hl j List.mem_cons_self
          have hne : j ≠ start := by omega
          rw [List.foldl_cons, List.foldl_cons]
          have hstep : prodStepCir factors products c (if j = start + 1 then products[start]! else products[j - 1]!) j =
              prodStepCir factors products c (if j = start then prev else products[j - 1]!) j := by
            by_cases hjeq : j = start + 1
            · simp [hjeq]
            · simp [hjeq, hne]
          rw [hstep]
          exact ih' (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) _
      exact hcongr (List.range' (start + 1) n) (fun j hj ↦ by rw [List.mem_range'] at hj; omega) _

private theorem constraints_prodLoop (factors products : Array (Array (Expression K)))
    (r : Row) (data : ProverData K) (l : List ℕ) (prevFn : ℕ → Array (Expression K))
    (cir : Circuit K Unit) (n : ℕ) :
    ConstraintsHoldFlat ⟨r, data⟩
      (Operations.toFlat ((l.foldl (fun c j ↦ prodStepCir factors products c (prevFn j) j) cir) n).2) ↔
      ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat (cir n).2) ∧
      ∀ j ∈ l,
        let prev := prevFn j
        let prod := products[j]!
        let nxt := factors[j + 1]!
        Expression.eval ⟨r, data⟩ prod[0]! =
          mulPair0 (Expression.eval ⟨r, data⟩ prev[0]!) (Expression.eval ⟨r, data⟩ prev[1]!)
            (Expression.eval ⟨r, data⟩ nxt[0]!) (Expression.eval ⟨r, data⟩ nxt[1]!) ∧
        Expression.eval ⟨r, data⟩ prod[1]! =
          mulPair1 (Expression.eval ⟨r, data⟩ prev[0]!) (Expression.eval ⟨r, data⟩ prev[1]!)
            (Expression.eval ⟨r, data⟩ nxt[0]!) (Expression.eval ⟨r, data⟩ nxt[1]!) := by
  induction l generalizing cir with
  | nil => simp
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    simp only [prodStepCir, eMulExpr, mulPair0, mulPair1, toFlat_seq, constraintsHoldFlat_append,
      constraintsHoldFlat_assertZero, eval_add', eval_mul', eval_constWord, List.mem_cons,
      forall_eq_or_imp, and_assoc]
    constructor
    · rintro ⟨hc, h0, h1, hrest⟩
      exact ⟨hc, char2_eq_of_add_zero h0, char2_eq_of_add_zero h1, hrest⟩
    · rintro ⟨hc, h0, h1, hrest⟩
      exact ⟨hc, by rw [h0, CharTwo.add_self_eq_zero], by rw [h1, CharTwo.add_self_eq_zero], hrest⟩

private theorem flatTuples_prodLoop (factors products : Array (Array (Expression K)))
    (dir : Direction) (r : Row) (data : ProverData K) (l : List ℕ)
    (prevFn : ℕ → Array (Expression K)) (cir : Circuit K Unit) (n : ℕ) :
    (Operations.toFlat ((l.foldl (fun c j ↦ prodStepCir factors products c (prevFn j) j) cir) n).2).filterMap
      (flatTuple shared16.cmap dir ⟨r, data⟩) =
    (Operations.toFlat (cir n).2).filterMap (flatTuple shared16.cmap dir ⟨r, data⟩) := by
  induction l generalizing cir with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    simp [prodStepCir, toFlat_seq]

/-! ## Loop 6: pushing `weight` to all 32 blobs -/

private def weightIdCol (b : ℕ) : Ir.Column :=
  { name := toString "weight id " ++ toString b,
    kind := .structure (rowIds (CODEWORD_SYMBOLS.toUInt64 * b.toUInt64) 1 14) }

private def weightPushStepCir (weightCh : UInt64) (w0 w1 : Expression K) (base : ℕ)
    (cir : Circuit K Unit) (b : ℕ) : Circuit K Unit :=
  do cir
     flushDynamic .push #[constWord weightCh, colVar (base + b), w0, w1] none

private theorem forIn_weightPushLoop (weightCh : UInt64) (w0 w1 : Expression K)
    (start n : ℕ) (name : String) (rows : UInt64) (lh : ℕ) (cols : Array Ir.Column)
    (body : Circuit K Unit) (hbase : cols.size = 91 + start) :
    StateT.run (forIn (m := TB) (List.range' start n) () fun b _ ↦ do
      let id ← TB.structureCol (toString "weight id " ++ toString b)
        (rowIds (CODEWORD_SYMBOLS.toUInt64 * b.toUInt64) 1 14)
      TB.push #[constWord weightCh, id, w0, w1]
      pure (ForInStep.yield ())) ⟨name, rows, lh, cols, body⟩ =
    ((), ⟨name, rows, lh,
          cols ++ ((List.range' start n).map weightIdCol).toArray,
          (List.range' start n).foldl (weightPushStepCir weightCh w0 w1 91) body⟩) := by
  induction n generalizing start cols body with
  | zero =>
    simp only [List.range'_zero, List.forIn_nil, run_pure, List.map_nil, List.foldl_nil,
      Array.append_empty]
  | succ n ih =>
    simp only [List.range'_succ, List.forIn_cons, List.foldl_cons, run_bind, run_pure,
      TB.structureCol_run, TB.push_run, hbase]
    have hnext : (cols.push
        ({ name := toString "weight id " ++ toString start,
           kind := .structure (rowIds (CODEWORD_SYMBOLS.toUInt64 * start.toUInt64) 1 14) } : Ir.Column)).size =
        91 + (start + 1) := by
      simp [hbase]; omega
    rw [ih (start + 1) _ _ hnext]
    refine Prod.ext rfl ?_
    simp only [CleanTB.mk.injEq, true_and]
    refine ⟨?_, rfl⟩
    apply Array.ext'
    simp [weightIdCol]

private theorem constraints_weightPushLoop (weightCh : UInt64) (w0 w1 : Expression K) (base : ℕ)
    (r : Row) (data : ProverData K) (l : List ℕ) (cir : Circuit K Unit) (n : ℕ) :
    ConstraintsHoldFlat ⟨r, data⟩
      (Operations.toFlat ((l.foldl (weightPushStepCir weightCh w0 w1 base) cir) n).2) ↔
      ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat (cir n).2) := by
  induction l generalizing cir with
  | nil => rfl
  | cons b rest ih =>
    rw [List.foldl_cons, ih]
    simp [weightPushStepCir, toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_flushDynamic]

private theorem flatTuples_weightPushLoop (weightCh : UInt64) (w0 w1 : Expression K) (base : ℕ)
    (dir : Direction) (r : Row) (data : ProverData K) (l : List ℕ)
    (cir : Circuit K Unit) (n : ℕ) :
    (Operations.toFlat ((l.foldl (weightPushStepCir weightCh w0 w1 base) cir) n).2).filterMap
      (flatTuple shared16.cmap dir ⟨r, data⟩) =
    (Operations.toFlat (cir n).2).filterMap (flatTuple shared16.cmap dir ⟨r, data⟩) ++
      match dir with
      | .push => l.map fun b ↦
          tupleOf [word weightCh, r (base + b),
            Expression.eval ⟨r, data⟩ w0, Expression.eval ⟨r, data⟩ w1]
      | .pull => [] := by
  induction l generalizing cir with
  | nil => cases dir <;> simp
  | cons b rest ih =>
    rw [List.foldl_cons, ih]
    simp only [weightPushStepCir, toFlat_seq, List.filterMap_append, flatTuples_flushDynamic,
      Option.map_none, Option.getD_none, eval_constWord, eval_colVar, List.map_cons,
      List.map_nil, List.append_assoc]
    cases dir <;> simp

/-! ## Main theorem for `da weights` -/

private theorem getElem?_append_right_eq {α : Type} {l₁ l₂ : List α} {n k : ℕ}
    (hl : l₁.length = n) : (l₁ ++ l₂)[n + k]? = l₂[k]? := by
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

private theorem length_flatMap_pairCols (pfx : String) (s n : ℕ) :
    ((List.range' s n).flatMap (pairCols pfx)).length = 2 * n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, ih]
    simp only [pairCols, Array.length_toList, Array.size_map, Array.size_range]
    omega

private theorem length_flatMap_factorCols (ntt : AdditiveNtt) (s n : ℕ) :
    ((List.range' s n).flatMap (factorCols ntt)).length = 3 * n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, ih]
    simp only [factorCols, pairCols, List.length_cons, Array.length_toList, Array.size_map,
      Array.size_range]
    omega

private theorem getElem?_flatMap_factorCols (ntt : AdditiveNtt) (s n k : ℕ) (hk : k < n) :
    ((List.range' s n).flatMap (factorCols ntt))[3 * k]? =
      some { name := toString "vhat " ++ toString (s + k),
             kind := .structure (vhatStructure ntt (s + k)) } := by
  induction n generalizing s k with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons]
    cases k with
    | zero => simp [factorCols]
    | succ k =>
      have hlen : (factorCols ntt s).length = 3 := by simp [factorCols, pairCols]
      rw [show 3 * (k + 1) = 3 + 3 * k by omega, getElem?_append_right_eq hlen,
        ih (s + 1) k (by omega), show s + 1 + k = s + (k + 1) by omega]

theorem weightsTable_gen (ntt : AdditiveNtt) {tbl : Table}
    (h : TB.run "da weights" CODEWORD_SYMBOLS.toUInt64 shared16.cmap
      (daWeightsBody ntt zCh weightCh) = .ok ((), tbl)) :
    tbl.rows = 16384 ∧ tbl.logHeight = 14 ∧
      ∀ z < 16384, ∀ r, RowOk tbl z r →
        ((∀ j, 1 ≤ j → j < 13 →
            r (2 + 2 * j) = r (2 * j) * r (2 * j) + r (2 * j + 1) * r (2 * j + 1) ∧
            r (3 + 2 * j) = r (2 * j + 1) * r (2 * j + 1) * word 2) ∧
          (∀ j < 13,
            let vh := structureEval (vhatStructure ntt j) z
            r (29 + 3 * j) = r (2 + 2 * j) * vh + 1 ∧
            r (30 + 3 * j) = r (3 + 2 * j) * vh) ∧
          (r 67 = mulPair0 (r 29) (r 30) (r 32) (r 33) ∧
           r 68 = mulPair1 (r 29) (r 30) (r 32) (r 33)) ∧
          (∀ k, 1 ≤ k → k < 12 →
            r (67 + 2 * k) = mulPair0 (r (65 + 2 * k)) (r (66 + 2 * k)) (r (29 + 3 * (k + 1))) (r (30 + 3 * (k + 1))) ∧
            r (68 + 2 * k) = mulPair1 (r (65 + 2 * k)) (r (66 + 2 * k)) (r (29 + 3 * (k + 1))) (r (30 + 3 * (k + 1))))) ∧
        rowFlushes .push tbl r = weightsPushes z r ∧
        rowFlushes .pull tbl r = weightsPulls z r := by
  have h16384 : CODEWORD_SYMBOLS.toUInt64 = 16384 := rfl
  have hlog : log2Ceil 16384 = 14 := log2Ceil_eq_of_toNat (b := 14) rfl
  rw [h16384] at h
  obtain ⟨st, hrun, hc⟩ := tbRun_ok h
  unfold daWeightsBody at hrun
  simp only [Option.getD_none, FACTORS, DA_MAX_ROWS, POSITION_BITS,
    run_bind, run_pure, TB.structureCol_run, TB.pull_run, TB.push_run,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    Nat.add_one_sub_one, Nat.div_one, Array.mkEmpty, Array.size_empty, Array.size_push] at hrun
  -- Run the 6 loops symbolically via `rw`.
  rw [forIn_pairArrays "z " 0 13] at hrun
  simp only [Array.empty_append, Array.size_push, Array.size_empty, Nat.reduceAdd] at hrun
  rw [forIn_sqLoop] at hrun
  dsimp only at hrun
  have hsz28 : ((((#[] : Array Ir.Column).push
      { name := "z in id", kind := .structure (rowIds 0 1 14) }).push
      { name := "z out id", kind := .structure (rowIds 1 1 14) }) ++
      ((List.range' 0 13).flatMap (pairCols "z ")).toArray).size = 28 + 3 * 0 := by
    simp only [Array.size_append, Array.size_push, List.size_toArray,
      length_flatMap_pairCols]; rfl
  rw [forIn_factorLoop ntt _ 0 13 _ _ _ _ _ _ hsz28] at hrun
  simp only [Array.empty_append] at hrun
  rw [forIn_pairArrays "product " 1 12] at hrun
  simp only [Array.empty_append, Array.size_append, Array.size_push,
    List.size_toArray, List.length_nil, length_flatMap_pairCols,
    length_flatMap_factorCols, Nat.reduceAdd, Nat.reduceMul] at hrun
  rw [forIn_prodLoop] at hrun
  simp only [show (12 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.zero_add, Nat.reduceSub] at hrun
  have hz0 : ((List.range 13).map fun i ↦ pairColArr (2 + 2 * i)).toArray[0]! = pairColArr 2 := by
    simp
  have hp11 : ((List.range 12).map fun i ↦ pairColArr (67 + 2 * i)).toArray[11]! = pairColArr 89 := by
    simp
  rw [hz0, hp11] at hrun
  simp only [pairColArr, SigPath.getElem!_map_range, Nat.reduceLT, Nat.add_zero] at hrun
  have hsz91 : ((((((#[] : Array Ir.Column).push
      { name := "z in id", kind := .structure (rowIds 0 1 14) }).push
      { name := "z out id", kind := .structure (rowIds 1 1 14) }) ++
      ((List.range' 0 13).flatMap (pairCols "z ")).toArray) ++
      ((List.range' 0 13).flatMap (factorCols ntt)).toArray) ++
      ((List.range' 1 12).flatMap (pairCols "product ")).toArray).size = 91 + 0 := by
    simp only [Array.size_append, Array.size_push, List.size_toArray,
      length_flatMap_pairCols, length_flatMap_factorCols]; rfl
  rw [forIn_weightPushLoop weightCh (colVar 89) (colVar 90) 0 32 _ _ _ _ _ hsz91] at hrun
  dsimp only at hrun
  have hst : st = _ := (Prod.mk.inj hrun).2.symm
  obtain ⟨hrows, hlh, hp⟩ := compileCleanTable_shape hc
  rw [hst] at hrows hlh hp
  dsimp only at hrows hlh hp
  rw [hlog] at hlh
  refine ⟨hrows, hlh, fun z hz r hr ↦ ?_⟩
  have hz14 : z < 2 ^ 14 := hz
  -- Structure columns: 0 (`z in id`), 1 (`z out id`), `28 + 3*j` (`vhat j`), `91 + b` (`weight id b`).
  simp only [Array.toList_append, Array.toList_push, List.nil_append,
    List.cons_append, List.append_assoc] at hp
  have hcol0 : r 0 = gp z := by
    rw [rowOk_col hr hp (i := 0) rfl,
      structureEval_rowIds (b := 0) (s := 1) rfl rfl (by norm_num) hz14, Nat.zero_add, Nat.one_mul]
  have hcol1 : r 1 = gp (z + 1) := by
    rw [rowOk_col hr hp (i := 1) rfl,
      structureEval_rowIds (b := 1) (s := 1) rfl rfl (by norm_num) hz14, Nat.one_mul, Nat.add_comm]
  have hcol_vhat : ∀ j < 13,
      r (28 + 3 * j) = structureEval (vhatStructure ntt j) z := by
    intro j hj
    have hidx : (({ name := "z in id", kind := .structure (rowIds 0 1 14) } : Ir.Column) ::
        { name := "z out id", kind := .structure (rowIds 1 1 14) } ::
        ((List.range' 0 13).flatMap (pairCols "z ") ++
        ((List.range' 0 13).flatMap (factorCols ntt) ++
        ((List.range' 1 12).flatMap (pairCols "product ") ++
        (List.range' 0 32).map weightIdCol))))[28 + 3 * j]?.map Ir.Column.kind =
        some (.structure (vhatStructure ntt j)) := by
      have hpre28 : ([({ name := "z in id", kind := .structure (rowIds 0 1 14) } : Ir.Column),
          { name := "z out id", kind := .structure (rowIds 1 1 14) }] ++
          (List.range' 0 13).flatMap (pairCols "z ")).length = 28 := by
        simp only [List.length_append, List.length_cons, List.length_nil, length_flatMap_pairCols]
      change (([({ name := "z in id", kind := .structure (rowIds 0 1 14) } : Ir.Column),
          { name := "z out id", kind := .structure (rowIds 1 1 14) }] ++
          (List.range' 0 13).flatMap (pairCols "z ")) ++
          ((List.range' 0 13).flatMap (factorCols ntt) ++
          ((List.range' 1 12).flatMap (pairCols "product ") ++
          (List.range' 0 32).map weightIdCol)))[28 + 3 * j]?.map Ir.Column.kind = _
      rw [getElem?_append_right_eq hpre28,
        List.getElem?_append_left (by rw [length_flatMap_factorCols]; omega),
        getElem?_flatMap_factorCols _ 0 13 j hj]
      simp
    exact rowOk_col hr hp hidx
  have hcol_wid : ∀ b < 32, r (91 + b) = gp (16384 * b + z) := by
    intro b hb
    have hidx : (({ name := "z in id", kind := .structure (rowIds 0 1 14) } : Ir.Column) ::
        { name := "z out id", kind := .structure (rowIds 1 1 14) } ::
        ((List.range' 0 13).flatMap (pairCols "z ") ++
        ((List.range' 0 13).flatMap (factorCols ntt) ++
        ((List.range' 1 12).flatMap (pairCols "product ") ++
        (List.range' 0 32).map weightIdCol))))[91 + b]?.map Ir.Column.kind =
        some (.structure (rowIds (CODEWORD_SYMBOLS.toUInt64 * b.toUInt64) 1 14)) := by
      have hpre91 : ([({ name := "z in id", kind := .structure (rowIds 0 1 14) } : Ir.Column),
          { name := "z out id", kind := .structure (rowIds 1 1 14) }] ++
          ((List.range' 0 13).flatMap (pairCols "z ") ++
          ((List.range' 0 13).flatMap (factorCols ntt) ++
          (List.range' 1 12).flatMap (pairCols "product ")))).length = 91 := by
        simp only [List.length_append, List.length_cons, List.length_nil,
          length_flatMap_pairCols, length_flatMap_factorCols]
      have hreassoc : (({ name := "z in id", kind := .structure (rowIds 0 1 14) } : Ir.Column) ::
          { name := "z out id", kind := .structure (rowIds 1 1 14) } ::
          ((List.range' 0 13).flatMap (pairCols "z ") ++
          ((List.range' 0 13).flatMap (factorCols ntt) ++
          ((List.range' 1 12).flatMap (pairCols "product ") ++
          (List.range' 0 32).map weightIdCol)))) =
          ([({ name := "z in id", kind := .structure (rowIds 0 1 14) } : Ir.Column),
            { name := "z out id", kind := .structure (rowIds 1 1 14) }] ++
          ((List.range' 0 13).flatMap (pairCols "z ") ++
          ((List.range' 0 13).flatMap (factorCols ntt) ++
          (List.range' 1 12).flatMap (pairCols "product ")))) ++
          (List.range' 0 32).map weightIdCol := by
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [hreassoc, getElem?_append_right_eq hpre91, List.getElem?_map,
        List.getElem?_range' (by omega)]
      simp [weightIdCol]
    rw [rowOk_col hr hp hidx]
    have hbase : (CODEWORD_SYMBOLS.toUInt64 * b.toUInt64).toNat = 16384 * b := by
      rw [h16384, UInt64.toNat_mul, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        show (16384 : UInt64).toNat = 16384 from rfl,
        Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [structureEval_rowIds (s := 1) hbase rfl (by omega) hz14, Nat.one_mul]
  -- Constraints: unfold through the 4 loops.
  have hcon := compileCleanTable_constraints hc r noData hr.constraints
  rw [hst] at hcon
  dsimp only at hcon
  rw [constraints_weightPushLoop, prodLoopCir, constraints_prodLoop, constraints_factorLoop, constraints_sqLoop] at hcon
  obtain ⟨⟨⟨-, hsq⟩, hfac⟩, hprod⟩ := hcon
  -- Helper lemmas to index `zPows`, `factors`, `products`.
  have hzPow : ∀ i < 13,
      ((List.range 13).map fun j ↦ (Array.range 2).map fun k ↦ colVar (2 + 2 * j + k)).toArray[i]! =
        pairColArr (2 + 2 * i) := by
    intro i hi
    simp [pairColArr, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi]
  have hfact : ∀ i < 13,
      ((List.range' 0 13).map fun j ↦ (Array.range 2).map fun k ↦ colVar (28 + 3 * j + 1 + k)).toArray[i]! =
        pairColArr (28 + 3 * i + 1) := by
    intro i hi
    simp [pairColArr, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range' hi]
  have hpr : ∀ i < 12,
      ((List.range 12).map fun j ↦ (Array.range 2).map fun k ↦ colVar (67 + 2 * j + k)).toArray[i]! =
        pairColArr (67 + 2 * i) := by
    intro i hi
    simp [pairColArr, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi]
  have hWeightsRow :
      (∀ j, 1 ≤ j → j < 13 →
        r (2 + 2 * j) = r (2 * j) * r (2 * j) + r (2 * j + 1) * r (2 * j + 1) ∧
        r (3 + 2 * j) = r (2 * j + 1) * r (2 * j + 1) * word 2) ∧
      (∀ j < 13,
        let vh := structureEval (vhatStructure ntt j) z
        r (29 + 3 * j) = r (2 + 2 * j) * vh + 1 ∧
        r (30 + 3 * j) = r (3 + 2 * j) * vh) ∧
      (r 67 = mulPair0 (r 29) (r 30) (r 32) (r 33) ∧
       r 68 = mulPair1 (r 29) (r 30) (r 32) (r 33)) ∧
      (∀ k, 1 ≤ k → k < 12 →
        r (67 + 2 * k) = mulPair0 (r (65 + 2 * k)) (r (66 + 2 * k)) (r (29 + 3 * (k + 1))) (r (30 + 3 * (k + 1))) ∧
        r (68 + 2 * k) = mulPair1 (r (65 + 2 * k)) (r (66 + 2 * k)) (r (29 + 3 * (k + 1))) (r (30 + 3 * (k + 1)))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj1 hj13
      have hj := hsq j (List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩)
      rw [hzPow (j - 1) (by omega), hzPow j hj13] at hj
      simp only [pairColArr, SigPath.getElem!_map_range, Nat.reduceLT, eSquareExpr,
        eval_add', eval_mul', eval_colVar, eval_constWord,
        show 2 + 2 * (j - 1) + 0 = 2 * j by omega,
        show 2 + 2 * (j - 1) + 1 = 2 * j + 1 by omega,
        show 2 + 2 * j + 0 = 2 + 2 * j by omega,
        show 2 + 2 * j + 1 = 3 + 2 * j by omega] at hj
      exact hj
    · intro j hj
      have hfj := hfac j (List.mem_range'.mpr ⟨j, by omega, by omega⟩)
      rw [hzPow j hj, hcol_vhat j hj] at hfj
      simp only [pairColArr, SigPath.getElem!_map_range, Nat.reduceLT, eval_colVar,
        show 28 + 3 * j + 1 = 29 + 3 * j by omega,
        show 28 + 3 * j + 2 = 30 + 3 * j by omega,
        show 2 + 2 * j + 0 = 2 + 2 * j by omega,
        show 2 + 2 * j + 1 = 3 + 2 * j by omega] at hfj
      exact hfj
    · have hp0 := hprod 0 (List.mem_range'.mpr ⟨0, by decide, by decide⟩)
      simp only [↓reduceIte] at hp0
      rw [hfact 0 (by decide), hfact 1 (by decide), hpr 0 (by decide)] at hp0
      simp only [pairColArr, SigPath.getElem!_map_range, Nat.reduceLT, eval_colVar] at hp0
      exact hp0
    · intro k hk1 hk12
      have hpk := hprod k (List.mem_range'.mpr ⟨k, by omega, by omega⟩)
      have hne : k ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hpk
      rw [hpr (k - 1) (by omega), hpr k hk12, hfact (k + 1) (by omega)] at hpk
      simp only [pairColArr, SigPath.getElem!_map_range, Nat.reduceLT, eval_colVar,
        show 67 + 2 * (k - 1) + 0 = 65 + 2 * k by omega,
        show 67 + 2 * (k - 1) + 1 = 66 + 2 * k by omega,
        show 67 + 2 * k + 0 = 67 + 2 * k by omega,
        show 67 + 2 * k + 1 = 68 + 2 * k by omega,
        show 28 + 3 * (k + 1) + 1 = 29 + 3 * (k + 1) by omega,
        Nat.add_zero,
        show 29 + 3 * (k + 1) + 1 = 30 + 3 * (k + 1) by omega] at hpk
      exact hpk
  -- Flushes: push and pull.
  refine ⟨hWeightsRow, ?_, ?_⟩
  · rw [compileCleanTable_flushes hc .push r noData, hst]
    dsimp only
    rw [flatTuples_weightPushLoop, prodLoopCir, flatTuples_prodLoop, flatTuples_factorLoop, flatTuples_sqLoop]
    simp only [toFlat_seq, toFlat_pure, List.filterMap_append,
      flatTuples_flushDynamic, Option.map_none, Option.getD_none, eval_constWord, eval_colVar,
      List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      reduceCtorEq, false_and, and_self, ↓reduceIte, hcol1, weightsPushes]
    congr 1
    rw [show List.range' 0 32 = List.range 32 from by simp [List.range'_eq_map_range]]
    refine List.map_congr_left fun b hb ↦ ?_
    rw [hcol_wid b (List.mem_range.mp hb)]
  · rw [compileCleanTable_flushes hc .pull r noData, hst]
    dsimp only
    rw [flatTuples_weightPushLoop, prodLoopCir, flatTuples_prodLoop, flatTuples_factorLoop, flatTuples_sqLoop]
    simp only [toFlat_seq, toFlat_pure, List.filterMap_append,
      flatTuples_flushDynamic, Option.map_none, Option.getD_none, eval_constWord, eval_colVar,
      List.map_cons, List.map_nil, List.nil_append, List.append_nil,
      reduceCtorEq, false_and, and_self, ↓reduceIte, hcol0, weightsPulls]

theorem weightsTable {tbl : Table}
    (h : TB.run "da weights" CODEWORD_SYMBOLS.toUInt64 shared16.cmap
      (daWeightsBody (AdditiveNtt.standard POSITION_BITS) zCh weightCh) = .ok ((), tbl)) :
    tbl.rows = 16384 ∧ tbl.logHeight = 14 ∧
      ∀ z < 16384, ∀ r, RowOk tbl z r →
        WeightsRow z r ∧ rowFlushes .push tbl r = weightsPushes z r ∧
          rowFlushes .pull tbl r = weightsPulls z r :=
  weightsTable_gen (AdditiveNtt.standard POSITION_BITS) h

end LeanCircuitFormal.Da

end
