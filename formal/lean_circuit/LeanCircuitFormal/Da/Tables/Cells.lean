module

public import LeanCircuitFormal.Da.Vocab
public import LeanCircuitFormal.Xmss.Tables.ClaimsStmt.Common
public import LeanCircuitFormal.Xmss.Tables.SigPath.Basic

/-!
# `da cells` flushes `cellsPushes`/`cellsPulls` and enforces `CellsRow`
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.FixedDa LeanCircuitFormal.Xmss
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Xmss.SigPath

private theorem char2_eq_of_add_zero {x y : K} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, CharTwo.add_self_eq_zero] using this

/-! ## Structure column evaluations for `da cells` -/

private def weightSteps : Array UInt64 :=
  (Array.range 15).map fun i ↦
    if i < 3 then (17 : UInt64) <<< i.toUInt64 else (128 : UInt64) <<< (i - 3).toUInt64

private def accSkip : Array UInt64 :=
  (Array.range 15).map fun i ↦
    ((1 : UInt64) <<< i.toUInt64) + if i ≥ 10 then (1 : UInt64) <<< (i - 10).toUInt64 else 0

private def weightValid (s : ℕ) : Array UInt64 :=
  (Array.range CELL_ROWS).map fun r ↦ if ROW_SYMBOLS * r + s < CELL_SYMBOLS then (1 : UInt64) else 0

private theorem sum_testBit_range (n z : ℕ) :
    ((List.range n).map fun k ↦ if z.testBit k then 2 ^ k else 0).sum = z % 2 ^ n :=
  sum_testBit z n

private theorem structureEval_weightId {s z : ℕ} (hs : s < 17) (hz : z < 32768) :
    structureEval (Structure.gpowAffine s.toUInt64 weightSteps) z =
      gp (128 * (z / 8) + 17 * (z % 8) + s) := by
  rw [structureEval_gpowAffine]
  have hsz : weightSteps.size = 15 := by simp [weightSteps]
  rw [hsz, show (15 : ℕ) = 3 + 12 by decide, List.range_add, List.map_append, List.sum_append]
  have hlo : ((List.range 3).map fun k ↦ if z.testBit k then weightSteps[k]!.toNat else 0).sum =
      17 * (z % 8) := by
    have hcongr : ∀ k ∈ List.range 3,
        (if z.testBit k then weightSteps[k]!.toNat else 0) =
        17 * if z.testBit k then 2 ^ k else 0 := by
      intro k hk
      have hk3 : k < 3 := List.mem_range.mp hk
      have hw : weightSteps[k]!.toNat = 17 * 2 ^ k := by
        unfold weightSteps
        rw [getElem!_pos _ k (by simp; omega), Array.getElem_map, Array.getElem_range]
        simp only [hk3, ↓reduceIte]
        rw [UInt64.toNat_shiftLeft, toNat_toUInt64 (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 64), show (17 : UInt64).toNat = 17 from rfl,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
            have : 2 ^ k < 2 ^ 3 := Nat.pow_lt_pow_right (by norm_num) hk3
            omega)]
      split_ifs <;> simp [hw]
    rw [List.map_congr_left hcongr, List.sum_map_mul_left, sum_testBit_range]
    rfl
  have hhi : ((List.range 12).map fun k ↦ if z.testBit (3 + k) then weightSteps[3 + k]!.toNat else 0).sum =
      128 * (z / 8) := by
    have hcongr : ∀ k ∈ List.range 12,
        (if z.testBit (3 + k) then weightSteps[3 + k]!.toNat else 0) =
        128 * if (z / 2 ^ 3).testBit k then 2 ^ k else 0 := by
      intro k hk
      have hk12 : k < 12 := List.mem_range.mp hk
      have hw : weightSteps[3 + k]!.toNat = 128 * 2 ^ k := by
        unfold weightSteps
        rw [getElem!_pos _ (3 + k) (by simp; omega), Array.getElem_map, Array.getElem_range]
        have hnot : ¬ (3 + k < 3) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [UInt64.toNat_shiftLeft, toNat_toUInt64 (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 64), show (128 : UInt64).toNat = 128 from rfl,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
            have : 2 ^ k < 2 ^ 12 := Nat.pow_lt_pow_right (by norm_num) hk12
            omega)]
      rw [Nat.testBit_div_two_pow, Nat.add_comm k 3]
      split_ifs <;> simp [hw]
    rw [List.map_congr_left hcongr, List.sum_map_mul_left, sum_testBit_range,
      show (2 ^ 3 : ℕ) = 8 from rfl, Nat.mod_eq_of_lt (by omega : z / 8 < 2 ^ 12)]
  rw [List.map_map]
  change word 2 ^ ((s.toUInt64.toNat + (_ + ((List.range 12).map fun k ↦
    if z.testBit (3 + k) then weightSteps[3 + k]!.toNat else 0).sum)) % (2 ^ 64 - 1)) = _
  rw [hlo, hhi, toNat_toUInt64 (by omega : s < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : s + (17 * (z % 8) + 128 * (z / 8)) < 2 ^ 64 - 1)]
  congr 1; omega

private theorem structureEval_accSkip {base z : ℕ} (hb : base < 2) (hz : z < 32768) :
    structureEval (Structure.gpowAffine base.toUInt64 accSkip) z =
      gp (1025 * (z / 1024) + z % 1024 + base) := by
  rw [structureEval_gpowAffine]
  have hsz : accSkip.size = 15 := by simp [accSkip]
  rw [hsz, show (15 : ℕ) = 10 + 5 by decide, List.range_add, List.map_append, List.sum_append]
  have hlo : ((List.range 10).map fun k ↦ if z.testBit k then accSkip[k]!.toNat else 0).sum =
      z % 1024 := by
    have hcongr : ∀ k ∈ List.range 10,
        (if z.testBit k then accSkip[k]!.toNat else 0) = if z.testBit k then 2 ^ k else 0 := by
      intro k hk
      have hk10 : k < 10 := List.mem_range.mp hk
      have ha : accSkip[k]!.toNat = 2 ^ k := by
        unfold accSkip
        rw [getElem!_pos _ k (by simp; omega), Array.getElem_map, Array.getElem_range]
        have hnot : ¬ (k ≥ 10) := by omega
        simp only [hnot, ↓reduceIte, UInt64.add_zero]
        rw [UInt64.toNat_shiftLeft, toNat_toUInt64 (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 64), UInt64.toNat_one, Nat.one_shiftLeft,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega : k < 64))]
      split_ifs <;> simp [ha]
    rw [List.map_congr_left hcongr, sum_testBit_range]
    rfl
  have hhi : ((List.range 5).map fun k ↦ if z.testBit (10 + k) then accSkip[10 + k]!.toNat else 0).sum =
      1025 * (z / 1024) := by
    have hcongr : ∀ k ∈ List.range 5,
        (if z.testBit (10 + k) then accSkip[10 + k]!.toNat else 0) =
        1025 * if (z / 2 ^ 10).testBit k then 2 ^ k else 0 := by
      intro k hk
      have hk5 : k < 5 := List.mem_range.mp hk
      have ha : accSkip[10 + k]!.toNat = 1025 * 2 ^ k := by
        unfold accSkip
        rw [getElem!_pos _ (10 + k) (by simp; omega), Array.getElem_map, Array.getElem_range]
        have hge : 10 + k ≥ 10 := by omega
        simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft,
          toNat_toUInt64 (by omega : 10 + k < 2 ^ 64), toNat_toUInt64 (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 10 + k < 64), Nat.mod_eq_of_lt (by omega : k < 64),
          UInt64.toNat_one, Nat.one_shiftLeft, Nat.one_shiftLeft,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega : 10 + k < 64)),
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega : k < 64)),
          Nat.pow_add, show (2 ^ 10 : ℕ) = 1024 from rfl,
          Nat.mod_eq_of_lt (by have : 2 ^ k < 2 ^ 5 := Nat.pow_lt_pow_right (by norm_num) hk5; omega)]
        ring
      rw [Nat.testBit_div_two_pow, Nat.add_comm k 10]
      split_ifs <;> simp [ha]
    rw [List.map_congr_left hcongr, List.sum_map_mul_left, sum_testBit_range,
      show (2 ^ 10 : ℕ) = 1024 from rfl, Nat.mod_eq_of_lt (by omega : z / 1024 < 2 ^ 5)]
  rw [List.map_map]
  change word 2 ^ ((base.toUInt64.toNat + (_ + ((List.range 5).map fun k ↦
    if z.testBit (10 + k) then accSkip[10 + k]!.toNat else 0).sum)) % (2 ^ 64 - 1)) = _
  rw [hlo, hhi, toNat_toUInt64 (by omega : base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base + (z % 1024 + 1025 * (z / 1024)) < 2 ^ 64 - 1)]
  congr 1; omega

private theorem weightValid_all_lt {s : ℕ} (hs : s < 9) :
    (weightValid s).all (· == 1) = true := by
  rw [Array.all_eq_true]
  intro i hi
  simp only [weightValid, CELL_ROWS, Array.size_map, Array.size_range] at hi
  simp only [weightValid, Array.getElem_map, Array.getElem_range]
  have hlt : ROW_SYMBOLS * i + s < CELL_SYMBOLS := by unfold ROW_SYMBOLS CELL_SYMBOLS; omega
  simp [hlt]

private theorem weightValid_all_ge {s : ℕ} (hs1 : 9 ≤ s) (hs2 : s < 17) :
    (weightValid s).all (· == 1) = false := by
  rw [Bool.eq_false_iff]
  intro hall
  have h7 := Array.all_eq_true.mp hall 7 (by simp [weightValid, CELL_ROWS])
  simp only [weightValid, Array.getElem_map, Array.getElem_range] at h7
  have hnot : ¬ (ROW_SYMBOLS * 7 + s < CELL_SYMBOLS) := by unfold ROW_SYMBOLS CELL_SYMBOLS; omega
  simp [hnot] at h7

private theorem structureEval_weightGate {s z : ℕ} (hs1 : 9 ≤ s) (hs2 : s < 17) :
    structureEval (Structure.byLowBits (weightValid s)) z = ind (z % 8 ≠ 7) := by
  rw [structureEval_byLowBits_of_size (bits := 3) (by decide) (by simp [weightValid, CELL_ROWS])]
  have hsz : (weightValid s).size = 8 := by simp [weightValid, CELL_ROWS]
  rw [hsz, Array.getD_eq_getD_getElem?, weightValid]
  have hlt : z % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [Array.getElem?_eq_getElem (by simp [CELL_ROWS]; omega), Option.getD_some,
    Array.getElem_map, Array.getElem_range]
  unfold ind
  by_cases h7 : z % 8 = 7
  · have hge : ¬ (ROW_SYMBOLS * (z % 8) + s < CELL_SYMBOLS) := by unfold ROW_SYMBOLS CELL_SYMBOLS; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge, ite_eq_right_iff.mpr fun h ↦ absurd h7 h, word_zero]
  · have hlt' : ROW_SYMBOLS * (z % 8) + s < CELL_SYMBOLS := by unfold ROW_SYMBOLS CELL_SYMBOLS; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt' h, ite_eq_left_iff.mpr fun h ↦ absurd h7 h, word_one]

private theorem forIn_list_append {α β : Type} (l₁ l₂ : List α) (init : β)
    (f : α → β → TB (ForInStep β)) (st : CleanTB)
    (hyield : ∀ a b st, ∃ b' st', StateT.run (f a b) st = (.yield b', st')) :
    StateT.run (forIn (m := TB) (l₁ ++ l₂) init f) st =
      let p := StateT.run (forIn (m := TB) l₁ init f) st
      StateT.run (forIn (m := TB) l₂ p.1 f) p.2 := by
  induction l₁ generalizing init st with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, List.forIn_cons, run_bind]
    obtain ⟨b, st', hstep⟩ := hyield a init st
    rw [hstep]
    exact ih b st'

/-! ## Symbolic loop lemmas for `buildSponge` (with `header = #[]`, `items = 0`) -/

private def msgCols (l : ℕ) : Ir.Column :=
  { name := toString "m" ++ toString l, kind := .committed 0 }

private theorem forIn_msgLoop (start n : ℕ) (acc : Array (Expression K))
    (name : String) (rows : UInt64) (lh : ℕ) (cols : Array Ir.Column) (body : Circuit K Unit) :
    StateT.run (forIn (m := TB) (List.range' start n) acc fun l message ↦ do
      let c ← TB.committed (toString "m" ++ toString l)
      pure (ForInStep.yield (message.push c))) ⟨name, rows, lh, cols, body⟩ =
    (acc ++ ((List.range n).map fun i ↦ colVar (cols.size + i)).toArray,
     ⟨name, rows, lh, cols ++ ((List.range' start n).map msgCols).toArray, body⟩) := by
  induction n generalizing start acc cols with
  | zero =>
    simp only [List.range'_zero, List.forIn_nil, run_pure, List.range_zero, List.map_nil,
      Array.append_empty]
  | succ n ih =>
    simp only [List.range'_succ, List.forIn_cons, run_bind, run_pure, TB.committed_run]
    rw [ih]
    refine Prod.ext ?_ ?_
    · apply Array.ext'
      simp only [Array.toList_append, Array.toList_push, List.range_succ_eq_map, List.map_cons,
        List.map_map, Function.comp_def, List.append_assoc, List.singleton_append, Array.size_push]
      refine congrArg (acc.toList ++ ·) (congrArg₂ List.cons (by simp) ?_)
      refine List.map_congr_left fun i _ ↦ ?_
      congr 1; omega
    · simp only [CleanTB.mk.injEq, true_and, and_true]
      apply Array.ext'
      simp [msgCols]

private def stateZeroCir (first : Expression K) (cir : Circuit K Unit) (lane : Expression K) :
    Circuit K Unit :=
  do cir; assertZero (first * lane)

private theorem forIn_stateZero (first : Expression K) (lanes : Array (Expression K))
    (name : String) (rows : UInt64) (lh : ℕ) (cols : Array Ir.Column) (body : Circuit K Unit) :
    StateT.run (forIn (m := TB) lanes () fun lane _ ↦ do
      TB.constrain (first * lane)
      pure (ForInStep.yield ())) ⟨name, rows, lh, cols, body⟩ =
    ((), ⟨name, rows, lh, cols, lanes.toList.foldl (stateZeroCir first) body⟩) := by
  cases lanes with | mk l =>
  rw [List.forIn_toArray]
  induction l generalizing body with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, run_bind, run_pure, TB.constrain_run]
    exact ih _

private theorem constraints_stateZero (first : Expression K) (r : Row) (data : ProverData K)
    (l : List (Expression K)) (cir : Circuit K Unit) (n : ℕ) :
    ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat ((l.foldl (stateZeroCir first) cir) n).2) ↔
      ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat (cir n).2) ∧
      ∀ e ∈ l, Expression.eval ⟨r, data⟩ first * Expression.eval ⟨r, data⟩ e = 0 := by
  induction l generalizing cir with
  | nil => simp
  | cons x rest ih =>
    rw [List.foldl_cons, ih]
    simp only [stateZeroCir, toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_assertZero,
      eval_mul', List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem flatTuples_stateZero (first : Expression K) (dir : Direction) (r : Row)
    (data : ProverData K) (l : List (Expression K)) (cir : Circuit K Unit) (n : ℕ) :
    (Operations.toFlat ((l.foldl (stateZeroCir first) cir) n).2).filterMap
      (flatTuple shared16.cmap dir ⟨r, data⟩) =
    (Operations.toFlat (cir n).2).filterMap (flatTuple shared16.cmap dir ⟨r, data⟩) := by
  induction l generalizing cir with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons, ih]
    simp [stateZeroCir, toFlat_seq]

private def padEntries : List (ℕ × UInt64) :=
  (List.range 16).map fun k ↦
    (18 + k, (if k = 0 then PAD_FIRST else 0) ||| (if k = 15 then PAD_LAST else 0))

private def padStepCir (sel : Expression K) (message : Array (Expression K))
    (cir : Circuit K Unit) (p : ℕ × UInt64) : Circuit K Unit :=
  do cir; assertZero (sel * (message[p.1]! + constWord p.2))

private theorem forIn_padConstr (sel : Expression K) (message : Array (Expression K))
    (entries : Array (ℕ × UInt64))
    (name : String) (rows : UInt64) (lh : ℕ) (cols : Array Ir.Column) (body : Circuit K Unit) :
    StateT.run (forIn (m := TB) entries () fun x _ ↦ do
      TB.constrain (sel * (message[x.1]! + constWord x.2))
      pure (ForInStep.yield ())) ⟨name, rows, lh, cols, body⟩ =
    ((), ⟨name, rows, lh, cols, entries.toList.foldl (padStepCir sel message) body⟩) := by
  cases entries with | mk l =>
  rw [List.forIn_toArray]
  induction l generalizing body with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, run_bind, run_pure, TB.constrain_run]
    exact ih _

private theorem constraints_padConstr (sel : Expression K) (message : Array (Expression K))
    (r : Row) (data : ProverData K) (l : List (ℕ × UInt64)) (cir : Circuit K Unit) (n : ℕ) :
    ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat ((l.foldl (padStepCir sel message) cir) n).2) ↔
      ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat (cir n).2) ∧
      ∀ p ∈ l, Expression.eval ⟨r, data⟩ sel *
        (Expression.eval ⟨r, data⟩ message[p.1]! + word p.2) = 0 := by
  induction l generalizing cir with
  | nil => simp
  | cons p rest ih =>
    rw [List.foldl_cons, ih]
    simp only [padStepCir, toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_assertZero,
      eval_mul', eval_add', eval_constWord, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem flatTuples_padConstr (sel : Expression K) (message : Array (Expression K))
    (dir : Direction) (r : Row) (data : ProverData K) (l : List (ℕ × UInt64))
    (cir : Circuit K Unit) (n : ℕ) :
    (Operations.toFlat ((l.foldl (padStepCir sel message) cir) n).2).filterMap
      (flatTuple shared16.cmap dir ⟨r, data⟩) =
    (Operations.toFlat (cir n).2).filterMap (flatTuple shared16.cmap dir ⟨r, data⟩) := by
  induction l generalizing cir with
  | nil => rfl
  | cons p rest ih =>
    rw [List.foldl_cons, ih]
    simp [padStepCir, toFlat_seq]

private theorem innerPad_empty (b : ℕ) (hb : b < 7) (st : CleanTB) :
    StateT.run (forIn (m := TB) (List.range' 0 34) (#[] : Array (ℕ × UInt64)) fun l padding ↦
      if 34 * b + l ≥ 256 then
        let fPad : UInt64 := if 34 * b + l == 256 then PAD_FIRST else 0
        let lPad : UInt64 := if 34 * b + l == 272 - 1 then PAD_LAST else 0
        pure (ForInStep.yield (padding.push (l, fPad ||| lPad)))
      else pure (ForInStep.yield padding)) st = (#[], st) := by
  have hgen : ∀ (s n : ℕ) (_ : s + n ≤ 34),
      StateT.run (forIn (m := TB) (List.range' s n) (#[] : Array (ℕ × UInt64)) fun l padding ↦
        if 34 * b + l ≥ 256 then
          let fPad : UInt64 := if 34 * b + l == 256 then PAD_FIRST else 0
          let lPad : UInt64 := if 34 * b + l == 272 - 1 then PAD_LAST else 0
          pure (ForInStep.yield (padding.push (l, fPad ||| lPad)))
        else pure (ForInStep.yield padding)) st = (#[], st) := by
    intro s n
    induction n generalizing s with
    | zero => intro _; rfl
    | succ n ih =>
      intro hbound
      rw [List.range'_succ, List.forIn_cons]
      have hlt : ¬ (34 * b + s ≥ 256) := by omega
      simp only [hlt, ↓reduceIte, run_bind, run_pure]
      exact ih (s + 1) (by omega)
  exact hgen 0 34 (by decide)

private theorem innerPad_seven (st : CleanTB) :
    StateT.run (forIn (m := TB) (List.range' 0 34) (#[] : Array (ℕ × UInt64)) fun l padding ↦
      if 34 * 7 + l ≥ 256 then
        let fPad : UInt64 := if 34 * 7 + l == 256 then PAD_FIRST else 0
        let lPad : UInt64 := if 34 * 7 + l == 272 - 1 then PAD_LAST else 0
        pure (ForInStep.yield (padding.push (l, fPad ||| lPad)))
      else pure (ForInStep.yield padding)) st = (padEntries.toArray, st) := by
  have hlo : ∀ (s n : ℕ) (_ : s + n ≤ 18),
      StateT.run (forIn (m := TB) (List.range' s n) (#[] : Array (ℕ × UInt64)) fun l padding ↦
        if 34 * 7 + l ≥ 256 then
          let fPad : UInt64 := if 34 * 7 + l == 256 then PAD_FIRST else 0
          let lPad : UInt64 := if 34 * 7 + l == 272 - 1 then PAD_LAST else 0
          pure (ForInStep.yield (padding.push (l, fPad ||| lPad)))
        else pure (ForInStep.yield padding)) st = (#[], st) := by
    intro s n
    induction n generalizing s with
    | zero => intro _; rfl
    | succ n ih =>
      intro hbound
      rw [List.range'_succ, List.forIn_cons]
      have hlt : ¬ (34 * 7 + s ≥ 256) := by omega
      simp only [hlt, ↓reduceIte, run_bind, run_pure]
      exact ih (s + 1) (by omega)
  have hhi : ∀ (k n : ℕ) (acc : Array (ℕ × UInt64)),
      StateT.run (forIn (m := TB) (List.range' (18 + k) n) acc fun l padding ↦
        if 34 * 7 + l ≥ 256 then
          let fPad : UInt64 := if 34 * 7 + l == 256 then PAD_FIRST else 0
          let lPad : UInt64 := if 34 * 7 + l == 272 - 1 then PAD_LAST else 0
          pure (ForInStep.yield (padding.push (l, fPad ||| lPad)))
        else pure (ForInStep.yield padding)) st =
      (acc ++ ((List.range' k n).map fun j ↦
        (18 + j, (if j = 0 then PAD_FIRST else 0) ||| (if j = 15 then PAD_LAST else 0))).toArray, st) := by
    intro k n
    induction n generalizing k with
    | zero =>
      intro acc
      simp only [List.range'_zero, List.forIn_nil, run_pure, List.map_nil, Array.append_empty]
    | succ n ih =>
      intro acc
      rw [List.range'_succ, List.forIn_cons]
      have hge : 34 * 7 + (18 + k) ≥ 256 := by omega
      simp only [hge, ↓reduceIte, run_bind, run_pure, show 18 + k + 1 = 18 + (k + 1) by omega]
      rw [ih (k + 1)]
      refine Prod.ext ?_ rfl
      apply Array.ext'
      simp only [Array.toList_append, Array.toList_push, List.range'_succ, List.map_cons,
        List.append_assoc, List.singleton_append]
      have h1 : (34 * 7 + (18 + k) == 256) = decide (k = 0) := by
        by_cases hk : k = 0 <;> simp [hk]; omega
      have h2 : (34 * 7 + (18 + k) == 272 - 1) = decide (k = 15) := by
        by_cases hk : k = 15 <;> simp [hk]; omega
      refine congrArg (acc.toList ++ ·) (congrArg₂ List.cons ?_ rfl)
      by_cases hk0 : k = 0 <;> by_cases hk15 : k = 15 <;> simp [h1, h2, hk0, hk15]
  rw [show (34 : ℕ) = 18 + 16 by decide, ← List.range'_append, forIn_list_append]
  · dsimp only
    rw [hlo 0 18 (by decide)]
    simp only [show (0 + 18 : ℕ) = 18 + 0 from rfl, hhi 0 16 #[]]
    simp [padEntries, List.range'_eq_map_range]
  · intro a b st'
    split_ifs <;> exact ⟨_, st', rfl⟩

private def padRow7Col : Ir.Column :=
  { name := toString "padding row " ++ toString 7,
    kind := .structure (Structure.times (Structure.pattern (7 : ℕ).toUInt64 3) (Structure.lessThan 32768 15)) }

private theorem forIn_padOuter (message : Array (Expression K))
    (name : String) (rows : UInt64) (lh : ℕ) (cols : Array Ir.Column) (body : Circuit K Unit) :
    StateT.run (forIn (m := TB) (List.range' 0 8) () fun b _ ↦ do
      let padding ← forIn (m := TB) (List.range' 0 34) (#[] : Array (ℕ × UInt64)) fun l padding ↦
        if 34 * b + l ≥ 256 then
          let fPad : UInt64 := if 34 * b + l == 256 then PAD_FIRST else 0
          let lPad : UInt64 := if 34 * b + l == 272 - 1 then PAD_LAST else 0
          pure (ForInStep.yield (padding.push (l, fPad ||| lPad)))
        else pure (ForInStep.yield padding)
      if !padding.isEmpty then
        let sel ← TB.structureCol (toString "padding row " ++ toString b)
          (Structure.times (Structure.pattern b.toUInt64 3) (Structure.lessThan 32768 15))
        forIn (m := TB) padding () fun x _ ↦ do
          TB.constrain (sel * (message[x.1]! + constWord x.2))
          pure (ForInStep.yield ())
      pure (ForInStep.yield ())) ⟨name, rows, lh, cols, body⟩ =
    ((), ⟨name, rows, lh, cols.push padRow7Col,
          padEntries.foldl (padStepCir (colVar cols.size) message) body⟩) := by
  have hlo : ∀ (s n : ℕ) (_ : s + n ≤ 7),
      StateT.run (forIn (m := TB) (List.range' s n) () fun b _ ↦ do
        let padding ← forIn (m := TB) (List.range' 0 34) (#[] : Array (ℕ × UInt64)) fun l padding ↦
          if 34 * b + l ≥ 256 then
            let fPad : UInt64 := if 34 * b + l == 256 then PAD_FIRST else 0
            let lPad : UInt64 := if 34 * b + l == 272 - 1 then PAD_LAST else 0
            pure (ForInStep.yield (padding.push (l, fPad ||| lPad)))
          else pure (ForInStep.yield padding)
        if !padding.isEmpty then
          let sel ← TB.structureCol (toString "padding row " ++ toString b)
            (Structure.times (Structure.pattern b.toUInt64 3) (Structure.lessThan 32768 15))
          forIn (m := TB) padding () fun x _ ↦ do
            TB.constrain (sel * (message[x.1]! + constWord x.2))
            pure (ForInStep.yield ())
        pure (ForInStep.yield ())) ⟨name, rows, lh, cols, body⟩ =
      ((), ⟨name, rows, lh, cols, body⟩) := by
    intro s n
    induction n generalizing s with
    | zero => intro _; rfl
    | succ n ih =>
      intro hbound
      rw [List.range'_succ, List.forIn_cons]
      simp only [run_bind, innerPad_empty s (by omega), Array.isEmpty_empty, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, run_pure]
      exact ih (s + 1) (by omega)
  rw [show (8 : ℕ) = 7 + 1 by decide, ← List.range'_append, forIn_list_append]
  · dsimp only
    rw [hlo 0 7 (by decide)]
    simp only [show (0 + 7 : ℕ) = 7 from rfl, List.range'_one,
      List.forIn_cons, List.forIn_nil, run_bind, innerPad_seven]
    have hne : (!padEntries.toArray.isEmpty) = true := rfl
    simp only [hne, ↓reduceIte, run_bind, TB.structureCol_run, forIn_padConstr, run_pure, padRow7Col]
  · intro b _ st
    simp only [run_bind]
    rcases StateT.run (forIn (m := TB) (List.range' 0 34) (#[] : Array (ℕ × UInt64)) fun l padding ↦
      if 34 * b + l ≥ 256 then
        let fPad : UInt64 := if 34 * b + l == 256 then PAD_FIRST else 0
        let lPad : UInt64 := if 34 * b + l == 272 - 1 then PAD_LAST else 0
        pure (ForInStep.yield (padding.push (l, fPad ||| lPad)))
      else pure (ForInStep.yield padding)) st with ⟨padding, st₁⟩
    by_cases hne : (!padding.isEmpty) = true
    · simp only [hne, ↓reduceIte, run_bind, TB.structureCol_run]
      exact ⟨(), _, rfl⟩
    · simp only [hne]
      exact ⟨(), st₁, rfl⟩

private theorem forIn_itemsZero (elseBranch : ℕ → TB (ForInStep PUnit)) (st : CleanTB) :
    StateT.run (forIn (m := TB) (List.range' 0 17) PUnit.unit fun k _ ↦
      if ((Array.range 8).map fun b ↦
          if (if (decide (17 * b + k ≥ 0) && decide (17 * b + k < 0)) = true
              then some (17 * b + k) else none).isSome = true
          then (1 : UInt64) else 0).all (· == 0) 0 8 = true
      then pure (ForInStep.yield PUnit.unit)
      else elseBranch k) st = (PUnit.unit, st) := by
  have hall : ∀ k, ((Array.range 8).map fun b ↦
      if (if (decide (17 * b + k ≥ 0) && decide (17 * b + k < 0)) = true
          then some (17 * b + k) else none).isSome = true
      then (1 : UInt64) else 0).all (· == 0) 0 8 = true := by
    intro k
    have h := (Array.all_eq_true (as := (Array.range 8).map fun b ↦
      if (if (decide (17 * b + k ≥ 0) && decide (17 * b + k < 0)) = true
          then some (17 * b + k) else none).isSome = true
      then (1 : UInt64) else 0) (p := (· == 0))).mpr (fun i hi ↦ by simp)
    simpa only [Array.size_map, Array.size_range] using h
  have hgen : ∀ (s n : ℕ),
      StateT.run (forIn (m := TB) (List.range' s n) PUnit.unit fun k _ ↦
        if ((Array.range 8).map fun b ↦
            if (if (decide (17 * b + k ≥ 0) && decide (17 * b + k < 0)) = true
                then some (17 * b + k) else none).isSome = true
            then (1 : UInt64) else 0).all (· == 0) 0 8 = true
        then pure (ForInStep.yield PUnit.unit)
        else elseBranch k) st = (PUnit.unit, st) := by
    intro s n
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_succ, List.forIn_cons]
      simp only [hall s, ↓reduceIte, run_bind, run_pure]
      exact ih (s + 1)
  exact hgen 0 17

/-! ## Symbolic loop lemmas for `daCellsExtend` -/

private def pairColArrC (base : ℕ) : Array (Expression K) :=
  (Array.range 2).map fun k ↦ colVar (base + k)

private def pairColsC (pfx : String) (j : ℕ) : List Ir.Column :=
  ((Array.range 2).map fun k ↦
    ({ name := toString (toString pfx ++ toString j) ++ toString "_" ++ toString k,
       kind := .committed 0 } : Ir.Column)).toList

private theorem forIn_weightPairs (start n : ℕ) (acc : Array (Array (Expression K)))
    (name : String) (rows : UInt64) (lh : ℕ) (cols : Array Ir.Column) (body : Circuit K Unit) :
    StateT.run (forIn (m := TB) (List.range' start n) acc fun j cur ↦ do
      let arr ← TB.committedArray (toString "weight " ++ toString j) 2
      pure (ForInStep.yield (cur.push arr))) ⟨name, rows, lh, cols, body⟩ =
    (acc ++ ((List.range n).map fun i ↦ pairColArrC (cols.size + 2 * i)).toArray,
     ⟨name, rows, lh, cols ++ ((List.range' start n).flatMap (pairColsC "weight ")).toArray, body⟩) := by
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
      refine congrArg (acc.toList ++ ·) (congrArg₂ List.cons (by simp [pairColArrC]) ?_)
      refine List.map_congr_left fun i _ ↦ ?_
      congr 1; omega
    · simp only [CleanTB.mk.injEq, true_and, and_true]
      apply Array.ext'
      simp only [Array.toList_append, List.flatMap_cons, List.append_assoc, pairColsC]

/-- Column index of `weight id s` in `da cells` (`s ≤ 9`: `127 + s`, `s > 9`: `127 + 2*s - 9`). -/
private def weightColBase (s : ℕ) : ℕ :=
  127 + (if s ≤ 9 then s else 2 * s - 9)

private def weightStructCols (s : ℕ) : List Ir.Column :=
  let idCol : Ir.Column :=
    { name := toString "weight id " ++ toString s,
      kind := .structure (Structure.gpowAffine s.toUInt64 weightSteps) }
  if (weightValid s).all (· == 1) then [idCol]
  else [idCol, { name := toString "weight gate " ++ toString s,
                 kind := .structure (Structure.byLowBits (weightValid s)) }]

private def weightStepCir (weightCh : UInt64) (weights : Array (Array (Expression K)))
    (cir : Circuit K Unit) (s : ℕ) : Circuit K Unit :=
  let w := weights[s]!
  let id := colVar (weightColBase s)
  let tup := #[constWord weightCh, id, w[0]!, w[1]!]
  if (weightValid s).all (· == 1) then
    do cir; flushDynamic .pull tup none
  else
    let gate := colVar (weightColBase s + 1)
    do (do (do cir; assertZero ((gate + constWord 1) * w[0]!))
           assertZero ((gate + constWord 1) * w[1]!))
       flushDynamic .pull tup (some gate)

private def sumStepExpr (weights : Array (Array (Expression K))) (message : Array (Expression K))
    (acc : Expression K × Expression K) (s : ℕ) : Expression K × Expression K :=
  let w := weights[s]!
  let (p0, p1) := eMulExpr w[0]! w[1]! message[2 * s]! message[2 * s + 1]!
  (acc.1 + p0, acc.2 + p1)

private theorem forIn_weightAccum (weightCh : UInt64) (weights : Array (Array (Expression K)))
    (message : Array (Expression K)) (start n : ℕ) (hbound : start + n ≤ 17)
    (acc : Expression K × Expression K)
    (name : String) (rows : UInt64) (lh : ℕ) (cols : Array Ir.Column) (body : Circuit K Unit)
    (hbase : cols.size = weightColBase start) :
    StateT.run (forIn (m := TB) (List.range' start n) acc fun s p ↦ do
      let id ← TB.structureCol (toString "weight id " ++ toString s)
        (Structure.gpowAffine s.toUInt64 weightSteps)
      if (weightValid s).all (· == 1) then
        TB.flush .pull #[constWord weightCh, id, (weights[s]!)[0]!, (weights[s]!)[1]!] none
        pure (ForInStep.yield
          (p.1 + (eMulExpr (weights[s]!)[0]! (weights[s]!)[1]! message[2 * s]! message[2 * s + 1]!).1,
           p.2 + (eMulExpr (weights[s]!)[0]! (weights[s]!)[1]! message[2 * s]! message[2 * s + 1]!).2))
      else
        let gate ← TB.structureCol (toString "weight gate " ++ toString s)
          (Structure.byLowBits (weightValid s))
        TB.constrain ((gate + constWord 1) * (weights[s]!)[0]!)
        TB.constrain ((gate + constWord 1) * (weights[s]!)[1]!)
        TB.flush .pull #[constWord weightCh, id, (weights[s]!)[0]!, (weights[s]!)[1]!] (some gate)
        pure (ForInStep.yield
          (p.1 + (eMulExpr (weights[s]!)[0]! (weights[s]!)[1]! message[2 * s]! message[2 * s + 1]!).1,
           p.2 + (eMulExpr (weights[s]!)[0]! (weights[s]!)[1]! message[2 * s]! message[2 * s + 1]!).2))) ⟨name, rows, lh, cols, body⟩ =
    ((List.range' start n).foldl (sumStepExpr weights message) acc,
     ⟨name, rows, lh,
      cols ++ ((List.range' start n).flatMap weightStructCols).toArray,
      (List.range' start n).foldl (weightStepCir weightCh weights) body⟩) := by
  induction n generalizing start acc cols body with
  | zero =>
    simp only [List.range'_zero, List.forIn_nil, run_pure, List.foldl_nil, List.flatMap_nil,
      Array.append_empty]
  | succ n ih =>
    rw [List.range'_succ, List.forIn_cons, List.foldl_cons, List.foldl_cons]
    simp only [run_bind, TB.structureCol_run, hbase]
    by_cases hall : (weightValid start).all (· == 1) = true
    · have hlt9 : start < 9 := by
        by_contra hge
        have hfalse := weightValid_all_ge (s := start) (by omega) (by omega)
        rw [hfalse] at hall; exact Bool.false_ne_true hall
      simp only [hall, ↓reduceIte, TB.flush_run, run_bind, run_pure]
      have hnext : (cols.push
          ({ name := toString "weight id " ++ toString start,
             kind := .structure (Structure.gpowAffine start.toUInt64 weightSteps) } : Ir.Column)).size =
          weightColBase (start + 1) := by
        simp only [Array.size_push, hbase, weightColBase]
        have h1 : start ≤ 9 := by omega
        have h2 : start + 1 ≤ 9 := by omega
        simp only [h1, h2, ↓reduceIte]
        omega
      rw [ih (start + 1) (by omega) _ _ _ hnext]
      refine Prod.ext rfl ?_
      simp only [CleanTB.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · apply Array.ext'
        simp only [Array.toList_append, Array.toList_push, List.flatMap_cons, List.append_assoc,
          List.singleton_append, weightStructCols, hall, ↓reduceIte]
      · congr 1
        simp only [weightStepCir, hall, ↓reduceIte]
    · have hfalse : (weightValid start).all (· == 1) = false := Bool.eq_false_iff.mpr hall
      have hge9 : 9 ≤ start := by
        by_contra hlt
        have htrue := weightValid_all_lt (s := start) (by omega)
        rw [htrue] at hfalse; cases hfalse
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, TB.structureCol_run, TB.constrain_run,
        TB.flush_run, Array.size_push, hbase, run_bind, run_pure]
      have hnext : ((cols.push
          ({ name := toString "weight id " ++ toString start,
             kind := .structure (Structure.gpowAffine start.toUInt64 weightSteps) } : Ir.Column)).push
          ({ name := toString "weight gate " ++ toString start,
             kind := .structure (Structure.byLowBits (weightValid start)) } : Ir.Column)).size =
          weightColBase (start + 1) := by
        simp only [Array.size_push, hbase, weightColBase]
        have h2 : ¬ (start + 1 ≤ 9) := by omega
        by_cases h1 : start ≤ 9 <;> simp only [h1, h2, ↓reduceIte] <;> omega
      rw [ih (start + 1) (by omega) _ _ _ hnext]
      refine Prod.ext rfl ?_
      simp only [CleanTB.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · apply Array.ext'
        simp only [Array.toList_append, Array.toList_push, List.flatMap_cons, List.append_assoc,
          List.cons_append, List.nil_append, weightStructCols, hfalse,
          Bool.false_eq_true, ↓reduceIte]
      · congr 1
        simp only [weightStepCir, hfalse, Bool.false_eq_true, ↓reduceIte]

private theorem constraints_weightAccum (weightCh : UInt64) (weights : Array (Array (Expression K)))
    (r : Row) (data : ProverData K) (l : List ℕ) (cir : Circuit K Unit) (n : ℕ) :
    ConstraintsHoldFlat ⟨r, data⟩
      (Operations.toFlat ((l.foldl (weightStepCir weightCh weights) cir) n).2) ↔
      ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat (cir n).2) ∧
      ∀ s ∈ l, (weightValid s).all (· == 1) = false →
        (r (weightColBase s + 1) + 1) * Expression.eval ⟨r, data⟩ (weights[s]!)[0]! = 0 ∧
        (r (weightColBase s + 1) + 1) * Expression.eval ⟨r, data⟩ (weights[s]!)[1]! = 0 := by
  induction l generalizing cir with
  | nil => simp
  | cons s rest ih =>
    rw [List.foldl_cons, ih]
    simp only [weightStepCir, List.mem_cons, forall_eq_or_imp]
    cases hall : (weightValid s).all (· == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, toFlat_seq, constraintsHoldFlat_append,
        constraintsHoldFlat_assertZero, constraintsHoldFlat_flushDynamic, eval_mul', eval_add',
        eval_colVar, eval_constWord, word_one, and_true, true_implies]
      exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ↦ ⟨h0, ⟨h1, h2⟩, h3⟩,
        fun ⟨h0, ⟨h1, h2⟩, h3⟩ ↦ ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩
    · simp only [↓reduceIte, toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_flushDynamic,
        and_true, Bool.true_eq_false, false_implies, true_and]

private theorem flatTuples_weightAccum (weightCh : UInt64) (weights : Array (Array (Expression K)))
    (dir : Direction) (r : Row) (data : ProverData K) (l : List ℕ)
    (cir : Circuit K Unit) (n : ℕ) :
    (Operations.toFlat ((l.foldl (weightStepCir weightCh weights) cir) n).2).filterMap
      (flatTuple shared16.cmap dir ⟨r, data⟩) =
    (Operations.toFlat (cir n).2).filterMap (flatTuple shared16.cmap dir ⟨r, data⟩) ++
      match dir with
      | .push => []
      | .pull => l.flatMap fun s ↦
          let tup := tupleOf [word weightCh, r (weightColBase s),
            Expression.eval ⟨r, data⟩ (weights[s]!)[0]!, Expression.eval ⟨r, data⟩ (weights[s]!)[1]!]
          if (weightValid s).all (· == 1) then [tup]
          else gated (r (weightColBase s + 1)) [tup] := by
  induction l generalizing cir with
  | nil => cases dir <;> simp
  | cons s rest ih =>
    rw [List.foldl_cons, ih]
    simp only [weightStepCir, List.flatMap_cons]
    cases hall : (weightValid s).all (· == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, toFlat_seq, toFlat_assertZero,
        List.filterMap_append, List.filterMap_cons, List.filterMap_nil, flatTuple_assert,
        flatTuples_flushDynamic, Option.map_some, Option.getD_some, eval_constWord, eval_colVar,
        List.map_cons, List.map_nil, List.nil_append, List.append_assoc, gated]
      cases dir <;> simp
    · simp only [↓reduceIte, toFlat_seq, List.filterMap_append, flatTuples_flushDynamic,
        Option.map_none, Option.getD_none, eval_constWord, eval_colVar, List.map_cons,
        List.map_nil, List.append_assoc]
      cases dir <;> simp

private theorem eval_sumStepExpr (weights : Array (Array (Expression K))) (message : Array (Expression K))
    (r : Row) (data : ProverData K) (l : List ℕ) (acc : Expression K × Expression K) :
    Expression.eval ⟨r, data⟩ (l.foldl (sumStepExpr weights message) acc).1 =
      Expression.eval ⟨r, data⟩ acc.1 +
        (l.map fun s ↦ mulPair0
          (Expression.eval ⟨r, data⟩ (weights[s]!)[0]!) (Expression.eval ⟨r, data⟩ (weights[s]!)[1]!)
          (Expression.eval ⟨r, data⟩ message[2 * s]!) (Expression.eval ⟨r, data⟩ message[2 * s + 1]!)).sum ∧
    Expression.eval ⟨r, data⟩ (l.foldl (sumStepExpr weights message) acc).2 =
      Expression.eval ⟨r, data⟩ acc.2 +
        (l.map fun s ↦ mulPair1
          (Expression.eval ⟨r, data⟩ (weights[s]!)[0]!) (Expression.eval ⟨r, data⟩ (weights[s]!)[1]!)
          (Expression.eval ⟨r, data⟩ message[2 * s]!) (Expression.eval ⟨r, data⟩ message[2 * s + 1]!)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    obtain ⟨h1, h2⟩ := ih (sumStepExpr weights message acc s)
    rw [h1, h2]
    simp only [sumStepExpr, eMulExpr, eval_add', eval_mul', eval_constWord, mulPair0, mulPair1]
    exact ⟨by ring, by ring⟩

/-! ## Column indexing helpers -/

private theorem getElem?_append_right_eq {α : Type} {l₁ l₂ : List α} {n k : ℕ}
    (hl : l₁.length = n) : (l₁ ++ l₂)[n + k]? = l₂[k]? := by
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

private theorem length_flatMap_pairColsC (pfx : String) (s n : ℕ) :
    ((List.range' s n).flatMap (pairColsC pfx)).length = 2 * n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, ih]
    simp only [pairColsC, Array.length_toList, Array.size_map, Array.size_range]
    omega

private theorem length_flatMap_weightStructCols (s n : ℕ) (hbound : s + n ≤ 17) :
    ((List.range' s n).flatMap weightStructCols).length =
      weightColBase (s + n) - weightColBase s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, ih (s + 1) (by omega)]
    have hstep : (weightStructCols s).length = weightColBase (s + 1) - weightColBase s := by
      unfold weightStructCols weightColBase
      by_cases hs : s < 9
      · have h1 : s ≤ 9 := by omega
        have h2 : s + 1 ≤ 9 := by omega
        simp only [weightValid_all_lt hs, h1, h2, ↓reduceIte, List.length_singleton]
        omega
      · have h2 : ¬ (s + 1 ≤ 9) := by omega
        have hfalse := weightValid_all_ge (s := s) (by omega) (by omega)
        by_cases h1 : s ≤ 9 <;> simp only [hfalse, Bool.false_eq_true, h1, h2, ↓reduceIte,
          List.length_cons, List.length_nil] <;> omega
    have hmono1 : weightColBase s ≤ weightColBase (s + 1) := by
      unfold weightColBase; split_ifs <;> omega
    have hmono2 : weightColBase (s + 1) ≤ weightColBase (s + 1 + n) := by
      unfold weightColBase; split_ifs <;> omega
    rw [hstep, show s + (n + 1) = s + 1 + n by omega]
    omega

private theorem getElem?_flatMap_weightStructCols (s : ℕ) (hs : s < 17) :
    ((List.range' 0 17).flatMap weightStructCols)[weightColBase s - 127]? =
      some { name := toString "weight id " ++ toString s,
             kind := .structure (Structure.gpowAffine s.toUInt64 weightSteps) } ∧
    (9 ≤ s →
      ((List.range' 0 17).flatMap weightStructCols)[weightColBase s + 1 - 127]? =
        some { name := toString "weight gate " ++ toString s,
               kind := .structure (Structure.byLowBits (weightValid s)) }) := by
  have hsplit : List.range' 0 17 = List.range' 0 s ++ (s :: List.range' (s + 1) (16 - s)) := by
    rw [show (17 : ℕ) = s + (1 + (16 - s)) by omega, ← List.range'_append, ← List.range'_append]
    simp
  have hlen : ((List.range' 0 s).flatMap weightStructCols).length = weightColBase s - 127 := by
    rw [length_flatMap_weightStructCols 0 s (by omega), Nat.zero_add]; rfl
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  constructor
  · rw [show weightColBase s - 127 = (weightColBase s - 127) + 0 by omega,
      getElem?_append_right_eq hlen]
    unfold weightStructCols
    split_ifs <;> rfl
  · intro h9
    have hfalse := weightValid_all_ge h9 hs
    have hpos : weightColBase s + 1 - 127 = (weightColBase s - 127) + 1 := by
      unfold weightColBase; split_ifs <;> omega
    rw [hpos, getElem?_append_right_eq hlen]
    simp [weightStructCols, hfalse]

private def sumIdCol : Ir.Column :=
  { name := "sum id", kind := .structure (Structure.gpowAffine 0 accSkip) }

private def nextSumIdCol : Ir.Column :=
  { name := "next sum id", kind := .structure (Structure.gpowAffine 1 accSkip) }

private def spongeStructCols : List Ir.Column :=
  [{ name := "first", kind := .structure (Structure.pattern (0 : ℕ).toUInt64 3) },
   { name := "not first", kind := .structure (Structure.add (Structure.constant 1) (Structure.pattern (0 : ℕ).toUInt64 3)) },
   { name := "group id", kind := .structure (Structure.gpowAffine 0 (highSteps 3 1 15)) },
   padRow7Col,
   { name := "req a", kind := .structure (rowIds 4098 2 15) },
   { name := "req b", kind := .structure (rowIds (4098 + 1) 2 15) },
   { name := "req previous b", kind := .structure (rowIds (4098 - 1) 2 15) }]

/-! ## Main theorem for `da cells` -/

theorem cellsTable {info : SpongeInfo} {tbl : Table} {ch' : Channels} {reqs' : Requests}
    (h : buildSponge shared16 { next := 12 } { next := 4098 } cellsSpongeShape =
      .ok (info, tbl, ch', reqs')) :
    info = cellsSpongeInfo ∧ ch' = { next := 13 } ∧ reqs' = { next := 69634 } ∧
      tbl.rows = 32768 ∧ tbl.logHeight = 15 ∧
      ∀ z < 32768, ∀ r, RowOk tbl z r →
        CellsRow z r ∧ rowFlushes .push tbl r = cellsPushes z r ∧
          rowFlushes .pull tbl r = cellsPulls z r := by
  unfold buildSponge at h
  dsimp only [cellsSpongeShape, LEAVES, DA_MAX_ROWS, CELLS_PER_ROW, CELL_SYMBOLS,
    RATE_LANES, SPONGE_LANES, STATE_LANES, Requests.take, Channels.fresh] at h
  simp only [Array.size_empty, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub,
    show (8 : ℕ).toUInt64 = 8 from rfl, show (4096 : ℕ).toUInt64 = 4096 from rfl,
    show log2Ceil 8 = 3 from log2Ceil_eq_of_toNat (b := 3) rfl,
    show log2Ceil 32768 = 15 from log2Ceil_eq_of_toNat (b := 15) rfl,
    show (8 : UInt64) * 4096 = 32768 from rfl,
    show (2 : UInt64) * 32768 = 65536 from rfl,
    show (4098 : UInt64) + 65536 = 69634 from rfl,
    show (12 : UInt64) + 1 = 13 from rfl] at h
  obtain ⟨⟨u, tbl'⟩, hrun, hok⟩ := except_bind_ok h
  cases hok
  obtain ⟨st, hst_run, hc⟩ := tbRun_ok hrun
  -- Run the sponge builder symbolically!
  simp only [Option.getD_none, show log2Ceil 32768 = 15 from log2Ceil_eq_of_toNat (b := 15) rfl,
    run_bind, run_pure, TB.committedArray_run, TB.structureCol_run, TB.emit_run,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    Nat.add_one_sub_one, Nat.div_one, Array.mkEmpty,
    Array.size_push, Array.size_append, Array.size_map, Array.size_range, List.size_toArray,
    Nat.reduceAdd, List.range'_zero, List.forIn_nil, List.length_cons,
    List.length_nil, show (2 > 2 : Prop) = False by decide, ↓reduceIte] at hst_run
  rw [forIn_msgLoop 0 34] at hst_run
  simp only [Array.empty_append, List.size_toArray, List.length_nil, Nat.zero_add,
    List.length_map, List.length_range', Nat.reduceAdd] at hst_run
  rw [forIn_stateZero] at hst_run
  dsimp only at hst_run
  rw [forIn_padOuter] at hst_run
  dsimp only at hst_run
  rw [forIn_itemsZero] at hst_run
  dsimp only at hst_run
  simp only [Array.size_push, Array.size_append, Array.size_map, Array.size_range, List.size_toArray,
    List.length_map, List.length_range', Nat.reduceAdd] at hst_run
  dsimp only [daCellsExtend] at hst_run
  simp only [run_bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    Nat.add_one_sub_one, Nat.div_one, Array.mkEmpty] at hst_run
  rw [show List.range' 0 ROW_SYMBOLS = List.range' 0 17 from rfl] at hst_run
  rw [forIn_weightPairs 0 17] at hst_run
  simp only [Array.empty_append, TB.committedArray_run, SigPath.getElem!_map_range, Nat.reduceLT,
    Nat.add_zero] at hst_run
  have hsz91 : ((((((((((List.map msgCols (List.range' 0 34)).toArray ++
      (Array.range 25).map fun i ↦
        ({ name := toString "state" ++ toString "_" ++ toString i,
           kind := ColumnKind.committed 0 } : Ir.Column)) ++
      (Array.range 25).map fun i ↦
        ({ name := toString "middle" ++ toString "_" ++ toString i,
           kind := ColumnKind.committed 0 } : Ir.Column)).push
      ({ name := "first", kind := ColumnKind.structure (Structure.pattern (0 : ℕ).toUInt64 3) } : Ir.Column)).push
      ({ name := "not first", kind := ColumnKind.structure (Structure.add (Structure.constant 1) (Structure.pattern (0 : ℕ).toUInt64 3)) } : Ir.Column)).push
      ({ name := "group id", kind := ColumnKind.structure (Structure.gpowAffine 0 (highSteps 3 1 15)) } : Ir.Column)).push
      padRow7Col).push
      ({ name := "req a", kind := ColumnKind.structure (rowIds 4098 2 15) } : Ir.Column)).push
      ({ name := "req b", kind := ColumnKind.structure (rowIds (4098 + 1) 2 15) } : Ir.Column)).push
      ({ name := "req previous b", kind := ColumnKind.structure (rowIds (4098 - 1) 2 15) } : Ir.Column)).size = 91 := by
    simp only [Array.size_append, Array.size_push, Array.size_map, Array.size_range,
      List.size_toArray, List.length_map, List.length_range']
  have hsz125 : (((((((((((List.map msgCols (List.range' 0 34)).toArray ++
      (Array.range 25).map fun i ↦
        ({ name := toString "state" ++ toString "_" ++ toString i,
           kind := ColumnKind.committed 0 } : Ir.Column)) ++
      (Array.range 25).map fun i ↦
        ({ name := toString "middle" ++ toString "_" ++ toString i,
           kind := ColumnKind.committed 0 } : Ir.Column)).push
      ({ name := "first", kind := ColumnKind.structure (Structure.pattern (0 : ℕ).toUInt64 3) } : Ir.Column)).push
      ({ name := "not first", kind := ColumnKind.structure (Structure.add (Structure.constant 1) (Structure.pattern (0 : ℕ).toUInt64 3)) } : Ir.Column)).push
      ({ name := "group id", kind := ColumnKind.structure (Structure.gpowAffine 0 (highSteps 3 1 15)) } : Ir.Column)).push
      padRow7Col).push
      ({ name := "req a", kind := ColumnKind.structure (rowIds 4098 2 15) } : Ir.Column)).push
      ({ name := "req b", kind := ColumnKind.structure (rowIds (4098 + 1) 2 15) } : Ir.Column)).push
      ({ name := "req previous b", kind := ColumnKind.structure (rowIds (4098 - 1) 2 15) } : Ir.Column)) ++
      ((List.range' 0 17).flatMap (pairColsC "weight ")).toArray).size = 125 := by
    rw [Array.size_append, hsz91, List.size_toArray, length_flatMap_pairColsC]
  rw [hsz91, hsz125] at hst_run
  simp only [Nat.reduceAdd] at hst_run
  have hsz127 : ((((((((((((List.map msgCols (List.range' 0 34)).toArray ++
      (Array.range 25).map fun i ↦
        ({ name := toString "state" ++ toString "_" ++ toString i,
           kind := ColumnKind.committed 0 } : Ir.Column)) ++
      (Array.range 25).map fun i ↦
        ({ name := toString "middle" ++ toString "_" ++ toString i,
           kind := ColumnKind.committed 0 } : Ir.Column)).push
      ({ name := "first", kind := ColumnKind.structure (Structure.pattern (0 : ℕ).toUInt64 3) } : Ir.Column)).push
      ({ name := "not first", kind := ColumnKind.structure (Structure.add (Structure.constant 1) (Structure.pattern (0 : ℕ).toUInt64 3)) } : Ir.Column)).push
      ({ name := "group id", kind := ColumnKind.structure (Structure.gpowAffine 0 (highSteps 3 1 15)) } : Ir.Column)).push
      padRow7Col).push
      ({ name := "req a", kind := ColumnKind.structure (rowIds 4098 2 15) } : Ir.Column)).push
      ({ name := "req b", kind := ColumnKind.structure (rowIds (4098 + 1) 2 15) } : Ir.Column)).push
      ({ name := "req previous b", kind := ColumnKind.structure (rowIds (4098 - 1) 2 15) } : Ir.Column)) ++
      ((List.range' 0 17).flatMap (pairColsC "weight ")).toArray) ++
      (Array.range 2).map fun i ↦
        ({ name := toString "acc" ++ toString "_" ++ toString i,
           kind := ColumnKind.committed 0 } : Ir.Column)).size = weightColBase 0 := by
    simp only [Array.size_append, Array.size_push, Array.size_map, Array.size_range,
      List.size_toArray, List.length_map, List.length_range', length_flatMap_pairColsC]
    rfl
  simp only [← weightSteps.eq_def, ← weightValid.eq_def, ← accSkip.eq_def] at hst_run
  rw [forIn_weightAccum weightCh _ _ 0 17 (by decide) _ _ _ _ _ _ hsz127] at hst_run
  simp only [TB.structureCol_run, TB.pull_run, TB.push_run,
    Array.size_append, Array.size_push, Array.size_map, Array.size_range, List.size_toArray,
    List.length_map, List.length_range', length_flatMap_pairColsC,
    length_flatMap_weightStructCols 0 17 (by decide), show weightColBase (0 + 17) - weightColBase 0 = 25 by decide,
    Nat.reduceAdd, Nat.reduceMul] at hst_run
  have hst : st = _ := (Prod.mk.inj hst_run).2.symm
  obtain ⟨hrows, hlh, hp⟩ := compileCleanTable_shape hc
  rw [hst] at hrows hlh hp
  dsimp only at hrows hlh hp
  refine ⟨rfl, rfl, rfl, hrows, hlh, fun z hz r hr ↦ ?_⟩
  have hz15 : z < 2 ^ 15 := hz
  -- Structure column prefix indexing (without ever expanding `List.range 34/25/17`).
  simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append] at hp
  have hp84 : ∃ pre84 tail84 : List Ir.Column, pre84.length = 84 ∧
      pre84 ++ (spongeStructCols ++ tail84) <+: tbl'.columns.toList := by
    refine ⟨List.map msgCols (List.range' 0 34) ++
        ((Array.range 25).map fun i ↦
          ({ name := toString "state" ++ toString "_" ++ toString i,
             kind := ColumnKind.committed 0 } : Ir.Column)).toList ++
        ((Array.range 25).map fun i ↦
          ({ name := toString "middle" ++ toString "_" ++ toString i,
             kind := ColumnKind.committed 0 } : Ir.Column)).toList,
      (List.range' 0 17).flatMap (pairColsC "weight ") ++
        ((Array.range 2).map fun i ↦
          ({ name := toString "acc" ++ toString "_" ++ toString i,
             kind := ColumnKind.committed 0 } : Ir.Column)).toList ++
        (List.range' 0 17).flatMap weightStructCols ++ [sumIdCol, nextSumIdCol],
      by simp, ?_⟩
    simpa only [spongeStructCols, sumIdCol, nextSumIdCol, List.append_assoc, List.cons_append,
      List.nil_append] using hp
  obtain ⟨pre84, tail84, hpre84, hp84⟩ := hp84
  have h84 : r 84 = ind (z % 8 = 0) := by
    rw [rowOk_col hr hp84 (i := 84) (by
      rw [show (84 : ℕ) = 84 + 0 from rfl, getElem?_append_right_eq hpre84]; rfl),
      structureEval_pattern (by decide : 3 ≤ 64)]
    rfl
  have h85 : r 85 = ind (z % 8 ≠ 0) := by
    rw [rowOk_col hr hp84 (i := 85) (by
      rw [show (85 : ℕ) = 84 + 1 from rfl, getElem?_append_right_eq hpre84]; rfl),
      structureEval_add (isSeparable_constant _) (isSeparable_pattern _ _),
      structureEval_constant, structureEval_pattern (by decide : 3 ≤ 64), word_one]
    unfold ind
    rw [show (2 ^ 3 : ℕ) = 8 from rfl, show (0 : ℕ).toUInt64.toNat % 8 = 0 from rfl]
    by_cases hm : z % 8 = 0 <;> simp [hm, CharTwo.add_self_eq_zero]
  have h87 : r 87 = ind (z % 8 = 7) := by
    rw [rowOk_col hr hp84 (i := 87) (by
      rw [show (87 : ℕ) = 84 + 3 from rfl, getElem?_append_right_eq hpre84]; rfl),
      structureEval_times (isSeparable_pattern _ _) (isSeparable_lessThan _ _),
      structureEval_pattern (by decide : 3 ≤ 64),
      structureEval_lessThan (by decide : 15 < 64) (by decide) hz15]
    unfold ind
    have hlt : z < (32768 : UInt64).toNat := hz
    simp only [hlt, ↓reduceIte, mul_one, show (2 ^ 3 : ℕ) = 8 from rfl,
      show (7 : ℕ).toUInt64.toNat % 8 = 7 from rfl]
  have h88 : r 88 = gp (4098 + 2 * z) := by
    rw [rowOk_col hr hp84 (i := 88) (by
      rw [show (88 : ℕ) = 84 + 4 from rfl, getElem?_append_right_eq hpre84]; rfl),
      structureEval_rowIds (b := 4098) (s := 2) rfl rfl (by omega) hz15]
  have h89 : r 89 = gp (4099 + 2 * z) := by
    rw [rowOk_col hr hp84 (i := 89) (by
      rw [show (89 : ℕ) = 84 + 5 from rfl, getElem?_append_right_eq hpre84]; rfl),
      structureEval_rowIds (b := 4099) (s := 2) rfl rfl (by omega) hz15]
  have h90 : r 90 = gp (4097 + 2 * z) := by
    rw [rowOk_col hr hp84 (i := 90) (by
      rw [show (90 : ℕ) = 84 + 6 from rfl, getElem?_append_right_eq hpre84]; rfl),
      structureEval_rowIds (b := 4097) (s := 2) rfl rfl (by omega) hz15]
  -- Helper for tail columns starting at 127 (`weightStructCols` + `sum id` + `next sum id`).
  have hp127 : ∃ pre : List Ir.Column, pre.length = 127 ∧
      pre ++ ((List.range' 0 17).flatMap weightStructCols ++ [sumIdCol, nextSumIdCol]) <+:
      tbl'.columns.toList := by
    refine ⟨List.map msgCols (List.range' 0 34) ++
        ((Array.range 25).map fun i ↦
          ({ name := toString "state" ++ toString "_" ++ toString i,
             kind := ColumnKind.committed 0 } : Ir.Column)).toList ++
        ((Array.range 25).map fun i ↦
          ({ name := toString "middle" ++ toString "_" ++ toString i,
             kind := ColumnKind.committed 0 } : Ir.Column)).toList ++
        spongeStructCols ++
        (List.range' 0 17).flatMap (pairColsC "weight ") ++
        ((Array.range 2).map fun i ↦
          ({ name := toString "acc" ++ toString "_" ++ toString i,
             kind := ColumnKind.committed 0 } : Ir.Column)).toList,
      ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.length_range', List.length_cons,
        List.length_nil, Array.length_toList, Array.size_map, Array.size_range,
        length_flatMap_pairColsC, spongeStructCols]
    · simpa only [spongeStructCols, sumIdCol, nextSumIdCol, List.append_assoc, List.cons_append,
        List.nil_append] using hp
  obtain ⟨pre127, hpre127_len, hp127⟩ := hp127
  have hwid : ∀ s < 17, r (weightColBase s) = gp (128 * (z / 8) + 17 * (z % 8) + s) := by
    intro s hs
    have hge127 : 127 ≤ weightColBase s := by unfold weightColBase; split_ifs <;> omega
    have hlen_ws : ((List.range' 0 17).flatMap weightStructCols).length = 25 := by
      rw [length_flatMap_weightStructCols 0 17 (by decide)]; decide
    have hlt25 : weightColBase s - 127 < 25 := by unfold weightColBase; split_ifs <;> omega
    have hidx : (pre127 ++ ((List.range' 0 17).flatMap weightStructCols ++
        [sumIdCol, nextSumIdCol]))[weightColBase s]?.map Ir.Column.kind =
        some (ColumnKind.structure (Structure.gpowAffine s.toUInt64 weightSteps)) := by
      rw [show weightColBase s = 127 + (weightColBase s - 127) by omega,
        getElem?_append_right_eq hpre127_len,
        List.getElem?_append_left (by omega),
        (getElem?_flatMap_weightStructCols s hs).1]
      rfl
    rw [rowOk_col hr hp127 hidx]
    exact structureEval_weightId hs hz
  have hwgate : ∀ s, 9 ≤ s → s < 17 → r (weightColBase s + 1) = ind (z % 8 ≠ 7) := by
    intro s h9 hs
    have hge127 : 127 ≤ weightColBase s := by unfold weightColBase; split_ifs <;> omega
    have hlen_ws : ((List.range' 0 17).flatMap weightStructCols).length = 25 := by
      rw [length_flatMap_weightStructCols 0 17 (by decide)]; decide
    have hlt25 : weightColBase s + 1 - 127 < 25 := by unfold weightColBase; split_ifs <;> omega
    have hidx : (pre127 ++ ((List.range' 0 17).flatMap weightStructCols ++
        [sumIdCol, nextSumIdCol]))[weightColBase s + 1]?.map Ir.Column.kind =
        some (ColumnKind.structure (Structure.byLowBits (weightValid s))) := by
      rw [show weightColBase s + 1 = 127 + (weightColBase s + 1 - 127) by omega,
        getElem?_append_right_eq hpre127_len,
        List.getElem?_append_left (by omega),
        (getElem?_flatMap_weightStructCols s hs).2 h9]
      rfl
    rw [rowOk_col hr hp127 hidx]
    exact structureEval_weightGate h9 hs
  have h152 : r 152 = gp (1025 * (z / 1024) + z % 1024) := by
    have hlen152 : (pre127 ++ (List.range' 0 17).flatMap weightStructCols).length = 152 := by
      rw [List.length_append, hpre127_len, length_flatMap_weightStructCols 0 17 (by decide)]; decide
    have hidx : ((pre127 ++ (List.range' 0 17).flatMap weightStructCols) ++
        [sumIdCol, nextSumIdCol])[152]?.map Ir.Column.kind =
        some (ColumnKind.structure (Structure.gpowAffine 0 accSkip)) := by
      rw [show (152 : ℕ) = 152 + 0 from rfl, getElem?_append_right_eq hlen152]; rfl
    rw [← List.append_assoc] at hp127
    rw [rowOk_col hr hp127 hidx, show (0 : UInt64) = (0 : ℕ).toUInt64 from rfl,
      structureEval_accSkip (base := 0) (by decide) hz, Nat.add_zero]
  have h153 : r 153 = gp (1025 * (z / 1024) + z % 1024 + 1) := by
    have hlen152 : (pre127 ++ (List.range' 0 17).flatMap weightStructCols).length = 152 := by
      rw [List.length_append, hpre127_len, length_flatMap_weightStructCols 0 17 (by decide)]; decide
    have hidx : ((pre127 ++ (List.range' 0 17).flatMap weightStructCols) ++
        [sumIdCol, nextSumIdCol])[153]?.map Ir.Column.kind =
        some (ColumnKind.structure (Structure.gpowAffine 1 accSkip)) := by
      rw [show (153 : ℕ) = 152 + 1 from rfl, getElem?_append_right_eq hlen152]; rfl
    rw [← List.append_assoc] at hp127
    rw [rowOk_col hr hp127 hidx, show (1 : UInt64) = (1 : ℕ).toUInt64 from rfl,
      structureEval_accSkip (base := 1) (by decide) hz]
  -- Indexing helpers for `message` and `weights`.
  have hmsg : ∀ i < 34,
      ((List.range 34).map fun k ↦ colVar k).toArray[i]! = colVar i := by
    intro i hi
    simp [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi]
  have hwt : ∀ s < 17,
      ((List.range 17).map fun i ↦ pairColArrC (91 + 2 * i)).toArray[s]! = pairColArrC (91 + 2 * s) := by
    intro s hs
    simp [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hs]
  -- Constraints -> `CellsRow z r`.
  have hcon := compileCleanTable_constraints hc r noData hr.constraints
  rw [hst] at hcon
  dsimp only at hcon
  simp only [toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_flushDynamic, and_true] at hcon
  rw [constraints_weightAccum] at hcon
  obtain ⟨hcon_sp, hcon_wt⟩ := hcon
  simp only [toFlat_seq, toFlat_keccakCall, constraintsHoldFlat_append,
    constraintsHoldFlat_keccakInputs, constraintsHoldFlat_keccakOutputs, and_true] at hcon_sp
  rw [constraints_padConstr, constraints_stateZero] at hcon_sp
  obtain ⟨⟨-, hcon_st⟩, hcon_pad⟩ := hcon_sp
  have hCellsRow : CellsRow z r := by
    refine ⟨?_, ?_⟩
    · intro hz0 l hl
      have hlmem : colVar (34 + l) ∈ ((Array.range 25).map fun i ↦ colVar (34 + i)).toList := by
        rw [Array.toList_map, Array.toList_range]
        exact List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩
      have h0 := hcon_st (colVar (34 + l)) hlmem
      simp only [eval_colVar, h84, ind, hz0, ↓reduceIte, one_mul] at h0
      exact h0
    · intro hz7
      have hpad_at : ∀ k < 16, r (18 + k) = word ((if k = 0 then PAD_FIRST else 0) ||| (if k = 15 then PAD_LAST else 0)) := by
        intro k hk
        have hpmem : (18 + k, (if k = 0 then PAD_FIRST else 0) ||| (if k = 15 then PAD_LAST else 0)) ∈ padEntries :=
          List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
        have h0 := hcon_pad _ hpmem
        rw [hmsg (18 + k) (by omega)] at h0
        simp only [eval_colVar, h87, ind, hz7, ↓reduceIte, one_mul] at h0
        exact char2_eq_of_add_zero h0
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hpad_at 0 (by decide)
      · intro l hl1 hl2
        have h0 := hpad_at (l - 18) (by omega)
        have hne0 : l - 18 ≠ 0 := by omega
        have hne15 : l - 18 ≠ 15 := by omega
        simp only [hne0, hne15, ↓reduceIte, show 18 + (l - 18) = l by omega,
          show ((0 : UInt64) ||| 0) = 0 from rfl, word_zero] at h0
        exact h0
      · simpa using hpad_at 15 (by decide)
      · intro s hs9 hs17
        have h0 := hcon_wt s (List.mem_range'.mpr ⟨s, hs17, by omega⟩) (weightValid_all_ge hs9 hs17)
        rw [hwgate s hs9 hs17, hwt s hs17] at h0
        simp only [ind, hz7, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Nat.cast_one, one_mul,
          pairColArrC, SigPath.getElem!_map_range, Nat.reduceLT, eval_colVar,
          show 91 + 2 * s + 0 = 91 + 2 * s by omega,
          show 91 + 2 * s + 1 = 92 + 2 * s by omega] at h0
        exact h0
  -- Flushes: push and pull.
  obtain ⟨-, hi0, hi1, ho0, ho1, ho2⟩ : lookupChannel shared16.cmap "public" = .ok (chanId 1) ∧
      lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 ∧
      lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 ∧
      lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 ∧
      lookupChannel shared16.cmap "keccak_out_1" = .ok kch.out1 ∧
      lookupChannel shared16.cmap "keccak_out_2" = .ok kch.out2 :=
    lookupChannel_standardChannelMap _ _
  refine ⟨hCellsRow, ?_, ?_⟩
  · -- Push flushes -> `cellsPushes z r`.
    rw [compileCleanTable_flushes hc .push r noData, hst]
    dsimp only
    simp only [toFlat_seq, List.filterMap_append, flatTuples_flushDynamic, flatTuples_weightAccum,
      toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_full ho0 ho1 ho2,
      flatTuples_padConstr, flatTuples_stateZero, toFlat_pure, List.filterMap_nil]
    have hsum := eval_sumStepExpr
      ((List.range 17).map fun i ↦ pairColArrC (91 + 2 * i)).toArray
      ((List.range 34).map fun k ↦ colVar k).toArray r noData (List.range' 0 17) (colVar 125, colVar 126)
    have h17 : List.range' 0 17 = List.range 17 := by simp [List.range'_eq_map_range]
    have hsum0 : (r 125 + ((List.range' 0 17).map fun s ↦ mulPair0
        (Expression.eval ⟨r, noData⟩ (((List.range 17).map fun i ↦ pairColArrC (91 + 2 * i)).toArray[s]!)[0]!)
        (Expression.eval ⟨r, noData⟩ (((List.range 17).map fun i ↦ pairColArrC (91 + 2 * i)).toArray[s]!)[1]!)
        (Expression.eval ⟨r, noData⟩ ((List.range 34).map fun k ↦ colVar k).toArray[2 * s]!)
        (Expression.eval ⟨r, noData⟩ ((List.range 34).map fun k ↦ colVar k).toArray[2 * s + 1]!)).sum) =
        cellsSum0 r := by
      rw [h17, cellsSum0]
      exact congrArg (r 125 + ·) (congrArg List.sum (List.map_congr_left fun s hs ↦ by
        have hs17 := List.mem_range.mp hs
        rw [hwt s hs17, hmsg (2 * s) (by omega), hmsg (2 * s + 1) (by omega)]
        simp [pairColArrC, eval_colVar,
          show 91 + 2 * s + 1 = 92 + 2 * s by omega]))
    have hsum1 : (r 126 + ((List.range' 0 17).map fun s ↦ mulPair1
        (Expression.eval ⟨r, noData⟩ (((List.range 17).map fun i ↦ pairColArrC (91 + 2 * i)).toArray[s]!)[0]!)
        (Expression.eval ⟨r, noData⟩ (((List.range 17).map fun i ↦ pairColArrC (91 + 2 * i)).toArray[s]!)[1]!)
        (Expression.eval ⟨r, noData⟩ ((List.range 34).map fun k ↦ colVar k).toArray[2 * s]!)
        (Expression.eval ⟨r, noData⟩ ((List.range 34).map fun k ↦ colVar k).toArray[2 * s + 1]!)).sum) =
        cellsSum1 r := by
      rw [h17, cellsSum1]
      exact congrArg (r 126 + ·) (congrArg List.sum (List.map_congr_left fun s hs ↦ by
        have hs17 := List.mem_range.mp hs
        rw [hwt s hs17, hmsg (2 * s) (by omega), hmsg (2 * s + 1) (by omega)]
        simp [pairColArrC, eval_colVar,
          show 91 + 2 * s + 1 = 92 + 2 * s by omega]))
    simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      reduceCtorEq, false_and, and_self, ↓reduceIte, List.nil_append, List.append_nil,
      List.map_cons, List.map_nil, eval_constWord, eval_colVar, h153, hsum.1, hsum.2,
      hsum0, hsum1, cellsPushes]
  · -- Pull flushes -> `cellsPulls z r`.
    rw [compileCleanTable_flushes hc .pull r noData, hst]
    dsimp only
    simp only [toFlat_seq, List.filterMap_append, flatTuples_flushDynamic, flatTuples_weightAccum,
      toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_full ho0 ho1 ho2,
      flatTuples_padConstr, flatTuples_stateZero, toFlat_pure, List.filterMap_nil]
    have h17 : List.range' 0 17 = List.range 17 := by simp [List.range'_eq_map_range]
    have habsA : ∀ (off : ℕ) (n : ℕ) (hbound : off + n ≤ 25),
        (List.range n).map (fun i ↦ Expression.eval ⟨r, noData⟩
          (((Array.range 25).map fun l ↦
            if h : l < (((List.range 34).map fun k ↦ colVar k).toArray.extract 0 17).size then
              ((Array.range 25).map fun i ↦ colVar (34 + i))[l]! +
                (((List.range 34).map fun k ↦ colVar k).toArray.extract 0 17)[l]
            else ((Array.range 25).map fun i ↦ colVar (34 + i))[l]!)[off + i]!)) =
        (List.range n).map (fun i ↦ absorbAt r 34 0 (off + i)) := by
      intro off n hbound
      refine List.map_congr_left fun i hi ↦ ?_
      have hi' := List.mem_range.mp hi
      rw [SigPath.getElem!_map_range _ (by omega : off + i < 25)]
      have hexsz : (((List.range 34).map fun k ↦ colVar k).toArray.extract 0 17).size = 17 := by simp
      by_cases hlt : off + i < 17
      · simp only [hexsz, hlt, ↓reduceDIte, eval_add', SigPath.getElem!_map_range _ (by omega : off + i < 25),
          eval_colVar, absorbAt, ↓reduceIte, Nat.zero_add]
        congr 1
        simp
      · simp only [hexsz, hlt, ↓reduceDIte, SigPath.getElem!_map_range _ (by omega : off + i < 25),
          eval_colVar, absorbAt, ↓reduceIte]
    have habsB : ∀ (off : ℕ) (n : ℕ) (hbound : off + n ≤ 25),
        (List.range n).map (fun i ↦ Expression.eval ⟨r, noData⟩
          (((Array.range 25).map fun l ↦
            if h : l < (((List.range 34).map fun k ↦ colVar k).toArray.extract 17 34).size then
              ((Array.range 25).map fun i ↦ colVar (59 + i))[l]! +
                (((List.range 34).map fun k ↦ colVar k).toArray.extract 17 34)[l]
            else ((Array.range 25).map fun i ↦ colVar (59 + i))[l]!)[off + i]!)) =
        (List.range n).map (fun i ↦ absorbAt r 59 17 (off + i)) := by
      intro off n hbound
      refine List.map_congr_left fun i hi ↦ ?_
      have hi' := List.mem_range.mp hi
      rw [SigPath.getElem!_map_range _ (by omega : off + i < 25)]
      have hexsz : (((List.range 34).map fun k ↦ colVar k).toArray.extract 17 34).size = 17 := by simp
      by_cases hlt : off + i < 17
      · simp only [hexsz, hlt, ↓reduceDIte, eval_add', SigPath.getElem!_map_range _ (by omega : off + i < 25),
          eval_colVar, absorbAt, ↓reduceIte]
        congr 1
        simp
      · simp only [hexsz, hlt, ↓reduceDIte, SigPath.getElem!_map_range _ (by omega : off + i < 25),
          eval_colVar, absorbAt, ↓reduceIte]
    have habsA0 := by simpa only [Nat.zero_add] using habsA 0 14 (by decide)
    have habsB0 := by simpa only [Nat.zero_add] using habsB 0 14 (by decide)
    have hw_eq : (List.range' 0 17).flatMap (fun s ↦
        let tup := tupleOf [word weightCh, r (weightColBase s),
          Expression.eval ⟨r, noData⟩ (((List.range 17).map fun i ↦ pairColArrC (91 + 2 * i)).toArray[s]!)[0]!,
          Expression.eval ⟨r, noData⟩ (((List.range 17).map fun i ↦ pairColArrC (91 + 2 * i)).toArray[s]!)[1]!]
        if (weightValid s).all (· == 1) then [tup] else gated (r (weightColBase s + 1)) [tup]) =
        cellsWeightPulls z r := by
      rw [h17, cellsWeightPulls]
      refine List.flatMap_congr fun s hs ↦ ?_
      have hs17 := List.mem_range.mp hs
      rw [hwid s hs17, hwt s hs17]
      simp only [pairColArrC, SigPath.getElem!_map_range, Nat.reduceLT, eval_colVar,
        show 91 + 2 * s + 0 = 91 + 2 * s by omega,
        show 91 + 2 * s + 1 = 92 + 2 * s by omega]
      by_cases h9 : s < 9
      · simp only [weightValid_all_lt h9, h9, ↓reduceIte]
      · simp only [weightValid_all_ge (by omega) hs17, Bool.false_eq_true, h9, ↓reduceIte,
          hwgate s (by omega) hs17]
    rw [hw_eq]
    simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      reduceCtorEq, false_and, true_and, and_self, ↓reduceIte, List.nil_append, List.append_nil,
      List.map_cons, List.map_nil, eval_constWord, eval_colVar, h85, h88, h89, h90, h152,
      cellsPulls, kin, kout0, kout1, kout2, gated, List.cons_append, List.append_assoc]
    simp (disch := omega) only [map_getElem!_map_range, map_getElem!_map_range₀, eval_colVar,
      habsA0, habsA 14 11 (by decide), habsB0, habsB 14 11 (by decide)]

end LeanCircuitFormal.Da

end
