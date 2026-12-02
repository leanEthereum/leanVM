module

public import LeanCircuitFormal.Xmss.Vocab
public import LeanCircuitFormal.Compile
public import LeanCircuitFormal.Structure

/-!
# Helpers for `xmss chains`

The table builder's binds, Clean expressions' values, `oneBlockExpr`'s lanes, and the values of
the chains table's structure columns.
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss.Chains

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss

/-! ## The table builder -/

theorem run_bind {α β : Type} (x : TB α) (f : α → TB β) (s : CleanTB) :
    StateT.run (x >>= f) s = StateT.run (f (StateT.run x s).1) (StateT.run x s).2 := by
  rw [StateT.run_bind]; rfl

theorem run_pure {α : Type} (a : α) (s : CleanTB) : StateT.run (pure a : TB α) s = (a, s) := by
  rw [StateT.run_pure]; rfl

/-! ## Clean expressions -/

@[simp] theorem eval_colVar (env : Environment K) (i : Nat) :
    Expression.eval env (colVar i) = env.get i := rfl

@[simp] theorem eval_constWord (env : Environment K) (w : UInt64) :
    Expression.eval env (constWord w) = word w := rfl

@[simp] theorem eval_add' (env : Environment K) (a b : Expression K) :
    Expression.eval env (a + b) = Expression.eval env a + Expression.eval env b := rfl

@[simp] theorem eval_mul' (env : Environment K) (a b : Expression K) :
    Expression.eval env (a * b) = Expression.eval env a * Expression.eval env b := rfl

/-- Lane `l` of a one-block call's input is `oneBlockLanes` of its message's values. -/
theorem eval_oneBlockExpr (env : Environment K) (msg : Array (Expression K)) {l : Nat}
    (hl : l < STATE_LANES) :
    Expression.eval env (oneBlockExpr msg)[l]! =
      oneBlockLanes (msg.toList.map (Expression.eval env)) l := by
  have hl' : l < (oneBlockExpr msg).size := by simpa [oneBlockExpr] using hl
  rw [getElem!_pos _ l hl']
  simp only [oneBlockExpr, Array.getElem_map, Array.getElem_range, oneBlockLanes, List.length_map,
    Array.length_toList]
  by_cases h : l < msg.size
  · simp [h, List.getD_eq_getElem?_getD]
  · simp only [h, ↓reduceDIte, ↓reduceIte, beq_iff_eq, eval_constWord, RATE_LANES]

theorem map_oneBlock14 (env : Environment K) (msg : Array (Expression K)) :
    (List.range 14).map (fun i ↦ Expression.eval env (oneBlockExpr msg)[i]!) =
      (List.range 14).map (oneBlockLanes (msg.toList.map (Expression.eval env))) :=
  List.map_congr_left fun i hi ↦ eval_oneBlockExpr env msg (by
    have := List.mem_range.mp hi; simp only [STATE_LANES]; omega)

theorem map_oneBlock11 (env : Environment K) (msg : Array (Expression K)) :
    (List.range 11).map (fun i ↦ Expression.eval env (oneBlockExpr msg)[14 + i]!) =
      (List.range 11).map fun i ↦ oneBlockLanes (msg.toList.map (Expression.eval env)) (14 + i) :=
  List.map_congr_left fun i hi ↦ eval_oneBlockExpr env msg (by
    have := List.mem_range.mp hi; simp only [STATE_LANES]; omega)

/-- Two flushes under the same gate. -/
theorem ite_append_ite {α : Type} (p : Prop) [Decidable p] (a b : List α) :
    ((if p then a else []) ++ if p then b else []) = if p then a ++ b else [] := by
  split <;> rfl

/-! ## Field facts -/

theorem eq_zero_or_one_of_sq_add {x : K} (h : x * x + x = 0) : x = 0 ∨ x = 1 := by
  have h' : x * (x + 1) = 0 := by rw [mul_add, mul_one]; exact h
  rcases mul_eq_zero.mp h' with hx | hx
  · exact Or.inl hx
  · right
    have := congrArg (· + 1) hx
    simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
    exact this

/-! ## Row-index arithmetic -/

theorem sum_testBit' (z bits : Nat) :
    ((List.range bits).map fun k ↦ if z.testBit k then 2 ^ k else 0).sum = z % 2 ^ bits := by
  induction bits with
  | zero => simp [Nat.mod_one]
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.mod_pow_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (z / 2 ^ b) with h | h <;> simp [h]

/-- The wire identifiers' steps: bit `k` of the row index moves `2^k`, plus `2^(k-6)` for the
layer's skip. -/
def skipSteps : Array UInt64 :=
  (Array.range 11).map fun k =>
    ((1 : UInt64) <<< k.toUInt64) + (if k ≥ 6 then ((1 : UInt64) <<< (k - 6).toUInt64) else 0)

theorem skipSteps_toNat {k : Nat} (hk : k < 11) :
    (skipSteps[k]!).toNat = 2 ^ k + if 6 ≤ k then 2 ^ (k - 6) else 0 := by
  rw [getElem!_pos skipSteps k (by simpa [skipSteps] using hk)]
  simp only [skipSteps, Array.getElem_map, Array.getElem_range]
  interval_cases k <;> simp

theorem skipSteps_sum {z : Nat} (hz : z < 2048) :
    ((List.range skipSteps.size).map fun k ↦ if z.testBit k then skipSteps[k]!.toNat else 0).sum =
      z + z / 64 := by
  have hsize : skipSteps.size = 11 := by simp [skipSteps]
  rw [hsize, List.map_congr_left (g := fun k ↦ (if z.testBit k then 2 ^ k else 0) +
    if z.testBit k ∧ 6 ≤ k then 2 ^ (k - 6) else 0), List.sum_map_add, sum_testBit',
    Nat.mod_eq_of_lt (by omega), show 11 = 6 + 5 from rfl, List.range_add, List.map_append,
    List.sum_append, List.map_map]
  · have h0 :
        ((List.range 6).map fun k ↦ if z.testBit k ∧ 6 ≤ k then 2 ^ (k - 6) else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have : ¬ 6 ≤ k := by have := List.mem_range.mp hk; omega
      simp [this]
    have h1 : ((List.range 5).map ((fun k ↦ if z.testBit k ∧ 6 ≤ k then 2 ^ (k - 6) else 0) ∘
        (6 + ·))).sum =
          ((List.range 5).map fun k ↦ if (z / 2 ^ 6).testBit k then 2 ^ k else 0).sum := by
      refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
      rw [Nat.testBit_div_two_pow, Nat.add_comm k 6]
      simp
    rw [h0, h1, sum_testBit', Nat.mod_eq_of_lt (by omega)]
    simp
  · intro k hk
    have hk := List.mem_range.mp hk
    rw [skipSteps_toNat hk]
    by_cases hb : z.testBit k <;> by_cases h6 : 6 ≤ k <;> simp [hb, h6]

/-! ## Structure columns -/

/-- A structure column of a table's builder prefix holds its value on a checked row. -/
theorem structCol {t : Table} {cols : Array Column} (hpre : cols.toList <+: t.columns.toList)
    {z : Nat} {r : Row} (hr : RowOk t z r) (c : Nat) (hc : c < cols.size) (s : Ir.Structure)
    (hk : cols[c].kind = .structure s) : r c = structureEval s z := by
  have hlen := hpre.length_le
  simp only [Array.length_toList] at hlen
  have hct : c < t.columns.size := by omega
  refine hr.structureCols c hct s ?_
  have : t.columns[c] = cols[c] := by
    have h1 := hpre.getElem (i := c) (by simpa using hc)
    simpa using h1.symm
  rw [this, hk]

theorem word_ite (p : Prop) [Decidable p] : word (if p then 1 else 0) = ind p := by
  unfold ind; split <;> rfl

/-- `byLowBits` over a layer's 64 rows. -/
theorem structureEval_byLowBits64 (f : Nat → UInt64) (z : Nat) :
    structureEval (Structure.byLowBits ((Array.range GROUP).map f)) z = word (f (z % 64)) := by
  rw [structureEval_byLowBits_of_size (bits := 6) (by decide) (by simp [GROUP])]
  have h : z % 64 < 64 := Nat.mod_lt _ (by decide)
  simp [GROUP, Array.getD, h]

theorem chainOfRow_isSome (k : Nat) (hk : k < 64) :
    (xmssChainSpec.chainOfRow k).isSome = decide (6 ≤ k) := by
  have hc : GROUP - 1 - k < V ↔ 6 ≤ k := by simp only [GROUP, V]; omega
  simp only [xmssChainSpec]
  by_cases h : 6 ≤ k <;> simp [h, hc]

theorem active_eval (z : Nat) :
    structureEval (Structure.byLowBits ((Array.range GROUP).map fun k ↦
      if (xmssChainSpec.chainOfRow k).isSome then 1 else 0)) z = ind (chainActive z) := by
  rw [structureEval_byLowBits64, chainOfRow_isSome _ (Nat.mod_lt _ (by decide))]
  simp only [decide_eq_true_eq]
  exact word_ite _

theorem tag_eval (z : Nat) :
    structureEval (Structure.byLowBits ((Array.range GROUP).map fun k ↦
      match xmssChainSpec.chainOfRow k with | some c => xmssChainSpec.tag c | none => 0)) z =
      word (if chainActive z then 63 - z % 64 else 0).toUInt64 := by
  rw [structureEval_byLowBits64]
  have h : z % 64 < 64 := Nat.mod_lt _ (by decide)
  have hc : GROUP - 1 - z % 64 < V ↔ 6 ≤ z % 64 := by simp only [GROUP, V]; omega
  simp only [xmssChainSpec, chainActive]
  by_cases h6 : 6 ≤ z % 64
  · simp only [hc, h6, ↓reduceIte]
    rfl
  · simp only [hc, h6, ↓reduceIte]
    rfl

theorem high_eval (z : Nat) :
    structureEval (Structure.byLowBits ((Array.range GROUP).map fun k ↦
      if k < GROUP / 2 then 1 else 0)) z = ind (z % 64 < 32) := by
  rw [structureEval_byLowBits64]
  exact word_ite _

theorem highAct_eval (z : Nat) :
    structureEval (Structure.byLowBits ((Array.range GROUP).map fun k ↦
      (if k < GROUP / 2 then 1 else 0) * if (xmssChainSpec.chainOfRow k).isSome then 1 else 0)) z =
      ind (z % 64 < 32 ∧ chainActive z) := by
  rw [structureEval_byLowBits64, chainOfRow_isSome _ (Nat.mod_lt _ (by decide)), ← word_ite]
  unfold chainActive
  have h : z % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize z % 64 = k at *
  congr 1
  by_cases h1 : k < 32 <;> by_cases h2 : 6 ≤ k <;> simp [h1, h2, GROUP]

theorem lowAct_eval (z : Nat) :
    structureEval (Structure.byLowBits ((Array.range GROUP).map fun k ↦
      (1 - if k < GROUP / 2 then 1 else 0) *
        if (xmssChainSpec.chainOfRow k).isSome then 1 else 0)) z =
      ind (¬ z % 64 < 32 ∧ chainActive z) := by
  rw [structureEval_byLowBits64, chainOfRow_isSome _ (Nat.mod_lt _ (by decide)), ← word_ite]
  unfold chainActive
  have h : z % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize z % 64 = k at *
  congr 1
  by_cases h1 : k < 32 <;> by_cases h2 : 6 ≤ k <;> simp [h1, h2, GROUP]

theorem rowIds_eval {base stride : UInt64} {z : Nat} (hs : stride.toNat * 2 ^ 11 ≤ 2 ^ 64)
    (hz : z < 2048) (h : base.toNat + stride.toNat * z < 2 ^ 64 - 1) :
    structureEval (rowIds base stride 11) z = gp (base.toNat + stride.toNat * z) := by
  rw [rowIds, structureEval_gpowIndex hs (by simpa using hz), Nat.mod_eq_of_lt h]

theorem wireId_eval (base : UInt64) {z : Nat} (hz : z < 2048) (hb : base.toNat < 2 ^ 32) :
    structureEval (Structure.gpowAffine base skipSteps) z = gp (base.toNat + (z + z / 64)) := by
  rw [structureEval_gpowAffine, skipSteps_sum hz, Nat.mod_eq_of_lt (by omega)]

theorem forIn_count (p : Nat → Bool) (l : List Nat) (n : Nat) :
    Id.run (forIn l n fun k m ↦ if p k then ForInStep.yield (m + 1) else ForInStep.yield m) =
      n + l.countP p := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons]
    by_cases h : p a
    · simp only [h, ↓reduceIte]
      exact (ih (n + 1)).trans (by simp [h]; omega)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact (ih n).trans (by simp [h])

theorem chainOfRow_isNone (k : Nat) (hk : k < 64) :
    (xmssChainSpec.chainOfRow k).isNone = decide (k < 6) := by
  rw [← Option.not_isSome, chainOfRow_isSome k hk]
  by_cases h : k < 6
  · simp [h, show ¬ 6 ≤ k by omega]
  · simp [h, show 6 ≤ k by omega]

/-- The number of rows of a layer that open no chain. -/
theorem target_eq : xmssChainSpec.targetSum + 3 * (Id.run (forIn [:GROUP] 0 fun k (n : Nat) ↦
      if (xmssChainSpec.chainOfRow k).isNone then ForInStep.yield (n + 1)
      else ForInStep.yield n)).toUInt64 = 124 := by
  have hc : (List.range 64).countP (fun k ↦ (xmssChainSpec.chainOfRow k).isNone) = 6 := by
    rw [show 64 = 6 + 58 from rfl, List.range_add, List.countP_append,
      List.countP_eq_length.mpr, List.countP_eq_zero.mpr]
    · simp
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      rw [chainOfRow_isNone _ (by have := List.mem_range.mp hj; omega)]
      simp
    · intro k hk
      have := List.mem_range.mp hk
      rw [chainOfRow_isNone _ (by omega)]
      simpa using this
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, GROUP, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rw [forIn_count, ← List.range_eq_range', hc]
  decide

end LeanCircuitFormal.Xmss.Chains

end
